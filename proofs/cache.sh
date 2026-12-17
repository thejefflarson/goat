#!/bin/sh
# A content-addressed cache of compiled proofs, shared by every worktree.
#
#   cache.sh restore          copy cached .vo/.vos/.vok/.glob into this directory
#   cache.sh save             store the up-to-date ones that the cache lacks
#   cache.sh prune [--unused | DAYS]
#                             drop entries not in the current tree, or not
#                             restored for DAYS days (default 30)
#   cache.sh status           say how many files the cache would restore
#
# Each .v file has a key: the hash of the Rocq version, a digest of every
# installed library .vo (Corelib, Stdlib, Metalib, ...), the _CoqProject flags,
# the file's text and the keys of the files it Requires. A changed file,
# dependency or library therefore changes the key of everything downstream, and
# a stale .vo is never restored. Rocq also refuses to load a .vo whose
# dependencies' digests differ, which backstops the key.
#
# The key names sources, not bytes: two builds of one source can differ, and an
# entry saved against one build of a dependency is inconsistent with another.
# So each entry records the digest of every dependency .vo it was built against
# (the "deps" file), and restore skips an entry unless those digests match the
# dependencies now in the tree. See README.md, "Compiled-proof cache".
#
# The cache lives at $GOAT_COQ_CACHE, by default .coq-cache/ at the root of the
# main checkout (gitignored), so every worktree of the repository shares it.
# Entries are written to a scratch directory and renamed into place, so
# concurrent builds never see a half-written entry.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
if [ -z "${GOAT_COQ_CACHE:-}" ]; then
  if common=$(git -C "$here" rev-parse --path-format=absolute --git-common-dir 2>/dev/null); then
    GOAT_COQ_CACHE=$(dirname "$common")/.coq-cache
  else
    GOAT_COQ_CACHE=${HOME:-/tmp}/.cache/goat-coq
  fi
fi
export GOAT_COQ_CACHE
export ROCQ=${ROCQ:-rocq}

cd "$here"
exec python3 -I - "$here" "$@" <<'PY'
import hashlib, os, shutil, subprocess, sys, time

here, cmd, *args = sys.argv[1:] or [None, "help"]
cache = os.environ["GOAT_COQ_CACHE"]
rocq = os.environ["ROCQ"]
EXTS = (".vo", ".vos", ".vok", ".glob")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def project():
    flags, files = [], []
    for line in open("_CoqProject"):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        (files if line.endswith(".v") else flags).append(line)
    return flags, files


def stdlib_digest():
    # Every installed .vo, not only the ones we load: a rebuilt Corelib keeps its
    # version string but changes its digests, and Rocq then refuses our .vo files.
    where = subprocess.run([rocq, "c", "-where"], capture_output=True, text=True, check=True).stdout.strip()
    h = hashlib.sha256()
    for root, dirs, names in os.walk(where):
        dirs.sort()
        for name in sorted(names):
            if name.endswith(".vo"):
                path = os.path.join(root, name)
                h.update(os.path.relpath(path, where).encode())
                h.update(sha(open(path, "rb").read()).encode())
    return h.hexdigest()


def keys():
    """Return (order, deps, key) with files in dependency order."""
    flags, files = project()
    version = subprocess.run([rocq, "--version"], capture_output=True, text=True, check=True).stdout
    version += stdlib_digest()
    out = subprocess.run([rocq, "dep", "-R", ".", "Goat"] + files,
                         capture_output=True, text=True, check=True).stdout
    deps = {f[:-2]: [] for f in files}
    for line in out.replace("\\\n", " ").splitlines():
        if ":" not in line:
            continue
        left, right = line.split(":", 1)
        stem = left.split()[0][:-3]
        deps[stem] = sorted(d[:-3] for d in right.split() if d.endswith(".vo"))
    key, order, seen = {}, [], set()

    def visit(stem):
        if stem in seen:
            return
        seen.add(stem)
        for d in deps[stem]:
            visit(d)
        h = hashlib.sha256()
        h.update(version.encode())
        h.update("\n".join(flags).encode())
        h.update(sha(open(stem + ".v", "rb").read()).encode())
        for d in deps[stem]:
            h.update(key[d].encode())
        key[stem] = h.hexdigest()
        order.append(stem)

    sys.setrecursionlimit(10000)
    for f in files:
        visit(f[:-2])
    return order, deps, key


def entry(k):
    return os.path.join(cache, k[:2], k)


def same(a, b):
    return os.path.exists(b) and open(a, "rb").read() == open(b, "rb").read()


def built_against(stem, deps):
    """Digests of the dependency .vo files in the tree, or None if one is missing."""
    try:
        return "".join("%s %s\n" % (d, sha(open(d + ".vo", "rb").read())) for d in deps[stem])
    except FileNotFoundError:
        return None


def restore(order, deps, key):
    hit = 0
    for stem in order:
        src = entry(key[stem])
        try:
            recorded = open(os.path.join(src, "deps")).read()
        except FileNotFoundError:
            continue
        if not os.path.isfile(os.path.join(src, stem + ".vo")) or recorded != built_against(stem, deps):
            continue
        hit += 1
        os.utime(src)
        for ext in EXTS:
            s, d = os.path.join(src, stem + ext), stem + ext
            if not os.path.exists(s):
                continue
            if same(s, d):
                os.utime(d)
            else:
                tmp = d + ".tmp%d" % os.getpid()
                shutil.copyfile(s, tmp)
                os.replace(tmp, d)
    print("cache: restored %d of %d compiled files from %s" % (hit, len(order), cache))


def fresh(stem, deps):
    try:
        vo = os.stat(stem + ".vo").st_mtime_ns
    except FileNotFoundError:
        return False
    if vo < os.stat(stem + ".v").st_mtime_ns:
        return False
    for d in deps[stem]:
        try:
            if os.stat(d + ".vo").st_mtime_ns > vo:
                return False
        except FileNotFoundError:
            return False
    return True


def save(order, deps, key):
    added = 0
    scratch = os.path.join(cache, "tmp")
    os.makedirs(scratch, exist_ok=True)
    for stem in order:
        dest = entry(key[stem])
        against = built_against(stem, deps)
        if os.path.isdir(dest) or against is None or not fresh(stem, deps):
            continue
        tmp = os.path.join(scratch, "%s.%d" % (key[stem], os.getpid()))
        shutil.rmtree(tmp, ignore_errors=True)
        os.makedirs(os.path.join(tmp, os.path.dirname(stem)))
        for ext in EXTS:
            if os.path.exists(stem + ext):
                shutil.copyfile(stem + ext, os.path.join(tmp, stem + ext))
        open(os.path.join(tmp, "deps"), "w").write(against)
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        try:
            os.rename(tmp, dest)
            added += 1
        except OSError:
            shutil.rmtree(tmp, ignore_errors=True)
    print("cache: saved %d new entries to %s" % (added, cache))


def entries():
    for shard in sorted(os.listdir(cache)) if os.path.isdir(cache) else []:
        if len(shard) == 2:
            for k in os.listdir(os.path.join(cache, shard)):
                yield os.path.join(cache, shard, k)


def prune(arg, key):
    if arg == "--unused":
        keep = {entry(k) for k in key.values()}
        drop = [e for e in entries() if e not in keep]
    else:
        cutoff = time.time() - 86400 * float(arg or 30)
        drop = [e for e in entries() if os.stat(e).st_mtime < cutoff]
    for e in drop:
        shutil.rmtree(e, ignore_errors=True)
    print("cache: pruned %d entries" % len(drop))


order, deps, key = keys()
if cmd == "restore":
    restore(order, deps, key)
elif cmd == "save":
    save(order, deps, key)
elif cmd == "prune":
    prune(args[0] if args else None, key)
elif cmd == "status":
    hit = sum(os.path.isfile(os.path.join(entry(key[s]), "deps")) for s in order)
    print("cache: %d of %d files cached in %s" % (hit, len(order), cache))
else:
    sys.exit(__doc__ or "usage: cache.sh restore|save|prune|status")
PY
