#!/usr/bin/env bash
# A skipped required check counts as passing, and a fork PR runs its own copy of the workflows. So:
#  - no self-hosted (goat-runners) job may be able to run on a fork PR, and
#  - every required check has a GitHub-hosted, checkout-free job of the same name that fails fork PRs.
# Run from the repo root.
exec python3 -I - <<'PY'
import glob, re, sys

SAME = "github.event_name != 'pull_request' || github.event.pull_request.head.repo.full_name == github.repository"
FORK = "github.event_name == 'pull_request' && github.event.pull_request.head.repo.full_name != github.repository"
REQUIRED = "check wasm32 firmware web-runtime coq native-macos native-ok verus".split()  # proof-gate is hosted for every PR

def parse(path):
    jobs, cur, in_jobs, in_on, on = {}, None, False, False, ""
    block = None
    for line in open(path).read().splitlines():
        if re.match(r"^on:", line): in_on = True; on += line; continue
        if re.match(r"^\S", line):
            in_on = False
            in_jobs = line.startswith("jobs:")
            continue
        if in_on: on += line
        if not in_jobs: continue
        m = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", line)
        if m: cur = jobs.setdefault(m[1], {"body": []}); continue
        if cur is None: continue
        cur["body"].append(line)
        m = re.match(r"^    (runs-on|if|name|needs):\s*(.*)$", line)
        if m: cur[m[1]] = m[2].strip().strip("\"")
    return jobs, ("pull_request" in on)

errors = []
fork_jobs = {}
for path in sorted(glob.glob(".github/workflows/*.yml")):
    jobs, on_pr = parse(path)
    safe = {}
    def is_safe(jid, seen=()):
        if jid in safe: return safe[jid]
        j = jobs[jid]
        cond = j.get("if", "")
        ok = cond in (SAME, f"always() && ({SAME})")
        if not ok and "runs-on" in j and cond and not re.search(r"always\(\)|failure\(\)|cancelled\(\)", cond):
            needs = re.findall(r"[A-Za-z0-9_-]+", j.get("needs", "").strip("[]").replace(",", " "))
            ok = any(n in jobs and n not in seen and is_safe(n, seen + (jid,)) for n in needs)
        if not ok and "runs-on" in j and not cond:
            needs = re.findall(r"[A-Za-z0-9_-]+", j.get("needs", "").strip("[]").replace(",", " "))
            ok = any(n in jobs and n not in seen and is_safe(n, seen + (jid,)) for n in needs)
        safe[jid] = ok
        return ok
    for jid, j in jobs.items():
        runs = j.get("runs-on", "")
        if on_pr and runs == "goat-runners" and not is_safe(jid):
            errors.append(f"{path}: {jid} runs on goat-runners and can run on a fork PR")
        name = j.get("name", jid)
        if j.get("if") == FORK:
            body = "\n".join(j["body"])
            if runs != "ubuntu-latest" or "uses:" in body or "exit 1" not in body:
                errors.append(f"{path}: fork job {jid} must run on ubuntu-latest, use no actions, and exit 1")
            fork_jobs[name] = path
        elif name in REQUIRED and "fork" in jid:
            errors.append(f"{path}: {jid} is named {name} but its if: is not the exact fork condition")

for name in REQUIRED:
    if name not in fork_jobs:
        errors.append(f"no fork-gate job named {name}")

print("\n".join(errors))
sys.exit(1 if errors else 0)
PY
