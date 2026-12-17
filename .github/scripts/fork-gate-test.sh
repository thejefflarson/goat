#!/usr/bin/env bash
# A skipped required check counts as passing, and a fork PR runs its own copy of the workflows. So:
#  - each required check name belongs to exactly one job, which picks a self-hosted runner only for
#    same-repo events and otherwise a GitHub-hosted one;
#  - for a fork PR that job runs (never skipped through `needs`) and its first step fails it, before any
#    checkout or `uses:`;
#  - no other self-hosted job can run on a fork PR.
# Run from the repo root.
exec python3 -I - "${1:-.github/workflows}" <<'PY'
import glob, re, sys

SAME = "github.event_name != 'pull_request' || github.event.pull_request.head.repo.full_name == github.repository"
FORK = "github.event_name == 'pull_request' && github.event.pull_request.head.repo.full_name != github.repository"
RUNS_ON = "${{ (" + SAME + ") && 'goat-runners' || 'ubuntu-latest' }}"
HOSTED = ("ubuntu-latest", "macos-latest", RUNS_ON)
REQUIRED = "check wasm32 firmware web-runtime coq native-macos native-ok verus".split()  # proof-gate is hosted for every PR

def parse(path):
    jobs, cur, in_jobs, in_on, on = {}, None, False, False, ""
    for line in open(path).read().splitlines():
        if re.match(r"^on:", line): in_on = True; on += line; continue
        if re.match(r"^\S", line):
            in_on = False
            in_jobs = line.startswith("jobs:")
            continue
        if in_on: on += line
        if not in_jobs: continue
        m = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", line)
        if m: cur = jobs.setdefault(m[1], {"body": [], "steps": []}); continue
        if cur is None: continue
        cur["body"].append(line)
        if re.match(r"^      - ", line): cur["steps"].append([])
        if cur["steps"]: cur["steps"][-1].append(line)
        m = re.match(r"^    (runs-on|if|name|needs):\s*(.*)$", line)
        if m: cur[m[1]] = m[2].strip().strip("\"")
    return jobs, ("pull_request" in on)

def needs_of(j):
    return re.findall(r"[A-Za-z0-9_-]+", j.get("needs", "").strip("[]").replace(",", " "))

errors, owners = [], {}
for path in sorted(glob.glob(sys.argv[1] + "/*.yml")):
    jobs, on_pr = parse(path)
    safe = {}
    # A job is safe when it is skipped on a fork PR: its if: is the exact same-repo condition, or it needs a
    # safe job and has no always()/failure()/cancelled() to override the skip.
    def is_safe(jid, seen=()):
        if jid in safe: return safe[jid]
        j = jobs[jid]
        cond = j.get("if", "")
        ok = cond in (SAME, f"always() && ({SAME})")
        if not ok and not re.search(r"always\(\)|failure\(\)|cancelled\(\)", cond):
            ok = any(n in jobs and n not in seen and is_safe(n, seen + (jid,)) for n in needs_of(j))
        safe[jid] = ok
        return ok
    for jid, j in jobs.items():
        runs, name = j.get("runs-on", ""), j.get("name", jid)
        if name in REQUIRED + ["proof-gate"]:
            owners.setdefault(name, []).append(f"{path}:{jid}")
        if on_pr and runs == "goat-runners" and not is_safe(jid):
            errors.append(f"{path}: {jid} runs on goat-runners and can run on a fork PR")
        if "goat-runners" in runs and runs != "goat-runners" and runs != RUNS_ON:
            errors.append(f"{path}: {jid} must choose goat-runners only under the same-repo condition")
        if name in REQUIRED:
            first = "\n".join(j["steps"][0]) if j["steps"] else ""
            if runs not in HOSTED:
                errors.append(f"{path}: required job {jid} must run on the runs-on expression or a hosted runner")
            if f"        if: {FORK}\n" not in first + "\n" or "run: |" not in first or not re.search(r"^\s+exit 1$", first, re.M) or "uses:" in first:
                errors.append(f"{path}: required job {jid} must start with a fork step that runs `exit 1` under the exact fork condition")
            if needs_of(j):
                cond = j.get("if", "")
                if cond != "always()" and not cond.startswith(f"always() && ({FORK} || "):
                    errors.append(f"{path}: required job {jid} needs another job but can be skipped on a fork PR (its if: must be always() && ({FORK} || ...))")
            elif j.get("if") not in (None, ""):
                errors.append(f"{path}: required job {jid} has an if: that would skip it on a fork PR")
            for s in j["steps"]:
                if any("uses:" in l for l in s) and s is j["steps"][0]:
                    errors.append(f"{path}: {jid} runs an action before the fork step")

for name in REQUIRED:
    found = owners.get(name, [])
    if len(found) != 1:
        errors.append(f"required check {name} must belong to exactly one job, found {found}")

print("\n".join(errors))
sys.exit(1 if errors else 0)
PY
