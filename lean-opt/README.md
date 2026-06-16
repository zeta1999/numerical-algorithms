# lean-opt — numerical optimization kernels, verified by leanlift

A ladder of **C++/embedded-numerical optimization** kernels, each *lifted into a
Lean 4 model and proven the same function* by [leanlift](../../leanlift)'s
bit-exact differential execution. This folder is the **driver**: the kernels live
as leanlift examples (so `lift verify` works with repo-relative paths); `ci.sh`
here builds everything, runs the verifications, sweeps the **four C++→Lean
translation lanes**, and writes a lane-quality report.

## The ladder (all `double`, bit-exact vs C++)

| kernel | example | algorithm | property checked (L1) |
|---|---|---|---|
| 1D optimization | `opt-gss` | golden-section search | `a ≤ x ≤ b ∧ \|x−3\| ≤ ½·tol + √ε` |
| multi-D w/ gradient | `opt-gd` | fixed-step gradient descent | `0 ≤ f(x_K) ≤ f(x_0)` (descent, η ≤ 1) |
| derivative-free (à la NLOpt) | `opt-hj` | Hooke–Jeeves pattern search | `0 ≤ f(best) ≤ f(start)` |

Each kernel is `double`-only, uses just `+ − × ÷ √` and comparisons (so C++
`double` and Lean's native binary64 `Float` agree **bit-for-bit** under
`-ffp-contract=off`), and runs a **bounded** loop. The matching hand-written Lean
models are the ground truth; `cpp-opt-*` ask an LLM to reproduce them.

## The four translation lanes

The C++→Lean step is performed by an **agent**, on a swappable backend
(`lift verify --lane <name> cpp-opt-<k>`):

| lane | backend | where |
|---|---|---|
| `claude` | `claude -p` (reference) | local |
| `skill`  | same, driven from [`SKILL.md`](../../leanlift/SKILL.md) | local |
| `gemma`  | `gemma4:e4b` via ollama (16 GB class) | local (this machine) |
| `qwen`   | Qwen3 on an OpenAI-compatible endpoint | RTX 6000 Pro box (env-configured) |

`qwen` (and a 24 GB-class Gemma) run on other machines — they are env-configured
and **skipped** until their endpoints are supplied (see `lanes/`). The lanes
double as a **model-quality comparison**: who produces a bit-exact-verified
translation, and in how many repair iterations.

## Run

```bash
./ci.sh                       # build + verify hand models + sweep available lanes
LANES="claude gemma" ./ci.sh  # restrict the lane matrix
KERNELS="gss" ./ci.sh         # restrict the kernels
```

Outputs land in `report/`: `lanes.md` (the comparison table) and `lanes.json`.
Model responses are content-addressed under `leanlift/.leanlift-cache/`, so a
second run is free and deterministic.

## Layout

```
lean-opt/
  ci.sh            # build → verify → lane sweep → report
  lanes/
    gemma.env      # local ollama config (16 GB-class Gemma)
    qwen.env.example  # template for the RTX 6000 Pro endpoint
  report/          # generated: lanes.md, lanes.json, per-kernel report.json
```

The kernels + Lean models themselves live in `leanlift/examples/opt/` and
`leanlift/lean/LeanLift/Float.lean` (the audited float library).
