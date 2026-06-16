# leanlift × lean-opt — C++→Lean lane quality

Bit-exact L1 verification of the LLM-translated optimization kernels, per
translation lane. `✓` = the lane produced a bit-exact-verified Lean model
(with the repair-iteration count); `✗` = no conformant model within
max_iters; `skip` = lane not available on this machine.

| kernel | claude | skill | gemma | qwen |
|---|:-:|:-:|:-:|:-:|
| **gss** (golden-section) | ✓ 1 it / 1s | ✓ 1 it / 30s | ✗ | skip |
| **gd** (gradient-descent) | ✓ 1 it / 1s | ✓ 1 it / 18s | ✗ | skip |
| **hj** (hooke-jeeves) | ✓ 1 it / 0s | ✓ 1 it / 19s | ✗ | skip |

_Reference lane: `claude`. Local: `gemma` (gemma4:e4b, 16 GB-class)._
_`qwen` + 24 GB Gemma run on the RTX 6000 Pro / M4 boxes — see `lanes/`._
