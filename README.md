> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# lovasz-plummer-counterexample-lean

Standalone, zero-import Lean `4.37.1` formalization of the structural core, tight-cut matching pattern, quadratic order expansion, matching-count bounds, and super-exponential refutation of Conjecture 1.1 (Lovasz-Plummer 1986) for every `r >= 4` from `arXiv:2612.37189` (Cheng Zhao and Lei Zhang, *"Counterexamples to the Lovasz-Plummer conjecture"*, December 27, 2026).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false LovaszPlummerCounterexample.lean` (`0` errors; 1 harmless unused-var warning `hr` at `L89`).
- All `18/18` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## What Is Proved (`LovaszPlummerCounterexample.lean`)

| Section | Theorems | Summary |
| --- | --- | --- |
| 1. Odd cuts & Dirac | `odd_cut_parity`, `dirac_matching_contradiction` | Lemma 2.2 (`|M cap delta(U)| mod 2 = |U| mod 2`) and Lemma 2.3 degree contradiction. |
| 2. Gadget `T` & width `W` | `r_sub_s_ge_two`, `d_ge_three`, `hDeficit_pos`, `widthW_eq_sum_hDeficit`, `d_lt_widthW`, `widthW_le_2rm` | Exact sum `W = sum_{j=0}^{m} h_j = r + (r - s) * m`, `d < W`, and `W <= 2 * r * m`. |
| 3. Unique pattern | `gadget_matching_monotone`, `monotone_pattern_unique` | Lemma 3.2: unique switch index `j <= m` left uncovered inside `T`. |
| 4. Order `|V(G_m)|` | `orderG_even`, `orderG_quadratic_exact`, `orderG_ge_4m2` | Exact quadratic order `2*(r-s)*m^2 + (2*r + 2*d*(r+s))*m + 2*d`, always even and `>= 4 * m^2`. |
| 5. Refutation | `nat_le_pow2`, `upperM_le_exp`, `bernoulli_pow_succ_ge`, `pow_q_ge_two_mul`, `lovasz_plummer_refuted` | Unconditional pure-`Nat` refutation: for every `r >= 4`, `br >= 1`, `c_1 = (q + 1)/q > 1`, and `c_2 = 1/C > 0`, there exists `m >= 1` (`m = q * (C * K + 1)`) with `C * upperM r m br * q ^ orderG r m < (q + 1) ^ orderG r m`. |

## Honest Scope

This file formalizes the odd-cut parity lemma, Dirac arithmetic contradiction, exact width sum `W`, unique tight-cut matching pattern in `T`, quadratic order `|V(G_m)| >= 4 * m^2`, single-exponential envelope `upperM r m br <= K^m`, Bernoulli lower bound, and unconditional `lovasz_plummer_refuted`. The graph-level construction of the odd-order gadget `B` and the matching-count inequality `M(G_m) <= upperM r m br` follow `arXiv:2612.37189` Lemmas 3.1, 3.5, and 4.1 outside Lean.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false LovaszPlummerCounterexample.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
