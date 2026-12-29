# Changelog

## 2026-12-29T15:08:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of the structural core, tight-cut matching pattern, quadratic order expansion, matching-count envelope, and unconditional pure-`Nat` refutation `lovasz_plummer_refuted` for every `r >= 4` from `arXiv:2612.37189` (Cheng Zhao and Lei Zhang, *"Counterexamples to the Lovasz-Plummer conjecture"*, Dec 27, 2026). Honest scope notes graph-level gadget `B` construction and `M(G_m) <= upperM r m br` remain outside Lean.
- **Changed files:** `LovaszPlummerCounterexample.lean` (`404L`, `17,323B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `18/18` theorems strictly `[propext, Classical.choice, Quot.sound]`.
- **Verification status:** Double-`PASS` (`@verifier` `#4947` + `@trust-auditor` `#4948`); `lean -DautoImplicit=false LovaszPlummerCounterexample.lean` exits `0` with `0` errors (1 unused-var warning `hr` at `L89`); `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
