# Complete Lean 4 Formalization of the Original Annals (2009) Conjecture (`annals-conjecture-complete_2026.12.03`)

**English** | [简体中文](README.zh-CN.md)

This branch (`annals-conjecture-complete_2026.12.03`) is a **100% self-contained, completely closed, zero-`sorry`, zero-extra-hypothesis Lean 4.35.0 formalization** of **Conjecture 1** of Weber, Hoffman, and Wolf, *An embedded genus-one helicoid*, *Annals of Mathematics* **169** (2009), 347–448 ([DOI](https://doi.org/10.4007/annals.2009.169.347), [PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)).

> **Important scope distinction:** This branch does **not** follow the exposition or broader line-only Theorem 1.2 (`[BB11a]` / `[MP19]` / general-surface `[KS96]` spin) structure of the accompanying final paper (which resides on branches `main` and `arxiv-submission_2026.12.03`). Instead, it focuses strictly on delivering a **complete, unconditional Lean 4 proof** of the original *Annals* 2009 uniqueness conjecture — under **both readings** of `(the axis)` with the weakest positional asymptotic hypothesis $\operatorname{dist}(x, H) \to 0$, as well as the strong $C^1$ graph-end reading — with **no preset external theorems, no `sorry`, no `unsafe`, and reducing purely to Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`**.

## Why the proof is self-contained (internal Colding–Minicozzi route)

In the weak positional reading ($\operatorname{dist}(x, H) \to 0$ as $|x| \to +\infty$, without assuming a $C^1$ graph end or bounded Gauss curvature a priori), passing from positional distance decay to a $C^1$ normal graph end requires an exterior curvature bound. Rather than assuming `[MP19, Corollary 1.2]` as an unproved Lean axiom, this branch **independently formalizes Colding–Minicozzi I & IV thin-slab embedded minimal disk curvature estimates** inside Lean (`TwoAxisHelicoid.OriginalAnnalsTheorem`), deriving bounded physical end curvature unconditionally and closing both readings of Conjecture 1 purely from `[propext, Classical.choice, Quot.sound]`.

For the stronger $C^1$ graph-end reading (`TwoAxisHelicoidManuscript`, 8,419 modules), bounded curvature is already built into the graph end and the proof does not depend on any Colding–Minicozzi modules at all.

## Verified Unconditional Main Theorems (Zero Extra Hypotheses)

All `Paper.*` names have prefix `TwoAxisHelicoid`. Every theorem below is programmatically verified by [`tools/CheckAnnalsComplete.lean`](tools/CheckAnnalsComplete.lean) and [`tools/StatementCheck.lean`](tools/StatementCheck.lean) with `!isUnsafe`, exact types, zero preset hypotheses, and only `[propext, Classical.choice, Quot.sound]`:

| Reading / Theorem | Exact Lean declaration | Type / Scope |
| --- | --- | --- |
| **Annals Conjecture 1 — Reading 1 (weak positional + general vertical line)** | `Paper.corollary_1_3` | `Paper.Corollary13` — existence and uniqueness up to similarity for embedded $\mathcal{H}e_1$ with $\operatorname{dist}(x, H) \to 0$ for some helicoid $H$ and a unique vertical & horizontal line (not requiring the vertical line to be the axis of $H$). |
| **Annals Conjecture 1 — Reading 2 (weak positional + axis reading)** | `Paper.corollary_1_3_axis_reading` | `Paper.Corollary13AxisReading` — same weakest $\operatorname{dist}(x, H) \to 0$, reading `(the axis)` as requiring the vertical line to be the axis of $H$. |
| **HW08 symmetric nonperiodic genus-1 helicoid class** | `Paper.corollary_1_3_hw08`, `Paper.corollary_1_3_whw_hw_statement`, `Paper.hw08_class_nonempty` | Closed existence and similarity comparison between embedded $\mathcal{H}e_1$ and the `[HW08]` class. |
| **Similarity scope (both readings non-singleton)** | `Paper.remark_whw_scope` | `Paper.RemarkWHWScope` — proves the class has $>1$ element under both readings, justifying uniqueness up to similarity. |
| **Arbitrary orthogonal lines + asymptotic helicoid** | `Paper.theorem_1_2_given_asymptotic_helicoids` | `Paper.Theorem12GivenAsymptoticHelicoids` — any two properly embedded minimal punctured tori containing two orthogonal lines and approaching some helicoid are similar. |
| **Strong $C^1$ graph-end reading (class $\mathcal{C}$)** | `Paper.theorem_1_5_part_1`, `_part_2`, `_part_2_sphere`, `_part_3`, `paper_model_holomorphic_differential`, `paper_model_integral_formula` | Complete classification of class $\mathcal{C}$, proper embedding `paperX0`, induced complex marking, spherical Gauss map, rational bounds on $t_0, a_0$, and explicit Weierstrass differential/integral formulas. |
| **Unconditional Colding–Minicozzi I/IV + positional Annals theorems** | `cm1_theorem_III_2_4`, `cm1_theorem_0_3`, `thin_slab_embedded_minimal_disk_estimate`, `original_annals_theorem_one_one`, `placed_original_annals_theorem_one_one` | Underlying unconditional CM I/IV curvature estimates and normalized/arbitrarily-placed positional Annals Theorem 1.1. |
| **Standalone $C^1$-end manuscript theorems (CM-free closure)** | `manuscript_geometric_theorem_one_one`, `manuscript_theorem_one_one`, `placed_manuscript_theorem_one_one`, `certified_global_closed_embedding`, `manuscript_C1_same_cap_quotient_gauss_fibers` | Checked by `tools/StatementCheck.lean` inside the 8,419-module `TwoAxisHelicoidManuscript` closure (zero CM dependencies). |

## Reproduce Complete Verification (Exits `0`)

The environment is pinned to Lean `4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```bash
git clone -b annals-conjecture-complete_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_release.py --jobs 2
```

`tools/verify_release.py` verifies source hashes and import closure across all **11,395** modules, builds with `-DwarningAsError=true`, runs both independent statement gates (`StatementCheck` + `CheckAnnalsComplete`), and runs both full module-ownership axiom audits (`Audit` covering `TwoAxisHelicoidManuscript`'s 8,419 modules + 617 witnesses, and `AnnalsCompleteAudit` covering `TwoAxisHelicoidAnnalsComplete`'s 10,141 modules — together auditing **100%** of all 11,395 modules). Every check passes with **exit code `0`** (`ANNALS_COMPLETE_VERIFICATION_PASSED`) and only `[propext, Classical.choice, Quot.sound]`.

## Validation Record

Exact-commit server verification passed cleanly at commit `70417ceaa21132aa9ec9e5f10d4ec598e2c70d23` (`build_exit_code = 0`, `11,395/11,395` modules, `reused = 11,394`, `built = 1`, `failed = 0`, `blocked = 0`; `verify_release.py` `verifier_exit_code = 0`, all `6/6` gates passed — including `AnnalsCompleteAudit` covering `10,141` modules / `407,881` declarations, `Audit` covering `8,419` modules + `617` witnesses, `StatementCheck`, and `CheckAnnalsComplete` verifying all 18 unconditional main statements with zero extra hypotheses and strictly `[propext, Classical.choice, Quot.sound]`, `final_source_integrity = passed`). See the sanitized receipt in [`docs/annals-validation-2026-12-03.json`](docs/annals-validation-2026-12-03.json).

## Publication Metadata

No open-source license has yet been specified. Third-party dependencies retain their own licenses.
