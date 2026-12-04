# arXiv Submission Formalization Scope (`arxiv-submission_2026.12.03`)

**English** | [简体中文](ARXIV_SCOPE.zh-CN.md)

This branch (`arxiv-submission_2026.12.03`) is the reproducible Lean 4.35.0 citation snapshot accompanying the arXiv submission of *Proof of the Weber–Hoffman–Wolf conjecture* ([PDF](../paper/two-axis-helicoid-uniqueness.pdf), [LaTeX](../paper/two-axis-helicoid-uniqueness.tex)). Compared to the unamended baseline manuscript (`SHA-256` recorded below), the mathematical content and all 92 numbered statements of Sections 1–12 are verbatim untouched; only the `Formal verification` subsection, the Appendix A snapshot note, 26 Appendix A `Relation` cells (distinguishing `e5d5b1de` partial correspondences from `f78801ce` full closures while keeping all `204` `e5d5b1de` declaration names intact), the `[TAH26]` bibliography entry, and two minor `pdflatex` compatibility lines (`xcolor`/`tikz` load order and ASCII citation key `Per26`) were updated for arXiv submission.

## Quick Verification

To verify the complete formalized scope of this arXiv branch end-to-end (returns exit code `0` and prints `ARXIV_SCOPE_VERIFICATION_PASSED`):

```bash
git clone -b arxiv-submission_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_arxiv_scope.py --jobs 2
```

`tools/verify_arxiv_scope.py` checks:
1. Complete source/dependency/toolchain integrity (`source_inventory.json`, `tools/audit-module-inventory.json`, `lean-toolchain`, `lake-manifest.json`) across all **12,660** published modules.
2. Strict Lean `4.35.0` compilation with warnings treated as errors (`-DwarningAsError=true`).
3. All **24** module-ownership axiom audits (`Audit`, `PaperAudit`, `AlignmentAudit`..`AlignmentSupplement21Audit`) covering **100%** of the 12,660 modules with only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
4. `StatementCheck`, `CheckPaperTheorems`, all **22** hardened rigid-universe exact-type alignment checkers (**157** exact statements, `!isUnsafe`, zero type-unchecked `extra` declarations), and the dedicated arXiv scope gate [`tools/CheckArxivPaperScope.lean`](../tools/CheckArxivPaperScope.lean) (checking all **11** closed main theorems, both explicit model-formula theorems, all **4** negative controls, conditional `[BB11a] => Theorem 1.2`, and all **10** Section 11 `cited as the proof` / zero-uniqueness declarations).
5. Transparent cross-check of [`tools/FinalPaperAcceptance.lean`](../tools/FinalPaperAcceptance.lean): unmodified and never weakened, confirming zero hard errors and honestly recording that unconditional `Paper.theorem_1_2 : Paper.Theorem12` remains absent (consistent with the manuscript's own disclosure on pp. 5–6).

For the stricter unconditional-Theorem-1.2 acceptance run (which returns exit code `1` specifically because unconditional `Paper.Theorem12` is not yet closed), run `python3 tools/verify_release.py --jobs 2`.

---

## Complete Accounting: What IS Formalized vs. What Is NOT Yet Formalized

Across all **92 numbered environments (228 clauses/contexts)** in `paper/two-axis-helicoid-uniqueness.tex` (catalogued line-by-line in [`paper-alignment.json`](paper-alignment.json), whose `reference_sha256`, line numbers, and historical appendix labels index the unamended baseline manuscript whose 92 numbered statements are verbatim identical to the arXiv submission `.tex`, with `0` unaudited items and `0` unresolved symbol references):

- **Environments with no `open` or `partial` clauses (`87 / 92` numbered environments, containing `206` clauses/contexts); across all `92` environments, `216 / 228` clauses/contexts have no open or partial gap (including `10` non-open items inside the `5` partially completed environments):**
  - `160` clauses `matched`, `23` `definition-matched`, `32` `shared-context`, `1` `interpretation` (Conjecture 1.1).
  - **100% (`204 / 204`)** of the deduplicated project-internal Lean names cited in the manuscript's `e5d5b1de` snapshot (Introduction pp. 5–6, Section 11, and Appendix A pp. 90–97), together with the two Mathlib identifiers `tsum` and `deriv`, remain present and verified without deletion.
  - **100% of the statements the manuscript cites Lean as the proof for** (Section 11 numerical/interval theorems: Lemmas 11.3, 11.4, 11.5, 11.6, 11.7, Definition-Lemma 11.9, Lemma 11.10, plus Definition-Theorem 11.8).
- **Explicitly NOT yet fully formalized (`5` numbered environments: `1.2`, `2.9`, `4.5`, `8.1`, `8.2`; `12 / 228` clauses — `3` `open`, `9` `partial`):**
  - **Every single one** of these remaining 5 environments is already explicitly disclosed as unformalized / hypothesis-only / `none` / `related` in the historical `e5d5b1de` disclosure (`Formal verification`, pp. 5–6, and Appendix A, pp. 90–97).

### 1. What IS Formalized and Kernel-Verified

| Manuscript section | Scope verified in this branch (`[propext, Classical.choice, Quot.sound]` only) |
| --- | --- |
| **Section 1** (`1.3`, `1.4`, `1.5`) | **Fully closed:** Corollary 1.3 (both readings of “the axis” plus HW08 class comparison and nonemptiness `hw08_class_nonempty_c1_graph`), Remark 1.4 (`remark_whw_scope` + exact `infDist_similarity_eq`), Theorem 1.5(1)–(3) literally matching the paper (actual `paperX0`, `IsProperMap paperX0`, induced complex marking, spherical Gauss map `g ∘ X = g₁`, and rational enclosures of `t₀, a₀`), plus the original weak-positional theorems `original_annals_theorem_one_one` and `placed_original_annals_theorem_one_one`. |
| **Section 2** (`2.1`–`2.8`, `2.9(1)`) | **Fully closed:** All helicoid, Weierstrass, rhombic-lattice, and $\wp_t$ preliminaries (including orientation conventions and real-locus identities not present at `e5d5b1de`), plus Construction-Theorem 2.9(1) unconditionally from raw geometry and the implication `2.9(2)+(3) ⇒ 2.9(4)` unconditionally for every raw `PaperSurface` (no straight-line, symmetry, or flux assumptions). |
| **Section 3** (`3.1`–`3.10`) | **Fully closed:** `C¹` graph end invariance, class $\mathcal{C}$, Claim 3.3(1)–(2), exterior graph bounds, line intersection and horizontal/vertical classification, and full Proposition 3.10 standard position without vertical-axis restriction. |
| **Section 4** (`4.1`–`4.4`, `4.6`, plus `2.9(4) ⇒ 4.5`) | **Closed except unconditional 4.5:** Normal tubular neighborhood with derivative bounds (4.1), tail-angle constant (4.2), one-end topology (4.3), general single-end `C¹` graph criterion (4.4, lifting the narrower `e5d5b1de` class), Proposition 4.6 (`no_compact_boundaryless_minimal_surface` and HW08/$\mathcal{H}e_1$ membership), and `paper_proposition_4_5 : 2.9(4) ⇒ 4.5` unconditionally without external `[MP19]` curvature hypotheses. |
| **Sections 5–7** (`5.1`–`5.6`, `6.1`–`6.9`, `7.1`–`7.4`) | **Fully closed:** Half-turn involutions (including `OnePoint M` compactification), Lemmas 5.2–5.3 (both missing at `e5d5b1de`), end pole structure, rhombic torus normalization with uniqueness of `t` and `±J`, height/Gauss divisors, integer normal form `g_m`, unique logarithmic formula, all six geometric/phase clauses of 7.2, helicoid intersection principle 7.3, and `m ∈ {0, 1}` (7.4). |
| **Section 8** (`8.1(1)–(3)(6)`, `8.2(1)(7)`, `8.3`–`8.8`, plus compact/punctured genus-1 homology theory & open-plane `8.1(4), 8.2(2)–(4)`) | **Closed at full homology level for compact genus-1 and punctured genus-1 surfaces; for general non-punctured genus-1 open subsets and general planar open domains, `8.1(4)` and `8.2(2)–(4)` are closed at homology level while `8.2(5)` is proved on regular closed curves; regular-curve level closed on arbitrary genus; Proposition 8.7 and Theorem 8.8 closed:** Actual `[KS96]` spin structures, Weierstrass spinor sections `g dh / 4` (8.3), Lemma 8.4 via abstract `SpinHolomorphicAtlas`, Definition-Proposition 8.5(1)–(4) with literal induced spin isomorphism for all `m : ℤ`, smooth ball cap (8.6), Proposition 8.7 (`Arf = +1` for every `M ∈ 𝒞`), Theorem 8.8 (`m = 1`), curve-level 8.1(4) & 8.2(3)–(5) + `H¹(Y; ℤ/2)` torsor + smooth closed spin lifts on arbitrary Riemann surfaces, plus 49 all-genus spin/multicurve modules in `Supplement21`. (Homology-level 8.2(5) naturality on arbitrary non-curve homology classes of general non-punctured genus-1 open subsets and planar open domains remains open.) |
| **Sections 9–12** (`9.1`–`9.8`, `10.1`–`10.16`, `11.1`–`11.10`, `12.1`) | **Fully closed:** All period reductions (including continuous-loop period vanishing), dual-lattice small-`t` asymptotics, every Section 11 numerical certificate cited as the proof (`11.3`–`11.7`, `11.9`, `11.10`) and global zero uniqueness (`11.8`), and full model reconstruction (`12.1(1)–(2)` with explicit holomorphic differential & integral formulas). |
| **Additional unconditional results beyond `e5d5b1de`** | Independent formalization of the CM IV one-sided curvature estimate in the form used in our application (`OneSidedEmbeddedMinimalDiskEstimate` via `paper_unconditional_one_sided_disk_estimate`, quantifying over disk patches inside globally closed-embedded minimal surfaces with the boundary conditions verified here, rather than the broader local-disk statement of `[CM04, Theorem 0.2]`) and Corollary 0.4, global continuous unit normal & blowdown lamination atlases, unconditional halfspace/origin-plane double-leaf barriers, unconditional Osserman/Bernstein Gauss-cap omission planarity (`PaperUnconditionalGaussCapPlanarity`), intrinsic smooth universal cover & Perron–Green uniformization, and conditional reductions from twisting cones / two-graph pairs / vertical blowdown profiles to Theorem 1.2. |

### 2. What Is Explicitly NOT Yet Formalized (Matches Manuscript Disclosures)

| Clause(s) | Status | Exact manuscript disclosure (`main_sysv2.pdf`) | Remaining mathematical obligation |
| --- | --- | --- | --- |
| **Theorem 1.2** | `open` | Introduction p. 6 (*“No theorem of [TAH26] states Theorem 1.2 or Corollary 1.3”*); Appendix A p. 97 (`related`). | Unconditional `Paper.theorem_1_2 : Paper.Theorem12` without asymptotic-end premise. (Conditional `theorem_1_2_of_bernstein_breiner` under `[BB11a]` — matching the paper's proof — IS proved.) |
| **Construction-Theorem 2.9(2)–(3)** and **2.9(4)** | `open` / `partial` | Appendix A p. 90 (*“appears only as a hypothesis (a Lean proposition without proof)”*). | Deriving conformal compactification `2.9(2)` and meromorphic double-pole end data `2.9(3)` unconditionally from raw minimal surface PDE (without straight-line assumptions). Note: `2.9(1)` and `(2)+(3) ⇒ (4)` ARE unconditionally proved. |
| **Proposition 4.5** | `partial` | Appendix A p. 92 (*“related (`[BB11a, Theorem 1.1]` appears in Lean only as a hypothesis)”*). | Unconditional membership `M ∈ 𝒞` awaits unconditional `2.9(4)`. Note: `2.9(4) ⇒ 4.5` IS unconditionally proved without `[MP19]`. |
| **Definition 8.1(4)–(5)** and **Lemma 8.2(2)–(6)** (`2` environments) | `partial` | Appendix A p. 93 (`8.1–8.4`: *“none (Lean does not formalize spin structures in the sense of `[KS96, Definition 1]`)”*). | Homology-level quadratic refinement against the mod-2 intersection form (`8.1(4)–(5)`, `8.2(2)–(5)`) and Atiyah–Mumford parity `Arf(q_S) = (-1)^{dim H⁰(Y, S)}` (`8.2(6)`) for compact Riemann surfaces of arbitrary genus `g ≥ 2`, plus homology-level biholomorphic naturality (`8.2(5)`) on non-curve homology classes of general non-punctured genus-1 open subsets and general planar open domains. Closed at the full homology level for compact genus-1 surfaces and punctured genus-1 surfaces; for general non-punctured genus-1 open subsets and planar open domains, `8.1(4)` and `8.2(2)–(4)` are closed at homology level and `8.2(5)` is closed on regular closed curves (with curve-level `8.1(4)` and `8.2(3)–(5)` closed for arbitrary genus). |

---

## Manuscript Fingerprints

- Paired arXiv-updated `paper/two-axis-helicoid-uniqueness.tex` (subsequent manuscript-only revision; all `.lean` sources, toolchain, dependencies, and verification scripts remain byte-identical to verified code commit `f78801ce`): `aad6521c4a3540c1641e23ae542142657a2233e01780615f2178f37c6700c5e0`
- Paired arXiv-updated `paper/two-axis-helicoid-uniqueness.pdf` (103 pages, `pdflatex` 3 passes, 0 errors / 0 warnings / 0 undefined refs): `302403cf47235aad0f65e58b5a2e210bdecd3bcaf6dd44293e6bfe3a81945389`
- Baseline manuscript present at verified Lean code commit `f78801ce` (and preserved untouched on `main`): `.tex` `f0e670ec1be6e8b67b1d2daf772e3917f1c9c1d804ec7737e20af5b57198c3eb`, `.pdf` `3ee776b00c0b24d24a8f77f2697ffbaa8842941721fe00dee443d3b89b28551c`

Exact-commit server verification for this branch passed cleanly at commit `f78801ce00b93cae6f07c1b9ba3ad9e93ea16692` (`build_exit_code = 0`, `12,660/12,660` modules, `0` failed, `0` blocked; `verify_arxiv_scope.py` `verifier_exit_code = 0`, all `51/51` arXiv-scope gates passed with `[propext, Classical.choice, Quot.sound]` and `final_source_integrity = passed`, with `FinalPaperAcceptance` honestly recorded as `incomplete_expected_out_of_arxiv_scope` solely for missing unconditional `Paper.theorem_1_2 : Paper.Theorem12`). The sanitized receipt is recorded in [`arxiv-validation-2026-12-03.json`](arxiv-validation-2026-12-03.json) alongside historical receipts in [`validation-2026-12-01.json`](validation-2026-12-01.json).
