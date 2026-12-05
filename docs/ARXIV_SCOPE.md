# arXiv Submission Formalization Scope (`arxiv-submission_2026.12.03`)

**English** | [简体中文](ARXIV_SCOPE.zh-CN.md)

This branch accompanies *Proof of the Weber–Hoffman–Wolf conjecture* (101-page submission manuscript paired directly with verified Lean code commit `b68d5f63`). All 92 numbered mathematical statements and all proofs in Sections 1–12 are verbatim identical to the baseline manuscript, while the Formal verification subsection and the 92-row Appendix A align directly with `b68d5f63`. [PDF](../paper/two-axis-helicoid-uniqueness.pdf) · [LaTeX](../paper/two-axis-helicoid-uniqueness.tex)

## Quick Verification

To verify the complete formalized scope of this arXiv branch end-to-end (returns exit code `0` and prints `ARXIV_SCOPE_VERIFICATION_PASSED`):

```bash
git clone -b arxiv-submission_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_arxiv_scope.py --jobs 2
```

The verifier performs the following checks.

1. Complete source/dependency/toolchain integrity (`source_inventory.json`, `tools/audit-module-inventory.json`, `lean-toolchain`, `lake-manifest.json`) across all **12,660** published modules.
2. Strict Lean 4.35.0 compilation with warnings treated as errors, or content-addressed validation of the build artifacts supplied with `--build-receipt`.
3. All **24** module-ownership axiom audits (`Audit`, `PaperAudit`, `AlignmentAudit`..`AlignmentSupplement21Audit`) covering **100%** of the 12,660 modules with only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
4. The scope gate resolves the 204 historical project constants and the two Mathlib constants by full name. `StatementCheck`, `CheckPaperTheorems`, the rigid-universe exact-type checks and the dedicated arXiv scope check cover the principal closed statements, model formulas, negative controls and the conditional passage to Theorem 1.2. The Section 8 integer-spin gate checks the regular-locus formula, the full-domain extension and the induced spin isomorphism. [Scope gate](../tools/CheckArxivPaperScope.lean) · [Spin gate](../tools/CheckSection8IntegerSpin.lean)
5. The final-paper acceptance check records the missing unconditional `Paper.theorem_1_2 : Paper.Theorem12`. The scope verifier distinguishes this expected outcome from any other failure. [Final-paper gate](../tools/FinalPaperAcceptance.lean)

For the stricter unconditional-Theorem-1.2 acceptance run (which returns exit code `1` specifically because unconditional `Paper.Theorem12` is not yet closed), run `python3 tools/verify_release.py --jobs 2`.

---

## Clause-level coverage

The registry contains the 92 numbered mathematical environments of Sections 1–12 and 228 clauses or contexts. `reference_sha256` and `tex_line` refer to the immutable baseline manuscript (whose 92 numbered statements are verbatim preserved). Use `paired_tex_line` for the corresponding location in the paired 101-page submission TeX. Source references identify each declaration, its source file and line, and the SHA-256 of that file at commit `b68d5f63`. [Clause registry](paper-alignment.json)

- **Environments with no `open` or `partial` clauses (`87 / 92` numbered environments, containing `206` clauses/contexts); across all `92` environments, `216 / 228` clauses/contexts have no open or partial gap (including `10` non-open items inside the `5` partially completed environments):**
  - `160` clauses `matched`, `23` `definition-matched`, `32` `shared-context`, `1` `interpretation` (Conjecture 1.1).
  - Appendix A lists one row for each of the 92 numbered environments in order (`1.1`–`12.1`), directly citing the principal declarations at `b68d5f63` (validated by `tools/check_paper_alignment.py`), while the codebase also preserves all 204 earlier baseline project names and Mathlib `tsum`/`deriv`.
  - The seven Section 11 proofs marked `cited as the proof` in Appendix A directly cite eight Lean declarations (11.3–11.7, 11.9, 11.10; two citations in 11.7). Definition-Theorem 11.8 has a separate mathematical proof; its global uniqueness, location, and derivative conclusions are also established across the declarations indexed for 11.8.
- **Explicitly NOT yet fully formalized (`5` numbered environments: `1.2`, `2.9`, `4.5`, `8.1`, `8.2`; `12 / 228` clauses — `3` `open`, `9` `partial`):**
  - The five environments with remaining open or partial obligations are listed below.

### 1. What IS Formalized and Kernel-Verified

| Manuscript section | Scope verified in this branch (`[propext, Classical.choice, Quot.sound]` only) |
| --- | --- |
| Section 1 (1.3–1.5) | Corollary 1.3 proves existence and uniqueness up to Euclidean isometry and positive scaling in the asymptotic class, for both readings of the parenthetical “the axis”. Both surface predicates require exactly one vertical and one horizontal line. The HW08 comparison quantifies over members of the respective classes, with a `C¹` graph-end existence witness (`hw08_class_nonempty_c1_graph`). Membership of the particular historical examples is supplied by the cited papers. Remark 1.4 gives distinct similar subsets under the axis reading and the exact distance scaling `infDist_similarity_eq`. Theorem 1.5 gives the classified model, its properness, actual complex marking, geometric Gauss map and rational parameter enclosures. |
| **Section 2** (`2.1`–`2.8`, `2.9(1)`) | **Fully closed:** All helicoid, Weierstrass, rhombic-lattice, and $\wp_t$ preliminaries (including orientation conventions and real-locus identities), plus Construction-Theorem 2.9(1) unconditionally from raw geometry and the implication `2.9(2)+(3) ⇒ 2.9(4)` unconditionally for every raw `PaperSurface` (no straight-line, symmetry, or flux assumptions). |
| **Section 3** (`3.1`–`3.10`) | **Fully closed:** `C¹` graph end invariance, class $\mathcal{C}$, Claim 3.3(1)–(2), exterior graph bounds, line intersection and horizontal/vertical classification, and full Proposition 3.10 standard position without vertical-axis restriction. |
| Section 4 (4.1–4.6) | The tubular and distance formulas, normal-graph and angle estimates, one-end topology, general graph criterion and HW08/He₁ membership statements are covered. For Proposition 4.5 the given asymptotic helicoid H yields all stated conclusions for that H. Construction of H from raw geometry is listed below. |
| **Sections 5–7** (`5.1`–`5.6`, `6.1`–`6.9`, `7.1`–`7.4`) | **Fully closed:** Half-turn involutions (including `OnePoint M` compactification), Lemmas 5.2–5.3, end pole structure, rhombic torus normalization with uniqueness of `t` and `±J`, height/Gauss divisors, integer normal form `g_m`, unique logarithmic formula, all six geometric/phase clauses of 7.2, helicoid intersection principle 7.3, and `m ∈ {0, 1}` (7.4). |
| Section 8 | For a smooth spin structure, 8.1(1)–(3) give its bundle, pullback and canonical holomorphic structure. For a conformal immersion, 8.1(6) constructs the induced spin, and 8.3(1)–(2) prove its restriction and biholomorphic naturality. In 8.3(3), minimality, nonconstant height and the compatible unit normal give a nonzero holomorphic section with square g dh/4. Part (4) identifies spin structures from nonzero meromorphic sections with equal squares and applies this to the immersion of (3). Curve-level 8.1(4) and 8.2(3)–(5) hold in every genus, including the spin-difference character formula on regular curves. On compact genus-one surfaces, 8.1(4)–(5) and 8.2(2)–(7) hold on genuine singular homology. For a once-punctured compact genus-one surface, 8.2(1) gives a unique compact extension, 8.1(4) and 8.2(2)–(5) hold intrinsically, and compact Arf and parity apply to the extension. On general open subsets of compact genus-one surfaces and open planar domains, 8.1(4) and 8.2(2)–(4) hold on homology, and 8.2(5) holds for classes supplied with an embedded regular closed-curve representative. The ledger also records the marked-sphere winding, Gauss sum and parity. For the normal form of Set-up 6.9, `paper_defprop_8_5_part_2_global` represents the continued product `g dh` by the actual immersion coefficient `−(Φ₁+iΦ₂)`. It proves holomorphicity and equality with the descended theta-spinor square scaled by c σₜ(a)⁻² throughout the punctured torus, including both zeros of the height differential. Its direct stereographic product formula is stated off the lattice translates of 0 and ±a. In 8.5(3) the branch m satisfies the Gauss formula for that same immersion. Lemma 8.4 gives the two torus parity implications under the specified meromorphic-square hypotheses. The remaining parts of 8.5, the compact cap for M in 𝒞 (8.6), evenness of the compact extension of its inclusion-induced spin (8.7), and m = 1 under Set-up 6.9 (8.8) are proved. The cap and parity proofs use class-𝒞 classification in a different order from the manuscript. |
| **Sections 9–12** (`9.1`–`9.8`, `10.1`–`10.16`, `11.1`–`11.10`, `12.1`) | **Fully closed:** All period reductions (including continuous-loop period vanishing), dual-lattice small-`t` asymptotics, every Section 11 numerical certificate cited as the proof (`11.3`–`11.7`, `11.9`, `11.10`) and global zero uniqueness (`11.8`), and full model reconstruction (`12.1(1)–(2)` with explicit holomorphic differential & integral formulas). |
| **Additional unconditional results** | Independent formalization of the CM IV one-sided curvature estimate in the form used in our application (`OneSidedEmbeddedMinimalDiskEstimate` via `paper_unconditional_one_sided_disk_estimate`, quantifying over disk patches inside globally closed-embedded minimal surfaces with the boundary conditions verified here, rather than the broader local-disk statement of `[CM04, Theorem 0.2]`) and the application-form two-sheet curvature estimate (`TwoNearSheetsCurvatureEstimate` via `paper_unconditional_two_near_sheets_estimate`, concerning distinct local ball components of one globally closed-embedded minimal surface with the stated global path-connection and `TransverseDiskCutAt` hypotheses and bounding curvature at the specified near-center point, rather than the broader disjoint-surfaces statement of `[CM04, Corollary 0.4]`), global continuous unit normal & blowdown lamination atlases, unconditional halfspace/origin-plane double-leaf barriers, unconditional Osserman/Bernstein Gauss-cap omission planarity (`PaperUnconditionalGaussCapPlanarity`), intrinsic smooth universal cover & Perron–Green uniformization, and conditional reductions from twisting cones / two-graph pairs / vertical blowdown profiles to Theorem 1.2. |

### Open and partial environments

| Environment | Registry status | Remaining obligation |
| --- | --- | --- |
| Theorem 1.2 | `open` | Prove that any two surfaces satisfying the original two-line hypotheses are similar. The formalized route obtains this once the requisite asymptotic helicoids are supplied; Construction-Theorem 2.9(4) would supply them. The conditional implication using the Bernstein–Breiner end result is proved. |
| Construction-Theorem 2.9 | (2), (3) `open`; (4) `partial` | Derive the conformal compactification (2) and the rotated meromorphic differentials with exact double poles and the stated principal-part relation (3) from the original once-punctured minimal-surface geometry, as well as existence of the asymptotic helicoid (4). Part (1) and the implication (2) + (3) ⇒ (4) are proved. |
| Proposition 4.5 | `partial` | Given the helicoid H specified in the proposition, `paper_proposition_4_5` proves every conclusion for that same H: a C¹ graph end, the two given lines as its axis and a ruling in either order, and membership in 𝒞. Producing such an H from the raw surface and lines remains open; 2.9(4) would provide it. The proof derives the required curvature bound internally. |
| Definition 8.1 | (4), (5) `partial` | Construct the geometric quadratic refinement on arbitrary higher-genus singular homology and its normalized Arf sum on arbitrary compact surfaces of genus g ≥ 2. Curve winding and the abstract finite-dimensional Gauss-sum result are proved. |
| Lemma 8.2 | (2)–(6) `partial` | Establish the geometric homology-level quadratic identity, restriction and naturality in arbitrary higher genus, and analytic parity in compact genus g ≥ 2. Naturality (5) on arbitrary open subsets of compact genus-one surfaces and open planar domains remains incomplete for homology classes without a supplied embedded regular representative. |

---

## Manuscripts and build records

The verified Lean code paired directly with this submission is commit `b68d5f63` (including the global proof of 8.5(2) and its exact-type check). The server verification receipt identifies the verified source inventory, inputs, 12,660-module build, 51/51 gate results, and 101-page manuscript fingerprints. [Verification receipt](arxiv-validation-2026-12-04.json) · [Clause registry](paper-alignment.json)

In Proposition 4.6 the manuscript uses Richards’ classification to identify an orientable, one-ended surface of genus one with a punctured torus. The Lean surface predicate takes this homeomorphism as its topological input. The checked classification quantifies over that predicate.

Paired submission `paper/two-axis-helicoid-uniqueness.tex` SHA-256 — `999c8dbe44c204734576b4100f4eafef50b097e2a9b5011d65a12fb140cf2417`

Paired submission `paper/two-axis-helicoid-uniqueness.pdf` SHA-256 (101 pages) — `5db70ad29bd404367e4478e170a89aa310c7da1f21e5aec66af2337336355d6f`

Baseline TeX SHA-256 — `f0e670ec1be6e8b67b1d2daf772e3917f1c9c1d804ec7737e20af5b57198c3eb`

Baseline PDF SHA-256 — `3ee776b00c0b24d24a8f77f2697ffbaa8842941721fe00dee443d3b89b28551c`
