# Uniqueness of the two-axis genus-one helicoid

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper *Proof of the Weber–Hoffman–Wolf conjecture* and its Lean 4 development.

The manuscript on branch `arxiv-submission_2026.12.03` is paired with Lean proof sources frozen at `b68d5f63`. Appendix A also discusses the historical `e5d5b1de` development. The December 3 and December 4 validation records identify the code checked in each run. [Formalization scope](docs/ARXIV_SCOPE.md) · [December 3 record](docs/arxiv-validation-2026-12-03.json) · [December 4 record](docs/arxiv-validation-2026-12-04.json)

**The original asymptotic uniqueness conjecture has a closed Lean proof under both axis readings in Remark 1.4.** The broader Theorem 1.2, on properly embedded minimal punctured tori containing two lines with orthogonal directions, still requires an external end-structure result or its Lean equivalent. Five numbered environments retain open or partial statements. Their precise hypotheses are listed below.

## Background and paper

Weber, Hoffman and Wolf proved the existence of an embedded genus-one helicoid in *Annals of Mathematics* **169** (2009), 347–448. Their Conjecture 1 asks for uniqueness among the embedded members of their class. A member is a properly immersed minimal surface of genus one, with one end asymptotic to the helicoid, containing exactly one vertical straight line and exactly one horizontal straight line. The present paper understands uniqueness up to Euclidean isometries of either orientation and positive scaling. [WHW09, pp. 350–351](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf#page=4)

In Remark 1.4 one-sided positional convergence means that `dist(x,H) → 0` as `x ∈ M` tends to infinity, for some helicoid `H`. One reading requires the vertical line to be the axis of that same helicoid. Both readings require exactly one line of each kind and the stated end condition. Theorem 1.2 removes the asymptotic-end hypothesis altogether. The paper invokes Bernstein–Breiner end theory at this step.

| File | Contents |
| --- | --- |
| [Paper PDF](paper/two-axis-helicoid-uniqueness.pdf) | Paired submission manuscript, including the historical and current formalization scope |
| [LaTeX source](paper/two-axis-helicoid-uniqueness.tex) | Source of the arXiv submission paper |

The 92 numbered mathematical statements in Sections 1–12 retain their baseline wording. Appendix A's middle column records declarations cited at `e5d5b1de`. Its relation column describes how those declarations match the paper, with later evidence identified by snapshot. A statement may already follow from a different declaration at that historical commit. The date of a later verification identifies the version checked. Establishing when a result first appeared requires separate evidence. The historical references include 204 distinct internal names and the Mathlib identifiers `tsum` and `deriv`. Manuscript fingerprints and the per-clause source references are available in the scope and inventory. [Scope and fingerprints](docs/ARXIV_SCOPE.md) · [Clause inventory](docs/paper-alignment.json)

## Main statements and scope

All `Paper.*` names below have prefix `TwoAxisHelicoid`.

| Paper statement | Formal declaration | Current scope |
| --- | --- | --- |
| Theorem 1.2 | `Paper.Theorem12` in [PaperStatements.lean](TwoAxisHelicoid/PaperStatements.lean) | Missing closed proof `Paper.theorem_1_2 : Paper.Theorem12`. Theorems ending in `_of_bernstein_breiner` and `_of_two_lines_asymptotic` are conditional. |
| Corollary 1.3, original conjecture | `Paper.corollary_1_3`, `Paper.corollary_1_3_axis_reading` | Closed proofs for both readings of “the axis”, using the original asymptotic premise. |
| Corollary 1.3, WHW09 and HW08 | `Paper.corollary_1_3_hw08`, `Paper.hw08_class_nonempty_c1_graph` | The theorem compares any two members of the respective classes. Their published membership applies it to the two historical constructions (WHW09, Theorems 1 and 3, and HW08, Theorem 1.1). Lean also constructs its own witness. |
| Remark 1.4 | `Paper.remark_whw_scope`, `Paper.infDist_similarity_eq` | A similarity preserving the vertical direction up to sign preserves both classes. Distinct subsets of space can represent the same similarity class. |
| Theorem 1.5(1)–(3) | `Paper.theorem_1_5_part_1`, `_part_2`, `_part_3` | Closed for the paper's class 𝒞, including the explicit graph end, actual induced complex marking and Gauss map, and rational parameter bounds. |
| Clause inventory | [paper-alignment.json](docs/paper-alignment.json) | Across 92 numbered environments, 87 have no open or partial item. The 228 entries also count definitions, shared context and the interpretation of Conjecture 1.1. |

The geometric surface predicate formalizes a smooth closed embedding of a surface homeomorphic to a once-punctured torus, with injective differential and zero mean curvature computed from the immersion. The two proofs of Corollary 1.3 use `Paper.IsEmbeddedHe1` and `Paper.IsEmbeddedHe1AxisReading`. The end condition and the two unique lines appear in those definitions. The weak-positional statements also have separate acceptance types `OriginalPositionalTheoremOneOne` and `PlacedPositionalJointTheoremOneOne`. The proof of Proposition 4.6 uses Richards’ classification to pass from genus one and one end to punctured-torus topology. Lean takes the resulting homeomorphism as its topological input. [Surface predicates](TwoAxisHelicoid/PaperStatements.lean) · [Corollary proofs](TwoAxisHelicoid/PaperMainTheorems.lean)

### Which parts remain open?

| Paper item | Exact scope |
| --- | --- |
| Theorem 1.2 | Unconditional uniqueness for once-punctured tori with two orthogonal lines remains open. Given an asymptotic helicoid for every candidate, the implication is proved. |
| Construction-Theorem 2.9 | Part (1) is proved from the original geometric hypotheses. Parts (2)–(3), which yield conformal compactification and meromorphic end data, remain open for a general raw surface. The implication (2)+(3) ⇒ (4) is proved. |
| Proposition 4.5 | For the helicoid given in the statement, one-sided positional convergence implies the asserted graph end, axis and ruling identification, and membership in 𝒞. Obtaining such a helicoid from the two-line hypotheses alone still requires 2.9(4). |
| Definition 8.1(4)–(5) | The arbitrary-genus curve formula and the compact genus-one homology/Arf statements are proved. For open subsets of compact genus-one surfaces and planar domains the code defines a function on all of singular H₁ and proves agreement with winding for every supplied regular embedded representative. The general higher-genus homology-level refinement and geometric Arf construction remain partial. |
| Lemma 8.2(2)–(6) | Full homology-level results hold on compact genus-one surfaces. Parts (2)–(5) also hold on once-punctured genus-one surfaces. The Arf/parity identity (6) concerns compact surfaces. On general open subsets of compact genus-one surfaces and planar domains, (2)–(4) hold at the homology level and (5) is proved for classes with a supplied regular embedded representative. Higher-genus homology-level statements and unrestricted naturality on these open domains remain partial. |

Three of the 228 inventory entries are open and nine are partial. The counts concern the scopes above. The two spin entries also have results for topological spheres with a chosen homeomorphism to the sphere, including the geometric Arf sum and its parity identity. [Formalization status](docs/FORMALIZATION_STATUS.md) · [Sphere spin parity](TwoAxisHelicoid/PaperSphereSpinParity.lean)

For two spin structures on an arbitrary Riemann surface, the code constructs the difference character `H₁(Y; ℤ/2) → ℤ/2` and evaluates it on a regular closed curve to compare the two winding values. This is how the formula customarily expressed using a class in H¹ enters the formalization. In Definition-Proposition 8.5(2), the finite stereographic product agrees with the holomorphic coefficient of `g dh` off the Gauss divisor. Under Set-up 6.9, `paper_defprop_8_5_part_2_global` identifies that coefficient with the scaled square of the descended spinor on the **entire punctured torus**, including the classes of both `+a` and `−a`. This global statement is present at `b68d5f63`. [Difference character](TwoAxisHelicoid/PaperGeneralSurfaceSpinTorsor.lean) · [Global spinor identity](TwoAxisHelicoid/PaperSection8IntegerSpinBridge.lean)

The sections on the helicoid, end data and periods include the general one-end graph criterion under bounded Gaussian curvature (4.4), the integer Weierstrass normal form (6.8), the selection of the branch `m = 1` in class 𝒞 (8.8) and reconstruction of the closed periods as the model immersion (12.1). The application-specific one-sided and two-sheet curvature estimates are also formalized; their geometric hypotheses are listed separately. [Detailed scope](docs/ARXIV_SCOPE.md)

The seven Section 11 rows marked *cited as the proof* in Appendix A are 11.3–11.7, 11.9 and 11.10. They cite eight Lean proof declarations because 11.7 cites two. Definition-Theorem 11.8 has a written proof combining the interval results and also has Lean theorems for uniqueness, root location and simplicity. [Paper and Appendix A](paper/two-axis-helicoid-uniqueness.pdf)

The submission gate also looks up all 204 historical project constants and the Mathlib constants `tsum` and `deriv` after importing their defining modules. Three short field names in Appendix A refer to structure projections.

## Reproduce the build and audits

The environment is pinned to Lean `4.35.0` (compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Transitive dependencies are pinned in `lake-manifest.json`.

```bash
git clone -b arxiv-submission_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/check_paper_alignment.py --root . --json
python3 tools/verify_arxiv_scope.py --jobs 2
python3 tools/verify_release.py --jobs 2
```

The static alignment check compares the numbered statements, Appendix A citations, clause references and manuscript fingerprints. The arXiv-scope verifier checks source hashes and import coverage, runs the strict build with warnings as errors and the type and axiom audits, and records the outcome of the broader main-theorem check. The strict release verifier returns exit code 1 while `Paper.theorem_1_2 : Paper.Theorem12` is missing. Individual checks can also be run after building.

```bash
lake env lean -DwarningAsError=true tools/StatementCheck.lean
lake env lean -DwarningAsError=true tools/CheckPaperTheorems.lean
lake env lean -DwarningAsError=true tools/FinalPaperAcceptance.lean
lake env lean -DwarningAsError=true tools/Audit.lean
lake env lean -DwarningAsError=true tools/PaperAudit.lean
lake env lean -DwarningAsError=true tools/AlignmentAudit.lean
```

`CheckPaperTheorems.lean` is a **progress check** that accepts explicitly conditional statements; its success marker is `PAPER_PROGRESS_CHECK_PASSED`. `FinalPaperAcceptance.lean` independently requires exact closed main-theorem types (and `!isUnsafe`) and rejects all four conditional or narrower Theorem 1.2 substitutes (`_of_bernstein_breiner`, `_of_two_lines_asymptotic`, `_given_asymptotic_helicoids`, `_of_two_axis_parts_2_3`). Neither check alone certifies every intermediate statement of the paper.

The ownership audits cover declarations by their defining module, including private declarations and vendor namespaces, and check every inventoried imported module, including modules with no declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. `Audit.lean` additionally checks the 617 historical manuscript witness declarations. Source inventories and theorem-type checks complement the axiom audit.

`lakefile.toml` declares 25 library roots. The 24 ownership-audit entrypoints together cover all 12,660 published modules. The exact union is in the audit inventory. Large import closures are checked separately. `--jobs` sets Lean runtime workers via `LEAN_NUM_THREADS`. The frozen manifest supplies the dependency revisions. [Audit inventory](tools/audit-module-inventory.json)

## Source and validation record

`source_inventory.json` records all published proof sources, sizes, hashes and project imports. `tools/audit-module-inventory.json` requires the audit roots together to cover every published module. Module and declaration counts are not a measure of mathematical completeness. The many `TraceData*.lean` files are kernel-checked numerical certificates and remain part of the source.

Proof sources occupy about 4.17 GiB. Dependencies and build artifacts require additional space. The repository's ignore rules exclude local build outputs and caches.

| Commit | Purpose and evidence |
| --- | --- |
| `e5d5b1de` | Historical code cited by the paper and by Appendix A. |
| `f78801ce` | Earlier verified code snapshot. The December 3 receipt records the strict build and its arXiv-scope checks for this commit. [December 3 receipt](docs/arxiv-validation-2026-12-03.json) |
| `b68d5f63` | Frozen Lean code paired with this submission, including the global proof of 8.5(2). The December 4 receipt records the validation of this snapshot. [December 4 receipt](docs/arxiv-validation-2026-12-04.json) |

The earlier development record retains the checks on `bc32bb00` and preceding commits. The paired TeX and PDF fingerprints are recorded in the clause registry. [Earlier validation history](docs/validation-2026-12-01.json) · [Submission fingerprints](docs/paper-alignment.json)

## Publication metadata

No open-source license has yet been specified. The rights holders should supply the license, authors and citation information before formal publication. Third-party dependencies retain their own licenses.
