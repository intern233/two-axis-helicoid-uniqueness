# Uniqueness of the two-axis genus-one helicoid

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper *Proof of the Weber–Hoffman–Wolf conjecture* and its Lean 4 development.

**Formalization status:** the original Annals conjecture, with its asymptotic-helicoid hypothesis, has closed Lean proofs. The broader Theorem 1.2 of the final paper is **not yet closed**: the existing proof takes asymptotic-helicoid existence (or the Construction-Theorem 2.9(2)–(3) compactification/end-data model) as an additional argument. Formalizing every numbered statement of the final paper also remains incomplete (specifically Theorem 1.2, Construction-Theorem 2.9(2)–(3) from raw geometry, unconditional Proposition 4.5 without assuming 2.9(4), and the higher-genus `g ≥ 2` homology-level scope of Definition 8.1(4)–(5) and Lemma 8.2(2)–(6)). A successful build or axiom audit does not discharge those arguments.

## Background and paper

Weber, Hoffman and Wolf proved existence in *An embedded genus-one helicoid*, *Annals of Mathematics* **169** (2009), 347–448 ([DOI](https://doi.org/10.4007/annals.2009.169.347), [publisher PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)). Their Conjecture 1 concerns embedded genus-one minimal surfaces with one end asymptotic to a helicoid, a vertical line and a horizontal line. Uniqueness here is understood up to Euclidean isometry and positive scaling.

The final paper's Theorem 1.2 considers a broader class: properly embedded minimal once-punctured tori containing two lines with orthogonal directions. It has **no asymptotic-end hypothesis**. The paper uses Bernstein–Breiner end theory to bridge these classes; that bridge still lacks a closed Lean proof.

| File | Contents |
| --- | --- |
| [Paper PDF](paper/two-axis-helicoid-uniqueness.pdf) | Immutable final paper, 98 pages |
| [LaTeX source](paper/two-axis-helicoid-uniqueness.tex) | Source of the final paper |

The paper's introduction and Appendix A describe the older formal snapshot at commit `e5d5b1de`. The source and acceptance checks below record the current development. The paper itself has not been changed during this alignment work.

## Main statements and scope

All `Paper.*` names below have prefix `TwoAxisHelicoid`.

| Paper statement | Formal declaration | Current scope |
| --- | --- | --- |
| Theorem 1.2 | `Paper.Theorem12` in [PaperStatements.lean](TwoAxisHelicoid/PaperStatements.lean) | Missing closed proof `Paper.theorem_1_2 : Paper.Theorem12`. Theorems ending in `_of_bernstein_breiner` and `_of_two_lines_asymptotic` are conditional. |
| Corollary 1.3, original conjecture | `Paper.corollary_1_3`, `Paper.corollary_1_3_axis_reading` | Closed proofs for both readings of “the axis”, using the original asymptotic premise. |
| Corollary 1.3, HW08 class | `Paper.corollary_1_3_hw08`, `Paper.hw08_class_nonempty` | Closed class-level comparison and existence. Identification with the particular historical constructions is a mathematical literature comparison, not a reconstruction of those papers. |
| Remark 1.4 | `Paper.remark_whw_scope` | Closed. |
| Theorem 1.5(1)–(3) | `Paper.theorem_1_5_part_1`, `_part_2`, `_part_3` | Closed for the paper's class 𝒞, including the explicit graph end, actual induced complex marking and Gauss map, and rational parameter bounds. |
| Other numbered statements | [TwoAxisHelicoidFinalAlignment.lean](TwoAxisHelicoidFinalAlignment.lean) and the existing manuscript sources | Selected exact correspondences and new proofs; this is not a claim that all 92 numbered statements are fully formalized. |

The exact weak-positional original conclusions are also checked as `original_annals_theorem_one_one : OriginalPositionalTheoremOneOne` and `placed_original_annals_theorem_one_one : PlacedPositionalJointTheoremOneOne`. Definitions describing the candidate surfaces are ordinary theorem hypotheses. An unproved theorem about all such surfaces, supplied as an extra argument, is a different matter and is rejected by the completion gate.

The current alignment adds exact geometric, analytic, and spin-theoretic statements across Sections 1–12, including Remark 1.4 axis-reading non-uniqueness and exact similarity distance scaling (`infDist_similarity_eq`), Theorem 1.5(1) explicit properness (`paperX0_isProperMap`), Lemma 3.2(1)–(2), Claim 3.3(1)–(2), Lemma 3.5, Proposition 3.10(5), the tail-angle estimate with its literal constant, the general one-end graph criterion, Proposition 4.6 (including the direct proof `no_compact_boundaryless_minimal_surface` from `coordinateMeanCurvature = 0` and the `C¹`-graph-end HW08 witness `hw08_class_nonempty_c1_graph`; note that `IsEmbeddedHe1` encodes “properly embedded minimal surface of genus 1 with one end” via `IsEmbeddedMinimalPuncturedTorus`, encapsulating orientability and `[Ric63]`), Lemma 5.3 pointwise and puncture-germ `U^* Ω' = ε Ω`, Lemma 5.6 bundled with compactified Schwarz involutions on `OnePoint M`, actual axis reflections, Weierstrass end orders, height/Gauss divisors, the unique integer logarithmic formula, all six geometric/phase clauses of 7.2, and complete literal bundles for 9.1(3), 10.5(2), 10.8, 10.11, 11.3, 11.9, 11.10, and continuous-loop 12.1(1). General Construction-Theorem 2.9(1) is proved without an end or axes premise; the implication 2.9(2)+(3) ⇒ 2.9(4) is unconditionally proved for every raw `PaperSurface` (without straight-line, symmetry, or peripheral-flux assumptions, reducing Theorem 1.2 to `Construction29Parts23Model`), and the implication 2.9(4) ⇒ 4.5 (`paper_proposition_4_5`) is proved without any external `[MP19]` curvature premise (so Proposition 4.5 is honestly recorded as `partial` pending 2.9(4)), alongside unconditional two-axis blowdown symmetry, automatic helicoid-axis identification (`Z = x1Axis ∨ Z = x3Axis`), raw blowdown regular lamination atlases with local `C²` minimal graph charts and path-connected leaves, CM IV one-sided half-space multigraph tilt/slab barriers, and complete punctured-plane foliation rigidity (`S = x3Axis` or `S = x1Axis`), while deriving 2.9(2)–(3) from raw geometry remains open. In Section 8, Definition 8.1(1)–(3) and 8.1(6), Lemma 8.2(1) and 8.2(7), Lemma 8.3(1)–(4) (with literal geometric Weierstrass data `g dh / 4`), Lemma 8.4 (through the abstract Definition 8.1(3) `SpinHolomorphicAtlas` interface returning `genusOneSpinArf`), Definition-Proposition 8.5(1)–(4) (including the literal induced-spin isomorphism `𝓢_{ι_M ∘ X} ≅ 𝓢_m|_{𝕋_t \ {0}}` for arbitrary `m : ℤ`), and Proposition 8.7 (cap parity for every `M ∈ 𝒞`) are closed; on **arbitrary** Riemann surfaces `Y` of any genus, curve-level Definition 8.1(4) and Lemma 8.2(3)–(5) plus the canonical `H¹(Y; ℤ/2)` spin-torsor formula `q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])` are proved; and homology-level Definition 8.1(4)–(5) and Lemma 8.2(2)–(6) are proved on every abstract compact genus-1 surface `Y`, every open subset `U ⊂ Y` of a compact genus-1 surface (generalizing `Y \ {y₀}`), and every open planar domain `U ⊂ ℂ` (including nested restriction 8.2(3) and spin-isomorphism invariance 8.2(4) on `H₁(U; ℤ/2)`), leaving only the higher-genus `g ≥ 2` homology-level theory (and non-curve homology-level biholomorphisms on general non-punctured genus-1 open subsets) partial. See the bilingual [formalization status](docs/FORMALIZATION_STATUS.md) and the [complete clause registry](docs/paper-alignment.json) for all 92 numbered environments and 228 clause/context entries. These numbers are not completion percentages.

## Reproduce the build and audits

The environment is pinned to Lean `4.35.0` (compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Transitive dependencies are pinned in `lake-manifest.json`.

```bash
git clone https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_release.py
```

The verification script checks source hashes and import coverage, builds with warnings treated as errors, and runs the statement and axiom audits. It retains logs and the actual exit codes. **Its final completion gate currently fails because the closed Theorem 1.2 is missing.** This failure is intentional evidence of incompleteness; it must not be hidden or changed into a success. To inspect individual checks after building:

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

`lakefile.toml` declares 11 library roots (`TwoAxisHelicoid`, `TwoAxisHelicoidManuscript`, `TwoAxisHelicoidPaper`, and the eight `TwoAxisHelicoidFinalAlignment*` peers), and `source_inventory.json` lists the 10 audited entrypoints (`TwoAxisHelicoidManuscript`, `TwoAxisHelicoidPaper`, and the eight `TwoAxisHelicoidFinalAlignment*` peers) whose recursive dependency union covers all 12,002 published modules (including `TwoAxisHelicoid`). The verification script pins `lakefile.toml` and `lake-manifest.json`, runs all ten module-ownership audits, `StatementCheck.lean` (with programmatic `!isUnsafe` and axiom verification), `CheckPaperTheorems.lean`, all six independent exact-type alignment checkers (`CheckFinalAlignment.lean`, `CheckFaithfulAlignment.lean`, `CheckSection8Alignment.lean`, `CheckSection8IntegerSpin.lean`, `CheckSection8GeneralSurface.lean`, `CheckConstruction29AndBlowdown.lean` — each enforcing rigid universe-parameter bijections and `!isUnsafe` with zero type-unchecked declarations), and `FinalPaperAcceptance.lean`. Keeping large import closures separate avoids exceeding Linux memory-mapping limits. `LEAN_NUM_THREADS` controls Lean runtime threads; it does not specify the number of concurrently compiled Lake modules. Keep `lake-manifest.json`; `lake update` is unnecessary.

## Source and validation record

`source_inventory.json` records all published proof sources, sizes, hashes and project imports. `tools/audit-module-inventory.json` requires the audit roots together to cover every published module. Module and declaration counts are not a measure of mathematical completeness. The many `TraceData*.lean` files are kernel-checked numerical certificates and remain part of the source.

The repository contains approximately 4.16 GiB of proof source; dependencies and compilation outputs require additional storage. Unused historical drafts, work logs, credentials and machine configuration are excluded. Compilation outputs and local caches are ignored by Git. Existing publication build repairs, including the strict simplifier/ring proof in `SpinGeneratorCoreRetraction.lean`, are preserved.

The [server validation record](docs/validation-2026-12-01.json) records exact-commit server validations up through GitHub code commit `1bbcf74daf772b56ba2d1ad1c905b4a822c9e57f`: a strict build of all 12,002 modules (`build_exit_code = 0`), all 10 module-ownership axiom audits (`Audit`, `PaperAudit`, `AlignmentAudit`..`AlignmentSupplement7Audit`), programmatic `StatementCheck`, `CheckPaperTheorems`, and all 6 hardened rigid-universe exact-type alignment checkers (`CheckFinalAlignment`, `CheckFaithfulAlignment`, `CheckSection8Alignment`, `CheckSection8IntegerSpin`, `CheckSection8GeneralSurface`, `CheckConstruction29AndBlowdown`, checking 97 exact statements with zero type-unchecked `extra` declarations) passed with only `[propext, Classical.choice, Quot.sound]` and `final_source_integrity = passed`. The only incomplete gate was `FinalPaperAcceptance` (passing all 4 negative controls, all 11 closed main theorems, and both model formulas, and reporting `incomplete` solely for missing closed `Paper.theorem_1_2 : Paper.Theorem12`), so the overall verifier returned exit code 1. The build used independently generated content-addressed artifacts with source, dependency, toolchain, and artifact hashes checked; earlier receipts (`108bb2d0`, `f2833df1`, `7cf6962b`, `4d1a1e91`, `47894e03`) are retained alongside it. Any subsequent code changes require fresh verification against their own exact commit.

## Publication metadata

No open-source license has yet been specified. The rights holders should supply the license, authors and citation information before formal publication. Third-party dependencies retain their own licenses.
