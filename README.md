# Uniqueness of the two-axis genus-one helicoid

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper on uniqueness of the two-axis genus-one helicoid and its accompanying Lean 4 formalization.
The `two-axis-helicoid-uniqueness/` directory containing this file is the GitHub repository root.
The complete manuscript entry point is [`TwoAxisHelicoidManuscript.lean`](TwoAxisHelicoidManuscript.lean), and the statements of the final paper are collected in [`TwoAxisHelicoidPaper.lean`](TwoAxisHelicoidPaper.lean); the repository has **11,386 project modules** and approximately **4.16 GiB** of source code.
The many `TraceData*.lean` files contain computational certificates checked by the Lean kernel and are part of the proof source.

## Background

Matthias Weber, David Hoffman and Michael Wolf proved embedded existence in *An embedded genus-one helicoid*, *Annals of Mathematics* **169** (2009), 347–448 ([DOI](https://doi.org/10.4007/annals.2009.169.347), [publisher PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)). Their Theorem 1 and Conjecture 1 on p. 351 give the existence result and state the corresponding embedded uniqueness conjecture; their definition (1) on p. 350 includes a vertical axis and a horizontal straight line.

This project addresses that uniqueness problem with both axes retained and with the explicit C¹ graph-end condition of the class 𝒞 in Theorem 1.5 of the accompanying paper. See [Entry points and theorem scope](#entry-points-and-theorem-scope) for the precise formal hypotheses.

## Paper

*Proof of the Weber–Hoffman–Wolf conjecture* (final version)

| File | Contents |
| --- | --- |
| [Paper PDF](paper/two-axis-helicoid-uniqueness.pdf) | Complete typeset paper, 98 pages |
| [Paper LaTeX source](paper/two-axis-helicoid-uniqueness.tex) | Self-contained LaTeX source of the PDF |

The final version of the paper replaces the earlier working manuscript (`paper/two-axis-helicoid-uniqueness.md` and its PDF), which remains available in the history of this repository at commit `e5d5b1de`. The subsection "Formal verification" of the introduction and Appendix A of the paper describe the formal development at commit `e5d5b1de`. The modules added afterwards, which state Theorem 1.2, Corollary 1.3, Remark 1.4 and Theorem 1.5 of the final paper in Lean, are described in [Statements of the final paper](#statements-of-the-final-paper). Author and final citation information remain to be supplied.

## Environment

| Component | Pinned version |
| --- | --- |
| Lean | `4.35.0`, specified by `lean-toolchain` |
| Lean compiler commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Transitive mathlib dependencies | Pinned by `lake-manifest.json` |

The project has been verified on Linux x86-64. You need Git, [elan](https://github.com/leanprover/elan), and network access to GitHub and the mathlib cache service.
Lean, mathlib, third-party sources, and compilation caches are downloaded by the build tools and are not bundled in this directory.
Allow additional disk space and memory for dependencies and build outputs; the 4.16 GiB figure refers only to project source code.

## Build and audit

Clone the repository, then build and audit it:

```bash
git clone https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lake build
lake env lean tools/StatementCheck.lean
lake env lean tools/Audit.lean
lake env lean tools/CheckPaperTheorems.lean
lake env lean tools/PaperAudit.lean
```

`lake exe cache get` downloads precompiled mathlib dependencies; `lake build` compiles this project.
The default build includes the three root modules `TwoAxisHelicoid`, `TwoAxisHelicoidManuscript` and `TwoAxisHelicoidPaper` and their recursive dependencies. The last two are kept as separate roots, because one file importing both dependency closures (about 20,000 `.olean` files together with mathlib) exceeds the default Linux limit `vm.max_map_count = 65530` on memory mappings. Numerical certificates do not need to be regenerated.
Keep the committed `lake-manifest.json` when reproducing the build; running `lake update` is unnecessary.
The project does not require the original workspace, a VPN, a server account, or machine-specific absolute paths.

If the curl executable used by `cache get` reports an OpenSSL certificate-file path error, set `CURL_CA_BUNDLE` to an existing system CA certificate file. For example, on a RHEL/CentOS system where this file exists:

```bash
CURL_CA_BUNDLE=/etc/pki/tls/certs/ca-bundle.crt lake exe cache get
```

`StatementCheck.lean` checks the complete types of five main conclusions and prints their axiom dependencies.
`Audit.lean` visits every declaration in the `TwoAxisHelicoid` namespace imported by the manuscript entry point. It checks that their axiom dependencies are limited to
`propext`, `Classical.choice`, and `Quot.sound`, and that 617 manuscript witness declarations exist and are neither axioms nor unsafe declarations.
`CheckPaperTheorems.lean` checks that each theorem of the final paper listed under [Statements of the final paper](#statements-of-the-final-paper) has exactly the stated type, that it depends only on the three standard axioms, and prints the definitions used in these statements. On success it prints `PAPER_ACCEPTANCE_PASSED`. `PaperAudit.lean` applies the axiom audit of `Audit.lean` to every `TwoAxisHelicoid` declaration imported by `TwoAxisHelicoidPaper`.
A failed check causes Lean to return a nonzero exit code.

## Entry points and theorem scope

| Source file | Contents |
| --- | --- |
| [`TwoAxisHelicoidManuscript.lean`](TwoAxisHelicoidManuscript.lean) | Unified entry point for the manuscript, original-path interval certificates, and appendices |
| [`TwoAxisHelicoid/ManuscriptGeometricTheoremOneOne.lean`](TwoAxisHelicoid/ManuscriptGeometricTheoremOneOne.lean) | Geometric main theorem, `TwoAxisHelicoid.manuscript_geometric_theorem_one_one` |
| [`TwoAxisHelicoid/ManuscriptTheoremOneOne.lean`](TwoAxisHelicoid/ManuscriptTheoremOneOne.lean) | Main uniqueness theorem in normalized and physical coordinates |
| [`tools/StatementCheck.lean`](tools/StatementCheck.lean) | Checks of the main statements, an embedded representative, and spherical Gauss fibers on the same cap |
| [`tools/Audit.lean`](tools/Audit.lean) | Axiom audit of all imported project declarations and manuscript witness checks |
| [`TwoAxisHelicoidPaper.lean`](TwoAxisHelicoidPaper.lean) | Entry point for the statements of the final paper and their proofs |
| [`tools/CheckPaperTheorems.lean`](tools/CheckPaperTheorems.lean) | Acceptance check of the statements of the final paper |
| [`tools/PaperAudit.lean`](tools/PaperAudit.lean) | Axiom audit of all declarations imported by `TwoAxisHelicoidPaper` |
| [`source_inventory.json`](source_inventory.json) | Paths, sizes, SHA-256 hashes, and project imports for all 11,386 proof modules |

The main theorem `manuscript_geometric_theorem_one_one` concerns the surface class explicitly specified in Sections 1 and 2.2 of the earlier working manuscript (commit `e5d5b1de`): smooth, properly embedded minimal surfaces containing two complete straight axes, with the topology of a once-punctured torus and a single-sheeted C¹ helicoid normal graph outside compact sets.
The types and proofs can be inspected directly in the Lean files above.
Some end-structure reductions for broader surface classes, and the full geometric compactness theorem in Appendix B.3 of the earlier working manuscript, still appear with explicit literature inputs or hypotheses. The alternative compactness route in Appendix B.3 is not a dependency of the main uniqueness theorem.

## Statements of the final paper

The modules `TwoAxisHelicoid/Paper*.lean` state the main results of the final version of the paper in its own terms and prove them from the development above. The surfaces are subsets of Euclidean space `E3 = EuclideanSpace ℝ (Fin 3)`; helicoids, graph ends, the class `𝒞`, similarity, standard position, the unit normal, the complex structure of `(M,N)` and the Gauss map follow the definitions of the paper. All names below are in the namespace `TwoAxisHelicoid.Paper`.

| Paper | Lean statement | Lean proof | Scope |
| --- | --- | --- | --- |
| Theorem 1.2 (two orthogonal lines) | `Theorem12` ([`PaperStatements.lean`](TwoAxisHelicoid/PaperStatements.lean)) | `theorem_1_2_of_bernstein_breiner : BernsteinBreinerAsymptoticHelicoid → Theorem12` ([`PaperMainTheorems.lean`](TwoAxisHelicoid/PaperMainTheorems.lean)) | Uses, as an explicit hypothesis, the part of Construction-Theorem 2.9(4) of the paper (Bernstein–Breiner's asymptotic helicoid [BB11a, Corollary 1.3]) that the proof needs: `theorem_1_2_of_two_lines_asymptotic : TwoLinesAsymptoticHelicoid → Theorem12`, where `TwoLinesAsymptoticHelicoid` asks only surfaces of the class of Theorem 1.2 to approach some helicoid. This literature input is the only part of the paper's results not proved in Lean; formalizing it requires the end theory of [BB11a] and the Colding–Minicozzi theory on which it rests. `theorem_1_2_given_asymptotic_helicoids` is the unconditional version for surfaces that approach some helicoid |
| Corollary 1.3 (Weber–Hoffman–Wolf conjecture, up to similarity) | `Corollary13`, `Corollary13AxisReading` (first two sentences, both readings of "(the axis)"); `Corollary13HW08` ([`PaperStandardStatements.lean`](TwoAxisHelicoid/PaperStandardStatements.lean), last sentence, with the class of [HW08] as defined in the introduction, including the conformal type) | `corollary_1_3`, `corollary_1_3_axis_reading`, `corollary_1_3_hw08` ([`PaperStandardPosition.lean`](TwoAxisHelicoid/PaperStandardPosition.lean)); `hw08_class_nonempty : HW08ClassNonempty` ([`PaperRemark.lean`](TwoAxisHelicoid/PaperRemark.lean)), the existence of an embedded, symmetric, nonperiodic genus-1 helicoid of [HW08, Theorem 1.1] | Unconditional. The sentence names the surfaces constructed in [WHW09] and [HW08]; Lean states it for the two classes they belong to, and the membership of these specific surfaces is taken from those papers, as in the paper |
| Remark 1.4 (similarities with `Ae₃ = ±e₃` preserve embedded `𝓗e₁`; `cM ≠ M` for some `c > 0`; more than one embedded `𝓗e₁`) | `RemarkWHWScope` ([`PaperStandardStatements.lean`](TwoAxisHelicoid/PaperStandardStatements.lean)) | `remark_whw_scope` ([`PaperRemark.lean`](TwoAxisHelicoid/PaperRemark.lean)) | Unconditional |
| Theorem 1.5(1) (`M₀ ∈ 𝒞`, every `M ∈ 𝒞` is similar to `M₀`, `X₀` is a proper smooth embedding) | `Theorem15Part1` ([`PaperModelStatements.lean`](TwoAxisHelicoid/PaperModelStatements.lean)) | `theorem_1_5_part_1` ([`PaperTheorem15.lean`](TwoAxisHelicoid/PaperTheorem15.lean)) | Unconditional |
| Theorem 1.5(2) (such a `U` exists; `U(M)` is in standard position; unit normal `N` and biholomorphism `X : 𝕋_{t₀} \ {0} → U(M)` for the complex structure of `(U(M),N)`, extending to `𝕋_{t₀} → M̄`, with `g ∘ X = g₁`) | `Theorem15Part2` ([`PaperStandardStatements.lean`](TwoAxisHelicoid/PaperStandardStatements.lean)) | `theorem_1_5_part_2` ([`PaperStandardPosition.lean`](TwoAxisHelicoid/PaperStandardPosition.lean), [`PaperModelMarking.lean`](TwoAxisHelicoid/PaperModelMarking.lean)) | Unconditional |
| Theorem 1.5(3) (`t₀`, `a₀` and their bounds) | `Theorem15Part3` ([`PaperModelStatements.lean`](TwoAxisHelicoid/PaperModelStatements.lean)) | `theorem_1_5_part_3` ([`PaperTheorem15.lean`](TwoAxisHelicoid/PaperTheorem15.lean)) | Unconditional |

Each statement module contains only definitions, and its docstrings record how each clause of the paper is encoded. Standard position uses a `C¹` graph end over `H_p` itself (Definition `defn:standard`). The complex structure of `(M,N)` is a holomorphic atlas on `M` whose inverse charts are conformal immersions positively oriented by `N` (Definition `defn:weierstrass`); `X` and its extension `X̄ : 𝕋_{t₀} → M̄` are holomorphic in both directions, where `M̄ = M ∪ {E}` is the one-point compactification with a compact Riemann surface structure for which the inclusion `M → M̄` is holomorphic (Construction-Theorem 2.9(2)). The auxiliary `Corollary13WHWHW` states the last sentence of Corollary 1.3 for the larger class with the topological type in place of the conformal type.

## Source snapshot

This directory contains the complete dependency graph of the manuscript entry point, with module and namespace names based on the mathematical subject. After a file-by-file check of the uniform renaming, a full server rebuild found an unfinished additive simplification. An explicit `add_assoc` was added in `SpinGeneratorCoreRetraction.lean`, and the module was successfully recompiled. Mathematical definitions and theorem statements were unchanged.
`source_inventory.json` covers the 11,386 proof modules, excluding the standalone check files in `tools/`.
Historical experiments, unused older certificate modules, logs, build outputs, and machine configuration from the original workspace are not included.
Build outputs and local caches are listed in `.gitignore`.

On 27 November 2026, all 8,419 project modules were compiled from source under the publication names using standard Lake on a Linux server. The build started with an empty project output directory; resumed runs reused only project outputs produced during that build. mathlib used its pinned precompiled dependency cache.
The five main statement checks, the axiom audit of 368,507 project declarations, and all 617 manuscript witness checks subsequently passed, using only the three standard axioms above. A final `lake --no-build build` confirmed that all targets were up to date.
On 1 December 2026, all 11,386 project modules of this snapshot were compiled from source on a 16-core Linux server, starting from an empty project output directory; after the last source changes the affected modules were recompiled incrementally. The build invoked `lean -o` in dependency order with the pinned toolchain and the pinned precompiled mathlib; the lakefile sets no extra Lean options, so this is the compilation that `lake build` performs. Then `CheckPaperTheorems.lean` printed `PAPER_ACCEPTANCE_PASSED`, `StatementCheck.lean` passed, `Audit.lean` passed the axiom audit of 368,507 declarations and all 617 manuscript witness checks, and `PaperAudit.lean` passed the axiom audit of the 352,704 declarations imported by `TwoAxisHelicoidPaper`.
Use the commands above to reproduce the checks. Concurrency can be set with `LEAN_NUM_THREADS`; the later stages of the recorded build used 64 worker threads.

## Publication metadata

No open-source license has yet been specified for this snapshot. Before a formal release, the rights holder should determine the license, authorship, and citation information.
Third-party dependencies retain their respective licenses.
