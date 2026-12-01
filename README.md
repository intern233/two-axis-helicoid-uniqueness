# Uniqueness of the two-axis genus-one helicoid

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper on uniqueness of the two-axis genus-one helicoid and its accompanying Lean 4 formalization.
The `two-axis-helicoid-uniqueness/` directory containing this file is the GitHub repository root.
The complete manuscript entry point is [`TwoAxisHelicoidManuscript.lean`](TwoAxisHelicoidManuscript.lean), and the statements of the final paper are collected in [`TwoAxisHelicoidPaper.lean`](TwoAxisHelicoidPaper.lean); the repository has **11,385 project modules** and approximately **4.16 GiB** of source code.
The many `TraceData*.lean` files contain computational certificates checked by the Lean kernel and are part of the proof source.

## Background

Matthias Weber, David Hoffman and Michael Wolf proved embedded existence in *An embedded genus-one helicoid*, *Annals of Mathematics* **169** (2009), 347–448 ([DOI](https://doi.org/10.4007/annals.2009.169.347), [publisher PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)). Their Theorem 1 and Conjecture 1 on p. 351 give the existence result and state the corresponding embedded uniqueness conjecture; their definition (1) on p. 350 includes a vertical axis and a horizontal straight line.

This project addresses that uniqueness problem with both axes retained and with the explicit C¹ graph-end condition of the class 𝒞 in Theorem 1.3 of the accompanying paper. See [Entry points and theorem scope](#entry-points-and-theorem-scope) for the precise formal hypotheses.

## Paper

*Proof of the Weber–Hoffman–Wolf conjecture* (final version)

| File | Contents |
| --- | --- |
| [Paper PDF](paper/two-axis-helicoid-uniqueness.pdf) | Complete typeset paper, 98 pages |
| [Paper LaTeX source](paper/two-axis-helicoid-uniqueness.tex) | Self-contained LaTeX source of the PDF |

The final version of the paper replaces the earlier working manuscript (`paper/two-axis-helicoid-uniqueness.md` and its PDF), which remains available in the history of this repository at commit `e5d5b1de`. The subsection "Formal verification" of the introduction and Appendix A of the paper describe the formal development at commit `e5d5b1de`. The modules added afterwards, which state Theorem 1.1, Corollary 1.2 and Theorem 1.3 of the final paper in Lean, are described in [Statements of the final paper](#statements-of-the-final-paper). Author and final citation information remain to be supplied.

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
| [`source_inventory.json`](source_inventory.json) | Paths, sizes, SHA-256 hashes, and project imports for all 11,385 proof modules |

The main theorem `manuscript_geometric_theorem_one_one` concerns the surface class explicitly specified in Sections 1 and 2.2 of the earlier working manuscript (commit `e5d5b1de`): smooth, properly embedded minimal surfaces containing two complete straight axes, with the topology of a once-punctured torus and a single-sheeted C¹ helicoid normal graph outside compact sets.
The types and proofs can be inspected directly in the Lean files above.
Some end-structure reductions for broader surface classes, and the full geometric compactness theorem in Appendix B.3 of the earlier working manuscript, still appear with explicit literature inputs or hypotheses. The alternative compactness route in Appendix B.3 is not a dependency of the main uniqueness theorem.

## Statements of the final paper

The modules `TwoAxisHelicoid/Paper*.lean` state the main results of the final version of the paper in its own terms and prove them from the development above. The surfaces are subsets of Euclidean space `E3 = EuclideanSpace ℝ (Fin 3)`; helicoids, graph ends, the class `𝒞`, similarity, standard position, the unit normal, the complex structure of `(M,N)` and the Gauss map follow the definitions of the paper. All names below are in the namespace `TwoAxisHelicoid.Paper`.

| Paper | Lean statement | Lean proof | Scope |
| --- | --- | --- | --- |
| Theorem 1.1 (two orthogonal lines) | `Theorem11` ([`PaperStatements.lean`](TwoAxisHelicoid/PaperStatements.lean)) | `theorem_1_1_of_bernstein_breiner : BernsteinBreinerAsymptoticHelicoid → Theorem11` ([`PaperMainTheorems.lean`](TwoAxisHelicoid/PaperMainTheorems.lean)) | Uses Construction-Theorem 2.9(4) of the paper, i.e. Bernstein–Breiner's asymptotic helicoid [BB11a, Corollary 1.3], as an explicit hypothesis; `theorem_1_1_given_asymptotic_helicoids` is the unconditional version for surfaces that approach some helicoid |
| Corollary 1.2 (Weber–Hoffman–Wolf conjecture, up to similarity) | `Corollary12`, `Corollary12AxisReading`, `Corollary12WHWHW` | `corollary_1_2`, `corollary_1_2_axis_reading`, `corollary_1_2_whw_hw_statement` | Unconditional; both readings of "(the axis)" |
| Theorem 1.3(1) (`M₀ ∈ 𝒞`, every `M ∈ 𝒞` is similar to `M₀`, `X₀` is a proper embedding) | `Theorem13Part1` ([`PaperModelStatements.lean`](TwoAxisHelicoid/PaperModelStatements.lean)) | `theorem_1_3_part_1` ([`PaperTheorem13.lean`](TwoAxisHelicoid/PaperTheorem13.lean)) | Unconditional |
| Theorem 1.3(2) (standard position, biholomorphism `X : 𝕋_{t₀} \ {0} → U(M)` with `g ∘ X = g₁`) | `Theorem13Part2` ([`PaperStandardStatements.lean`](TwoAxisHelicoid/PaperStandardStatements.lean)) | `theorem_1_3_part_2` ([`PaperStandardPosition.lean`](TwoAxisHelicoid/PaperStandardPosition.lean), [`PaperModelMarking.lean`](TwoAxisHelicoid/PaperModelMarking.lean)) | Unconditional |
| Theorem 1.3(3) (`t₀`, `a₀` and their bounds) | `Theorem13Part3` ([`PaperModelStatements.lean`](TwoAxisHelicoid/PaperModelStatements.lean)) | `theorem_1_3_part_3` ([`PaperTheorem13.lean`](TwoAxisHelicoid/PaperTheorem13.lean)) | Unconditional |

Each statement module contains only definitions, and its docstrings record how each clause of the paper is encoded. For example, the biholomorphism of Theorem 1.3(2) is stated as a homeomorphism that, in the coordinate of the torus, is a conformal immersion positively oriented by the unit normal `N`. The compactification `M̄ = M ∪ {E}` is the one-point compactification.

## Source snapshot

This directory contains the complete dependency graph of the manuscript entry point, with module and namespace names based on the mathematical subject. After a file-by-file check of the uniform renaming, a full server rebuild found an unfinished additive simplification. An explicit `add_assoc` was added in `SpinGeneratorCoreRetraction.lean`, and the module was successfully recompiled. Mathematical definitions and theorem statements were unchanged.
`source_inventory.json` covers the 11,385 proof modules, excluding the standalone check files in `tools/`.
Historical experiments, unused older certificate modules, logs, build outputs, and machine configuration from the original workspace are not included.
Build outputs and local caches are listed in `.gitignore`.

On 27 November 2026, all 8,419 project modules were compiled from source under the publication names using standard Lake on a Linux server. The build started with an empty project output directory; resumed runs reused only project outputs produced during that build. mathlib used its pinned precompiled dependency cache.
The five main statement checks, the axiom audit of 368,507 project declarations, and all 617 manuscript witness checks subsequently passed, using only the three standard axioms above. A final `lake --no-build build` confirmed that all targets were up to date.
On 1 December 2026, all 11,385 project modules of this snapshot were compiled from source on a 16-core Linux server, starting from an empty project output directory. The build invoked `lean -o` in dependency order with the pinned toolchain and the pinned precompiled mathlib; the lakefile sets no extra Lean options, so this is the compilation that `lake build` performs. Then `CheckPaperTheorems.lean` printed `PAPER_ACCEPTANCE_PASSED`, `StatementCheck.lean` passed, `Audit.lean` passed the axiom audit of 368,507 declarations and all 617 manuscript witness checks, and `PaperAudit.lean` passed the axiom audit of the 352,636 declarations imported by `TwoAxisHelicoidPaper`.
Use the commands above to reproduce the checks. Concurrency can be set with `LEAN_NUM_THREADS`; the later stages of the recorded build used 64 worker threads.

## Publication metadata

No open-source license has yet been specified for this snapshot. Before a formal release, the rights holder should determine the license, authorship, and citation information.
Third-party dependencies retain their respective licenses.
