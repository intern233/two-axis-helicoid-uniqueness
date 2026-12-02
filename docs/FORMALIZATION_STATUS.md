# Final-paper alignment and verification status

**English** | [简体中文](FORMALIZATION_STATUS.zh-CN.md)

The original asymptotic Annals conjecture has closed Lean proofs. **The whole final paper is not yet faithfully formalized.** In particular, its broader Theorem 1.2 has no closed proof in this release. The completion check deliberately reports that missing theorem as a failure.

## Read the statements, not just the build result

The [clause registry](paper-alignment.json) retains all 92 numbered environments of the unchanged [final manuscript](../paper/two-axis-helicoid-uniqueness.tex), with 228 clause/context entries. Each entry gives the paper text, semantic status, exact declaration and source line, public source hash, and the remaining obligation. These counts are an index, not a completion percentage.

`matched` means the listed statement and its scope have been reviewed against the manuscript. `definition-matched` records an object or predicate, not a proof. `partial` identifies a narrower proved result and a remaining gap. `open` means a complete faithful proof is missing. `not-independently-audited` keeps a candidate correspondence unconfirmed. Shared context and interpretations are recorded separately.

Source hashes refer to the published `TwoAxisHelicoid` files. Evidence explicitly labelled `prepublication_work_*` belongs to earlier differently named files; it must not be treated as a compilation receipt for the published file. Committed-release verification is separate.

## What is closed, and what is missing

| Final-paper item | Current result |
| --- | --- |
| Corollary 1.3 and Remark 1.4 | Closed original asymptotic uniqueness statements, including both readings of “the axis” and the stated class-level comparison. |
| Theorem 1.5 | Closed classification for the paper's class 𝒞, including its graph-end premise, actual complex marking and Gauss map, and parameter bounds. |
| Theorem 1.2 | **Open.** Its surface class has no asymptotic-end premise. `PaperConstruction29Part4Bridge.theorem_1_2_of_two_axis_parts_2_3` reduces `Theorem12` to `Construction29Parts23Model` via the unconditional `2.9(2)+(3) ⇒ 2.9(4)` bridge, and unconditional two-axis blowdown symmetry, automatic helicoid-axis identification (`Z = x1Axis ∨ Z = x3Axis`), raw blowdown lamination leaves, CM IV one-sided multigraph tilt/slab barriers, and complete punctured-plane foliation rigidity are proved; the raw-PDE bridge to `2.9(2)–(3)` remains open. Conditional theorems do not close Theorem 1.2. |
| Construction-Theorem 2.9 | Part (1) is proved from raw geometry and the given actual normal, without end or axis assumptions. Part (4) is now **partial**: the implication `(2)+(3) ⇒ (4)` (`paper_construction_2_9_part_4_of_parts_2_3`) is unconditionally proved for every raw `PaperSurface` (zero peripheral flux proved internally, without straight lines or symmetry). Parts (2)–(3) remain **open**: general conformal compactification and meromorphic end data from raw once-punctured-torus geometry are not yet derived, though unconditional blowdown lamination leaves, one-sided slab barriers, and two-axis foliation rigidity are established. |
| Sections 3–7 | Matched across all numbered geometric and analytic statements, including Lemma 3.2(1)–(2), Claim 3.3(1)–(2), Lemma 3.5, Proposition 3.10(5), the literal tail-angle constant in 4.2, general one-end graph criterion 4.4, Proposition 4.5 (taking the `C⁰`-asymptotic helicoid from 2.9(4) as explicit input), Proposition 4.6 (`prop:examples`), actual reflections, Weierstrass end orders, height/Gauss divisors, the unique integer logarithmic formula, and all six geometric/phase clauses of 7.2. See each clause for exact scope. |
| Section 8 | Definition 8.1(1)–(3) and 8.1(6), Lemma 8.2(1) and 8.2(7), Lemma 8.3(1)–(4) (literal geometric Weierstrass data `g dh / 4`), Definition-Proposition 8.5(1)–(4) (literal `g dh = c σ_t(a)⁻² ψ_m² dz` and `SurfaceSpinIsomorphic` between `𝓢_{ι_M ∘ X}` and `𝓢_m|_{𝕋_t \ {0}}` for arbitrary `m : ℤ`), and Proposition 8.7 (`Arf = +1` for every `M ∈ 𝒞`) are completely matched. On **arbitrary** Riemann surfaces `Y` of any genus, curve-level Definition 8.1(4) and Lemma 8.2(3)–(5) plus the canonical `H¹(Y; ℤ/2)` spin-torsor formula `q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])` are proved (`PaperGeneralSurfaceSpinWinding`, `PaperGeneralSurfaceSpinTorsor`). Homology-level Definition 8.1(4)–(5) and Lemma 8.2(2)–(6) are proved on every abstract compact genus-1 surface `Y`, every open subset `U ⊂ Y` of a compact genus-1 surface (`PaperSection8GeneralSurfaceSpin`, including nested `V ⊆ U` restriction), and every open planar domain `U ⊂ ℂ` (`PaperOpenPlaneSpin`). Only the higher-genus `g ≥ 2` homology-level quadratic-refinement/Arf/Atiyah theory (and non-curve homology-level biholomorphisms on general non-punctured genus-1 open subsets) remains partial. |
| Sections 9–12 (analytic periods, certificates, and model reconstruction) | Matched across all numbered statements, including literal statement-level completions of 9.1(3), 10.5(2), 10.8 (independent `t > 0`, `a ∈ (0, 1)`), 10.11 (direct `0 < t ≤ 1/8` and arbitrary complex `x` in the annulus), 11.3, 11.9, 11.10, and 12.1(1). These analytic results do not close the broad geometric (1.2, 2.9(2)–(3)) or higher-genus `g ≥ 2` spin gaps. |

The present geometric obstruction to Theorem 1.2 occurs between the proved blowdown lamination/one-sided multigraph barriers and the global foliation/compactification step: proving stability/parallel foliation and relative closedness of global blowdown leaves from raw embedded minimal-disk geometry (producing `Construction29Parts23Model`) remains open. These conclusions have not been inserted into the candidate-surface definition.

## Reproduce the checks

Follow the pinned setup in the [README](../README.md), then run `python3 tools/verify_release.py`. The script checks source and dependency inventories, a strict build, exact theorem types, and module-ownership axiom audits. Every published module must be covered, including modules defining no declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

`tools/CheckPaperTheorems.lean` is a progress check and accepts explicitly conditional results. `tools/FinalPaperAcceptance.lean` requires `Paper.theorem_1_2 : Paper.Theorem12`, without an extra theorem argument, and tests negative controls against the conditional substitutes. **The latter check currently fails.** Even a future pass of this main-theorem check would not replace the clause-level review of all intermediate statements.

The separate alignment roots and their ownership audits cover the exact union recorded in the inventories. They avoid a per-process Linux memory-map limit; no dependency is omitted. Full server validation of the final public commit is recorded separately from earlier work-tree and isolated checks.

The manuscript PDF and LaTeX source are unchanged. Their SHA-256 digests are recorded in the registry. The manuscript's introduction and Appendix A describe an earlier formal snapshot; the current code status is the one documented here.
