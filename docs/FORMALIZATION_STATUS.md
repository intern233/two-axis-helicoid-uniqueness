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
| Theorem 1.2 | **Open.** Its surface class has no asymptotic-end premise. The missing bridge derives a helicoidal asymptote from the stated raw geometry. Conditional theorems taking this bridge as an argument do not close the theorem. |
| Construction-Theorem 2.9 | Part (1) is proved from raw geometry and the given actual normal, without end or axis assumptions. Parts (2)–(4) remain open: general conformal compactification, double-pole end data and helicoid existence are not supplied by the narrower asymptotic-class proofs. |
| Sections 3–7 | Many exact geometric and analytic correspondences are proved, including the literal tail-angle constant in 4.2, general one-end graph criterion 4.4, actual reflections, Weierstrass end orders, height/Gauss divisors the unique integer logarithmic formula, and all six geometric/phase clauses of 7.2. See each clause for its scope. |
| Section 8 | The actual pullback of an arbitrary smooth spin structure along any biholomorphism is now proved, with no added holomorphic-line premise. General surface spin construction, geometric intersection pairing and arbitrary-genus Arf statements remain incomplete; the torus and explicit-model results cannot stand in for them. |
| Analytic periods, certificates and model reconstruction | Detailed correspondences and existing proofs are listed clause by clause. This does not remove the broad geometric and general-spin gaps. |

The present geometric obstruction to Theorem 1.2 occurs after construction of genuine local minimal limit sheets: the complete global leaves, stability from ordered sheets, extension/completeness at the singular set, and the resulting global end identification are still missing. These conclusions have not been inserted into the candidate-surface definition.

## Reproduce the checks

Follow the pinned setup in the [README](../README.md), then run `python3 tools/verify_release.py`. The script checks source and dependency inventories, a strict build, exact theorem types, and module-ownership axiom audits. Every published module must be covered, including modules defining no declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

`tools/CheckPaperTheorems.lean` is a progress check and accepts explicitly conditional results. `tools/FinalPaperAcceptance.lean` requires `Paper.theorem_1_2 : Paper.Theorem12`, without an extra theorem argument, and tests negative controls against the conditional substitutes. **The latter check currently fails.** Even a future pass of this main-theorem check would not replace the clause-level review of all intermediate statements.

The separate alignment roots and their ownership audits cover the exact union recorded in the inventories. They avoid a per-process Linux memory-map limit; no dependency is omitted. Full server validation of the final public commit is recorded separately from earlier work-tree and isolated checks.

The manuscript PDF and LaTeX source are unchanged. Their SHA-256 digests are recorded in the registry. The manuscript's introduction and Appendix A describe an earlier formal snapshot; the current code status is the one documented here.
