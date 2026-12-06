# 终稿对应与验证状态

[English](FORMALIZATION_STATUS.md) | **简体中文**

主分支已有论文编号结论的闭合源码。最后接入的一般构造定理 2.9(2)–(4) 已在服务器严格编译，逐项公理审计仅列出 `propext`、`Classical.choice`、`Quot.sound`。整库验证按确切的 Git 提交查阅下述发布回执。

## 核对命题，不能只看编译结果

[逐条对应表](paper-alignment.json) 保留了[终稿](../paper/two-axis-helicoid-uniqueness.tex)全部 92 个编号环境（正文数学环境与原始终稿 `f0e670ec` 逐字符一致），共 228 个子项及公共上下文。每项记录论文原文、语义状态、精确声明及源码行号、公开源码哈希，以及剩余义务。这些数量用于检索，不表示完成百分比。

`matched` 表示已核对列出的命题及范围；`definition-matched` 表示对象或谓词对应，不等于证明；`partial` 明确指出较窄的已证结论和剩余缺口；`open` 表示缺少完整忠实证明；`not-independently-audited` 表示候选对应尚未逐项确认。公共上下文和原猜想的解释另行记录。

源码哈希对应公开的 `TwoAxisHelicoid` 文件。标为 `prepublication_work_*` 的证据来自改名前的工作文件，不能作为公开文件的编译回执。公开提交的完整验证另外记录。

## 已闭合的论文陈述

| 条目 | 源码与适用范围 |
| --- | --- |
| 1.1、1.2 与 1.3 | 原文引用的猜想按正相似等价理解。推论 1.3 对“轴”的两种读法分别给出存在性与唯一性。定理 1.2 仅以原始曲面和两条直线为题设。[闭合定理](../TwoAxisHelicoid/PaperTheOriginalTwoAxisUniquenessTheoremFromTheRegularTangentPetalObstruction.lean) |
| 2.9 | 对原曲面给定的单位法向及其诱导复结构，构造亏格一紧化和同一个保向旋转。两个拉回微分在同一补点均有二阶极点，指定的差在该点全纯。对任意原曲面均推出位置距离趋于零的渐近螺旋面。[联合定理](../TwoAxisHelicoid/PaperConstruction29UnconditionalPrescribedFillingRotatedWeierstrassFormsAndPositionalHelicoid.lean) |
| 4.5 | 给定两条方向正交的直线，证明先给出渐近螺旋面，再对任一指定的渐近螺旋面推出单层 C¹ 图端、两条原直线分别为轴与母线的二择以及曲面类成员资格。[命题 4.5](../TwoAxisHelicoid/PaperEveryOriginalPairOfOrthogonalContainedLinesGivesTheHelicoidAndAllConclusionsOfProposition45.lean) |
| 8.1 与 8.2 | 在连通自旋黎曼面的奇异同调上定义二次加细。限制相容性及双全纯自然性覆盖所有同调类。在任意亏格的紧曲面上，归一化几何 Arf 符号等于原自旋束全纯截面空间的复维数奇偶符号。[同调结论](../TwoAxisHelicoid/PaperGeneralSpinHomologyClauses.lean) · [奇偶定理](../TwoAxisHelicoid/PaperSpinUnconditionalCompactAtiyahParity.lean) |
| 第 1–12 节 | 其余编号命题、定义和设置均可按原文条款查阅其具体声明。[逐条索引](paper-alignment.json) |

## 范围、证明顺序与忠实性说明

- **条款统计**：在 [paper-alignment.json](paper-alignment.json) 登记的全部 92 个编号环境（228 个条目）中，`172` 项为 `matched`、`23` 项为 `definition-matched`、`32` 项为 `shared-context`、`1` 项为 `interpretation`（猜想 1.1，由注记 1.4 澄清相似与双轴读法，并由推论 1.3 证明），`open` 与 `partial` 均为 `0`。
- **拓扑编码（`[Ric63]`）**：`PaperSurface` 直接以 `carrier ≃ₜ PuncturedPeriodTorus modelTorus` 编码定理 1.2 的穿孔环面题设，与论文原文“that is, each M_j is homeomorphic to a torus with one point removed”一致；Richards 非紧曲面分类定理 `[Ric63]` 本身未在 Lean 中单独形式化。
- **历史文献实例（`[WHW09]`、`[HW08]`）**：Lean 直接构造 `M₀`、证明 `𝒞 ≠ ∅`，并证明 `IsEmbeddedHe1`、`IsEmbeddedHe1AxisReading` 与 `IsHW08SymmetricNonperiodic` 类的存在性与相似唯一性；将 `[WHW09, Theorem 1]` 与 `[HW08, Theorem 1.1]` 的具体历史构造识别为这些类的成员属于文献对应。
- **无环替代证明顺序（`6.8`、`7.2(2)`、`7.4`、`8.6`、`8.7`、`8.8`）**：上述各条的数学命题均已忠实且无循环地证明（由 Lean 无环模块导入图强制保证），但依赖顺序不同于论文正文（例如 `8.6`、`8.7` 借由已独立闭合的 `𝒞` 类分类迁移显式封帽，`8.8` 通过几何分支排除而非经由 `8.6`/`8.7` 证明）。
- **原命题文件逐字节冻结与历史注释**：`TwoAxisHelicoid/PaperStatements.lean` 与 `TwoAxisHelicoid/PaperStandardStatements.lean` 相对闭合前提交 `30dc6817` 保持逐字节不变，以直接证明 `Theorem12`、`BernsteinBreinerAsymptoticHelicoid` 与 `PaperSurface` 从未被改动。因此 `PaperStatements.lean:130`、`PaperStandardStatements.lean:153` 中的旧注释 `(not proved in Lean)` 及早期 `TwoAxisHelicoidFinalAlignment*.lean` 文件头注释描述的是早期阶段；当前闭合声明分别为 `paper_construction_2_9_part_4 : BernsteinBreinerAsymptoticHelicoid` 和 `theorem_1_2 : Theorem12`。[原命题文件](../TwoAxisHelicoid/PaperStatements.lean) · [标准位置命题文件](../TwoAxisHelicoid/PaperStandardStatements.lean) · [早期导入入口](../TwoAxisHelicoidFinalAlignment.lean) · [论文原稿及附录 A](../paper/two-axis-helicoid-uniqueness.tex)

## 完整 17,798 模块服务器验证记录

完整 17,798 模块代码库在精确提交上的服务器验证记录保存在 [validation-2026-12-06.json](validation-2026-12-06.json)，涵盖代码提交 `255de836e7da374eaa925cafb11ed8969734ee9e`（`release_receipt_sha256: 6e63fbd6...`）与文档对齐提交 `31d965ebf9957f029ee7c9fac4f80b292511e701`（`release_receipt_sha256: 21a4b26c...`）：全部 `17,798/17,798` 模块在 `-j1 -M16384 -DwarningAsError=true` 下编译通过，60/60 项发布检查全部通过（`verifier_exit_code = 0`、`final_source_integrity = passed`、`FinalPaperAcceptance` 通过），32/32 个模块归属公理审计覆盖 100% 全部 17,798 个公开模块且仅依赖 `[propext, Classical.choice, Quot.sound]`，全库 17,798 文件敏感词扫描结果为 0 命中。

<details>
<summary>历史记录：12,660 个模块发布版当时的范围与缺口</summary>

| 终稿部分 | 当前结果 |
| --- | --- |
| 推论 1.3、注记 1.4 | 原始渐近类的唯一性已闭合，包括“the axis”的两种读法、轴读法非唯一性、精确相似距离缩放恒等式（`infDist_similarity_eq`）以及具备 `C¹` 图端的 HW08 见证（`hw08_class_nonempty_c1_graph`）。说明：`IsEmbeddedHe1` 通过 `IsEmbeddedMinimalPuncturedTorus` 编码“单端亏格 1 适当嵌入极小曲面”（携带穿孔环面同胚，内含连通性、可定向性与 `[Ric63]`）。 |
| 定理 1.5 | 对论文曲面类 𝒞 的分类已闭合，保留其图端题设，包含显式 `IsProperMap paperX0`、实际复标记、Gauss 映射及有理参数界。 |
| 定理 1.2 | **未闭合。** 该曲面类没有渐近端题设。现已无条件证明本文应用所需的 CM IV 单侧曲率估计（`paper_unconditional_one_sided_disk_estimate`，对全局闭嵌入极小曲面上的盘片量化并验证应用所需的边界条件，而非 `[CM04, Theorem 0.2]` 原文更广的局部圆盘陈述）与本文应用所需的双分支曲率估计（`paper_unconditional_two_near_sheets_estimate` / `TwoNearSheetsCurvatureEstimate`，针对同一全局闭嵌入极小曲面在球内的两个不同局部连通分支、在给定全局路径连通与 `TransverseDiskCutAt` 横截切盘条件下给出指定近中心点的曲率界，而非 `[CM04, Corollary 0.4]` 原文对球内两张互不相交极小曲面的更广陈述）、全局连续单位法向与第三轴爆破正则性、双平面带外正则性与平坦闭包、非零奇点周边的圆锥正则楔、二次衰减与非零奇点二分法、穿孔圆盘指数覆盖稳定性、全局半周旋转法向反对称性与单叶闭圈排除、Branch 1/2 半空间/带状刚性（`TwoAxisBranch2HalfspaceRigidity`）与角亏估计（`PaperNonflatDoubleAngularDefect`）、内蕴光滑万有覆盖、定向双覆盖、Perron–Green 抛物/双曲二分法、双曲单值化拉回与抛物 Liouville 理论（`PaperSmoothUniversalCover`..`PaperParabolicLiouville`）、**无条件**半空间/原点平面双叶障壁（`PaperUnconditionalHalfspaceDoubleLeafBarrier`）、**无条件 Osserman/Bernstein Gauss-cap 遗漏平面性定理**（`PaperUnconditionalGaussCapPlanarity`）、负 Jacobi 圆盘迫使单叶、原始孤立原点爆破非平坦叶存在性，以及从 `Construction29Parts23Model`、`CompactDoublePoleModel`、带标架竖直轴扭转锥、带标架扭转双图对与竖直爆破剖面二分法到 `Theorem12` 的多条归约；但从原始几何推出全局爆破叶状分类与共形紧化的剩余 raw-PDE 桥梁仍未闭合。条件性定理不能代替原命题。 |
| 构造定理 2.9 | 第 (1) 部分已从原始几何及给定实际单位法向推出，不需要端部或轴线前提。第 (4) 部分为**部分完成**：推论关系 `(2)+(3) ⇒ (4)`（`paper_construction_2_9_part_4_of_parts_2_3`）已对任意原始 `PaperSurface` 无条件闭合（内部证明端通量为零，不依赖直线或对称假设）。第 (2)–(3) 部分仍**未闭合**：从原始一次穿孔环面几何推出一般共形紧化与亚纯端数据尚未完成，但已建立无条件 CM IV 曲率估计、爆破叠层叶、带状/圆锥/双叶障壁、紧圆盘吸收单值化（`PaperUniformizationFromDiskAbsorption`）以及从扭转锥/双图对到 `CompactDoublePoleModel` 的归约。 |
| 第 3–7 节 | **除命题 4.5（现如实标注为 `partial`）外**，其余编号几何与解析陈述均已对齐闭合：`paper_proposition_4_5` 在不依赖外部 `[MP19]` 曲率前提下闭合了推论关系 `2.9(4) ⇒ 4.5`（导出 `C¹` 图端、轴/母线识别与 `M ∈ 𝒞`），而无条件成员性等待开放的 2.9(4)。已闭合项包括引理 3.2(1)–(2)、Claim 3.3(1)–(2)、引理 3.5、引理 3.8（含 `paper_asymptotic_line_classification`）、命题 3.10(5)、4.2 的字面尾部角度常数、4.4 的一般单端图判据、命题 4.6（含直接由 `coordinateMeanCurvature = 0` 证得的 `no_compact_boundaryless_minimal_surface` 与 `hw08_class_nonempty_c1_graph`）、引理 5.3 的逐点与端穿孔芽等式 `U^* Ω' = ε Ω`、引理 5.6 含 `OnePoint M` 紧化反射的完整打包、Weierstrass 端阶数、高度与 Gauss 除子、整数对数微分公式及整数唯一性，以及 7.2 的六项实际几何与相位结论。具体范围见逐条表。 |
| 第 8 节 | 定义 8.1(1)–(3) 与 8.1(6)、引理 8.2(1) 与 8.2(7)、引理 8.3(1)–(4)（真实几何 Weierstrass 数据 `g dh / 4`）、引理 8.4（经由抽象定义 8.1(3) 的 `SpinHolomorphicAtlas` 接口直接导出 `genusOneSpinArf`）、定义-命题 8.5(1)–(4)（字面 `g dh = c σ_t(a)⁻² ψ_m² dz` 及任意 `m : ℤ` 的字面诱导自旋同构 `𝓢_{ι_M ∘ X} ≅ 𝓢_m|_{𝕋_t \ {0}}`）以及命题 8.7（任意 `M ∈ 𝒞` 证明 `Arf = +1`）均已完全闭合。在**任意**亏格的黎曼面 `Y` 上完成了曲线级定义 8.1(4)——含**商圆周上的光滑闭合自旋场提升**（`PaperSmoothClosedSpinField`）——与引理 8.2(3)–(5) 以及规范 `H¹(Y; ℤ/2)` 自旋扭子公式 `q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])`（`PaperGeneralSurfaceSpinWinding`、`PaperGeneralSurfaceSpinTorsor`、`PaperSmoothClosedSpinField`），并且 `Supplement21` 新增双全纯/自旋同构 `H⁰` 不变性与归一化 Gauss 和拓扑同胚不变性（`PaperAllGenusSpinInvariance`）、紧曲面上的有限维 `H₁(Y; ℤ/2)` 与有限横截曲线基（`PaperCompactSurfaceSingularH1Finite`、`PaperEverySurfaceFiniteTransverseCurves`）及一般位置多曲线交点有限性与平移/重排不变性（`PaperAllGenusMulticurveShiftAndCount`、`PaperActualCompactSpinGaussTwist`）；在全同调层上，任意抽象紧致亏格 1 黎曼面 `Y` 闭合了定义 8.1(4)–(5) 与引理 8.2(2)–(6)，单点穿孔亏格 1 曲面 `Y \ {y₀}` 闭合了定义 8.1(4)、引理 8.2(2)–(5) 及 8.2(1) 延拓（Arf 与奇偶公式应用于其紧致延拓）；在任意紧致亏格 1 黎曼面的**一般非穿孔开子集** `U ⊂ Y`（`PaperSection8GeneralSurfaceSpin`，含嵌套开子集 `V ⊆ U` 限制）以及任意平面开域 `U ⊂ ℂ`（`PaperOpenPlaneSpin` 与 `PaperGeometricSpinRefinements`，含嵌套限制 8.2(3) 与自旋同构不变性 8.2(4)）上，同调级 8.1(4) 与 8.2(2)–(4) 已闭合，双全纯自然性 8.2(5) 在给定正则嵌入闭曲线代表的同调类上成立。仅高亏格 `g ≥ 2` 同调层二次加细/Arf 收口以及一般非穿孔亏格 1 开子集与平面开域上任意同调类（未给定正则嵌入闭曲线代表）的全同调层双全纯自然性 8.2(5) 仍标注为部分完成。 |
| 第 9–12 节（解析周期、计算证书、模型重建） | 全部编号陈述均已对齐闭合，含 9.1(3)、10.5(2)（`paper_lemma_10_5_part_2_full`）、10.8（独立 `t > 0, a ∈ (0, 1)`）、10.11（直接 `0 < t ≤ 1/8` 及环域任意复数 `x`）、11.3、11.9（`paper_lemma_11_9_full`）、11.10（`paper_lemma_11_10_full`）及 12.1(1)（`paper_defthm_12_1_part_1_continuous` 含连续闭路周期消失）的完整字面打包；这些结果不替代一般几何（1.2、2.9(2)–(3)、4.5）与高亏格 `g ≥ 2` 自旋缺口。 |

定理 1.2 当前的几何断点位于已证明的爆破叠层/单侧多图障壁与全局叶状化/紧化步骤之间：尚缺从原始嵌入极小圆盘几何推出全局爆破叶的稳定性、平行叶状结构与相对闭性（以构造 `Construction29Parts23Model`）。这些结论没有被加入候选曲面的定义作为前提。

</details>

## 复现检查

在待查提交的干净检出目录中运行 `python3 tools/verify_release.py --jobs 1 --output ../release-check`，然后打开新生成的 `../release-check/receipt.json`。将 `git_head` 与 `git rev-parse HEAD` 的完整 SHA 比对。成功回执的 `status` 为 `passed`、`exit_code` 为 0、`final_source_integrity` 为 `passed`，各项检查的退出码和结果保存在 `checks`。核查完整编译还须确认 `skip_build` 为 `false`，且存在成功的 `Build`，或与同一提交匹配且通过 `ContentAddressedBuild` 的完整构建回执。若要声称从头编译，还需确认起始目录没有既有的本项目编译产物。旧发布的验证回执对应各自列出的提交。[发布验证脚本](../tools/verify_release.py) · [完整构建回执的校验规则](../tools/content_build_receipt.py)

按 [README](../README.zh-CN.md) 配置固定环境，再运行 `python3 tools/verify_release.py`。脚本检查源码与依赖清单、严格编译、精确命题类型及模块归属公理审计。每个公开模块都必须覆盖，包括没有声明的模块。公理仅允许 `propext`、`Classical.choice`、`Quot.sound`。

`CheckPaperTheorems.lean` 检查包括条件性归约在内的中间结果。`FinalPaperAcceptance.lean` 通过四项负对照检验定理 1.2 的闭合类型，并检查原猜想、构造定理 2.9 的联合结论及其位置渐近螺旋面。其余编号条款的论文范围可在逐条索引中查阅。

各独立对齐入口及其归属审计共同覆盖清单记录的完整并集。拆分入口用于避免 Linux 单进程内存映射数量上限，没有省略依赖。最终公开提交的服务器验证与此前工作树检查、单文件检查分别记录。

论文 PDF 与 LaTeX 源码中第 1–12 节全部 92 个编号数学环境与原始终稿（`f0e670ec`）逐字符一致；首页署名/单位/字母表顺序脚注、引言 *Formal verification* 小节、*Acknowledgements*、附录 A（92 行完整对应表）及文献 `[TAH26]` 已同步更新以匹配完整 `main` 形式化（`255de836` / `b436cbab`），最新 SHA-256 已记录在对应表中。
