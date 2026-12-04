# 双轴亏格一螺旋面的唯一性

[English](README.md) | **简体中文**

本仓库包含论文 *Proof of the Weber–Hoffman–Wolf conjecture* 及配套 Lean 4 代码。

> **arXiv 投稿引用分支（`arxiv-submission_2026.12.03`）：** 详见 [arXiv 形式化范围说明](docs/ARXIV_SCOPE.zh-CN.md)（[English](docs/ARXIV_SCOPE.md)）及精确提交远端验证回执（[`docs/arxiv-validation-2026-12-03.json`](docs/arxiv-validation-2026-12-03.json)，已验 Lean 代码提交 `f78801ce00b93cae6f07c1b9ba3ad9e93ea16692`：`12,660/12,660` 模块、`51/51` 项 arXiv 范围门禁全部通过、`verifier_exit_code = 0`），其中逐条记录无 `open`/`partial` 子项的全部内容（`87/92` 个编号环境、`216/228` 个子项及上下文、论文原稿 `e5d5b1de` 去重引用的全部 `204/204` 个项目内名称及 Mathlib `tsum`/`deriv`、第 11 节全部 `cited as the proof` 引理），以及仍含 `open`/`partial` 子项的 5 个编号环境（`1.2`、`2.9`、`4.5`、`8.1`、`8.2`）。运行 `python3 tools/verify_arxiv_scope.py --jobs 2` 可完整跑通全部 arXiv 范围验证（退出码 `0`）；原有要求无条件定理 1.2 闭合的 `tools/FinalPaperAcceptance.lean`（由 `python3 tools/verify_release.py` 调用）保持原样、未作任何削弱，仍如实返回 `incomplete`（退出码 `1`）。

**形式化状态：**包含渐近螺旋端题设的原始 Annals 猜想已有闭合 Lean 证明。终稿定理 1.2 针对更宽的曲面类，**尚未闭合**：现有证明仍把“存在渐近螺旋面”（或构造定理 2.9(2)–(3) 的紧化与端数据模型）作为额外参数。终稿全部编号命题的逐项形式化也尚未全部完成（主要剩余定理 1.2、从原始几何推出构造定理 2.9(2)–(3) 及无条件 2.9(4)、不依赖 2.9(4) 的无条件命题 4.5、定义 8.1(4)–(5) 与引理 8.2(2)–(6) 的高亏格 `g ≥ 2` 同调层范围，以及一般非穿孔亏格 1 开子集与平面开域上任意同调类——未给定正则嵌入闭曲线代表——的全同调层双全纯自然性 8.2(5)）。编译通过或公理审计通过，不会自动消除这些额外参数。

## 问题背景与论文

Weber、Hoffman、Wolf 在 *An embedded genus-one helicoid*（*Annals of Mathematics* **169** (2009), 347–448）中证明存在性（[DOI](https://doi.org/10.4007/annals.2009.169.347)、[期刊原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)）。其中 Conjecture 1 涉及有一个渐近螺旋端、包含竖直直线和水平直线的嵌入亏格一极小曲面。这里的唯一性按欧氏等距与正缩放理解。

终稿定理 1.2 的对象更宽：包含两条方向正交直线、拓扑为一次穿孔环面的适当嵌入极小曲面，**没有渐近端题设**。论文通过 Bernstein–Breiner 端理论连接这两个曲面类；这个连接仍缺闭合 Lean 证明。

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/two-axis-helicoid-uniqueness.pdf) | arXiv 投稿版论文，103 页（第 1–12 节全部 92 个编号数学陈述逐字未改；仅更新 `Formal verification`、附录 A 快照说明与 29 处 `Relation` 栏，及 `[TAH26]` 文献条目） |
| [LaTeX 源码](paper/two-axis-helicoid-uniqueness.tex) | arXiv 投稿版排版源码 |

附录 A 表格中栏保留全部 204 个提交 `e5d5b1de` 历史声明名，并在 29 处右栏 `Relation` 明确区分 `e5d5b1de` 部分对应与 `f78801ce` 全条款补齐；本分支正文第 1 节 `Formal verification`、附录 A 说明及 `[TAH26]` 同时标注了兼容且经全量复验的 arXiv Lean 代码快照 `f78801ce`（分支 `arxiv-submission_2026.12.03`）。未改动的原始基线稿件仍完整保留于 `main` 分支。

## 主要命题与范围

下表中的 `Paper.*` 名称均以 `TwoAxisHelicoid` 为前缀。

| 论文命题 | Lean 声明 | 当前范围 |
| --- | --- | --- |
| 定理 1.2 | [PaperStatements.lean](TwoAxisHelicoid/PaperStatements.lean) 中的 `Paper.Theorem12` | 缺少闭合的 `Paper.theorem_1_2 : Paper.Theorem12`。名称以 `_of_bernstein_breiner`、`_of_two_lines_asymptotic` 结尾的定理仍有额外前提。 |
| 推论 1.3，原始猜想 | `Paper.corollary_1_3`、`Paper.corollary_1_3_axis_reading` | “the axis” 两种读法均有闭合证明；保留原猜想本身的渐近端题设。 |
| 推论 1.3，HW08 曲面类 | `Paper.corollary_1_3_hw08`、`Paper.hw08_class_nonempty` | 曲面类层面的比较和存在性已闭合。与历史论文中具体构造的识别属于文献对应，未重建那两篇论文的原始构造。 |
| 注记 1.4 | `Paper.remark_whw_scope` | 已闭合。 |
| 定理 1.5(1)–(3) | `Paper.theorem_1_5_part_1`、`_part_2`、`_part_3` | 对论文的曲面类 𝒞 已闭合，含明确的图端、实际诱导复结构与 Gauss 映射，以及参数有理数界。 |
| 其它编号命题 | [TwoAxisHelicoidFinalAlignment.lean](TwoAxisHelicoidFinalAlignment.lean) 和原有整稿源码 | 收录已证明的精确对应与补充；不表示终稿 92 个编号命题全部完成形式化。 |

原始弱位置渐近读法的结论还以 `original_annals_theorem_one_one : OriginalPositionalTheoremOneOne` 和 `placed_original_annals_theorem_one_one : PlacedPositionalJointTheoremOneOne` 独立验收。曲面定义本身的题设是正常假设；把关于所有这类曲面的未证明定理作为额外参数，是另一回事，完整性验收会拒绝后者。

本轮对齐补充了第 1–12 节的精确几何、解析与自旋命题，包括注记 1.4 的轴读法非唯一性与精确相似距离缩放恒等式（`infDist_similarity_eq`）、定理 1.5(1) 的显式真映射性（`paperX0_isProperMap`）、引理 3.2(1)–(2)、Claim 3.3(1)–(2)、引理 3.5、命题 3.10(5)、带字面常数的尾部角度估计、一般单端图判据、命题 4.6（含直接由 `coordinateMeanCurvature = 0` 证明的 `no_compact_boundaryless_minimal_surface` 与具备 `C¹` 图端的 HW08 见证 `hw08_class_nonempty_c1_graph`；并显式说明 `IsEmbeddedHe1` 通过 `IsEmbeddedMinimalPuncturedTorus` 将“单端亏格 1 适当嵌入极小曲面”编码为穿孔环面同胚，内含连通性、可定向性与 `[Ric63]`）、引理 5.3 的逐点与端穿孔芽等式 `U^* Ω' = ε Ω`、引理 5.6 含 `OnePoint M` 紧化反射的完整打包、实际轴反射、Weierstrass 端阶数、高度与 Gauss 除子、整数对数微分公式和整数唯一性、7.2 的六项实际几何与相位结论，以及 9.1(3)、10.5(2)、10.8、10.11、11.3、11.9、11.10 与含连续闭路周期消失的 12.1(1) 完整字面打包。一般构造定理 2.9(1) 已在没有端部或轴线前提下证明；推论关系 2.9(2)+(3) ⇒ 2.9(4) 已对任意原始 `PaperSurface` 无条件闭合（不依赖直线、对称或端通量前提，并将定理 1.2 归约为 `Construction29Parts23Model`），推论关系 2.9(4) ⇒ 4.5（`paper_proposition_4_5`）已在不依赖外部 `[MP19]` 曲率前提下闭合（命题 4.5 如实标注为 `partial`，等待 2.9(4)）。在原始几何端理论方面（`Supplement8`–`Supplement19`，新增 501 个零 `TraceData` 公开模块），现已无条件证明 **本文应用所需的 CM IV 单侧曲率估计**（`OneSidedDiskCurvatureUnconditional.paper_unconditional_one_sided_disk_estimate`，对全局闭嵌入极小曲面上的盘片量化并验证应用所需的边界条件，而非 `[CM04, Theorem 0.2]` 原文更广的局部圆盘陈述）与 **本文应用所需的双分支曲率估计**（`TwoAxisUnconditionalCM4.paper_unconditional_two_near_sheets_estimate` / `TwoNearSheetsCurvatureEstimate`，针对同一全局闭嵌入极小曲面在球内的两个不同局部连通分支、在给定全局路径连通与 `TransverseDiskCutAt` 横截切盘条件下给出指定近中心点的曲率界，而非 `[CM04, Corollary 0.4]` 原文对球内两张互不相交极小曲面的更广陈述），并建立了全局连续单位法向存在性与第三轴爆破正则性（`TwoAxisGlobalNormalAndThirdAxis`）、双轴爆破对称性、自动螺旋轴识别（`Z = x1Axis ∨ Z = x3Axis`）、原始曲面爆破正则叠层图册与局部 `C²` 极小图卡、双平面带外正则性与平坦闭包（`TwoAxisSlabExteriorRegularity`、`TwoAxisSlabExteriorAndFlatClosure`、`TwoAxisRegularClosureAndSlab`）、非零奇点周边的圆锥正则楔（`TwoAxisSingularConicalWedge`）、二次衰减与非零爆破奇点二分法（`TwoAxisQuadraticDecayDichotomy`）、穿孔圆盘指数覆盖稳定性（`TwoAxisPuncturedDiskCoverStability`）、全局半周旋转法向反对称性与单叶闭非竖直圈排除（`TwoAxisHalfTurnNormalAntisymmetry`）、双叶平坦性障壁（`TwoAxisDoubleLeafDisjointFlat`、`PaperAffineHalfspaceDoubleLeafPlane`、`PaperAffineFlatLeafDoubleBarrier`、`PaperIsolatedDoubleLeafPlaneBarrier`）、负 Jacobi 圆盘迫使单叶（`PaperNegativeHarmonicDiskForcesSingleSheet`）、孤立原点爆破非平坦叶存在性（`PaperOriginalIsolatedBlowdownNonflatLeaf`）、紧圆盘吸收单值化（`PaperUniformizationFromDiskAbsorption`），以及从紧致双极点模型（`PaperB1MainReduction`）、带标架竖直轴扭转锥（`PaperTwistingConeReductionToTheorem12`）、带标架扭转双图对（`PaperTwoGraphReductionToTheorem12`）与双轴竖直爆破剖面二分法（`PaperVerticalProfileDichotomy`）到 `Theorem12` 的多条归约；`Supplement20` 进一步通过 `PaperGeometricUnitNormalCore` 将 `TraceData` 与 Track A2/B 依赖锥解耦（使 8 个补充入口的闭包各缩减约 6,000 个模块），密封了 Branch 1/2 半空间/带状/角亏桥梁（`TwoAxisBranch2HalfspaceRigidity`、`PaperNonflatDoubleAngularDefect`），建立了内蕴光滑万有覆盖（`PaperSmoothUniversalCover`）、定向双覆盖（`PaperLeafOrientedDoubleCover`）、Perron–Green 抛物/双曲二分法（`PaperPerronGreenDichotomy`）、双曲单值化拉回（`PaperHyperbolicGreenPullback`、`PaperHyperbolicRiemannSurfaceUniformization`）及抛物 Liouville 理论（`PaperParabolicLiouville`），并无条件证明了半空间/原点平面双叶障壁（`PaperUnconditionalHalfspaceDoubleLeafBarrier`）及**无条件 Osserman/Bernstein Gauss-cap 遗漏平面性定理**（`PaperUnconditionalGaussCapPlanarity`，零 `ExactOrderedAreaJacobiComparison`、`cm`、完备性或半空间假设）；而从原始几何推出 `2.9(2)–(3)` 或全局爆破叶状分类仍未闭合。第 8 节中，定义 8.1(1)–(3) 与 8.1(6)、引理 8.2(1) 与 8.2(7)、引理 8.3(1)–(4)（含真实几何 Weierstrass 数据 `g dh / 4`）、引理 8.4（经由抽象定义 8.1(3) 的 `SpinHolomorphicAtlas` 接口直接导出 `genusOneSpinArf`）、定义-命题 8.5(1)–(4)（含任意 `m : ℤ` 的字面诱导自旋同构 `𝓢_{ι_M ∘ X} ≅ 𝓢_m|_{𝕋_t \ {0}}`）以及命题 8.7（任意 `M ∈ 𝒞` 的紧致帽奇偶性 `Arf = +1`）均已闭合；在**任意**亏格的黎曼面 `Y` 上完成了曲线级定义 8.1(4)——现含**商圆周上的光滑闭合自旋场提升**（`PaperSmoothClosedSpinField`）——与引理 8.2(3)–(5) 以及规范 `H¹(Y; ℤ/2)` 自旋扭子公式 `q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])`，并且 `Supplement21` 新增 49 个任意亏格第 8 节自旋模块，涵盖双全纯/自旋同构 `H⁰` 不变性与归一化 Gauss 和拓扑同胚不变性（`PaperAllGenusSpinInvariance`）、紧曲面上的有限维 `H₁(Y; ℤ/2)` 与有限横截曲线基（`PaperCompactSurfaceSingularH1Finite`、`PaperEverySurfaceFiniteTransverseCurves`）以及一般位置多曲线交点有限性、重排/平移不变性与光滑横截性基础设施（`PaperAllGenusMulticurveShiftAndCount`、`PaperActualCompactSpinGaussTwist`、`PaperGeneralPositionPlaneCurves`）；在全同调层上，任意抽象紧致亏格 1 黎曼面 `Y` 闭合了定义 8.1(4)–(5) 与引理 8.2(2)–(6)，单点穿孔亏格 1 曲面 `Y \ {y₀}` 闭合了定义 8.1(4)、引理 8.2(2)–(5) 及 8.2(1) 延拓（Arf 与奇偶公式应用于其紧致延拓），而在任意紧致亏格 1 黎曼面的**一般非穿孔开子集** `U ⊂ Y` 以及任意平面开域 `U ⊂ ℂ` 上，同调级 8.1(4) 与 8.2(2)–(4)（含 `H₁(U; ℤ/2)` 上的嵌套限制 8.2(3) 与自旋同构不变性 8.2(4)）已闭合，双全纯自然性 8.2(5) 在给定正则嵌入闭曲线代表的同调类上成立；仅余高亏格 `g ≥ 2` 同调层二次加细/Arf 收口以及一般非穿孔亏格 1 开子集与平面开域上任意同调类（未给定正则嵌入闭曲线代表）的全同调层双全纯自然性 8.2(5) 标注为部分完成。请查看中英文[形式化状态](docs/FORMALIZATION_STATUS.zh-CN.md)及[完整逐条对应表](docs/paper-alignment.json)，其中覆盖全部 92 个编号环境、228 个子项及上下文。这些数量不表示完成百分比。

## 复现编译与审计

固定环境为 Lean `4.35.0`（编译器提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）及 mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。间接依赖由 `lake-manifest.json` 固定。

```bash
git clone -b arxiv-submission_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_arxiv_scope.py --jobs 2   # 完整 arXiv 范围验证（退出码 0）
python3 tools/verify_release.py --jobs 2       # 严格无条件定理 1.2 总门禁（退出码 1）
```

验证脚本检查源码哈希、导入覆盖、将警告视为错误进行构建，并运行命题及公理审计，保留日志和真实退出码。**由于闭合定理 1.2 缺失，目前最终完整性验收会失败。**这个失败是未完成的证据，不应隐藏或改成成功。构建后可单独检查：

```bash
lake env lean -DwarningAsError=true tools/StatementCheck.lean
lake env lean -DwarningAsError=true tools/CheckPaperTheorems.lean
lake env lean -DwarningAsError=true tools/FinalPaperAcceptance.lean
lake env lean -DwarningAsError=true tools/Audit.lean
lake env lean -DwarningAsError=true tools/PaperAudit.lean
lake env lean -DwarningAsError=true tools/AlignmentAudit.lean
```

`CheckPaperTheorems.lean` 是允许显式条件性命题的**进度检查**，成功标记为 `PAPER_PROGRESS_CHECK_PASSED`。`FinalPaperAcceptance.lean` 独立要求主定理具有精确闭合类型（并检查 `!isUnsafe`），并拒绝全部四个条件性或较窄的定理 1.2 替代品（`_of_bernstein_breiner`、`_of_two_lines_asymptotic`、`_given_asymptotic_helicoids`、`_of_two_axis_parts_2_3`）。两者都不能单独认证论文每一个中间命题。

公理审计按声明所属模块检查，覆盖私有声明和第三方命名空间，并检查清单中的全部导入模块，包括不产生声明的模块。仅允许 `propext`、`Classical.choice`、`Quot.sound`。`Audit.lean` 另外检查 617 个历史原稿见证声明。源码清单、类型检查与公理审计需要配合使用。

`lakefile.toml` 声明了 25 个库根模块（`TwoAxisHelicoid`、`TwoAxisHelicoidManuscript`、`TwoAxisHelicoidPaper` 以及直至 `Supplement21` 的 22 个 `TwoAxisHelicoidFinalAlignment*` 入口），而 `source_inventory.json` 列出 24 个受审计入口（`TwoAxisHelicoidManuscript`、`TwoAxisHelicoidPaper` 与 22 个 `TwoAxisHelicoidFinalAlignment*` 入口），其递归依赖并集覆盖全部 12,660 个公开模块（包含 `TwoAxisHelicoid`）。验证脚本对 `lakefile.toml` 与 `lake-manifest.json` 计算哈希锁，依次运行全部 24 个模块归属审计、`StatementCheck.lean`（含程序化 `!isUnsafe` 与公理检查）、`CheckPaperTheorems.lean`、全部 22 个独立精确类型检查器（`CheckFinalAlignment.lean`、`CheckFaithfulAlignment.lean`、`CheckSection8Alignment.lean`、`CheckSection8IntegerSpin.lean`、`CheckSection8GeneralSurface.lean`、`CheckConstruction29AndBlowdown.lean`、`CheckTrackACM4AndSmoothSpin.lean`、`CheckTrackA2SlabExterior.lean`、`CheckTrackA2ConicalQuadratic.lean`、`CheckTrackA2CoverAndHalfTurn.lean`、`CheckTrackA2DisjointDoubleLeaf.lean`、`CheckTrackA2AffineHalfspaceBarrier.lean`、`CheckTrackA2AffineFlatBarrier.lean`、`CheckTrackA2HarmonicAndIsolated.lean`、`CheckTrackA2IsolatedOriginNonflat.lean`、`CheckTrackBTwistingConeAndB1.lean`、`CheckTrackBTwoGraphReduction.lean`、`CheckTrackBVerticalProfileDichotomy.lean`、`CheckUniversalCoverAndPerronUniformization.lean`、`CheckUnconditionalDoubleLeafPlanarity.lean`、`CheckBranch2HalfspaceRigidity.lean`、`CheckSection8AllGenusMulticurveSpin.lean`——全部启用刚性宇宙参数双射匹配与 `!isUnsafe`，共检查 157 条精确陈述、零未检类型的 `extra` 声明）以及 `FinalPaperAcceptance.lean`。分开大型导入闭包是为了避免超出 Linux 内存映射上限。`LEAN_NUM_THREADS` 控制 Lean 运行时线程，并不表示 Lake 同时编译的模块数。保留 `lake-manifest.json` 即可，无需 `lake update`。

## 源码与验证记录

`source_inventory.json` 记录发布源码、大小、哈希及项目内依赖。`tools/audit-module-inventory.json` 要求各审计入口合起来覆盖全部发布模块。模块数和声明数不代表数学完成比例。大量 `TraceData*.lean` 是 Lean 内核检查的数值证书，属于证明源码。

证明源码约 4.16 GiB，依赖和编译产物需要额外空间。未使用的历史草稿、工作日志、凭证及机器配置不收录；编译产物和缓存已被 Git 忽略。保留了发布树已有修复，包括 `SpinGeneratorCoreRetraction.lean` 的严格化简与 ring 证明。

[服务器验证记录](docs/validation-2026-12-01.json)完整记录了直至 GitHub 代码提交 `bc32bb00d5ee4bc1925c19c6ec1f6810f7b99f8c` 的精确提交验证：全部 12,660 个模块严格构建通过（`build_exit_code = 0`、`failed = 0`、`blocked = 0`），全部 24 个模块归属公理审计（`Audit`、`PaperAudit`、`AlignmentAudit`..`AlignmentSupplement21Audit`）、程序化 `StatementCheck`、`CheckPaperTheorems` 及全部 22 个加固刚性宇宙双射精确类型检查器（`CheckFinalAlignment`、`CheckFaithfulAlignment`、`CheckSection8Alignment`、`CheckSection8IntegerSpin`、`CheckSection8GeneralSurface`、`CheckConstruction29AndBlowdown`、`CheckTrackACM4AndSmoothSpin`、`CheckTrackA2SlabExterior`、`CheckTrackA2ConicalQuadratic`、`CheckTrackA2CoverAndHalfTurn`、`CheckTrackA2DisjointDoubleLeaf`、`CheckTrackA2AffineHalfspaceBarrier`、`CheckTrackA2AffineFlatBarrier`、`CheckTrackA2HarmonicAndIsolated`、`CheckTrackA2IsolatedOriginNonflat`、`CheckTrackBTwistingConeAndB1`、`CheckTrackBTwoGraphReduction`、`CheckTrackBVerticalProfileDichotomy`、`CheckUniversalCoverAndPerronUniformization`、`CheckUnconditionalDoubleLeafPlanarity`、`CheckBranch2HalfspaceRigidity`、`CheckSection8AllGenusMulticurveSpin`，共检验 157 条精确陈述、零未检类型 `extra` 声明）均以仅含 `[propext, Classical.choice, Quot.sound]` 且 `final_source_integrity = passed` 通过。唯一未完成门禁是 `FinalPaperAcceptance`（全部 4 个负对照、11 条闭合主定理与 2 条模型公式均通过，仅因闭合 `Paper.theorem_1_2 : Paper.Theorem12` 缺失而报告 `incomplete`），因此总验证器退出码仍为 1。构建采用按源码、依赖、工具链与产物哈希校验的内容寻址产物，并保留此前提交（`c54d7e7b`、`1bbcf74d`、`108bb2d0`、`f2833df1`、`7cf6962b`、`4d1a1e91`、`47894e03`）的历史记录。后续任何代码改动仍需针对其新提交另行验证。

## 发布信息

尚未指定开源许可证。正式发布前，由权利人确定许可证、作者及引用信息。第三方依赖保留各自许可证。
