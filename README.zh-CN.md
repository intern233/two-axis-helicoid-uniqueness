# 双轴亏格一螺旋面的唯一性

[English](README.md) | **简体中文**

本仓库包含论文 *Proof of the Weber–Hoffman–Wolf conjecture* 及配套 Lean 4 代码。

原始 Weber–Hoffman–Wolf 猜想在“轴”的两种读法下均有闭合 Lean 证明。终稿定理 1.2 适用于包含两条方向正交直线的适当嵌入极小穿孔环面，构造定理 2.9 适用于任意适当嵌入极小穿孔环面。逐条索引涵盖 92 个编号环境、228 条记录，其中包括定义和公共题设。端部定理已在服务器严格编译，公理审计仅列出 `propext`、`Classical.choice`、`Quot.sound`。整库验证结果按 Git 提交记录。核对时请使用与所查提交 SHA 完全相同的发布验证回执。[命题与验证记录](docs/FORMALIZATION_STATUS.zh-CN.md)

## 问题背景与论文

Weber、Hoffman、Wolf 在 *An embedded genus-one helicoid*（*Annals of Mathematics* **169** (2009), 347–448）中证明存在性（[DOI](https://doi.org/10.4007/annals.2009.169.347)、[期刊原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)）。其中 Conjecture 1 涉及有一个渐近螺旋端、包含竖直直线和水平直线的嵌入亏格一极小曲面。这里的唯一性按欧氏等距与正缩放理解。

终稿定理 1.2 的两条直线只需方向正交。Lean 证明从曲面的拓扑类型、适当嵌入性、极小性与这两条直线出发。构造定理 2.9 单独给出任意适当嵌入极小穿孔环面的端部几何。[定理 1.2](TwoAxisHelicoid/PaperTheOriginalTwoAxisUniquenessTheoremFromTheRegularTangentPetalObstruction.lean) · [构造定理 2.9](TwoAxisHelicoid/PaperConstruction29UnconditionalPrescribedFillingRotatedWeierstrassFormsAndPositionalHelicoid.lean)

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/two-axis-helicoid-uniqueness.pdf) | 含作者署名、致谢与 92 行完整附录 A 的终稿，101 页 |
| [LaTeX 源码](paper/two-axis-helicoid-uniqueness.tex) | 终稿的排版源码 |

正文第 1–12 节全部 92 个编号数学环境与原始终稿（`f0e670ec`）逐字符一致；首页署名/单位/字母表顺序脚注、引言 *Formal verification* 小节、独立 *Acknowledgements* 节、附录 A（92 行完整对应表）及文献 `[TAH26]` 均已同步更新为完整 `main` 分支（已验证 Lean 代码提交 `255de836` / `b436cbab`）的当前状态。

## 主要命题与范围

下表中的 `Paper.*` 名称均以 `TwoAxisHelicoid` 为前缀。

| 论文命题 | Lean 声明 | 当前范围 |
| --- | --- | --- |
| 定理 1.2 | `Paper.theorem_1_2 : Paper.Theorem12` | 整个双直线类在正缩放与欧氏等距意义下唯一。 |
| 推论 1.3，原始猜想 | `Paper.corollary_1_3`、`Paper.corollary_1_3_axis_reading` | “the axis” 两种读法均有闭合证明；保留原猜想本身的渐近端题设。 |
| 推论 1.3，HW08 曲面类 | `Paper.corollary_1_3_hw08`、`Paper.hw08_class_nonempty` | 曲面类层面的比较和存在性已闭合。与历史论文中具体构造的识别属于文献对应，未重建那两篇论文的原始构造。 |
| 注记 1.4 | `Paper.remark_whw_scope` | 已闭合。 |
| 定理 1.5(1)–(3) | `Paper.theorem_1_5_part_1`、`_part_2`、`_part_3` | 对论文的曲面类 𝒞 已闭合，含明确的图端、实际诱导复结构与 Gauss 映射，以及参数有理数界。 |
| 构造定理 2.9(2)–(4) | `Paper.paper_construction_2_9_parts_2_3_4`、`Paper.paper_construction_2_9_part_4` | 在原始无轴线标记的曲面上推出亏格一共形紧化、旋转后两个端微分的极点及位置渐近螺旋面。 |
| 命题 4.5 | `Paper.paper_proposition_4_5_unconditional` | 双直线类上存在渐近螺旋面。对任一指定渐近螺旋面均有论文规定的图端、轴和母线。 |
| 全部编号条目 | [逐条索引](docs/paper-alignment.json) | 逐项列出原文、适用范围和源码声明。 |

原始弱位置渐近读法的结论还以 `original_annals_theorem_one_one : OriginalPositionalTheoremOneOne` 和 `placed_original_annals_theorem_one_one : PlacedPositionalJointTheoremOneOne` 独立验收。曲面定义本身的题设是正常假设；把关于所有这类曲面的未证明定理作为额外参数，是另一回事，完整性验收会拒绝后者。

### 范围、证明顺序与忠实性说明

- **拓扑题设与 `[Ric63]`**：`PaperSurface` 通过同胚 `carrier ≃ₜ PuncturedPeriodTorus modelTorus` 直接编码定理 1.2 中的“单端亏格 1 适当嵌入极小曲面，即同胚于穿孔环面（that is, each M_j is homeomorphic to a torus with one point removed）”，与论文定理 1.2 原文表述一致；Richards 的非紧曲面分类定理 `[Ric63]` 本身未在 Lean 中单独形式化。
- **历史文献实例的归属（`[WHW09]`、`[HW08]`）**：Lean 直接构造了模型曲面 `M₀`、证明 `𝒞 ≠ ∅`，并证明 `IsEmbeddedHe1`、`IsEmbeddedHe1AxisReading` 与 `IsHW08SymmetricNonperiodic` 的存在性与相似唯一性；将 `[WHW09, Theorem 1]` 与 `[HW08, Theorem 1.1]` 所构造的历史具体曲面归入上述曲面类属于文献对应，未在 Lean 中重证那两篇历史存在性论文。
- **猜想 1.1（`interpretation`）**：`docs/paper-alignment.json` 中条目 `1.1` 标为 `interpretation`，因为原文引述的猜想省略了“在相似意义下唯一”且括号“(the axis)”存在两种读法；注记 1.4 澄清了范围，推论 1.3 已对两种读法分别给出闭合证明。
- **部分中间结果的无环替代证明顺序（`6.8`、`7.2(2)`、`7.4`、`8.6`、`8.7`、`8.8`）**：这些条款的数学陈述均已忠实且无循环地证明（由 Lean 的无环导入图严格保证），但依赖顺序不同于论文行文——例如 `8.6`（`lem:cap`）与 `8.7`（`prop:cap-parity`）借助已独立闭合的 `𝒞` 类分类迁移显式封帽，而 `8.8`（`thm:m1`）通过几何分支排除证明而非经由 `8.6`/`8.7`。
- **原命题文件逐字节冻结与历史注释**：`TwoAxisHelicoid/PaperStatements.lean` 与 `TwoAxisHelicoid/PaperStandardStatements.lean` 相对闭合前提交 `30dc6817` 刻意保持逐字节未改，以便审阅者通过 `git diff 30dc6817..HEAD -- TwoAxisHelicoid/PaperStatements.lean` 立即确认主命题未被修改或削弱；因此 `PaperStatements.lean:130`、`PaperStandardStatements.lean:153` 中的旧注释 `(not proved in Lean)` 及早期 `TwoAxisHelicoidFinalAlignment*.lean` 文件头注释反映的是当时快照，而 `Paper.paper_construction_2_9_part_4 : Paper.BernsteinBreinerAsymptoticHelicoid` 与 `Paper.theorem_1_2 : Paper.Theorem12` 现已无条件证明并通过 `FinalPaperAcceptance` 验收。

<details>
<summary>历史记录：12,660 个模块发布版的对应情况</summary>

本轮对齐补充了第 1–12 节的精确几何、解析与自旋命题，包括注记 1.4 的轴读法非唯一性与精确相似距离缩放恒等式（`infDist_similarity_eq`）、定理 1.5(1) 的显式真映射性（`paperX0_isProperMap`）、引理 3.2(1)–(2)、Claim 3.3(1)–(2)、引理 3.5、命题 3.10(5)、带字面常数的尾部角度估计、一般单端图判据、命题 4.6（含直接由 `coordinateMeanCurvature = 0` 证明的 `no_compact_boundaryless_minimal_surface` 与具备 `C¹` 图端的 HW08 见证 `hw08_class_nonempty_c1_graph`；并显式说明 `IsEmbeddedHe1` 通过 `IsEmbeddedMinimalPuncturedTorus` 将“单端亏格 1 适当嵌入极小曲面”编码为穿孔环面同胚，内含连通性、可定向性与 `[Ric63]`）、引理 5.3 的逐点与端穿孔芽等式 `U^* Ω' = ε Ω`、引理 5.6 含 `OnePoint M` 紧化反射的完整打包、实际轴反射、Weierstrass 端阶数、高度与 Gauss 除子、整数对数微分公式和整数唯一性、7.2 的六项实际几何与相位结论，以及 9.1(3)、10.5(2)、10.8、10.11、11.3、11.9、11.10 与含连续闭路周期消失的 12.1(1) 完整字面打包。一般构造定理 2.9(1) 已在没有端部或轴线前提下证明；推论关系 2.9(2)+(3) ⇒ 2.9(4) 已对任意原始 `PaperSurface` 无条件闭合（不依赖直线、对称或端通量前提，并将定理 1.2 归约为 `Construction29Parts23Model`），推论关系 2.9(4) ⇒ 4.5（`paper_proposition_4_5`）已在不依赖外部 `[MP19]` 曲率前提下闭合（命题 4.5 如实标注为 `partial`，等待 2.9(4)）。在原始几何端理论方面（`Supplement8`–`Supplement19`，新增 501 个零 `TraceData` 公开模块），现已无条件证明 **本文应用所需的 CM IV 单侧曲率估计**（`OneSidedDiskCurvatureUnconditional.paper_unconditional_one_sided_disk_estimate`，对全局闭嵌入极小曲面上的盘片量化并验证应用所需的边界条件，而非 `[CM04, Theorem 0.2]` 原文更广的局部圆盘陈述）与 **本文应用所需的双分支曲率估计**（`TwoAxisUnconditionalCM4.paper_unconditional_two_near_sheets_estimate` / `TwoNearSheetsCurvatureEstimate`，针对同一全局闭嵌入极小曲面在球内的两个不同局部连通分支、在给定全局路径连通与 `TransverseDiskCutAt` 横截切盘条件下给出指定近中心点的曲率界，而非 `[CM04, Corollary 0.4]` 原文对球内两张互不相交极小曲面的更广陈述），并建立了全局连续单位法向存在性与第三轴爆破正则性（`TwoAxisGlobalNormalAndThirdAxis`）、双轴爆破对称性、自动螺旋轴识别（`Z = x1Axis ∨ Z = x3Axis`）、原始曲面爆破正则叠层图册与局部 `C²` 极小图卡、双平面带外正则性与平坦闭包（`TwoAxisSlabExteriorRegularity`、`TwoAxisSlabExteriorAndFlatClosure`、`TwoAxisRegularClosureAndSlab`）、非零奇点周边的圆锥正则楔（`TwoAxisSingularConicalWedge`）、二次衰减与非零爆破奇点二分法（`TwoAxisQuadraticDecayDichotomy`）、穿孔圆盘指数覆盖稳定性（`TwoAxisPuncturedDiskCoverStability`）、全局半周旋转法向反对称性与单叶闭非竖直圈排除（`TwoAxisHalfTurnNormalAntisymmetry`）、双叶平坦性障壁（`TwoAxisDoubleLeafDisjointFlat`、`PaperAffineHalfspaceDoubleLeafPlane`、`PaperAffineFlatLeafDoubleBarrier`、`PaperIsolatedDoubleLeafPlaneBarrier`）、负 Jacobi 圆盘迫使单叶（`PaperNegativeHarmonicDiskForcesSingleSheet`）、孤立原点爆破非平坦叶存在性（`PaperOriginalIsolatedBlowdownNonflatLeaf`）、紧圆盘吸收单值化（`PaperUniformizationFromDiskAbsorption`），以及从紧致双极点模型（`PaperB1MainReduction`）、带标架竖直轴扭转锥（`PaperTwistingConeReductionToTheorem12`）、带标架扭转双图对（`PaperTwoGraphReductionToTheorem12`）与双轴竖直爆破剖面二分法（`PaperVerticalProfileDichotomy`）到 `Theorem12` 的多条归约；`Supplement20` 进一步通过 `PaperGeometricUnitNormalCore` 将 `TraceData` 与 Track A2/B 依赖锥解耦（使 8 个补充入口的闭包各缩减约 6,000 个模块），密封了 Branch 1/2 半空间/带状/角亏桥梁（`TwoAxisBranch2HalfspaceRigidity`、`PaperNonflatDoubleAngularDefect`），建立了内蕴光滑万有覆盖（`PaperSmoothUniversalCover`）、定向双覆盖（`PaperLeafOrientedDoubleCover`）、Perron–Green 抛物/双曲二分法（`PaperPerronGreenDichotomy`）、双曲单值化拉回（`PaperHyperbolicGreenPullback`、`PaperHyperbolicRiemannSurfaceUniformization`）及抛物 Liouville 理论（`PaperParabolicLiouville`），并无条件证明了半空间/原点平面双叶障壁（`PaperUnconditionalHalfspaceDoubleLeafBarrier`）及**无条件 Osserman/Bernstein Gauss-cap 遗漏平面性定理**（`PaperUnconditionalGaussCapPlanarity`，零 `ExactOrderedAreaJacobiComparison`、`cm`、完备性或半空间假设）；而从原始几何推出 `2.9(2)–(3)` 或全局爆破叶状分类仍未闭合。第 8 节中，定义 8.1(1)–(3) 与 8.1(6)、引理 8.2(1) 与 8.2(7)、引理 8.3(1)–(4)（含真实几何 Weierstrass 数据 `g dh / 4`）、引理 8.4（经由抽象定义 8.1(3) 的 `SpinHolomorphicAtlas` 接口直接导出 `genusOneSpinArf`）、定义-命题 8.5(1)–(4)（含任意 `m : ℤ` 的字面诱导自旋同构 `𝓢_{ι_M ∘ X} ≅ 𝓢_m|_{𝕋_t \ {0}}`）以及命题 8.7（任意 `M ∈ 𝒞` 的紧致帽奇偶性 `Arf = +1`）均已闭合；在**任意**亏格的黎曼面 `Y` 上完成了曲线级定义 8.1(4)——现含**商圆周上的光滑闭合自旋场提升**（`PaperSmoothClosedSpinField`）——与引理 8.2(3)–(5) 以及规范 `H¹(Y; ℤ/2)` 自旋扭子公式 `q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])`，并且 `Supplement21` 新增 49 个任意亏格第 8 节自旋模块，涵盖双全纯/自旋同构 `H⁰` 不变性与归一化 Gauss 和拓扑同胚不变性（`PaperAllGenusSpinInvariance`）、紧曲面上的有限维 `H₁(Y; ℤ/2)` 与有限横截曲线基（`PaperCompactSurfaceSingularH1Finite`、`PaperEverySurfaceFiniteTransverseCurves`）以及一般位置多曲线交点有限性、重排/平移不变性与光滑横截性基础设施（`PaperAllGenusMulticurveShiftAndCount`、`PaperActualCompactSpinGaussTwist`、`PaperGeneralPositionPlaneCurves`）；在全同调层上，任意抽象紧致亏格 1 黎曼面 `Y` 闭合了定义 8.1(4)–(5) 与引理 8.2(2)–(6)，单点穿孔亏格 1 曲面 `Y \ {y₀}` 闭合了定义 8.1(4)、引理 8.2(2)–(5) 及 8.2(1) 延拓（Arf 与奇偶公式应用于其紧致延拓），而在任意紧致亏格 1 黎曼面的**一般非穿孔开子集** `U ⊂ Y` 以及任意平面开域 `U ⊂ ℂ` 上，同调级 8.1(4) 与 8.2(2)–(4)（含 `H₁(U; ℤ/2)` 上的嵌套限制 8.2(3) 与自旋同构不变性 8.2(4)）已闭合，双全纯自然性 8.2(5) 在给定正则嵌入闭曲线代表的同调类上成立；仅余高亏格 `g ≥ 2` 同调层二次加细/Arf 收口以及一般非穿孔亏格 1 开子集与平面开域上任意同调类（未给定正则嵌入闭曲线代表）的全同调层双全纯自然性 8.2(5) 标注为部分完成。请查看中英文[形式化状态](docs/FORMALIZATION_STATUS.zh-CN.md)及[完整逐条对应表](docs/paper-alignment.json)，其中覆盖全部 92 个编号环境、228 个子项及上下文。这些数量不表示完成百分比。

</details>

## 复现编译与审计

固定环境为 Lean `4.35.0`（编译器提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）及 mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。间接依赖由 `lake-manifest.json` 固定。

```bash
git clone https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_release.py
```

发布验证脚本检查源码哈希、导入覆盖、严格编译、定理类型和清单内模块的公理。每次验证应连同具体 Git 提交保留日志和退出码。编译后可以单独运行以下检查。

```bash
lake env lean -DwarningAsError=true tools/StatementCheck.lean
lake env lean -DwarningAsError=true tools/CheckPaperTheorems.lean
lake env lean -DwarningAsError=true tools/FinalPaperAcceptance.lean
lake env lean -DwarningAsError=true tools/Audit.lean
lake env lean -DwarningAsError=true tools/PaperAudit.lean
lake env lean -DwarningAsError=true tools/AlignmentAudit.lean
```

`CheckPaperTheorems.lean` 检查包括条件性归约在内的中间结果。`FinalPaperAcceptance.lean` 通过四项负对照检验定理 1.2 的闭合类型，并检查原猜想、构造定理 2.9 的联合结论及其位置渐近螺旋面。其余编号条款的论文范围可在逐条索引中查阅。

公理审计按声明所属模块检查，覆盖私有声明和第三方命名空间，并检查清单中的全部导入模块，包括不产生声明的模块。仅允许 `propext`、`Classical.choice`、`Quot.sound`。`Audit.lean` 另外检查 617 个历史原稿见证声明。源码清单、类型检查与公理审计需要配合使用。

当前完整版中，`lakefile.toml` 声明了 33 个库根模块（`TwoAxisHelicoid`、`TwoAxisHelicoidManuscript`、`TwoAxisHelicoidPaper`、至 `Supplement21` 的 22 个 `TwoAxisHelicoidFinalAlignment*` 入口，以及 8 个原始端几何与全亏格自旋入口 `TwoAxisHelicoidEndGeometry`、`TwoAxisHelicoidOpenSpinNaturality`、`TwoAxisHelicoidSpinResidues`、`TwoAxisHelicoidSingleLeafTopology`、`TwoAxisHelicoidSpinBoundaryGeometry`、`TwoAxisHelicoidSingularSetGeometry`、`TwoAxisHelicoidFirstMergerGeometry`、`TwoAxisHelicoidRawEndGeometry`）。对应的 32 个模块归属公理审计并集精确覆盖全部 17,798 个公开模块（零遗漏）；少量重叠模块在不同审计日志中出现 1–2 个声明数差异仅源于 Lean 4 对跨模块自动生成的共享 `.congr_simp` 引理的归属槽位去重，所有声明均经过公理审计。`tools/verify_release.py` 共执行 60 项检查（58 项 Lean 检查、`LeanVersion` 及构建验证）。

使用当前提交中固定的 `lake-manifest.json`、`lakefile.toml` 与源码清单确定依赖和实际入口。

<details>
<summary>历史记录：12,660 个模块发布版的编译入口</summary>

`lakefile.toml` 声明了 25 个库根模块（`TwoAxisHelicoid`、`TwoAxisHelicoidManuscript`、`TwoAxisHelicoidPaper` 以及直至 `Supplement21` 的 22 个 `TwoAxisHelicoidFinalAlignment*` 入口），而 `source_inventory.json` 列出 24 个受审计入口（`TwoAxisHelicoidManuscript`、`TwoAxisHelicoidPaper` 与 22 个 `TwoAxisHelicoidFinalAlignment*` 入口），其递归依赖并集覆盖全部 12,660 个公开模块（包含 `TwoAxisHelicoid`）。验证脚本对 `lakefile.toml` 与 `lake-manifest.json` 计算哈希锁，依次运行全部 24 个模块归属审计、`StatementCheck.lean`（含程序化 `!isUnsafe` 与公理检查）、`CheckPaperTheorems.lean`、全部 22 个独立精确类型检查器（`CheckFinalAlignment.lean`、`CheckFaithfulAlignment.lean`、`CheckSection8Alignment.lean`、`CheckSection8IntegerSpin.lean`、`CheckSection8GeneralSurface.lean`、`CheckConstruction29AndBlowdown.lean`、`CheckTrackACM4AndSmoothSpin.lean`、`CheckTrackA2SlabExterior.lean`、`CheckTrackA2ConicalQuadratic.lean`、`CheckTrackA2CoverAndHalfTurn.lean`、`CheckTrackA2DisjointDoubleLeaf.lean`、`CheckTrackA2AffineHalfspaceBarrier.lean`、`CheckTrackA2AffineFlatBarrier.lean`、`CheckTrackA2HarmonicAndIsolated.lean`、`CheckTrackA2IsolatedOriginNonflat.lean`、`CheckTrackBTwistingConeAndB1.lean`、`CheckTrackBTwoGraphReduction.lean`、`CheckTrackBVerticalProfileDichotomy.lean`、`CheckUniversalCoverAndPerronUniformization.lean`、`CheckUnconditionalDoubleLeafPlanarity.lean`、`CheckBranch2HalfspaceRigidity.lean`、`CheckSection8AllGenusMulticurveSpin.lean`——全部启用刚性宇宙参数双射匹配与 `!isUnsafe`，共检查 157 条精确陈述、零未检类型的 `extra` 声明）以及 `FinalPaperAcceptance.lean`。分开大型导入闭包是为了避免超出 Linux 内存映射上限。`LEAN_NUM_THREADS` 控制 Lean 运行时线程，并不表示 Lake 同时编译的模块数。保留 `lake-manifest.json` 即可，无需 `lake update`。

</details>

## 源码与验证记录

`source_inventory.json` 记录发布源码、大小、哈希及项目内依赖。`tools/audit-module-inventory.json` 要求各审计入口合起来覆盖全部发布模块。模块数和声明数不代表数学完成比例。大量 `TraceData*.lean` 是 Lean 内核检查的数值证书，属于证明源码。

源码、依赖与编译产物均需磁盘空间。所选提交的模块清单与源码清单记录该版的具体规模。Git 忽略编译产物和本地缓存。

[完整服务器验证记录](docs/validation-2026-12-06.json)记录了 17,798 模块完整版在代码提交 `255de836e7da374eaa925cafb11ed8969734ee9e`（新编译 `4,836` 模块 + 内容寻址复用 `12,962` 模块，`release_receipt_sha256: 6e63fbd6...`）及文档对齐后继提交 `31d965ebf9957f029ee7c9fac4f80b292511e701`（复用全部 `17,798/17,798` 模块，`release_receipt_sha256: 21a4b26c...`）上的严格服务器验收结果：`-j1 -M16384 -DwarningAsError=true` 全部通过，60/60 项发布检查全部通过（`verifier_exit_code = 0`、`final_source_integrity = passed`），`FinalPaperAcceptance` 通过（含 4 项负对照、包括 `Paper.theorem_1_2 : Paper.Theorem12` 与 `Paper.paper_construction_2_9_part_4 : Paper.BernsteinBreinerAsymptoticHelicoid` 在内的 13 条闭合主定理、2 条模型公式与构造定理 2.9(2)–(4)），32 个模块归属公理审计精确覆盖全部 17,798 个公开模块且仅依赖 `[propext, Classical.choice, Quot.sound]`，并且对全部 17,798 个源码文件的独立词法扫描确认 `sorry`、`admit`、`axiom`、`unsafe`、`opaque`、`partial`、`native_decide`、`implemented_by`、`extern` 及元编程旁路全部为 0 命中。

作为历史对照，早期的[服务器验证记录](docs/validation-2026-12-01.json)完整记录了直至 GitHub 代码提交 `bc32bb00d5ee4bc1925c19c6ec1f6810f7b99f8c` 的精确提交验证：全部 12,660 个模块严格构建通过（`build_exit_code = 0`、`failed = 0`、`blocked = 0`），全部 24 个模块归属公理审计（`Audit`、`PaperAudit`、`AlignmentAudit`..`AlignmentSupplement21Audit`）、程序化 `StatementCheck`、`CheckPaperTheorems` 及全部 22 个加固刚性宇宙双射精确类型检查器（`CheckFinalAlignment`、`CheckFaithfulAlignment`、`CheckSection8Alignment`、`CheckSection8IntegerSpin`、`CheckSection8GeneralSurface`、`CheckConstruction29AndBlowdown`、`CheckTrackACM4AndSmoothSpin`、`CheckTrackA2SlabExterior`、`CheckTrackA2ConicalQuadratic`、`CheckTrackA2CoverAndHalfTurn`、`CheckTrackA2DisjointDoubleLeaf`、`CheckTrackA2AffineHalfspaceBarrier`、`CheckTrackA2AffineFlatBarrier`、`CheckTrackA2HarmonicAndIsolated`、`CheckTrackA2IsolatedOriginNonflat`、`CheckTrackBTwistingConeAndB1`、`CheckTrackBTwoGraphReduction`、`CheckTrackBVerticalProfileDichotomy`、`CheckUniversalCoverAndPerronUniformization`、`CheckUnconditionalDoubleLeafPlanarity`、`CheckBranch2HalfspaceRigidity`、`CheckSection8AllGenusMulticurveSpin`，共检验 157 条精确陈述、零未检类型 `extra` 声明）均以仅含 `[propext, Classical.choice, Quot.sound]` 且 `final_source_integrity = passed` 通过。唯一未完成门禁是 `FinalPaperAcceptance`（全部 4 个负对照、11 条闭合主定理与 2 条模型公式均通过，仅因闭合 `Paper.theorem_1_2 : Paper.Theorem12` 缺失而报告 `incomplete`），因此总验证器退出码仍为 1。构建采用按源码、依赖、工具链与产物哈希校验的内容寻址产物，并保留此前提交（`c54d7e7b`、`1bbcf74d`、`108bb2d0`、`f2833df1`、`7cf6962b`、`4d1a1e91`、`47894e03`）的历史记录。后续任何代码改动仍需针对其新提交另行验证。

## 发布信息

尚未指定开源许可证。正式发布前，由权利人确定许可证、作者及引用信息。第三方依赖保留各自许可证。
