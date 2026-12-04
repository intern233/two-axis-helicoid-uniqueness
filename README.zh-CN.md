# 双轴亏格一螺旋面的唯一性

[English](README.md) | **简体中文**

本仓库包含论文 *Proof of the Weber–Hoffman–Wolf conjecture* 及配套 Lean 4 代码。

`arxiv-submission_2026.12.03` 分支的投稿稿件与冻结在 `b68d5f63` 的 Lean 证明源码配对。附录 A 同时讨论历史提交 `e5d5b1de`。12 月 3 日与 4 日的服务器收据分别标明各次验证的代码版本。[形式化范围](docs/ARXIV_SCOPE.zh-CN.md) · [12 月 3 日收据](docs/arxiv-validation-2026-12-03.json) · [12 月 4 日收据](docs/arxiv-validation-2026-12-04.json)

**在注记 1.4 对轴的两种读法下，带渐近端条件的原始唯一性猜想已有闭合 Lean 证明。** 终稿定理 1.2 针对包含两条方向正交直线的适当嵌入极小穿孔环面，范围更广，其现有证明仍需一项外部端结构结论或相应的 Lean 证明。下文列出仍有开放或部分完成条款的五个编号环境。

## 问题背景与论文

Weber、Hoffman 与 Wolf 在 *Annals of Mathematics* **169** (2009), 347–448 证明了嵌入亏格一螺旋面的存在性。其猜想 1 问该类的嵌入成员是否唯一。类的定义要求曲面为适当浸入的亏格一极小曲面，只有一个渐近于螺旋面的端，并恰含一条竖直直线和一条水平直线。本文按任意定向的欧氏等距和正缩放理解唯一性。[WHW09，第 350–351 页](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf#page=4)

注记 1.4 采用单向的位置渐近。存在螺旋面 `H`，当 `x ∈ M` 趋于无穷远时，`dist(x,H) → 0`。一种读法另要求该竖直直线就是这个螺旋面的轴，两种读法都要求两类直线各恰有一条，并满足上述位置渐近。定理 1.2 完全去掉了渐近端题设，论文在这一步引用 Bernstein–Breiner 的端结构理论。

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/two-axis-helicoid-uniqueness.pdf) | 当前配对的投稿稿件，含历史及当前形式化范围说明 |
| [LaTeX 源码](paper/two-axis-helicoid-uniqueness.tex) | arXiv 投稿版排版源码 |

第 1–12 节的 92 个编号数学陈述保留了基线稿的原文。附录 A 中栏记录论文在 `e5d5b1de` 引用的声明，右栏说明这些声明与正文的对应，并按快照标注后续证据。某项结论可能在同一历史提交中已有另一条声明证明。后来的验证日期指认被检查的代码版本。要确定某项结果首次形式化的时间，需要另外查证。历史引用含 204 个不同的项目内部名称，另有 Mathlib 的 `tsum` 与 `deriv`。稿件指纹和各条款的源码出处见范围文档与清单。[范围与指纹](docs/ARXIV_SCOPE.zh-CN.md) · [逐条清单](docs/paper-alignment.json)

## 主要命题与范围

下表中的 `Paper.*` 名称均以 `TwoAxisHelicoid` 为前缀。

| 论文命题 | Lean 声明 | 当前范围 |
| --- | --- | --- |
| 定理 1.2 | [PaperStatements.lean](TwoAxisHelicoid/PaperStatements.lean) 中的 `Paper.Theorem12` | 缺少闭合的 `Paper.theorem_1_2 : Paper.Theorem12`。名称以 `_of_bernstein_breiner`、`_of_two_lines_asymptotic` 结尾的定理仍有额外前提。 |
| 推论 1.3，原始猜想 | `Paper.corollary_1_3`、`Paper.corollary_1_3_axis_reading` | “the axis” 两种读法均有闭合证明；保留原猜想本身的渐近端题设。 |
| 推论 1.3，WHW09 与 HW08 | `Paper.corollary_1_3_hw08`、`Paper.hw08_class_nonempty_c1_graph` | 比较两个曲面类的任意成员。原文给出的成员资格将结论应用于两个历史实例（WHW09 定理 1、3，HW08 定理 1.1）。Lean 另有自行构造的存在性见证。 |
| 注记 1.4 | `Paper.remark_whw_scope`、`Paper.infDist_similarity_eq` | 保持竖直方向至多变号的相似变换保持两种曲面类。空间中两个不同的曲面子集可以代表同一相似类。 |
| 定理 1.5(1)–(3) | `Paper.theorem_1_5_part_1`、`_part_2`、`_part_3` | 对论文的曲面类 𝒞 已闭合，含明确的图端、实际诱导复结构与 Gauss 映射，以及参数有理数界。 |
| 逐条清单 | [paper-alignment.json](docs/paper-alignment.json) | 92 个编号环境中，87 个没有开放或部分完成的子项。228 条登记也包括定义、共享上下文与猜想 1.1 的解释。 |

曲面的几何谓词包含光滑闭嵌入、与一次穿孔环面的拓扑同胚、微分单射，以及从实际浸入计算得到的平均曲率为零。推论 1.3 的两条证明使用 `Paper.IsEmbeddedHe1` 与 `Paper.IsEmbeddedHe1AxisReading`。渐近端及两条直线各自的唯一性都写在定义中。弱位置渐近结论也以 `OriginalPositionalTheoremOneOne` 和 `PlacedPositionalJointTheoremOneOne` 两个类型单独验收。[曲面谓词](TwoAxisHelicoid/PaperStatements.lean) · 命题 4.6 的纸面证明用 Richards 曲面分类定理把“亏格一且恰有一端”转成穿孔环面同胚。Lean 以这个同胚作为拓扑定义的入口。 [推论的证明](TwoAxisHelicoid/PaperMainTheorems.lean)

### 尚待完成的部分

| 论文编号 | 精确范围 |
| --- | --- |
| 定理 1.2 | 对只假定含两条正交方向直线的一次穿孔环面，无条件唯一性仍待证明。若每个候选曲面都存在渐近螺旋面，相应蕴含已证。 |
| 构造定理 2.9 | 第 (1) 款已从原始几何题设推出。对一般曲面，从原题设得出 (2)–(3) 的共形紧化与亚纯端数据仍待证明。(2)+(3) ⇒ (4) 已证。 |
| 命题 4.5 | 对命题给定的螺旋面，曲面到它的单向位置渐近可推出图端、轴线与直纹的识别及曲面属于 𝒞。只从两条直线的题设得到这样的螺旋面，仍需要 2.9(4)。 |
| 定义 8.1(4)–(5) | 任意亏格的曲线公式、紧致亏格一曲面的同调与 Arf 结论已证。对紧致亏格一曲面的开子集及平面开域，代码在整个奇异同调 H₁ 上定义函数，并对给定的每条正则嵌入闭曲线证明其值等于绕数公式。一般高亏格的同调层二次加细与几何 Arf 构造仍部分完成。 |
| 引理 8.2(2)–(6) | 紧致亏格一曲面的同调层结果已证。一次穿孔亏格一曲面的 (2)–(5) 也已证。第 (6) 款的 Arf 奇偶恒等式针对紧曲面。对紧致亏格一曲面的一般开子集及平面开域，(2)–(4) 已在同调层证明，(5) 已对给定正则嵌入代表的同调类证明。高亏格的一般同调结果以及这些开域上任意同调类的自然性仍部分完成。 |

228 个登记项中，3 项开放、9 项部分完成，具体范围如上。与拓扑球面给定同胚的情形也有自旋结果，包含几何 Arf 和及其奇偶恒等式。[形式化状态](docs/FORMALIZATION_STATUS.zh-CN.md) · [球面自旋奇偶性](TwoAxisHelicoid/PaperSphereSpinParity.lean)

在任意黎曼面上给定两个自旋结构，代码构造差特征 `H₁(Y; ℤ/2) → ℤ/2`，并对正则闭曲线计算该特征，从而比较两个绕数值。这是形式化对通常以 H¹ 中的类表述的公式所用的表示。在定义–命题 8.5(2) 中，有限立体投影坐标的乘积在 Gauss 除子外与 `g dh` 的全纯系数一致。在设定 6.9 下，`paper_defprop_8_5_part_2_global` 证明这个系数在**整个穿孔环面**上等于下降自旋子平方乘相应常数，包括 `+a` 和 `−a` 两个点类。冻结代码 `b68d5f63` 包含这条全域定理。[自旋差特征](TwoAxisHelicoid/PaperGeneralSurfaceSpinTorsor.lean) · [全域自旋子恒等式](TwoAxisHelicoid/PaperSection8IntegerSpinBridge.lean)

有关螺旋面、端部数据和周期的章节还包括有界 Gauss 曲率下的一般单端图判据 (4.4)、整数 Weierstrass 正规形 (6.8)、曲面类 𝒞 中分支 `m = 1` 的选择 (8.8)，以及从闭合周期重建模型浸入 (12.1)。用于本文的单侧及双分支曲率估计也已形式化，其几何前提见范围文档。[详细范围](docs/ARXIV_SCOPE.zh-CN.md)

附录 A 标为 *cited as the proof* 的七行属于第 11 节的 11.3–11.7、11.9 与 11.10，共直接引用八条 Lean 证明声明，其中 11.7 引用两条。定义–定理 11.8 在正文用区间结果推导。其零点唯一性、位置与单性也有 Lean 定理。[论文与附录 A](paper/two-axis-helicoid-uniqueness.pdf)

投稿范围门禁在导入相应定义模块后，按全名查找历史稿出现的 204 个项目常量以及 Mathlib 的 `tsum` 和 `deriv`。附录 A 的三个简写字段名对应结构体的投影。

## 复现编译与审计

固定环境为 Lean `4.35.0`（编译器提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）及 mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。间接依赖由 `lake-manifest.json` 固定。

```bash
git clone -b arxiv-submission_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/check_paper_alignment.py --root . --json
python3 tools/verify_arxiv_scope.py --jobs 2
python3 tools/verify_release.py --jobs 2
```

静态对齐检查核对编号数学陈述、附录 A 引用、条款对应及稿件指纹。投稿范围验证器检查源码哈希和导入覆盖，在将警告视为错误的设置下运行构建、类型及公理审计，并记录更宽主定理的验收结果。在缺少 `Paper.theorem_1_2 : Paper.Theorem12` 期间，严格发布验证器返回退出码 1。也可以在构建后单独运行下列检查。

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

`lakefile.toml` 声明了 25 个库根模块。24 个模块归属审计入口合起来覆盖全部 12,660 个发布模块，精确并集见审计清单。较大的导入闭包分开验证。`--jobs` 通过 `LEAN_NUM_THREADS` 设置 Lean 运行时线程数。冻结的清单给出依赖版本。[审计清单](tools/audit-module-inventory.json)

## 源码与验证记录

`source_inventory.json` 记录发布源码、大小、哈希及项目内依赖。`tools/audit-module-inventory.json` 要求各审计入口合起来覆盖全部发布模块。模块数和声明数不代表数学完成比例。大量 `TraceData*.lean` 是 Lean 内核检查的数值证书，属于证明源码。

证明源码约占 4.17 GiB，依赖和编译产物另需存储空间。仓库的忽略规则排除了本地构建产物和缓存。

| 提交 | 用途与依据 |
| --- | --- |
| `e5d5b1de` | 论文及附录 A 引用的历史代码。 |
| `f78801ce` | 较早的已验证代码快照。12 月 3 日收据记录了这次提交的严格构建与投稿范围检查。[12 月 3 日收据](docs/arxiv-validation-2026-12-03.json) |
| `b68d5f63` | 与本次投稿稿件配对的冻结 Lean 代码，包含 8.5(2) 的全域证明。12 月 4 日收据记录了这份快照的验证。[12 月 4 日收据](docs/arxiv-validation-2026-12-04.json) |

更早的开发记录保留了 `bc32bb00` 及之前提交的检查。当前配对的 TeX 和 PDF 文件指纹见逐条清单。[历史验证记录](docs/validation-2026-12-01.json) · [投稿稿件指纹](docs/paper-alignment.json)

## 发布信息

尚未指定开源许可证。正式发布前，由权利人确定许可证、作者及引用信息。第三方依赖保留各自许可证。
