# arXiv 投稿引用分支形式化范围说明（`arxiv-submission_2026.12.03`）

[English](ARXIV_SCOPE.md) | **简体中文**

本分支（`arxiv-submission_2026.12.03`）是随论文 *Proof of the Weber–Hoffman–Wolf conjecture*（[PDF](../paper/two-axis-helicoid-uniqueness.pdf)、[LaTeX](../paper/two-axis-helicoid-uniqueness.tex)）arXiv 投稿引用的可复现 Lean `4.35.0` 冻结快照。相较未改动的原始基线稿件（下方分别记录代码验证基线稿与配套 arXiv 版 SHA-256），第 1–12 节全部数学正文与全部 92 个编号数学陈述逐字未动，仅更新了 `Formal verification` 小节、附录 A 快照衔接说明、附录 A 中 29 处 `Relation` 栏（区分 `e5d5b1de` 部分对应与 `f78801ce` 全条款补齐，同时保留全部 `204` 个 `e5d5b1de` 声明名）、`[TAH26]` 文献条目及两处 `pdflatex` 兼容性细节（`xcolor`/`tikz` 加载顺序与 ASCII 引用键 `Per26`）。

## 一键复现与完整跑通

运行以下命令即可在固定环境下完整复现本 arXiv 分支范围内的全部构建、审计与精确类型检查（验证通过时退出码为 `0`，输出 `ARXIV_SCOPE_VERIFICATION_PASSED`）：

```bash
git clone -b arxiv-submission_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_arxiv_scope.py --jobs 2
```

`tools/verify_arxiv_scope.py` 按顺序执行并校验：
1. 全部 **12,660** 个公开模块的源码哈希、导入依赖图、审计覆盖清单及 `lean-toolchain` / `lake-manifest.json` 完整性锁。
2. Lean `4.35.0` 严格编译（`-DwarningAsError=true`，或通过 `--build-receipt` 逐文件核验内容寻址构建产物）。
3. 全部 **24** 个模块归属公理审计（`Audit`、`PaperAudit`、`AlignmentAudit`..`AlignmentSupplement21Audit`），100% 覆盖全部 12,660 个公开模块，仅允许标准三公理 `[propext, Classical.choice, Quot.sound]`。
4. `StatementCheck`、`CheckPaperTheorems`、全部 **22** 个加固刚性宇宙双射精确类型检查器（**157** 条精确陈述、`!isUnsafe`、零未检 `extra` 声明），以及专用 arXiv 范围门禁 [`tools/CheckArxivPaperScope.lean`](../tools/CheckArxivPaperScope.lean)（检验全部 **11** 条闭合主定理、2 条显式模型公式、4 个负对照、条件版 `[BB11a] ⇒ 定理 1.2`，以及论文第 11 节全部 **10** 条 `cited as the proof` 与唯一零点声明）。
5. 诚实交叉核验未作任何削弱的 [`tools/FinalPaperAcceptance.lean`](../tools/FinalPaperAcceptance.lean)：确认其零硬性错误，且仅因无条件 `Paper.theorem_1_2 : Paper.Theorem12` 尚未闭合而如实报告 `incomplete`（与论文原稿第 5–6 页的披露完全一致）。

如需运行要求无条件 `Paper.Theorem12` 闭合的严格总门禁（目前因无条件定理 1.2 缺失而如实返回退出码 `1`），请运行 `python3 tools/verify_release.py --jobs 2`。

---

## 逐项记录：哪些已完成 Lean 形式化、哪些暂未形式化

对照 `paper/two-axis-helicoid-uniqueness.tex` 的全部 **92 个编号环境（228 个子项及公共上下文）**（逐行映射见 [`paper-alignment.json`](paper-alignment.json)，其 `reference_sha256`、行号与历史附录标签索引的是未改动基线稿，92 个编号数学陈述与本分支 arXiv 投稿版 `.tex` 逐字相同；其中 `0` 个未独立审计项、`0` 个未解析符号）：

- **无 `open` 或 `partial` 子项的编号环境共 `87 / 92` 个（含 `206` 个子项及上下文）；全篇 92 个环境逐项合计 `216 / 228` 个子项及上下文无未闭合缺口（其中 `10` 个非开放项位于其余 `5` 个部分完成环境内）：**
  - 其中 `matched = 160`、`definition-matched = 23`、`shared-context = 32`、`interpretation = 1`（猜想 1.1）。
  - 论文原稿 `e5d5b1de` 快照（第 5–6 页、第 11 节及附录 A 第 90–97 页）全文去重引用的 **204 / 204 个项目内 Lean 名称**（另含 2 个 Mathlib 名称 `tsum`、`deriv`）100% 完整保留且验证通过。
  - 论文正文直接引用 Lean 作为证明（`cited as the proof`）的 **第 11 节全部数值/区间引理**（引理 11.3–11.7、定义-引理 11.9、引理 11.10，外加定义-定理 11.8）100% 无条件闭合。
- **暂未完成完整 Lean 形式化（共 `5` 个编号环境：`1.2`、`2.9`、`4.5`、`8.1`、`8.2`；`12 / 228` 个子项：`3` 个 `open`、`9` 个 `partial`）：**
  - **上述全部 5 个编号环境均严格落在原稿 `e5d5b1de` 披露（第 5–6 页与附录 A 第 90–97 页）已经明确声明“未形式化 / 仅作假设 / `none` / `related`”的范围之内。**

### 一、已完成忠实形式化并通过内核验证的部分

| 论文章节 | 本分支已验证范围（仅依赖 `[propext, Classical.choice, Quot.sound]`） |
| --- | --- |
| **第 1 节**（`1.3`、`1.4`、`1.5`） | **全部闭合：** 推论 1.3（“the axis” 两种读法、HW08 曲面类比较与非空见证 `hw08_class_nonempty_c1_graph`）、注记 1.4（`remark_whw_scope` 与精确相似缩放 `infDist_similarity_eq`）、定理 1.5(1)–(3) 完整字面版（实际 `paperX0`、`IsProperMap paperX0`、诱导复标记、球面 Gauss 映射 `g ∘ X = g₁` 与 `t₀, a₀` 有理数界），以及原始弱位置定理 `original_annals_theorem_one_one`、`placed_original_annals_theorem_one_one`。 |
| **第 2 节**（`2.1`–`2.8`、`2.9(1)`） | **全部闭合：** 螺旋面、Weierstrass 表示、菱形格与 $\wp_t$ 全部预备结论（补齐了 `e5d5b1de` 缺失的定向约定与实部轴恒等式）；无条件证得构造定理 `2.9(1)` 及对任意原始 `PaperSurface` 成立的推论关系 `2.9(2)+(3) ⇒ 2.9(4)`（无直线、对称或端通量假设）。 |
| **第 3 节**（`3.1`–`3.10`） | **全部闭合：** `C¹` 图端不变性、曲面类 $\mathcal{C}$、Claim 3.3(1)–(2)、图端外部界、直线相交与方向分类、以及去除竖直轴限制的完整命题 3.10 标准位置。 |
| **第 4 节**（`4.1`–`4.4`、`4.6`，以及 `2.9(4) ⇒ 4.5`） | **除无条件 4.5 外全部闭合：** 法管状邻域及导数界（4.1）、字面常数尾部角度估计（4.2）、单端拓扑（4.3）、一般单端 `C¹` 图端判据（4.4，消除了 `e5d5b1de` 的较窄曲面类限制）、命题 4.6（含直接由 `coordinateMeanCurvature = 0` 证得的无紧致无边极小曲面定理及 HW08/$\mathcal{H}e_1$ 归属），以及不依赖外部 `[MP19]` 曲率假设的 `paper_proposition_4_5 : 2.9(4) ⇒ 4.5`。 |
| **第 5–7 节**（`5.1`–`5.6`、`6.1`–`6.9`、`7.1`–`7.4`） | **全部闭合：** 半周旋转与 `OnePoint M` 紧化反射、原稿 `e5d5b1de` 标为 `none found` 的引理 5.2–5.3、端部二阶极点结构、菱形环面正规化与 `t` 及 `±J` 的唯一性、高度与 Gauss 除子、整数正规形 `g_m`、唯一对数微分公式、7.2 全部六条几何与相位结论、螺旋面交集原理 7.3 以及 `m ∈ {0, 1}`（7.4）。 |
| **第 8 节**（`8.1(1)–(3)(6)`、`8.2(1)(7)`、`8.3`–`8.8`，紧致/穿孔亏格 1 同调级，及一般开域的 `8.1(4), 8.2(2)–(4)`） | **紧致亏格 1 闭合 `8.1(4)–(5), 8.2(2)–(6)`；单点穿孔亏格 1 闭合 `8.1(4), 8.2(2)–(5)` 及 `8.2(1)` 延拓（Arf 与奇偶公式应用于其紧致延拓）；一般非穿孔亏格 1 开子集与一般平面开域闭合同调级 `8.1(4), 8.2(2)–(4)` 且 `8.2(5)` 在给定正则嵌入闭曲线代表的同调类上成立；全亏格正则曲线级及命题 8.7、定理 8.8 闭合：** 真实 `[KS96]` 自旋结构、Weierstrass 旋量截面 `g dh / 4`（8.3）、经由抽象 `SpinHolomorphicAtlas` 的引理 8.4、定义-命题 8.5(1)–(4) 含任意 `m : ℤ` 字面诱导自旋同构、球面区域光滑封口（8.6）、**命题 8.7**（任意 `M ∈ 𝒞` 证得 `Arf = +1`）、定理 8.8（`m = 1`），以及任意亏格黎曼面上的曲线级 8.1(4)/8.2(3)–(5)、`H¹(Y; ℤ/2)` 扭子公式、商圆周光滑闭合自旋场提升与 `Supplement21` 新增的 49 个全亏格自旋/多曲线模块。（一般非穿孔亏格 1 开子集与一般平面开域上任意同调类——未给定正则嵌入闭曲线代表——的全同调层双全纯自然性 8.2(5) 仍有缺口。） |
| **第 9–12 节**（`9.1`–`9.8`、`10.1`–`10.16`、`11.1`–`11.10`、`12.1`） | **全部闭合：** 周期约化（含连续闭路周期消失）、对偶格小 `t` 渐近分析、第 11 节全部被正文引作证明的数值证书（`11.3`–`11.7`、`11.9`、`11.10`）与全局唯一零点（`11.8`），以及完整模型重建（`12.1(1)–(2)` 含显式全纯微分与路径积分公式）。 |
| **超出 `e5d5b1de` 的额外无条件成果** | **本文应用所需的 CM IV 单侧曲率估计已独立形式化**（`OneSidedEmbeddedMinimalDiskEstimate` / `paper_unconditional_one_sided_disk_estimate`，对全局闭嵌入极小曲面上的盘片量化并验证应用所需的边界条件；CM IV 原文 `[CM04, Theorem 0.2]` 对半球内局部嵌入极小圆盘量化，范围更广）及**本文应用所需的双分支曲率估计**（`TwoNearSheetsCurvatureEstimate` / `paper_unconditional_two_near_sheets_estimate`，针对同一全局闭嵌入极小曲面在球内的两个不同局部连通分支、在给定全局路径连通与 `TransverseDiskCutAt` 横截切盘条件下给出指定近中心点的曲率界；CM IV 原文 `[CM04, Corollary 0.4]` 对球内两张互不相交嵌入极小曲面成立，范围更广）、全局连续单位法向与爆破正则叠层图册、无条件半空间/原点平面双叶障壁、无条件 Osserman/Bernstein Gauss 球冠省略平面性定理（`PaperUnconditionalGaussCapPlanarity`）、内蕴光滑万有覆盖与 Perron–Green 单值化框架，以及扭转锥/双图对/竖直爆破剖面到定理 1.2 的多条归约。 |

### 二、按论文原稿表述暂未完成完整 Lean 形式化的部分

| 对应条目 | 当前状态 | 论文原稿（`main_sysv2.pdf`）对应披露 | 剩余数学义务 |
| --- | --- | --- | --- |
| **定理 1.2** | `open` | 引言第 6 页（*“No theorem of [TAH26] states Theorem 1.2 or Corollary 1.3”*）；附录 A 第 97 页（`related`）。 | 不带渐近端前提的无条件闭合证明 `Paper.theorem_1_2 : Paper.Theorem12`。（与论文论证一致的条件版 `theorem_1_2_of_bernstein_breiner` 在 `[BB11a]` 前提下已完成证明。） |
| **构造定理 2.9(2)–(3)** 与 **2.9(4)** | `open` / `partial` | 附录 A 第 90 页（*“appears only as a hypothesis (a Lean proposition without proof)”*）。 | 从不带直线前提的原始极小曲面几何无条件推出共形紧化 `2.9(2)` 与亚纯二阶极点端数据 `2.9(3)`。（注：`2.9(1)` 及 `(2)+(3) ⇒ (4)` 已无条件证明。） |
| **命题 4.5** | `partial` | 附录 A 第 92 页（*“related (`[BB11a, Theorem 1.1]` appears in Lean only as a hypothesis)”*）。 | 无条件归属 `M ∈ 𝒞` 等待无条件 `2.9(4)`。（注：不依赖 `[MP19]` 的推论 `2.9(4) ⇒ 4.5` 已无条件证明。） |
| **定义 8.1(4)–(5)** 与 **引理 8.2(2)–(6)**（`2` 个环境） | `partial` | 附录 A 第 93 页（`8.1–8.4` 标为 *“none (Lean does not formalize spin structures in the sense of `[KS96, Definition 1]`)”*）。 | 任意紧致高亏格（`g ≥ 2`）黎曼面同调层上的模 2 相交二次加细（`8.1(4)–(5)`、`8.2(2)–(5)`）与 Atiyah–Mumford 奇偶定理 `Arf(q_S) = (-1)^{dim H⁰(Y, S)}`（`8.2(6)`），以及一般非穿孔亏格 1 开子集与一般平面开域上任意同调类（未给定正则嵌入闭曲线代表）的全同调层双全纯自然性（`8.2(5)`）。（紧致亏格 1 闭合 `8.1(4)–(5)` 与 `8.2(2)–(6)`；单点穿孔亏格 1 闭合 `8.1(4)`、`8.2(2)–(5)` 及 `8.2(1)` 延拓，Arf 与奇偶公式应用于其紧致延拓；一般非穿孔亏格 1 开子集与平面开域在同调级闭合了 `8.1(4)` 与 `8.2(2)–(4)`，在给定正则嵌入闭曲线代表的同调类上闭合了 `8.2(5)`；任意亏格的曲线级 `8.1(4)` 与 `8.2(3)–(5)` 均已闭合。） |

---

## 论文指纹

- 配套发布的 arXiv 更新版 `paper/two-axis-helicoid-uniqueness.tex`（仅改动稿件与文档；全部 `.lean` 源码、工具链、依赖与验证脚本与经全量验证的代码提交 `f78801ce` 逐字节一致）：`9e61971fde32ead6ed4b68d5021d52cb4b1073c6cafea94d61f08e72aac858b4`
- 配套发布的 arXiv 更新版 `paper/two-axis-helicoid-uniqueness.pdf`（103 页，`pdflatex` 三遍编译，0 错误、0 警告、0 未定义引用）：`7edca1cd462f0221badd0b4d830e43fad41bcd1844a447c0e20cb9fe94819548`
- 代码验证提交 `f78801ce` 当时对应的原始基线稿件（亦完整保留于 `main` 分支）：`.tex` `f0e670ec1be6e8b67b1d2daf772e3917f1c9c1d804ec7737e20af5b57198c3eb`，`.pdf` `3ee776b00c0b24d24a8f77f2697ffbaa8842941721fe00dee443d3b89b28551c`

本分支精确提交 `f78801ce00b93cae6f07c1b9ba3ad9e93ea16692` 的远端服务器全量验证已完整跑通（`build_exit_code = 0`，`12,660/12,660` 模块，0 失败、0 阻塞；`verify_arxiv_scope.py` 返回 `verifier_exit_code = 0`，全部 `51/51` 项 arXiv 范围门禁以 `[propext, Classical.choice, Quot.sound]` 且 `final_source_integrity = passed` 通过，`FinalPaperAcceptance` 未作修改并如实记录为 `incomplete_expected_out_of_arxiv_scope`，仅因无条件 `Paper.theorem_1_2 : Paper.Theorem12` 尚未闭合）。脱敏验证回执记录于 [`arxiv-validation-2026-12-03.json`](arxiv-validation-2026-12-03.json)，历史提交回执完整保留于 [`validation-2026-12-01.json`](validation-2026-12-01.json)。
