# Annals (2009) 原始猜想完整 Lean 4 形式化验证（`annals-conjecture-complete_2026.12.03`）

[English](README.md) | **简体中文**

本分支（`annals-conjecture-complete_2026.12.03`）是 Weber、Hoffman、Wolf 在 *An embedded genus-one helicoid*（*Annals of Mathematics* **169** (2009), 347–448，[DOI](https://doi.org/10.4007/annals.2009.169.347)、[期刊 PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)）中提出的 **Conjecture 1（原始猜想）**的**100% 自包含、完全闭合、零 `sorry`、零预设外部定理前提的 Lean 4.35.0 形式化**。

> **重要范围说明：** 本分支**不按照**配套论文终稿 `main_sysv2.tex` 的表述结构（后者以无渐近前提的定理 1.2、`[BB11a]`、`[MP19]` 及全亏格 `[KS96]` 自旋为主线，对应仓库的 `main` 与 `arxiv-submission_2026.12.03` 分支）。本分支专门针对 **Annals 2009 原始猜想 1 本身**——同时覆盖最弱位置渐近 $\operatorname{dist}(x, H) \to 0$ 下的**两种 “(the axis)” 理解方式**以及更强的 **$C^1$ 图端读法**——提供**无任何未证明前提、无 `sorry`、无 `unsafe`、全部归约到 Lean 三大标准公理 `[propext, Classical.choice, Quot.sound]`** 的完整形式化证明。

## 为何无需任何外部假设（自包含 Colding–Minicozzi 路线）

在最弱位置渐近读法（仅假设存在螺旋面 $H$ 使 $\operatorname{dist}(x, H) \to 0$，不预先假设 $C^1$ 图端或外部曲率有界）下，要导出单叶 $C^1$ 法向图端，必须先证曲面外部曲率有界。本分支不把 `[MP19, Corollary 1.2]` 当作 Lean 公理，而是**在 Lean 内部独立完整形式化了 Colding–Minicozzi I & IV 薄带嵌入极小圆盘曲率估计**（`TwoAxisHelicoid.OriginalAnnalsTheorem`），从而无条件导出有界物理端曲率，并仅凭 Lean 三大标准公理闭合原始猜想的两种理解方式。

对于更强的 $C^1$ 图端读法（`TwoAxisHelicoidManuscript`，8,419 个模块），图端本身已蕴含曲率有界，其证明闭包完全不依赖任何 Colding–Minicozzi 模块。

## 已完全闭合的无条件主定理（零预设条件、仅用 Lean 三大公理）

下表中 `Paper.*` 均以 `TwoAxisHelicoid` 为前缀。全部主定理均由 [`tools/CheckAnnalsComplete.lean`](tools/CheckAnnalsComplete.lean) 与 [`tools/StatementCheck.lean`](tools/StatementCheck.lean) 自动检验 `!isUnsafe`、精确语法/定义等价类型、零额外前提及仅依赖 `[propext, Classical.choice, Quot.sound]`：

| 原始猜想理解方式 / 主定理 | Lean 精确声明 | 数学内容与范围 |
| --- | --- | --- |
| **Annals 原始猜想 — 理解 1（弱位置渐近 + 一般竖直线读法）** | `Paper.corollary_1_3` | `Paper.Corollary13`：存在嵌入 $\mathcal{H}e_1$ 且任意两个嵌入 $\mathcal{H}e_1$ 相似；仅要求 $\operatorname{dist}(x, H)\to 0$ 且含唯一竖直线与唯一水平线（不限定竖直线是 $H$ 的轴）。 |
| **Annals 原始猜想 — 理解 2（弱位置渐近 + 轴读法）** | `Paper.corollary_1_3_axis_reading` | `Paper.Corollary13AxisReading`：同样采用最弱 $\operatorname{dist}(x, H)\to 0$，并将 “(the axis)” 理解为要求该竖直线就是渐近螺旋面 $H$ 的轴。 |
| **HW08 对称非周期亏格一螺旋面类** | `Paper.corollary_1_3_hw08`、`Paper.corollary_1_3_whw_hw_statement`、`Paper.hw08_class_nonempty` | 闭合存在性以及嵌入 $\mathcal{H}e_1$ 与 `[HW08]` 曲面类之间的相似唯一性比较。 |
| **唯一性按相似理解（两种读法均非单元素集）** | `Paper.remark_whw_scope` | `Paper.RemarkWHWScope`：证明两种读法下的嵌入 $\mathcal{H}e_1$ 集合都不止一个元素，因此唯一性必然在相似意义下理解。 |
| **任意两条正交直线 + 渐近螺旋面** | `Paper.theorem_1_2_given_asymptotic_helicoids` | `Paper.Theorem12GivenAsymptoticHelicoids`：任意两个包含两条方向正交直线且渐近于某个螺旋面的穿孔环面适当嵌入极小曲面均相似。 |
| **强 $C^1$ 图端读法（曲面类 $\mathcal{C}$）** | `Paper.theorem_1_5_part_1`、`_part_2`、`_part_2_sphere`、`_part_3`、`paper_model_holomorphic_differential`、`paper_model_integral_formula` | 类 $\mathcal{C}$ 的完整分类、真光滑嵌入 `paperX0`、诱导复标记、球面 Gauss 映射、$t_0, a_0$ 有理数界以及显式 Weierstrass 全纯微分与路径积分公式。 |
| **底层无条件 Colding–Minicozzi I/IV 与位置渐近主定理** | `cm1_theorem_III_2_4`、`cm1_theorem_0_3`、`thin_slab_embedded_minimal_disk_estimate`、`original_annals_theorem_one_one`、`placed_original_annals_theorem_one_one` | 独立形式化的 CM I/IV 曲率估计，以及标准位置与任意刚体放置下的原始 Annals 位置渐近主定理。 |
| **不经 CM 的 $C^1$ 图端原稿主定理** | `manuscript_geometric_theorem_one_one`、`manuscript_theorem_one_one`、`placed_manuscript_theorem_one_one`、`certified_global_closed_embedding`、`manuscript_C1_same_cap_quotient_gauss_fibers` | 由 `tools/StatementCheck.lean` 在 8,419 模块的 `TwoAxisHelicoidManuscript` 闭包内独立检验（零 CM 依赖）。 |

## 一键复现完整验证（退出码 `0`）

固定环境为 Lean `4.35.0`（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）与 mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```bash
git clone -b annals-conjecture-complete_2026.12.03 https://github.com/intern233/two-axis-helicoid-uniqueness.git
cd two-axis-helicoid-uniqueness
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
python3 tools/verify_release.py --jobs 2
```

`tools/verify_release.py` 依次核验全部 **11,395** 个模块的源码哈希与依赖闭合，以 `-DwarningAsError=true` 严格编译，运行两条独立精确命题门禁（`StatementCheck` + `CheckAnnalsComplete`）以及覆盖 **100%** 模块的两条模块归属公理审计（`Audit` 覆盖 `TwoAxisHelicoidManuscript` 8,419 模块及 617 个见证声明，`AnnalsCompleteAudit` 覆盖 `TwoAxisHelicoidAnnalsComplete` 10,141 模块）。全套验证零 `incomplete`、全部通过并输出 `ANNALS_COMPLETE_VERIFICATION_PASSED`（退出码 `0`），仅使用 `[propext, Classical.choice, Quot.sound]`。

## 验证记录

本分支精确提交 `70417ceaa21132aa9ec9e5f10d4ec598e2c70d23` 已在远端服务器完整跑通（`build_exit_code = 0`，`11,395/11,395` 模块，复用 `11,394`、新增编译 `1`，0 失败、0 阻塞；`verify_release.py` 返回 `verifier_exit_code = 0`，全部 `6/6` 门禁通过——包括覆盖 `10,141` 模块 / `407,881` 条声明的 `AnnalsCompleteAudit`、覆盖 `8,419` 模块及 `617` 条见证声明的 `Audit`、`StatementCheck`，以及检验全部 18 条无条件主定理、零额外前提、仅使用 `[propext, Classical.choice, Quot.sound]` 的 `CheckAnnalsComplete`，`final_source_integrity = passed`）。详见脱敏验证回执 [`docs/annals-validation-2026-12-03.json`](docs/annals-validation-2026-12-03.json)。

## 发布信息

尚未指定开源许可证；第三方依赖保留各自许可证。
