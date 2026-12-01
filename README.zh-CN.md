# 双轴亏格一螺旋面的唯一性

[English](README.md) | **简体中文**

本仓库提供双轴亏格一螺旋面唯一性论文及其配套的 Lean 4 形式化源码。
本文件所在的 `two-axis-helicoid-uniqueness/` 文件夹是 GitHub 仓库根目录。
整稿入口为 [`TwoAxisHelicoidManuscript.lean`](TwoAxisHelicoidManuscript.lean)，最终版论文的命题汇总于 [`TwoAxisHelicoidPaper.lean`](TwoAxisHelicoidPaper.lean)；仓库共 **11,385 个项目模块**，约 **4.16 GiB** 源码。
其中大量 `TraceData*.lean` 文件是由 Lean 内核检查的计算证书，属于证明源码。

## 问题背景

Matthias Weber、David Hoffman 和 Michael Wolf 在 *An embedded genus-one helicoid*（*Annals of Mathematics* **169** (2009), 347–448）中证明了嵌入亏格一螺旋面的存在性（[DOI](https://doi.org/10.4007/annals.2009.169.347)、[期刊原文 PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p01.pdf)）。原文第 351 页的 Theorem 1 给出存在性结果，紧接着的 Conjecture 1 提出对应的嵌入情形唯一性猜想；第 350 页的定义 (1) 包含竖直轴和水平直线。

本项目研究这一唯一性问题，保留双轴条件，并采用配套论文定理 1.3 中曲面类 𝒞 明确规定的 C¹ 图端条件。准确的形式化假设见[主要入口与命题范围](#主要入口与命题范围)。

## 论文

*Proof of the Weber–Hoffman–Wolf conjecture*（定稿）

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/two-axis-helicoid-uniqueness.pdf) | 排版后的完整论文，98 页 |
| [论文 LaTeX 源码](paper/two-axis-helicoid-uniqueness.tex) | 生成该 PDF 的自包含 LaTeX 源码 |

英文论文定稿放在仓库内的 `paper/` 目录，取代此前的工作稿（`paper/two-axis-helicoid-uniqueness.md` 及其 PDF）；工作稿仍可在本仓库历史提交 `e5d5b1de` 中查看。论文引言的 “Formal verification” 小节和附录 A 描述的是提交 `e5d5b1de` 时的形式化；此后新增的、在 Lean 中陈述定稿定理 1.1、推论 1.2 和定理 1.3 的模块，见[最终版论文的命题](#最终版论文的命题)。作者与正式引用信息待补。

## 环境

| 组件 | 固定版本 |
| --- | --- |
| Lean | `4.35.0`，由 `lean-toolchain` 指定 |
| Lean 编译器提交 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| mathlib 的间接依赖 | 由 `lake-manifest.json` 固定 |

已验证工程使用 Linux x86-64。需要 Git 和 [elan](https://github.com/leanprover/elan)，以及访问 GitHub 和 mathlib 缓存服务的网络。
Lean、mathlib、第三方源码和编译缓存由工具下载，不包含在本目录中。
完整构建还需要为依赖及编译产物预留磁盘和内存；4.16 GiB 仅指项目源码。

## 编译与审计

获取仓库并编译、审计：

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

`lake exe cache get` 下载 mathlib 的预编译依赖；`lake build` 编译本项目。
默认构建包含 `TwoAxisHelicoid`、`TwoAxisHelicoidManuscript`、`TwoAxisHelicoidPaper` 三个根模块及其递归依赖；后两者分为独立根模块，因为在同一文件中导入两者的依赖闭包（连同 mathlib 约 20,000 个 `.olean` 文件）会超出 Linux 默认的内存映射上限 `vm.max_map_count = 65530`。无需重新生成数值证书。
复现时保留提交中的 `lake-manifest.json`，无需执行 `lake update`。
本目录不需要原工作区、VPN、服务器账户或任何绝对路径配置。

若 `cache get` 使用的 curl 提示 OpenSSL 证书文件路径错误，可用 `CURL_CA_BUNDLE` 指定系统已有的 CA 证书文件。例如，在存在该文件的 RHEL/CentOS 系统上：

```bash
CURL_CA_BUNDLE=/etc/pki/tls/certs/ca-bundle.crt lake exe cache get
```

`StatementCheck.lean` 检查五个主要结论的完整类型，并打印其公理依赖。
`Audit.lean` 遍历整稿入口导入的全部 `TwoAxisHelicoid` 命名空间声明，检查其公理依赖仅为
`propext`、`Classical.choice`、`Quot.sound`，并检查 617 个原稿见证声明存在且不是公理或 unsafe 声明。
`CheckPaperTheorems.lean` 检查[最终版论文的命题](#最终版论文的命题)中列出的每个定理类型与表述完全一致、公理依赖仅为上述三项标准公理，并打印这些命题所用的定义；通过时输出 `PAPER_ACCEPTANCE_PASSED`。`PaperAudit.lean` 对 `TwoAxisHelicoidPaper` 导入的全部 `TwoAxisHelicoid` 声明执行与 `Audit.lean` 相同的公理审计。
任何检查失败都会令 Lean 返回非零退出码。

## 主要入口与命题范围

| 源文件 | 内容 |
| --- | --- |
| [`TwoAxisHelicoidManuscript.lean`](TwoAxisHelicoidManuscript.lean) | 整稿证明、原路径区间证书及附录的统一入口 |
| [`TwoAxisHelicoid/ManuscriptGeometricTheoremOneOne.lean`](TwoAxisHelicoid/ManuscriptGeometricTheoremOneOne.lean) | 几何表述的主定理 `TwoAxisHelicoid.manuscript_geometric_theorem_one_one` |
| [`TwoAxisHelicoid/ManuscriptTheoremOneOne.lean`](TwoAxisHelicoid/ManuscriptTheoremOneOne.lean) | 归一化及物理坐标下的主唯一性定理 |
| [`tools/StatementCheck.lean`](tools/StatementCheck.lean) | 主命题类型、嵌入代表及同一封帽 Gauss 纤维的检查 |
| [`tools/Audit.lean`](tools/Audit.lean) | 全部导入声明的公理审计和原稿见证检查 |
| [`TwoAxisHelicoidPaper.lean`](TwoAxisHelicoidPaper.lean) | 最终版论文命题及其证明的入口 |
| [`tools/CheckPaperTheorems.lean`](tools/CheckPaperTheorems.lean) | 最终版论文命题的验收检查 |
| [`tools/PaperAudit.lean`](tools/PaperAudit.lean) | `TwoAxisHelicoidPaper` 导入的全部声明的公理审计 |
| [`source_inventory.json`](source_inventory.json) | 11,385 个证明模块的路径、大小、SHA-256 和项目内依赖 |

主定理 `manuscript_geometric_theorem_one_one` 针对早期工作稿（提交 `e5d5b1de`）§1 与 §2.2 明确规定的曲面类：具有完整双轴、一次穿孔环面拓扑、光滑适当嵌入的极小曲面，且紧集外具有单层 C¹ 螺旋法向图。
类型与证明可直接在上述 Lean 文件中检查。
更宽曲面类的某些端结构归约，以及早期工作稿附录 B.3 的完整几何紧性定理，仍以明确的文献输入或前提出现；该附录的替代紧性路线不属于正文主唯一性定理的依赖。

## 最终版论文的命题

`TwoAxisHelicoid/Paper*.lean` 模块按最终版论文自身的表述陈述其主要结果，并由上面的形式化证明。曲面是欧氏空间 `E3 = EuclideanSpace ℝ (Fin 3)` 的子集；螺旋面、图端、曲面类 `𝒞`、相似、标准位置、单位法向、`(M,N)` 的复结构和 Gauss 映射均按论文中的定义给出。下表名称均位于命名空间 `TwoAxisHelicoid.Paper`。

| 论文 | Lean 命题 | Lean 证明 | 范围 |
| --- | --- | --- | --- |
| 定理 1.1（两条正交直线） | `Theorem11`（[`PaperStatements.lean`](TwoAxisHelicoid/PaperStatements.lean)） | `theorem_1_1_of_bernstein_breiner : BernsteinBreinerAsymptoticHelicoid → Theorem11`（[`PaperMainTheorems.lean`](TwoAxisHelicoid/PaperMainTheorems.lean)） | 以论文构造定理 2.9(4)，即 Bernstein–Breiner 的渐近螺旋面结论 [BB11a, Corollary 1.3]，作为显式前提；`theorem_1_1_given_asymptotic_helicoids` 是对已知趋近某螺旋面的曲面的无条件版本 |
| 推论 1.2（Weber–Hoffman–Wolf 猜想，相似意义下） | `Corollary12`、`Corollary12AxisReading`、`Corollary12WHWHW` | `corollary_1_2`、`corollary_1_2_axis_reading`、`corollary_1_2_whw_hw_statement` | 无条件；“(the axis)” 的两种读法 |
| 定理 1.3(1)（`M₀ ∈ 𝒞`，`𝒞` 中曲面均与 `M₀` 相似，`X₀` 为适当嵌入） | `Theorem13Part1`（[`PaperModelStatements.lean`](TwoAxisHelicoid/PaperModelStatements.lean)） | `theorem_1_3_part_1`（[`PaperTheorem13.lean`](TwoAxisHelicoid/PaperTheorem13.lean)） | 无条件 |
| 定理 1.3(2)（标准位置；双全纯映射 `X : 𝕋_{t₀} \ {0} → U(M)`，`g ∘ X = g₁`） | `Theorem13Part2`（[`PaperStandardStatements.lean`](TwoAxisHelicoid/PaperStandardStatements.lean)） | `theorem_1_3_part_2`（[`PaperStandardPosition.lean`](TwoAxisHelicoid/PaperStandardPosition.lean)、[`PaperModelMarking.lean`](TwoAxisHelicoid/PaperModelMarking.lean)） | 无条件 |
| 定理 1.3(3)（`t₀`、`a₀` 及其界） | `Theorem13Part3`（[`PaperModelStatements.lean`](TwoAxisHelicoid/PaperModelStatements.lean)） | `theorem_1_3_part_3`（[`PaperTheorem13.lean`](TwoAxisHelicoid/PaperTheorem13.lean)） | 无条件 |

各命题模块只含定义，其文档注释说明论文每一条款的编码方式。例如定理 1.3(2) 的双全纯映射表述为：在环面坐标下是共形浸入、并由单位法向 `N` 给出正定向的同胚；紧化 `M̄ = M ∪ {E}` 取为单点紧化。

## 源码快照

本目录按整稿入口的完整依赖图整理，模块和命名空间统一采用数学主题名称。逐文件检查完成一致的命名替换后，服务器全量重编发现一处加法化简未闭合；已在 `SpinGeneratorCoreRetraction.lean` 中显式补入 `add_assoc`，并通过该模块的重新编译。数学定义和定理陈述保持原样。
`source_inventory.json` 记录全部 11,385 个证明模块，不含 `tools/` 中的独立检查入口。
原工程的历史实验文件、未使用的旧证书模块、日志、编译产物及机器配置未收录。
构建输出和本机缓存已列入 `.gitignore`。

2026 年 11 月 27 日，发布命名下的全部 8,419 个项目模块已在 Linux 服务器上通过标准 Lake 从源码编译。构建从空的项目产物目录开始，续编时仅复用本次已经生成的项目产物；mathlib 使用固定版本的预编译依赖缓存。
随后五项主要结论检查、368,507 个项目声明的公理审计和 617 个原稿见证检查全部通过，仅使用上述三项标准公理。最后执行 `lake --no-build build`，确认所有目标均为最新。
2026 年 12 月 1 日，本快照全部 11,385 个项目模块在一台 16 核 Linux 服务器上从空的项目产物目录开始重新从源码编译：按依赖顺序以固定版本的工具链调用 `lean -o`，mathlib 使用固定版本的预编译缓存；lakefile 未设置额外的 Lean 选项，因此这与 `lake build` 执行的编译相同。随后 `CheckPaperTheorems.lean` 输出 `PAPER_ACCEPTANCE_PASSED`，`StatementCheck.lean` 通过，`Audit.lean` 完成 368,507 个声明的公理审计和全部 617 个原稿见证检查，`PaperAudit.lean` 完成 `TwoAxisHelicoidPaper` 导入的 352,636 个声明的公理审计。
独立复现请运行上面的编译和审计命令。并行量可通过 `LEAN_NUM_THREADS` 设置；本次后段构建使用 64 个工作线程。

## 发布前事项

本快照尚未指定开源许可证。正式发布前，请由权利人确定许可证、作者及引用信息。
第三方依赖遵循各自的许可证。
