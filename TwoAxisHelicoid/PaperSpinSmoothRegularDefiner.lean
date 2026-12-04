import TwoAxisHelicoid.PaperSpinNullOpenRegularLevel
import TwoAxisHelicoid.PaperSpinCompactSmoothCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology Manifold ContDiff SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Replace a continuous signed defining function with compact zero set by
a globally smooth one, without changing the germ on the zero set or its
two open sides. No countability assumption on the ambient atlas is needed. -/
theorem spin_smooth_signed_definer (f : C(Y,ℝ)) (compact : IsCompact (f ⁻¹' {0}))
    (regular : ∀ y, f y=0 → ∀ᶠ x in 𝓝 y,ContMDiffAt Rplane 𝓘(ℝ) ∞ f x) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧ (∀ y,f y=0 → g =ᶠ[𝓝 y] f) ∧
      (∀ y, 0<g y ↔ 0<f y) ∧ (∀ y, g y<0 ↔ f y<0) := by
  classical
  let O := interior {x : Y | ContMDiffAt Rplane 𝓘(ℝ) ∞ f x}
  have inc : f ⁻¹' {0}⊆O := fun y hy=>mem_interior_iff_mem_nhds.mpr (regular y hy)
  obtain ⟨b,sb,range,one,zero⟩ := spin_compact_smooth_cutoff compact isOpen_interior inc
  let sign (y : Y) : ℝ := if 0<f y then 1 else -1
  let g (y:Y) := b y*f y+(1-b y)*sign y
  have keep (y : Y) (hy : f y=0) : g =ᶠ[𝓝 y] f := by
    filter_upwards [one y hy] with w hw
    change b w=1 at hw
    simp [g,hw]
  have localSign (y:Y) (hy : f y≠0) : sign =ᶠ[𝓝 y] (fun _=>sign y) := by
    rcases lt_or_gt_of_ne hy with n|p
    · filter_upwards [(isOpen_lt f.continuous continuous_const).mem_nhds n] with w hw
      simp [sign,not_lt_of_gt n,not_lt_of_gt (show f w<0 from hw)]
    · filter_upwards [(isOpen_lt continuous_const f.continuous).mem_nhds p] with w hw
      simp [sign,p,(show 0<f w from hw)]
  have inO (y:Y) (hy : y∈O) : ContMDiffAt Rplane 𝓘(ℝ) ∞ f y := interior_subset (s:={x : Y | ContMDiffAt Rplane 𝓘(ℝ) ∞ f x}) hy
  have smooth : ContMDiff Rplane 𝓘(ℝ) ∞ g := by
    intro y
    by_cases z : f y=0
    · exact (inO y (inc z)).congr_of_eventuallyEq (keep y z)
    have ss : ContMDiffAt Rplane 𝓘(ℝ) ∞ sign y := contMDiffAt_const.congr_of_eventuallyEq (localSign y z)
    by_cases h : y∈O
    · exact ((sb y).mul (inO y h)).add ((contMDiffAt_const.sub (sb y)).mul ss)
    · apply ss.congr_of_eventuallyEq
      filter_upwards [zero y h] with w hw
      change b w=0 at hw
      simp [g,hw]
  have trueNeg (y:Y) (h : f y<0) : g y<0 := by
    obtain ⟨b0,b1⟩ := range y
    simp only [g,sign,ite_eq_right (not_lt_of_gt h),mul_neg, mul_one]
    by_cases e : b y=0
    · simp [e]
    · nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne b0 (Ne.symm e)) h]
  have truePos (y:Y) (h : 0<f y) : 0<g y := by
    obtain ⟨b0,b1⟩ := range y
    simp only [g,sign,ite_eq_left h,mul_one]
    by_cases e : b y=0
    · simp [e]
    · linarith [mul_pos (lt_of_le_of_ne b0 (Ne.symm e)) h]
  refine ⟨g,smooth,keep,fun y=>⟨fun h=>?_,truePos y⟩,fun y=>⟨fun h=>?_,trueNeg y⟩⟩
  · rcases lt_trichotomy (f y) 0 with n|z|p
    · exact False.elim ((not_lt_of_gt h) (trueNeg y n))
    · linarith [(keep y z).eq_of_nhds]
    · exact p
  · rcases lt_trichotomy (f y) 0 with n|z|p
    · exact n
    · linarith [(keep y z).eq_of_nhds]
    · exact False.elim ((not_lt_of_gt (truePos y p)) h)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_smooth_signed_definer
