import TwoAxisHelicoid.PaperTransverseTangentChart
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Recover a smooth curve's tangent line from its local set of image points.
This permits transversality to be transported through any reparametrization
producing the same geometric trace near the surviving ordinary intersections. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology

def spinSecantCone (L : ℂ →L[ℝ] ℝ) (ε : ℝ) : Set ℂ := {z | |L z| ≤ ε*‖z‖}

theorem spinSecantCone_closed (L : ℂ →L[ℝ] ℝ) (ε : ℝ) : IsClosed (spinSecantCone L ε) :=
  isClosed_le L.continuous.abs (continuous_const.mul continuous_norm)

theorem spinSecantCone_smul (L : ℂ →L[ℝ] ℝ) (ε k : ℝ) {z : ℂ}
    (h : z∈spinSecantCone L ε) : k • z∈spinSecantCone L ε := by
  change |L (k • z)| ≤ ε*‖k • z‖
  rw [map_smul,smul_eq_mul,abs_mul,norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem spinSecants_eventually_in_cone {f : ℝ → ℂ} {x : ℝ} {v : ℂ} (df : HasDerivAt f v x)
    (nz : v≠0) (L : ℂ →L[ℝ] ℝ) (flat : L v=0) {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ s in 𝓝 x, f s-f x∈spinSecantCone L ε := by
  have strict : |L v| < ε*‖v‖ := by rw [flat,abs_zero];exact mul_pos pos (norm_pos_iff.mpr nz)
  have V : {z : ℂ | |L z| < ε*‖z‖}∈𝓝 v :=
    (isOpen_lt L.continuous.abs (continuous_const.mul continuous_norm)).mem_nhds strict
  rw [←nhdsNE_sup_pure x,Filter.eventually_sup]
  constructor
  · filter_upwards [df.tendsto_slope V] with s h
    have js : (s-x) • slope f x s=f s-f x := sub_smul_slope f x s
    rw [←js]
    exact spinSecantCone_smul L ε (s-x) (show |L (slope f x s)| ≤ ε*‖slope f x s‖ from h.le)
  · simp [spinSecantCone]

theorem spinSecants_limit_in_cone {f : ℝ → ℂ} {x : ℝ} {v : ℂ} (df : HasDerivAt f v x)
    (L : ℂ →L[ℝ] ℝ) {ε : ℝ} (bound : ∀ᶠ s in 𝓝 x, f s-f x∈spinSecantCone L ε) :
    v∈spinSecantCone L ε := by
  apply (spinSecantCone_closed L ε).mem_of_tendsto df.tendsto_slope
  filter_upwards [bound.filter_mono nhdsWithin_le_nhds] with s h
  rw [slope_def_module]
  exact spinSecantCone_smul L ε (s-x)⁻¹ h

theorem spinSecants_annihilate_velocity {f : ℝ→ℂ} {x : ℝ} {v : ℂ} (df : HasDerivAt f v x)
    (L : ℂ →L[ℝ] ℝ) (bound : ∀ ε>0,∀ᶠ s in 𝓝 x,f s-f x∈spinSecantCone L ε) :
    L v=0 := by
  by_contra! h
  have p : 0 < |L v| := abs_pos.mpr h
  have nv : 0≤‖v‖ := norm_nonneg _
  let ε := |L v|/(‖v‖+1)
  have ep : 0<ε := div_pos p (by positivity)
  have le := spinSecants_limit_in_cone df L (bound ε ep)
  change |L v|≤ε*‖v‖ at le
  have id : ε*(‖v‖+1)=|L v| := div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- A condition holding locally about every point in a compact fiber holds
throughout the entire nearby trace. -/
theorem compact_trace_eventually {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) (p : Y) (P : Y→Prop)
    (all : ∀ x, f x=p → ∀ᶠ s in 𝓝 x,P (f s)) :
    ∀ᶠ q in 𝓝 p, q∈Set.range f → P q := by
  let V := interior {s | P (f s)}
  have hc := (isOpen_interior (s:={x | P (f x)})).isClosed_compl
  have K : IsClosed (f '' Vᶜ) := (hc.isCompact.image f.continuous).isClosed
  have out : p∉f '' Vᶜ := by
    rintro ⟨x,hx,fx⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (all x fx))
  filter_upwards [K.isOpen_compl.mem_nhds out] with q hq
  rintro ⟨s,rfl⟩
  have yes : s∈V := by by_contra h;exact hq ⟨s,h,rfl⟩
  exact interior_subset (s:={s | P (f s)}) yes

def spinTangentCovector (v : ℂ) : ℂ→L[ℝ]ℝ := v.re • Complex.imCLM-v.im • Complex.reCLM

theorem spinTangentCovector_eval (v z : ℂ) : spinTangentCovector v z=crossingDeterminant v z := rfl

theorem spinTangentCovector_nontrivial {v a b : ℂ} (nz : v≠0)
    (ha : spinTangentCovector v a=0) (hb : spinTangentCovector v b=0) : crossingDeterminant a b=0 := by
  change v.re*a.im-v.im*a.re=0 at ha
  change v.re*b.im-v.im*b.re=0 at hb
  change a.re*b.im-a.im*b.re=0
  by_cases h : v.re=0
  · have n : v.im≠0 := fun e=>nz (Complex.ext h e)
    apply (mul_eq_zero.mp (show v.im*(a.re*b.im-a.im*b.re)=0 by linear_combination a.im*hb-b.im*ha)).resolve_left n
  · exact (mul_eq_zero.mp (show v.re*(a.re*b.im-a.im*b.re)=0 by linear_combination a.re*hb-b.re*ha)).resolve_left h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSecants_annihilate_velocity
#print axioms TwoAxisHelicoid.Paper.compact_trace_eventually
