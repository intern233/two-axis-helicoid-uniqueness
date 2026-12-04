import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TwoAxisHelicoid.PaperBlowdownCompatibleSheets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff

/-- A spatial patch whose projected chords have a locally Lipschitz inverse has an injective projected derivative at its center. Only chords to the central point are needed here. -/
theorem injective_projected_derivative_of_chord_bound
    {X:ℂ→E3} (smooth:DifferentiableAt ℝ X 0) (inj:Injective (fderiv ℝ X 0))
    (T:E3→L[ℝ]ℂ) (chord:∀ᶠ z in 𝓝 (0:ℂ),‖X z-X 0‖≤2*‖T (X z-X 0)‖):
    Injective (T.comp (fderiv ℝ X 0)) := by
  let D:=fderiv ℝ X 0
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have line: Tendsto (fun t:ℝ=>t⁻¹ • (X (0+t • v)-X 0)) (𝓝[≠] 0) (𝓝 (D v)):=
    (smooth.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have tq:Tendsto (fun t:ℝ=>(0:ℂ)+t • v) (𝓝[≠] 0) (𝓝 0):=by
    have linec:Continuous (fun t:ℝ=>(0:ℂ)+t • v):=continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using (linec.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have lim:‖D v‖≤2*‖T (D v)‖:=by
    apply le_of_tendsto_of_tendsto line.norm (tendsto_const_nhds.mul (T.continuous.continuousAt.tendsto.comp line).norm)
    filter_upwards [tq.eventually chord] with t h
    simp only [Function.comp_apply,map_smul,norm_smul]
    linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg t⁻¹)]
  change T (D v)=0 at hv
  rw [hv,norm_zero,mul_zero] at lim
  exact inj (show D v=D 0 by rw [map_zero];exact norm_le_zero_iff.mp lim)

/-- A smooth immersed two-dimensional patch through a support point fills a relative neighborhood there if a single linear plane projection controls all spatial chords near that point. The conclusion holds after restricting to any prescribed neighborhood in the parameter. -/
theorem immersed_disk_fills_support_neighborhood_of_chord_projection
    {L:Set E3} {X:ℂ→E3} (sx:ContDiffAt ℝ ∞ X 0) (inj:Injective (fderiv ℝ X 0))
    (inside:∀ᶠ z in 𝓝 0,X z∈L) (center:X 0∈L) {r:ℝ} (rp:0<r) (T:E3→L[ℝ]ℂ)
    (chord:∀ y∈L∩ball (X 0) r,∀ z∈L∩ball (X 0) r,‖y-z‖≤2*‖T (y-z)‖)
    {U:Set ℂ} (u:U∈𝓝 0):∀ᶠ y in 𝓝 (X 0),y∈L→y∈X '' U := by
  let F:=T ∘ X
  let D:=T.comp (fderiv ℝ X 0)
  have localBall:∀ᶠ z in 𝓝 (0:ℂ),X z∈ball (X 0) r:=sx.continuousAt (ball_mem_nhds _ rp)
  have di:Injective D:=injective_projected_derivative_of_chord_bound (sx.differentiableAt (by simp)) inj T (by
    filter_upwards [inside,localBall] with z hz hb
    exact chord (X z) ⟨hz,hb⟩ (X 0) ⟨center,mem_ball_self rp⟩)
  have ds:Surjective D:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp di
  have deriv:HasStrictFDerivAt F D 0:=T.hasStrictFDerivAt.comp 0 (sx.hasStrictFDerivAt (by simp))
  have openAt:=deriv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr ds)
  let V:=U ∩ X ⁻¹' (L ∩ ball (X 0) r)
  have near:V∈𝓝 (0:ℂ):=inter_mem u (inside.and localBall)
  have available:F '' V∈𝓝 (F 0):=openAt ▸ image_mem_map near
  filter_upwards [T.continuous.continuousAt.preimage_mem_nhds available,ball_mem_nhds (X 0) rp] with y hy hb
  intro yl
  obtain ⟨z,hz,same⟩:=hy
  have h:=chord (X z) hz.2 y ⟨yl,hb⟩
  have eq:T (X z-y)=0:=by rw [map_sub];exact sub_eq_zero.mpr same
  rw [eq,norm_zero,mul_zero] at h
  exact ⟨z,hz.1,sub_eq_zero.mp (norm_le_zero_iff.mp h)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersed_disk_fills_support_neighborhood_of_chord_projection
