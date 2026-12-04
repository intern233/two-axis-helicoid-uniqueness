import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The continuous transition between two actual isothermal immersive
parameters of the same patch is smooth and conformal with the exact ratio
of their physical conformal speeds. -/
theorem physical_isothermal_transition_geometry {U V:Set ℂ} (ou:IsOpen U) (ov:IsOpen V)
    {X Z:ℂ→EuclideanSpace ℝ (Fin 3)} (sx:ContDiffOn ℝ ∞ X U) (sz:ContDiffOn ℝ ∞ Z V)
    (xi:∀ z∈U,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (zi:∀ z∈V,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (xr:∀ z∈U,Injective (fderiv ℝ X z)) (zr:∀ z∈V,Injective (fderiv ℝ Z z))
    {f:ℂ→ℂ} (cf:ContinuousOn f U) (maps:MapsTo f U V) (eq:∀ z∈U,Z (f z)=X z) :
    ContDiffOn ℝ ∞ f U ∧ ∀ z∈U,IsConformalMap (fderiv ℝ f z) ∧
      ∀ v:ℂ,‖fderiv ℝ Z (f z) 1‖*‖fderiv ℝ f z v‖=‖fderiv ℝ X z v‖ := by
  have germ(z:ℂ)(hz:z∈U):Z ∘ f=ᶠ[𝓝 z] X:=mem_of_superset (ou.mem_nhds hz) (fun w hw=>eq w hw)
  have sfz(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ f z:=contDiffAt_of_comp_immersion
    (sz.contDiffAt (ov.mem_nhds (maps hz))) (zr _ (maps hz)) (cf.continuousAt (ou.mem_nhds hz))
    ((sx.contDiffAt (ou.mem_nhds hz)).congr_of_eventuallyEq (germ z hz))
  refine ⟨fun z hz=>(sfz z hz).contDiffWithinAt,?_⟩
  intro z hz
  let A:=fderiv ℝ X z
  let B:=fderiv ℝ Z (f z)
  let L:=fderiv ℝ f z
  have Ap:0<‖A 1‖:=norm_pos_iff.mpr (fun H=>one_ne_zero ((xr z hz) (H.trans (map_zero _).symm)))
  have Bp:0<‖B 1‖:=norm_pos_iff.mpr (fun H=>one_ne_zero ((zr _ (maps hz)) (H.trans (map_zero _).symm)))
  have chain (v:ℂ):B (L v)=A v:=by
    change ((fderiv ℝ Z (f z)).comp (fderiv ℝ f z)) v=fderiv ℝ X z v
    rw [←fderiv_comp z ((sz.contDiffAt (ov.mem_nhds (maps hz))).differentiableAt (by simp)) ((sfz z hz).differentiableAt (by simp)),(germ z hz).fderiv_eq]
  have Bform:=conformal_linear_inner B (zi _ (maps hz)).1 (zi _ (maps hz)).2
  have Aform:=conformal_linear_inner A (xi z hz).1 (xi z hz).2
  refine ⟨(isConformalMap_iff L).mpr ⟨‖A 1‖^2/‖B 1‖^2,by positivity,?_⟩,?_⟩
  · intro v w
    have E:=Bform (L v) (L w)
    rw [chain,chain,Aform] at E
    field_simp [Bp.ne']
    nlinarith only [E]
  · intro v
    have E:=Bform (L v) (L v)
    rw [chain,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at E
    nlinarith [norm_nonneg (A v),mul_nonneg Bp.le (norm_nonneg (L v)),sq_nonneg (‖B 1‖*‖L v‖-‖A v‖)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_isothermal_transition_geometry
