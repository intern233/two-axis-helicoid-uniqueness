import Mathlib.Analysis.Calculus.LagrangeMultipliers
import TwoAxisHelicoid.PaperNormalParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At a minimum of the actual distance from the origin along a
horizontal slice, the horizontal part of its oriented tangent normal
is parallel to the horizontal position vector. The assertion also
covers critical points of height, where that normal is vertical. -/
theorem a_horizontal_slice_radial_minimum_aligns_the_horizontal_tangent_normal
    (X:ℂ→E3)(z:ℂ)(D:ℂ→L[ℝ]E3)(der:HasStrictFDerivAt X D z)
    (nearest:IsLocalMinOn (fun w=>‖X w‖^2) {w|(X w) 2=(X z) 2} z):
    (X z) 0*(cross3 (D 1) (D I)) 1=(X z) 1*(cross3 (D 1) (D I)) 0:=by
  let proj:E3→L[ℝ]ℝ:=(ContinuousLinearMap.proj 2).comp surfaceCartesianEquiv.toContinuousLinearMap
  have projVal(y:E3):proj y=y 2:=rfl
  have dh:HasStrictFDerivAt (fun w=>(X w) 2) (proj.comp D) z:=proj.hasStrictFDerivAt.comp z der
  have dr:HasStrictFDerivAt (fun w=>‖X w‖^2) ((2 • (innerSL ℝ (X z))).comp D) z:=
    (hasStrictFDerivAt_norm_sq (X z)).comp z der
  have extreme:IsLocalExtrOn (fun w=>‖X w‖^2) {w:ℂ|(X w) 2=(X z) 2} z:=Or.inl nearest
  obtain ⟨a,b,non,relation⟩:=extreme.exists_multipliers_of_hasStrictFDerivAt_1d dh dr
  have ev(v:ℂ):a*(D v) 2+b*(2*⟪X z,D v⟫)=0:=by
    have atv:=congrArg (fun f:ℂ→L[ℝ]ℝ=>f v) relation
    simpa only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
      projVal,innerSL_apply_apply,_root_.zero_apply,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat] using atv
  have det:(D 1) 2*⟪X z,D I⟫-(D I) 2*⟪X z,D 1⟫=0:=by
    by_cases bz:b=0
    · have an:a≠0:=fun az=>non (Prod.ext az bz)
      have zero(v:ℂ):(D v) 2=0:=by
        have hf:=ev v
        rw [bz,zero_mul,add_zero] at hf
        exact (mul_eq_zero.mp hf).resolve_left an
      rw [zero 1,zero I];ring
    · have prod:b*(2*((D 1) 2*⟪X z,D I⟫-(D I) 2*⟪X z,D 1⟫))=0:=by
        linear_combination (D 1) 2*(ev I)-(D I) 2*(ev 1)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left bz)).resolve_left (by norm_num)
  simp only [inner_eq_dot,dotProduct,Fin.sum_univ_three] at det
  change (X z) 0*((D 1) 2*(D I) 0-(D 1) 0*(D I) 2)=(X z) 1*((D 1) 1*(D I) 2-(D 1) 2*(D I) 1)
  linear_combination det
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_horizontal_slice_radial_minimum_aligns_the_horizontal_tangent_normal
