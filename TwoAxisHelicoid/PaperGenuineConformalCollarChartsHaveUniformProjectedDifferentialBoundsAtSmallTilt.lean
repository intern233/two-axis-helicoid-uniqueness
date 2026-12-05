import TwoAxisHelicoid.PaperRawDirichletParameter
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
set_option maxHeartbeats 700000
/-- A tangent vector to an original material sheet with small unoriented
normal tilt retains at least half of its length under the isometric complex
horizontal projection. -/
theorem small_unoriented_physical_tilt_bounds_both_projected_singular_values
    {m n v:E3}(mu:‖m‖=1)(perp:inner ℝ v n=0)(tilt:‖n-m‖≤1/2 ∨ ‖n+m‖≤1/2)
    (P:E3→L[ℝ]ℂ)(iso:∀w,‖fixedNormalProjection m w‖=‖P w‖):
    ‖v‖/2≤‖P v‖ ∧ ‖P v‖≤‖v‖:=by
  have h:|inner ℝ v m|≤‖v‖*(1/2):=by
    rcases tilt with pos|neg
    · have c:=abs_real_inner_le_norm v (n-m)
      rw [inner_sub_right,perp,zero_sub,abs_neg] at c
      exact c.trans (mul_le_mul_of_nonneg_left pos (norm_nonneg v))
    · have c:=abs_real_inner_le_norm v (n+m)
      rw [inner_add_right,perp,zero_add] at c
      exact c.trans (mul_le_mul_of_nonneg_left neg (norm_nonneg v))
  have split:v=fixedNormalProjection m v+inner ℝ v m • m:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,sub_add_cancel]
  have sz:=norm_add_le (fixedNormalProjection m v) (inner ℝ v m • m)
  rw [←split,iso,norm_smul,mu,mul_one,Real.norm_eq_abs] at sz
  refine ⟨by linarith only [sz,h],?_⟩
  rw [←iso v,fixedNormalProjection_apply]
  exact projectedTangentVelocity_norm_le v mu

/-- The two singular-value bounds are expressed in the *actual* prescribed
conformal chart. The common conformal speed is positive and is allowed to
vary from point to point. -/
theorem a_true_round_collar_coordinate_at_small_physical_tilt_has_a_uniform_projection_condition_number
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀w,‖fixedNormalProjection m w‖=‖P w‖)
    {w:ℂ}(ind:w∈d.target)(tilt:‖N (d.symm w)-m‖≤1/2 ∨ ‖N (d.symm w)+m‖≤1/2):
    let Y:=fun v:ℂ=>P (d.symm v:E3)
    ContDiffAt ℝ ∞ Y w ∧ ∃lam:ℝ,0<lam ∧ ∀v:ℂ,(lam/2)*‖v‖≤‖fderiv ℝ Y w v‖ ∧ ‖fderiv ℝ Y w v‖≤lam*‖v‖:=by
  intro Y
  let X:=fun z:ℂ=>(d.symm z:E3)
  obtain ⟨_,_,_,smooth,inj,conf,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d atlas
  have sx:ContDiffAt ℝ ∞ X w:=smooth.contDiffAt (d.open_target.mem_nhds ind)
  have sy:ContDiffAt ℝ ∞ Y w:=P.contDiff.contDiffAt.comp w sx
  let D:=fderiv ℝ X w
  have eq:fderiv ℝ Y w=P.comp D:=(P.hasFDerivAt.comp w (sx.differentiableAt (by simp)).hasFDerivAt).fderiv
  have ip:Injective D:=inj _ ind
  have lp:0<‖D 1‖:=norm_pos_iff.mpr (fun h=>one_ne_zero (ip (h.trans D.map_zero.symm)))
  refine ⟨sy,‖D 1‖,lp,?_⟩
  intro v
  have perp:inner ℝ (D v) (N (X w))=0:=normal.perpendicular X w D (sx.differentiableAt (by simp)).hasFDerivAt
    (Eventually.of_forall fun z=>(d.symm z).property) v
  have c:=small_unoriented_physical_tilt_bounds_both_projected_singular_values mu perp tilt P iso
  have lens:=complex_linear_parameter_conformal_speed D (conf _ ind).1 (conf _ ind).2 v
  rw [eq,ContinuousLinearMap.comp_apply]
  rw [lens] at c
  exact ⟨by linarith only [c.1,show ‖D 1‖/2*‖v‖=(‖D 1‖*‖v‖)/2 by ring],c.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.small_unoriented_physical_tilt_bounds_both_projected_singular_values
#print axioms TwoAxisHelicoid.Paper.a_true_round_collar_coordinate_at_small_physical_tilt_has_a_uniform_projection_condition_number
