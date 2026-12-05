import TwoAxisHelicoid.PaperSharpSmoothApproximationsToIntrinsicDistanceConesOnTheActualExteriorTurnQuadraticCurvatureDecayIntoACoefficientThreeHalvesEstimateForTheirTrueCurvatureMass
import TwoAxisHelicoid.PaperSharpSupportPreservingSmoothApproximationOfAnyIntrinsicCutoffContainedInOneActualConformalChart
import TwoAxisHelicoid.PaperTheActualOriginalSurfaceHasOneCofinalSmoothConformalCoordinateWithItsTruePositiveIntrinsicMetricScale
import TwoAxisHelicoid.PaperTheTruncatedIntrinsicDistanceConeHasSlopeOneOverRadiusOffAFixedCoreAndAnExplicitContinuousUpperBoundEverywhere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On the original unmarked surface every true intrinsic distance cone has
smooth exterior approximations with the sharp outer slope. -/
theorem all_original_intrinsic_distance_cones_have_sharp_smooth_exterior_approximations
    (s:PaperSurface)(o:s.carrier): HasSharpSmoothOriginalExteriorDistanceConeApproximations s o := by
  classical
  unfold HasSharpSmoothOriginalExteriorDistanceConeApproximations
  intro g d E
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=intrinsicSurfaceMetric g
  have val(q:s.carrier):d q=dist o q:=by
    change (riemannianEDistOf g o q).toReal=_
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  have ld:LipschitzWith 1 d:=by
    refine LipschitzWith.of_dist_le_mul fun p q=>?_
    rw [val,val,NNReal.coe_one,one_mul,Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith only [dist_triangle o q p,dist_comm q p],by linarith only [dist_triangle o p q]⟩
  obtain ⟨Φ,scale,ck,sc,sp,metric⟩ := the_original_intrinsic_metric_has_one_cofinal_conformal_diffeomorphism_with_continuous_positive_scale s
  obtain ⟨D,bound⟩:=ck.bddAbove_image ld.continuous.continuousOn
  refine ⟨max 1 (D+2),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro A hA R large h hp e ep
  have a1:1≤A:=(le_max_left _ _).trans hA
  have dA:D+2≤A:=(le_max_right _ _).trans hA
  have rp:0<R:=by linarith
  let F:=fun t:ℝ=>min (max 0 (t-A)) (max 0 (1-(t+h)/R))
  let B:=fun t:ℝ=>1/R+min 1 (max 0 (A+3-t))
  obtain ⟨cf,cb,bounds,values,levels,far,lip⟩ := the_truncated_distance_cone_admits_a_continuous_local_lipschitz_bound_constant_outside_its_inner_band a1 large hp.1
  let V:={q:s.carrier| A-1<d q ∧ d q<R}
  have vo:IsOpen V:=(isOpen_lt continuous_const ld.continuous).inter (isOpen_lt ld.continuous continuous_const)
  have inside:V⊆Φ.target:=by
    intro q hq
    by_contra out
    have b:d q≤D:=bound ⟨q,out,rfl⟩
    have lt:=hq.1
    linarith
  have sup:tsupport (F ∘ d)⊆{q| A≤d q ∧ d q≤R-h}:=by
    apply closure_minimal _ ((isClosed_le continuous_const ld.continuous).inter (isClosed_le ld.continuous continuous_const))
    intro p hp'
    obtain ⟨l,r⟩:=levels (d p) hp'
    exact ⟨l.le,r.le⟩
  have sv:tsupport (F ∘ d)⊆V:=by
    intro p hv
    obtain ⟨l,r⟩:=sup hv
    exact ⟨by linarith,by linarith [hp.1]⟩
  have compact:HasCompactSupport (F ∘ d):=by
    apply (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o rp.le).of_isClosed_subset (isClosed_tsupport _) 
    intro p hp'
    have b:dist o p≤R:=by rw [←val];linarith [(sup hp').2,hp.1]
    change riemannianEDistOf g o p≤ENNReal.ofReal R
    rw [←intrinsicSurfaceMetric_edist,edist_dist]
    exact ENNReal.ofReal_le_ofReal b
  have loc(p:s.carrier)(_ :p∈V):∃b>0,LipschitzOnWith (Real.toNNReal (B (d p))) (F ∘ d) (ball p b):=by
    obtain ⟨b,bp,l⟩:=lip (d p)
    have map:MapsTo d (ball p b) (ball (d p) b):=by
      intro q hq
      apply mem_ball.mpr
      exact (by simpa only [NNReal.coe_one,one_mul] using ld.dist_le_mul q p : dist (d q) (d p)≤dist q p).trans_lt (mem_ball.mp hq)
    exact ⟨b,bp,by simpa only [mul_one] using l.comp ld.lipschitzOnWith map⟩
  obtain ⟨ψ,smooth,cp,supp,close,grad⟩:=
    sharp_smooth_approximation_of_a_compact_intrinsic_cutoff_in_one_conformal_chart g Φ sc sp metric
      (F ∘ d) (B ∘ d) V (cf.comp ld.continuous) compact (fun q=>values (d q) ENNReal.toReal_nonneg)
      vo sv inside (cb.comp ld.continuous).continuousOn (fun p _=>(bounds (d p)).1) loc
      (e/R) (div_pos ep.1 rp) e ep.1
  have off(q:s.carrier)(hq:q∉V):E ψ q=0:=by
    have hq':q∉tsupport ψ:=fun he=>hq (supp he)
    have zero:ψ=ᶠ[𝓝 q] fun _=> (0:ℝ):=notMem_tsupport_iff_eventuallyEq.mp hq'
    apply normGradSqFun_eq_zero_iff.mpr
    rw [zero.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_zero]
  refine ⟨ψ,smooth,cp,fun q=>(close q).1,fun q=>(close q).2,supp,?_,?_⟩
  · intro q
    by_cases hin:q∈V
    · apply (grad q hin).trans
      have er:e/R≤1:=(div_le_iff₀ rp).mpr (by linarith [ep.2])
      have b:=bounds (d q)
      change (B (d q)+e/R)^2≤9
      calc
        _≤(3:ℝ)^2:=pow_le_pow_left₀ (add_nonneg b.1 (div_nonneg ep.1.le rp.le)) (by linarith only [b.2,er]) 2
        _=9:=by norm_num
    · rw [off q hin];norm_num
  · intro q high
    by_cases hin:q∈V
    · apply (grad q hin).trans
      change (B (d q)+e/R)^2≤((1+e)/R)^2
      rw [show B (d q)=1/R from far _ high,←add_div]
    · rw [off q hin];exact sq_nonneg _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_intrinsic_distance_cones_have_sharp_smooth_exterior_approximations
