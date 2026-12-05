import TwoAxisHelicoid.PaperEveryUnmarkedOriginalSurfaceHasSharpSmoothExteriorTestsForItsTrueIntrinsicDistanceCones
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every material ball disjoint from the compact complement of a conformal
end coordinate has smooth compact tests with the true cone slope uniformly
throughout the ball, also when its center varies. -/
theorem every_true_ball_in_one_conformal_coordinate_admits_smooth_outer_cones_with_the_sharp_global_slope
    (s:PaperSurface)(y:s.carrier)
    (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞)
    {scale:ℂ→ℝ}(sc:ContinuousOn scale Φ.source)(sp:∀z∈Φ.source,0<scale z)
    (metric:∀z∈Φ.source,∀v:ℂ,let w:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v
      s.physicalInducedMetric.inner (Φ z) w w=(scale z)^2*‖v‖^2)
    {R h e:ℝ}(rp:0<R)(hp:0<h)(ep:0<e):
    let d:=fun q=>(riemannianEDistOf s.physicalInducedMetric y q).toReal
    let B:={q|d q<R}
    B⊆Φ.target→
    ∃f:s.carrier→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f⊆B ∧ (∀q,0≤f q ∧ f q≤1) ∧
      (∀q,|f q-max 0 (1-(d q+h)/R)|≤e) ∧
      (∀q∈B,normGradSqFun (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric f q≤((1+e)/R)^2):=by
  intro d B inside
  let g:=s.physicalInducedMetric
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=intrinsicSurfaceMetric g
  have val(q:s.carrier):d q=dist y q:=by
    change (riemannianEDistOf g y q).toReal=_
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  have ld:LipschitzWith 1 d:=by
    refine LipschitzWith.of_dist_le_mul fun p q=>?_
    rw [val,val,NNReal.coe_one,one_mul,Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith only [dist_triangle y q p,dist_comm q p],by linarith only [dist_triangle y p q]⟩
  let F:=fun t:ℝ=>max 0 (1-(t+h)/R)
  have inv:0<1/R:=one_div_pos.mpr rp
  have raw:LipschitzWith (Real.toNNReal (1/R)) (fun t:ℝ=>1-(t+h)/R):=by
    refine LipschitzWith.of_dist_le_mul fun t u=>?_
    rw [Real.coe_toNNReal _ inv.le,Real.dist_eq,Real.dist_eq]
    rw [show 1-(t+h)/R-(1-(u+h)/R)=(u-t)/R by ring,abs_div,abs_of_pos rp,abs_sub_comm u t]
    exact le_of_eq (by ring)
  have lip:LipschitzWith (Real.toNNReal (1/R)) (F ∘ d):=by
    simpa only [mul_one] using (raw.const_max 0).comp ld
  have sup:tsupport (F ∘ d)⊆{q|d q≤R-h}:=by
    apply closure_minimal _ (isClosed_le ld.continuous continuous_const)
    intro p nz
    have ne:F (d p)≠0:=nz
    have pos:0<1-(d p+h)/R:=(lt_max_iff.mp ((le_max_left _ _).lt_of_ne ne.symm)).resolve_left (lt_irrefl _)
    have lt:(d p+h)/R<1:=by linarith
    have endlt:=(div_lt_iff₀ rp).mp lt
    change d p≤R-h
    linarith
  have sv:tsupport (F ∘ d)⊆B:=by
    intro q hq
    change d q<R
    linarith only [show d q≤R-h from sup hq,hp]
  have compact:HasCompactSupport (F ∘ d):=by
    apply (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s y rp.le).of_isClosed_subset (isClosed_tsupport _)
    intro p hp'
    change riemannianEDistOf g y p≤ENNReal.ofReal R
    rw [←intrinsicSurfaceMetric_edist,edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [←val]
    exact (show d p<R from sv hp').le
  have values(p:s.carrier):F (d p)∈Icc 0 1:=
    ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (div_nonneg (add_nonneg ENNReal.toReal_nonneg hp.le) rp.le))⟩
  obtain ⟨f,smooth,cp,supp,close,grad⟩:=
    sharp_smooth_approximation_of_a_compact_intrinsic_cutoff_in_one_conformal_chart g Φ sc sp metric
      (F ∘ d) (fun _=>1/R) B lip.continuous compact values
      (isOpen_lt ld.continuous continuous_const) sv inside continuousOn_const (fun _ _=>inv.le)
      (fun _ _=>⟨1,zero_lt_one,lip.lipschitzOnWith⟩) (e/R) (div_pos ep rp) e ep
  refine ⟨f,smooth,cp,supp,fun p=>(close p).1,fun p=>(close p).2,?_⟩
  intro p hp'
  simpa only [←add_div] using grad p hp'
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_ball_in_one_conformal_coordinate_admits_smooth_outer_cones_with_the_sharp_global_slope
