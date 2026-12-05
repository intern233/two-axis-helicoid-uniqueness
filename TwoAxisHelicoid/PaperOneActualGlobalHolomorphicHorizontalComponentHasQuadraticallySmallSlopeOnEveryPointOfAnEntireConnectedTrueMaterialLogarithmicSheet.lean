import TwoAxisHelicoid.PaperEveryActualUnwrappedMinimalGraphHasTheExactTrueHorizontalCorrectionDifferentialOnBothPhysicalOrientationBranchesWithTheRealProjectedRadialAndAngularVelocity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The sign cannot change on a connected material graph. The same globally single-valued physical function is the small correction all the way around every full turn and at every radius on the sheet. -/
theorem one_and_the_same_physical_horizontal_conjugate_component_has_the_exact_quadratic_slope_differential_everywhere_on_an_entire_connected_true_logarithmic_graph
    {n:E3}(unit:‖n‖=1)(Z Y:ℂ→E3)(A B:ℂ→ℂ)(α β:E3→ℂ)(h:ℂ→ℝ){R:ℝ}(rp:0<R)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (aa:AnalyticOnNhd ℂ A complexUnitDisk)(ab:AnalyticOnNhd ℂ B complexUnitDisk)
    (physical:∀w∈complexUnitDisk,A w=α (Z w) ∧ B w=β (Z w) ∧ concentrationPlaneProjection unit (Z w)=A w+starRingEnd ℂ (B w))
    (cy:Continuous Y)(land:∀t,Y t∈range (fun w:complexUnitDisk=>Z (w:ℂ)))(U:Set ℂ)(op:IsOpen U)(conn:IsPreconnected U)
    (smooth:∀z∈U,ContDiffAt ℝ ∞ Y z ∧ DifferentiableAt ℝ h z)
    (graph:∀z∈U,Y z=concentrationPlaneInclusion unit (materialHorizontalLogProjection R z)+h z • n):
    ∃U₀:E3→ℂ,(U₀=α ∨ U₀=fun q=>starRingEnd ℂ (β q)) ∧
      ∀z∈U,DifferentiableAt ℝ (U₀∘Y) z ∧ ∀v:ℂ,
        fderiv ℝ (U₀∘Y) z v=horizontalGraphConjugateError (materialCartesianSlopeOfLogHeight h R z) (v*materialHorizontalLogProjection R z):=by
  obtain ⟨G,_,maps,regular⟩:=embedded_regular_disk_smooth_physical_lift Z Y emb (fun w hw=>⟨(geo w hw).1,(geo w hw).2.2⟩) cy land
  let J(z:ℂ):=materialHorizontalDiskDet (fderiv ℝ G z)
  let K(z:ℂ):=‖fderiv ℝ Z (G z) 1‖^2
  have cj:ContinuousOn J U:=by
    intro z hz
    have d(v:ℂ):ContinuousAt (fun t=>fderiv ℝ G t v) z:=((regular z (smooth z hz).1).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact (((Complex.continuous_re.continuousAt.comp (d 1)).mul (Complex.continuous_im.continuousAt.comp (d I))).sub ((Complex.continuous_im.continuousAt.comp (d 1)).mul (Complex.continuous_re.continuousAt.comp (d I)))).continuousWithinAt
  have atpoint(z:ℂ)(hz:z∈U):K z*J z≠0 ∧ DifferentiableAt ℝ (α∘Y) z ∧ DifferentiableAt ℝ (fun t=>starRingEnd ℂ (β (Y t))) z ∧
      (0<K z*J z→∀v,fderiv ℝ (fun t=>starRingEnd ℂ (β (Y t))) z v=horizontalGraphConjugateError (materialCartesianSlopeOfLogHeight h R z) (v*materialHorizontalLogProjection R z)) ∧
      (K z*J z<0→∀v,fderiv ℝ (α∘Y) z v=horizontalGraphConjugateError (materialCartesianSlopeOfLogHeight h R z) (v*materialHorizontalLogProjection R z)):=by
    apply on_a_genuine_unwrapped_log_graph_the_small_global_horizontal_conjugate_coordinate_has_exact_differential_equal_to_the_true_cartesian_slope_tensor_applied_to_the_actual_projected_velocity unit Z Y G A B α β h rp (fun w hw=>⟨(geo _ hw).1,(geo _ hw).2.1⟩) aa ab physical maps ((regular z (smooth z hz).1).differentiableAt (by simp)) (smooth z hz).2
    filter_upwards [op.mem_nhds hz] with t ht using graph _ ht
  have kp(z:ℂ)(hz:z∈U):0<K z:=lt_of_le_of_ne (sq_nonneg _) (Ne.symm (left_ne_zero_of_mul (atpoint z hz).1))
  have jn(z:ℂ)(hz:z∈U):J z≠0:=right_ne_zero_of_mul (atpoint z hz).1
  by_cases any:∃z∈U,0<J z
  · obtain ⟨z,hz,up⟩:=any
    refine ⟨fun q=>starRingEnd ℂ (β q),Or.inr rfl,?_⟩
    intro t ht
    have gp:0<J t:=by
      by_contra d
      obtain ⟨s,hs,eq⟩:=conn.intermediate_value ht hz cj (show (0:ℝ)∈Icc (J t) (J z) from ⟨le_of_not_gt d,up.le⟩)
      exact jn s hs eq
    exact ⟨(atpoint t ht).2.2.1,(atpoint t ht).2.2.2.1 (mul_pos (kp t ht) gp)⟩
  · refine ⟨α,Or.inl rfl,?_⟩
    intro t ht
    have gn:J t<0:=lt_of_le_of_ne (le_of_not_gt (fun h=>any ⟨t,ht,h⟩)) (jn t ht)
    exact ⟨(atpoint t ht).2.1,(atpoint t ht).2.2.2.2 (mul_neg_of_pos_of_neg (kp t ht) gn)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_and_the_same_physical_horizontal_conjugate_component_has_the_exact_quadratic_slope_differential_everywhere_on_an_entire_connected_true_logarithmic_graph
