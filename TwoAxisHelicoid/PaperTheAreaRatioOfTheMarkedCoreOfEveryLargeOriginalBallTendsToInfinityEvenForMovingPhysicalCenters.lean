import TwoAxisHelicoid.PaperTheAreaOfAnyFixedProportionShellInsideOneDistinguishedOriginalBallComponentDividedByItsSquaredRadiusTendsToInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Manifold Topology MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- The distinguished area lower bound persists when the center moves
by a fixed small fraction of the shell radius. Both bounding spheres
and the marked component in the conclusion use that same moving center. -/
theorem the_marked_component_has_superquadratic_area_in_every_fixed_ratio_shell_uniformly_for_all_substantially_smaller_center_displacements
    (s:PaperSurface)(o:s.carrier){t:ℝ}(ht:1<t)(A:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let μ:=s.physicalRiemannianArea
    ∃δ>0,∃B>0,∀R≥B,∀y:E3,‖y‖≤δ*R→
      A*R^2<μ.real (connectedComponentIn (X ⁻¹' ball y (t*R)) o ∩
        {p|R≤dist (X p) y ∧ dist (X p) y≤t*R}):=by
  intro X μ
  let _:=s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let δ:=(t-1)/4
  let a:=1+δ
  let b:=1+2*δ
  have dp:0<δ:=by dsimp [δ];linarith
  have a1:1<a:=by dsimp [a];linarith
  have ap:0<a:=by linarith
  have ab:a<b:=by dsimp [a,b];linarith
  have midpoint:b+δ≤t:=by dsimp [b,δ];linarith
  obtain ⟨B,bp,bound⟩:=the_area_of_any_fixed_ratio_shell_in_one_marked_original_ball_component_exceeds_every_quadratic_bound s o
    (t:=b/a) ((one_lt_div ap).mpr ab) (|A|)
  refine ⟨δ,dp,B,bp,?_⟩
  intro R rb y near
  have rp:=bp.trans_le rb
  have rad:R≤a*R:=by nlinarith only [mul_pos (sub_pos.mpr a1) rp]
  have eqn:(b/a)*(a*R)=b*R:=by field_simp
  have inside(large:E3)(h:large∈ball 0 (b*R)):large∈ball y (t*R):=by
    have tri:=dist_triangle large 0 y
    rw [dist_zero_right,dist_zero_left] at tri
    have lo:=mem_ball_zero_iff.mp h
    exact mem_ball.mpr (by nlinarith only [tri,lo,near,mul_le_mul_of_nonneg_right midpoint rp.le])
  let F:=connectedComponentIn (X ⁻¹' ball 0 (b*R)) o
  let D:=connectedComponentIn (X ⁻¹' ball y (t*R)) o
  have sub:F⊆D:=connectedComponentIn_mono o (preimage_mono inside)
  let S:=F∩{p|a*R≤‖X p‖ ∧ ‖X p‖≤b*R}
  let T:=D∩{p|R≤dist (X p) y ∧ dist (X p) y≤t*R}
  have inc:S⊆T:=by
    rintro p ⟨f,low,hi⟩
    have lo:=dist_triangle (X p) y 0
    have up:=dist_triangle (X p) 0 y
    rw [dist_zero_right,dist_zero_right] at lo
    rw [dist_zero_right,dist_zero_left] at up
    refine ⟨sub f,?_,?_⟩
    · dsimp [a] at low
      nlinarith only [low,lo,near]
    · nlinarith only [hi,up,near,mul_le_mul_of_nonneg_right midpoint rp.le]
  have area:=bound (a*R) (rb.trans rad) (b*R) eqn.le
  rw [eqn] at area
  change |A| *(a*R)^2<μ.real S at area
  have fin:μ T≠⊤:=((measure_mono (show T⊆X ⁻¹' closedBall y (t*R) from fun p hp=>mem_closedBall.mpr hp.2.2)).trans_lt
    (emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top).ne
  calc
    A*R^2≤|A| *(a*R)^2:=mul_le_mul (le_abs_self _) (sq_le_sq' (by linarith) rad) (sq_nonneg _) (abs_nonneg _)
    _<μ.real S:=area
    _≤μ.real T:=ENNReal.toReal_mono fin (measure_mono inc)

/-- In particular the exact inner component occurring in the CM planar
domain estimate, centered at the physical marked point, has area divided
by its own squared radius tending to infinity. -/
theorem the_true_area_of_the_component_about_its_own_fixed_material_center_divided_by_the_squared_ball_radius_tends_to_infinity
    (s:PaperSurface)(o:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    let μ:=s.physicalRiemannianArea
    Tendsto (fun R:ℝ=>μ.real (connectedComponentIn (X ⁻¹' ball (X o) R) o)/R^2) atTop atTop:=by
  intro X μ
  let _:=s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  apply Filter.tendsto_atTop.2
  intro A
  obtain ⟨δ,dp,B,bp,bound⟩:=the_marked_component_has_superquadratic_area_in_every_fixed_ratio_shell_uniformly_for_all_substantially_smaller_center_displacements s o (t:=2) (by norm_num) (4*A)
  filter_upwards [eventually_ge_atTop (2*max B (‖X o‖/δ))] with R large
  have rb:B≤R/2:=by linarith only [large,le_max_left B (‖X o‖/δ)]
  have rp:0<R:=by linarith only [rb,bp]
  have off:‖X o‖≤δ*(R/2):=by
    rw [mul_comm δ]
    apply (div_le_iff₀ dp).mp
    linarith only [large,le_max_right B (‖X o‖/δ)]
  have h:=bound (R/2) rb (X o) off
  rw [show 2*(R/2)=R by ring,show 4*A*(R/2)^2=A*R^2 by ring] at h
  let D:=connectedComponentIn (X ⁻¹' ball (X o) R) o
  have fin:μ D≠⊤:=((measure_mono ((connectedComponentIn_subset _ o).trans (preimage_mono ball_subset_closedBall))).trans_lt
    (emb.isProperMap.isCompact_preimage (isCompact_closedBall (X o) R)).measure_lt_top).ne
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  exact h.le.trans (ENNReal.toReal_mono fin (measure_mono inter_subset_left))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_marked_component_has_superquadratic_area_in_every_fixed_ratio_shell_uniformly_for_all_substantially_smaller_center_displacements
#print axioms TwoAxisHelicoid.Paper.the_true_area_of_the_component_about_its_own_fixed_material_center_divided_by_the_squared_ball_radius_tends_to_infinity
