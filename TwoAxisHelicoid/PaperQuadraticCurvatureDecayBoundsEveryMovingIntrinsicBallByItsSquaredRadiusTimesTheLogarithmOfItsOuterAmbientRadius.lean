import TwoAxisHelicoid.PaperOneIntrinsicBallInTheOriginalPhysicalExteriorObeysAUniformAreaBoundUsingItsActualOuterAmbientRadius
import TwoAxisHelicoid.PaperQuadraticCurvatureDecayAloneFillsEveryPrescribedInducedComplexStructureOfTheActualUnmarkedPuncturedTorus
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Under quadratic curvature decay a single constant controls true intrinsic
balls with arbitrary material centers. The logarithm uses the outer ambient
radius about one fixed physical point, even for intrinsically remote centers. -/
theorem the_areas_of_all_moving_original_intrinsic_balls_are_bounded_by_their_squared_radii_times_the_logarithm_of_their_outer_ambient_radii
    (s:PaperSurface)(o:s.carrier){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    let X:=coordinateToEuclidean ∘ s.position
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃L>0,∀ᶠ R:ℝ in atTop,∀y:s.carrier,μ.real {q|riemannianEDistOf g y q<ENNReal.ofReal R}≤
      L*R^2*(1+Real.log (R+dist (X y) (X o))):=by
  classical
  intro X g μ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=intrinsicSurfaceMetric g
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  let B:=(fun (y:s.carrier) (R:ℝ)=>{q:s.carrier|riemannianEDistOf g y q<ENNReal.ofReal R})
  have val(y q:s.carrier):(riemannianEDistOf g y q).toReal=dist y q:=by
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  have member(y q:s.carrier){t:ℝ}(tp:0<t):q∈B y t ↔ dist y q<t:=by
    change riemannianEDistOf g y q<ENNReal.ofReal t ↔ dist y q<t
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.ofReal_lt_ofReal_iff tp]
  have lower(p q:s.carrier):dist (X p) (X q)≤dist p q:=
    ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) dist_nonneg
      (by rw [←intrinsicSurfaceMetric_edist,edist_dist])
  obtain ⟨Φ,scale,ck,sc,sp,metric⟩:=the_original_intrinsic_metric_has_one_cofinal_conformal_diffeomorphism_with_continuous_positive_scale s
  obtain ⟨b,_,half⟩:=all_true_original_exterior_tests_have_a_uniform_logarithmic_defect_in_the_half_stability_inequality s o decay
  obtain ⟨J,jp,st⟩:=half (1/10) (by norm_num)
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let K:=Φ.targetᶜ ∪ X ⁻¹' closedBall (X o) b
  have compact:IsCompact K:=ck.union (emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  obtain ⟨D,core⟩:=compact.bddAbove_image ((continuous_const.dist continuous_id : Continuous fun p:s.carrier=>dist o p).continuousOn)
  obtain ⟨L,lp,atL⟩:=quadratic_curvature_decay_on_the_unmarked_surface_bounds_its_true_intrinsic_ball_areas_by_a_quadratic_logarithm s o decay
  obtain ⟨H,area⟩:=eventually_atTop.1 atL
  let A:=9*L*(1+Real.log 3)
  let F:=4*Real.pi+2+2*J
  have log3:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  have posA:0<A:=by dsimp [A];positivity
  refine ⟨max A F,posA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop (max 16 (max D H))] with R high
  intro y
  have big:16≤R:=(le_max_left _ _).trans high
  have dR:D≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans high)
  have hR:H≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans high)
  have rp:0<R:=by linarith
  let T:=R+dist (X y) (X o)
  have rT:R≤T:=le_add_of_nonneg_right dist_nonneg
  have t1:1≤T:=by linarith
  have ln:0≤Real.log T:=Real.log_nonneg t1
  have logR:Real.log R≤Real.log T:=Real.log_le_log rp rT
  change μ.real (B y R)≤ max A F*R^2*(1+Real.log T)
  by_cases meet:∃p∈B y R,p∈K
  · obtain ⟨p,hp,pk⟩:=meet
    have od:dist o p≤D:=core ⟨p,pk,rfl⟩
    have py:dist p y<R:=by rw [dist_comm];exact (member y p rp).mp hp
    have sub:B y R⊆B o (3*R):=by
      intro q hq
      apply (member o q (by positivity)).mpr
      linarith only [dist_triangle o p q,dist_triangle p y q,od,dR,py,(member y q rp).mp hq]
    have fin:μ (B o (3*R))≠⊤:=by
      have sub':B o (3*R)⊆{q|riemannianEDistOf g o q≤ENNReal.ofReal (3*R)}:=fun q h=>(show riemannianEDistOf g o q<ENNReal.ofReal (3*R) from h).le
      exact ((measure_mono sub').trans_lt (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o (by positivity:0≤3*R)).measure_lt_top).ne
    calc
      _ ≤ μ.real (B o (3*R)):=measureReal_mono sub fin
      _ ≤ L*(3*R)^2*(1+Real.log (3*R)):=area _ (by linarith)
      _ ≤ A*R^2*(1+Real.log T):=by
        rw [Real.log_mul (by norm_num) rp.ne']
        have lg:1+Real.log 3+Real.log R≤(1+Real.log 3)*(1+Real.log T):=by nlinarith only [logR,mul_nonneg log3 ln]
        have bnd:=mul_le_mul_of_nonneg_left lg (show 0≤9*L*R^2 by positivity)
        dsimp only [A]
        linarith only [bnd]
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R)) (by linarith)
  · have out(q:s.carrier)(hq:q∈B y R):q∉K:=fun hk=>meet ⟨q,hq,hk⟩
    let B':={q:s.carrier|(riemannianEDistOf g y q).toReal<R}
    have id:B'=B y R:=by ext q;change (riemannianEDistOf g y q).toReal<R ↔ q∈B y R;rw [val,member _ _ rp]
    have chart:B'⊆Φ.target:=by
      intro q hq
      by_contra notIn
      exact out q (id ▸ hq) (Or.inl notIn)
    have bound:=one_original_intrinsic_ball_inside_the_exterior_stability_region_has_a_center_independent_area_bound s y (J:=J) (by linarith:1≤R) t1 Φ sc sp metric chart
    have result:μ.real B'≤F*R^2*(1+Real.log T):=by
      apply bound
      intro f sf cf unit supp
      apply st T (big.trans rT) f sf cf unit
      intro q hq
      have hq':q∈B y R:=id ▸ supp hq
      constructor
      · by_contra! near
        exact out q hq' (Or.inr (mem_closedBall.mpr near))
      · change dist (X q) (X o)<R+dist (X y) (X o)
        have le:=lower q y
        rw [dist_comm q y] at le
        linarith only [dist_triangle (X q) (X y) (X o),le,(member y q rp).mp hq']
    rw [id] at result
    exact result.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)) (by linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_areas_of_all_moving_original_intrinsic_balls_are_bounded_by_their_squared_radii_times_the_logarithm_of_their_outer_ambient_radii
