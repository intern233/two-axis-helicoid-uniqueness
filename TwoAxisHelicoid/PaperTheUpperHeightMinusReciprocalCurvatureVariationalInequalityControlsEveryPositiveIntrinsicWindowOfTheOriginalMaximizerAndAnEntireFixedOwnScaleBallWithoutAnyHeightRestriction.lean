import TwoAxisHelicoid.PaperAtEveryShrinkingCeilingAboveARemoteUpwardCurvatureCoreAHeightMinusReciprocalCurvatureMaximizerStaysAtVanishingTrueDistanceAndObeysItsVariationalInequalityInEveryFixedIntrinsicCurvatureWindow
set_option maxHeartbeats 650000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- All fixed intrinsic windows obey one affine upper height-curvature
estimate. Consequently the entire original material ball of radius
A/(4κ) has curvature at most twice its center's true curvature. -/
theorem a_vanishing_error_upper_height_reciprocal_curvature_maximizer_controls_the_true_curvature_of_every_positive_intrinsic_window_and_of_an_entire_fixed_own_scale_ball (s:PaperSurface){l:Filter ℕ}{a ε:ℕ→ℝ}(ap:∀i,0<a i)(z:ℕ→s.carrier){n:E3}(unit:‖n‖=1)
    {A:ℝ}(Ap:0<A)(ez:Tendsto ε l (𝓝 0)):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
    let c:=fun i=>κ i (z i)
    (∀ᶠ i in l,0<ε i ∧ 0<c i)→
    (∀K>0,∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→0<κ i q→
      h i q-h i (z i)≤A/κ i q-A/c i+ε i*d i (z i) q)→
    (∀K>0,∀δ>0,∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→
      (h i q-h i (z i)+(A-δ)/c i)*κ i q≤A) ∧
    (∀K>0,∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→
      (-A/(4*c i)≤h i q-h i (z i)→κ i q≤2*c i) ∧
      (0≤h i q-h i (z i)→(h i q-h i (z i))*κ i q≤A)) ∧
    ∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q ((A/4)/c i)→κ i q≤2*c i := by
  intro X h κ d c positive law
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have affine(K:ℝ)(kp:0<K)(δ:ℝ)(dp:0<δ):∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→(h i q-h i (z i)+(A-δ)/c i)*κ i q≤A:=by
    filter_upwards [positive,law K kp,ez.eventually_lt_const (div_pos dp kp)] with i ⟨ep,cp⟩ compare small q path
    rcases (surfaceCurvatureScale_nonnegative (fun v=>a i • s.position v) q).eq_or_lt with zero|up
    · change 0=κ i q at zero;rw [←zero,mul_zero];exact Ap.le
    have comp:=compare q path up
    have bd:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (ap i) path
    change riemannianEDistOf g (z i) q≤ENNReal.ofReal ((K/c i)/a i) at bd
    rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (div_pos kp cp).le (ap i).le),le_div_iff₀ (ap i)] at bd
    have near:d i (z i) q≤K/c i:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg,mul_comm];exact bd
    have err:ε i*d i (z i) q≤δ/c i:=by
      have e:=mul_le_mul_of_nonneg_left near ep.le
      rw [←mul_div_assoc] at e
      exact e.trans ((div_le_div_iff_of_pos_right cp).mpr ((lt_div_iff₀ kp).mp small).le)
    apply (le_div_iff₀ up).mp
    rw [sub_div]
    linarith only [comp,err]
  have localControl(K:ℝ)(kp:0<K):∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/c i)→
      (-A/(4*c i)≤h i q-h i (z i)→κ i q≤2*c i) ∧ (0≤h i q-h i (z i)→(h i q-h i (z i))*κ i q≤A):=by
    filter_upwards [positive,affine K kp (A/4) (by positivity)] with i ⟨_,cp⟩ all q path
    have cap:=all q path
    have kn:0≤κ i q:=surfaceCurvatureScale_nonnegative _ _
    have identity:-A/(4*c i)+(A-A/4)/c i=A/(2*c i):=by field_simp;ring
    refine ⟨?_,?_⟩
    · intro above
      have le:A/(2*c i)≤h i q-h i (z i)+(A-A/4)/c i:=identity ▸ add_le_add_left above _
      have bound:=(mul_le_mul_of_nonneg_right le kn).trans cap
      have two:0<2*c i:=by positivity
      have eq:(A/(2*c i))*κ i q=A*κ i q/(2*c i):=by ring
      rw [eq,div_le_iff₀ two] at bound
      exact (mul_le_mul_iff_right₀ Ap).mp bound
    · intro _
      have slack:0≤(A-A/4)/c i:=div_nonneg (by linarith) cp.le
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right slack) kn).trans cap
  refine ⟨affine,localControl,?_⟩
  filter_upwards [positive,localControl (A/4) (by positivity)] with i ⟨_,cp⟩ use q path
  apply (use q path).1
  have bound:=abs_real_inner_le_norm (X i q-X i (z i)) n
  rw [inner_sub_left,unit,mul_one,←dist_eq_norm] at bound
  change |h i q-h i (z i)|≤dist (X i q) (X i (z i)) at bound
  have le:=(abs_le.mp (bound.trans path.dist_le)).1
  have eq:-A/(4*c i) = -((A/4)/c i):=by ring
  rwa [eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_vanishing_error_upper_height_reciprocal_curvature_maximizer_controls_the_true_curvature_of_every_positive_intrinsic_window_and_of_an_entire_fixed_own_scale_ball
