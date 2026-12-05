import TwoAxisHelicoid.PaperEveryTrueIntrinsicBallWithALowerGaussianCurvatureBoundOnItsInteriorObeysTheSharpHyperbolicAreaComparisonAcrossItsEntireCutLocus
import TwoAxisHelicoid.PaperEveryLipschitzMaterialPathMeasuredWithPhysicalChordsBoundsTheExactDistanceInTheOriginalInducedRiemannianMetric
import TwoAxisHelicoid.PaperTheTrueIntrinsicBallAreaComparisonOnEveryOriginalSurfaceAbsorbsAnyHalfStabilityConeEstimateWithCoefficientBelowTwo
import TwoAxisHelicoid.PaperEveryGenuineMaterialSampleProducesACurvatureCoreCapturingAllNearbySheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A curvature-controlled physical window whose entire material reaches the center by short paths has uniformly bounded area in its curvature units. -/
theorem the_entire_measured_physical_window_of_a_captured_curvature_core_has_universal_normalized_area
    (s:PaperSurface){a c C T:ℝ}(ap:0<a)(cp:0<c)(up:0<C)(p:s.carrier)
    (control:∀w:s.carrier,HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) p w ((C+1)/c) →
      surfaceCurvatureScale (fun v=>a • s.position v) w≤2*c)
    (reach:∀w:s.carrier,dist (a • coordinateToEuclidean (s.position w)) (a • coordinateToEuclidean (s.position p))<T/c →
      HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) p w (C/c)):
    let X:=fun v=>a • coordinateToEuclidean (s.position v)
    (a*c)^2*s.physicalRiemannianArea.real (X ⁻¹' ball (X p) (T/c))≤
      (Real.pi/2)*(Real.cosh (2*(C+1))-1):=by
  intro X
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let Y:=coordinateToEuclidean ∘ s.position
  let b:=a*c
  let R:=(C+1)/b
  let k:=2*b
  let g:=s.physicalInducedMetric
  let μ:=s.physicalRiemannianArea
  let B:={w|riemannianEDistOf g p w<ENNReal.ofReal R}
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  have bp:0<b:=mul_pos ap cp
  have rp:0<R:=div_pos (by positivity) bp
  have kp:0<k:=mul_pos (by norm_num) bp
  have compact(t:ℝ):IsCompact {w|riemannianEDistOf g p w≤ENNReal.ofReal t}:=by
    by_cases ht:0≤t
    · exact all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p ht
    · simpa only [ENNReal.ofReal_of_nonpos (le_of_not_ge ht),ENNReal.ofReal_zero] using all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (le_refl (0:ℝ))
  have scaled(u v:s.carrier):dist (X u) (X v)=a*dist (Y u) (Y v):=by simp only [X,Y,comp_apply,dist_smul₀,Real.norm_of_nonneg ap.le]
  have forward(q:s.carrier)(near:q∈B):surfaceCurvatureScale s.position q≤k:=by
    have path:=has_short_physical_path_of_intrinsic_distance g Y s.physical_position_smooth_immersion.1 (fun _ _=>rfl) p q rp near
    have back:=path.of_dist_scale ap scaled
    have e:a*R=(C+1)/c:=by dsimp [R,b];field_simp
    have cur:=control q (e ▸ back)
    have dilation:surfaceCurvatureScale (fun v=>a • s.position v) q=surfaceCurvatureScale s.position q/a:=by
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 q
    rw [dilation,div_le_iff₀ ap] at cur
    change surfaceCurvatureScale s.position q≤2*(a*c)
    linarith only [cur,mul_assoc (2:ℝ) c a,mul_comm c a]
  have contain:X ⁻¹' ball (X p) (T/c)⊆B:=by
    intro q member
    have path:=reach q (mem_ball.mp member)
    have back:=path.of_dist_scale (inv_pos.mpr ap) (X:=Y) (fun u v=>by rw [scaled,←mul_assoc,inv_mul_cancel₀ ap.ne',one_mul])
    have d:=the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s back
    have lt:a⁻¹*(C/c)<R:=by dsimp [R,b];field_simp;linarith
    exact d.trans_lt ((ENNReal.ofReal_lt_ofReal_iff rp).mpr lt)
  have npc:=minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
  have area:=the_area_of_a_true_intrinsic_ball_with_a_lower_curvature_bound_obeys_the_hyperbolic_disk_upper_bound g p rp kp compact npc (fun q near=>by
    rw [←minimal_nonpos_curv_scale_sq g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q]
    exact pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) (forward q near) 2)
  have fin:μ B≠⊤:=((measure_mono (fun w h=>(show riemannianEDistOf g p w<ENNReal.ofReal R from h).le : B⊆{w|riemannianEDistOf g p w≤ENNReal.ofReal R})).trans_lt (compact R).measure_lt_top).ne
  have small:μ.real (X ⁻¹' ball (X p) (T/c))≤μ.real B:=ENNReal.toReal_mono fin (measure_mono contain)
  apply (mul_le_mul_of_nonneg_left (small.trans area) (sq_nonneg b)).trans_eq
  have eq:k*R=2*(C+1):=by dsimp [k,R];field_simp
  rw [eq];dsimp only [k];field_simp

/-- The bound holds in every ball of a prescribed number of curvature radii about the selected center, counting all material there. The center is reached from the prescribed material sample. -/
theorem every_original_sample_near_a_true_nonzero_singularity_reaches_a_core_with_uniform_total_area_in_any_prescribed_number_of_curvature_radii
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q) (T:ℝ)(tp:0<T):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃M>0,∀ε>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
      ∃q:s.carrier,HasShortPhysicalPath (X i) p q ε ∧ H<κ i q ∧ 0<κ i q ∧
        (a i*κ i q)^2*s.physicalRiemannianArea.real ((X i) ⁻¹' ball (X i q) (T/κ i q))≤M:=by
  intro X κ
  obtain ⟨C,J,cp,jp,get⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  obtain ⟨B,_,takeCore⟩:=get s
  let M:=(Real.pi/2)*(Real.cosh (2*(C+1))-1)
  have nn:0≤M:=mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _))
  refine ⟨M+1,by linarith,?_⟩
  intro ε ep H
  let R:=‖z‖/8
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  let H':=max H (J/R)
  obtain ⟨h,hp,cores⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing (min ε R) (lt_min ep rp) (C+1) (by linarith) H'
  have far:∀ᶠ i in atTop,a i*B<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  refine ⟨min h R,lt_min hp rp,?_⟩
  filter_upwards [cores,far] with i gen limit
  intro p pn
  obtain ⟨q,pq,large,qp,ctrl⟩:=gen p (ball_subset_ball (min_le_left _ _) pn)
  have point:dist (X i p) z<R:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have close:dist (X i q) z<2*R:=by linarith only [dist_triangle (X i q) (X i p) z,pq.dist_le.trans (min_le_right ε R),point]
  have size:J/κ i q<R:=by
    apply (div_lt_iff₀ qp).mpr
    have scale:=(div_lt_iff₀ rp).mp ((le_max_right H _).trans_lt large)
    linarith only [scale,mul_comm R (κ i q)]
  have zcap:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have room:a i*B+J/κ i q≤‖X i q‖:=by
    change a i*B<R at limit
    dsimp only [R] at limit size close
    linarith only [limit,size,close,zcap,norm_nonneg z]
  have all:=takeCore (a i) (ap i) q qp room ctrl
  have area:=the_entire_measured_physical_window_of_a_captured_curvature_core_has_universal_normalized_area s (ap i) qp cp q ctrl (fun v near=>(all v near).1)
  exact ⟨q,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt large,qp,area.trans (by dsimp [M];linarith)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_measured_physical_window_of_a_captured_curvature_core_has_universal_normalized_area
#print axioms TwoAxisHelicoid.Paper.every_original_sample_near_a_true_nonzero_singularity_reaches_a_core_with_uniform_total_area_in_any_prescribed_number_of_curvature_radii
