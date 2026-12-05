import TwoAxisHelicoid.PaperOneQuadraticAreaBoundOnAnActualRemoteIntrinsicBallControlsTheCurvatureOfEveryMaterialPointInItsConcentricQuarterBall
import TwoAxisHelicoid.PaperEveryLipschitzMaterialPathMeasuredWithPhysicalChordsBoundsTheExactDistanceInTheOriginalInducedRiemannianMetric
import TwoAxisHelicoid.PaperNonzeroRawSingularityForcesCurvatureNearEverySampleInIntrinsicPhysicalLength
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every individual material sample close enough to a true nonzero singularity has arbitrarily
large normalized area on its own fixed-radius intrinsic ball, eventually along the original
sequence and uniformly in the material sample. -/
theorem every_fixed_positive_radius_true_intrinsic_ball_at_every_material_sample_near_a_nonzero_singularity_has_diverging_normalized_area
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {T:ℝ}(tp:0<T)(K:ℝ):
    ∃h>0,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈ball z h →
      K<(a i)^2*s.physicalRiemannianArea.real {v|riemannianEDistOf s.physicalInducedMetric p v<ENNReal.ofReal (T/a i)}:=by
  let μ:=s.physicalRiemannianArea
  let g:=s.physicalInducedMetric
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun i (p:s.carrier)=>a i • X p
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  let t:=min (T/4) (‖z‖/32)
  have zp:=norm_pos_iff.mpr nz
  have sp:0<t:=lt_min (by positivity) (by positivity)
  have st:4*t≤T:=by linarith only [min_le_left (T/4) (‖z‖/32)]
  have sz:32*t≤‖z‖:=by linarith only [min_le_right (T/4) (‖z‖/32)]
  let M:=max K 0/(4*t)^2
  have mp:0≤M:=div_nonneg (le_max_right _ _) (sq_nonneg _)
  obtain ⟨B,_,general⟩:=the_area_of_one_remote_true_intrinsic_ball_controls_the_largest_normalized_curvature_on_its_concentric_quarter_ball s
  obtain ⟨C,cap⟩:=general M mp
  let H:=(|C|+2)/t
  obtain ⟨h,hp,select⟩:=nonzero_raw_singularities_have_arbitrarily_large_curvature_intrinsically_near_every_true_sample s ap shr z nz sing (t/2) (half_pos sp) H
  have aB:∀ᶠ i in atTop,a i*B<t:=(show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B).eventually_lt_const sp
  refine ⟨min h t,lt_min hp sp,?_⟩
  filter_upwards [select,aB] with i get small
  intro p hit
  obtain ⟨q,route,big⟩:=get p (ball_subset_ball (min_le_left _ _) hit)
  have close:dist (Z i p) z<t:=(mem_ball.mp hit).trans_le (min_le_right _ _)
  have low:‖z‖≤dist (Z i p) z+‖Z i p‖:=by simpa only [dist_zero_right,dist_comm z (Z i p)] using dist_triangle z (Z i p) 0
  have pos:=ap i
  let r:=t/a i
  have rp:0<r:=div_pos sp pos
  have far:B+6*r≤‖X p‖:=by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_add,show a i*(6*r)=6*t by dsimp only [r];field_simp]
    change ‖z‖≤dist (Z i p) z+‖a i • X p‖ at low
    rw [norm_smul,Real.norm_of_nonneg pos.le] at low
    linarith only [low,sz,close,small,sp]
  have scale(u v:s.carrier):dist (X u) (X v)=(a i)⁻¹*dist (Z i u) (Z i v):=by
    dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg pos.le,←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  have back:=route.of_dist_scale (inv_pos.mpr pos) scale
  have near:riemannianEDistOf g p q<ENNReal.ofReal r:=by
    refine (the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s back).trans_lt ((ENNReal.ofReal_lt_ofReal_iff rp).mpr ?_)
    dsimp only [r];field_simp;linarith
  let V:=fun u:ℝ=>{w|riemannianEDistOf g p w<ENNReal.ofReal u}
  have contain:V (4*r)⊆V (T/a i):=fun w hw=>(show riemannianEDistOf g p w<ENNReal.ofReal (4*r) from hw).trans_le (ENNReal.ofReal_le_ofReal (by dsimp only [r];rw [←mul_div_assoc];exact div_le_div_of_nonneg_right st pos.le))
  have finite:μ (V (T/a i))≠⊤:=((measure_mono (fun w h=>(show riemannianEDistOf g p w<ENNReal.ofReal (T/a i) from h).le:V (T/a i)⊆{w|riemannianEDistOf g p w≤ENNReal.ofReal (T/a i)})).trans_lt (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (div_nonneg tp.le pos.le)).measure_lt_top).ne
  by_contra! no
  change (a i)^2*μ.real (V (T/a i))≤K at no
  have smallArea:μ.real (V (4*r))≤M*(4*r)^2:=by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos pos)).mp
    calc
      _ ≤ (a i)^2*μ.real (V (T/a i)):=mul_le_mul_of_nonneg_left (ENNReal.toReal_mono finite (measure_mono contain)) (sq_nonneg _)
      _ ≤ max K 0:=no.trans (le_max_left _ _)
      _ = (a i)^2*(M*(4*r)^2):=by dsimp only [M,r];field_simp [sp.ne',pos.ne']
  have bounded:=cap p r rp far smallArea q near
  have cur:=positive_surface_dilation_curvature s.regular_charts s.minimal pos 0 q
  simp only [sub_zero] at cur
  rw [cur] at big
  have high:|C|+2<r*surfaceCurvatureScale s.position q:=by
    have b:|C|+2<surfaceCurvatureScale s.position q/a i*t:=(div_lt_iff₀ sp).mp big
    convert b using 1;dsimp only [r];ring
  nlinarith only [high,abs_nonneg C,le_abs_self C,bounded,sq_nonneg (r*surfaceCurvatureScale s.position q-1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_positive_radius_true_intrinsic_ball_at_every_material_sample_near_a_nonzero_singularity_has_diverging_normalized_area
