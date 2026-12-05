import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasAnExactUnitCurvatureMarkOnAnExpandingTrueNormalExponentialDiskEntirelyBelowAVanishingNormalizedCeilingWithEscapingPositiveCurvatureAndIntrinsicallyConcentricStrongMacroscopicSpirals
import TwoAxisHelicoid.PaperOneQuadraticAreaBoundOnAnActualRemoteIntrinsicBallControlsTheCurvatureOfEveryMaterialPointInItsConcentricQuarterBall
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem much_higher_curvature_at_vanishing_normalized_true_path_length_forces_every_fixed_intrinsic_ball_about_the_same_remote_mark_to_have_divergent_actual_area_in_that_normalization
    (s:PaperSurface){l:Filter ℕ}{a c δ:ℕ→ℝ}(p q:ℕ→s.carrier){w:E3}(nz:w≠0)(ap:∀i,0<a i)
    (az:Tendsto a l (𝓝 0))(grow:Tendsto c l atTop)(dz:Tendsto δ l (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    Tendsto (fun i=>X i (p i)) l (𝓝 w)→Tendsto (fun i=>(c i)⁻¹*κ i (q i)) l atTop→
    (∀ᶠ i in l,HasShortPhysicalPath (X i) (p i) (q i) (δ i/c i))→
    ∀ρ>0,Tendsto (fun i=>s.physicalRiemannianArea.real {v|riemannianEDistOf s.physicalInducedMetric (p i) v<ENNReal.ofReal ((ρ/c i)/a i)} / (((ρ/c i)/a i)^2)) l atTop := by
  intro X κ pw hot reach ρ rp
  obtain ⟨B,_,bounds⟩:=the_area_of_one_remote_true_intrinsic_ball_controls_the_largest_normalized_curvature_on_its_concentric_quarter_ball s
  let r:=fun i=>((ρ/4)/c i)/a i
  have zero:Tendsto (fun i=>a i*B+(6*(ρ/4))/c i) l (𝓝 0):=by simpa only [zero_mul,zero_add] using (az.mul_const B).add ((tendsto_const_nhds (x:=6*(ρ/4))).div_atTop grow)
  have far:=zero.eventually_lt pw.norm (norm_pos_iff.mpr nz)
  have scaled:Tendsto (fun i=>(ρ/4)*((c i)⁻¹*κ i (q i))) l atTop:=hot.const_mul_atTop (by positivity:0<ρ/4)
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨C,estimate⟩:=bounds (max M 0) (le_max_right _ _)
  filter_upwards [far,grow.eventually_gt_atTop 0,dz.eventually_lt_const (by positivity:0<ρ/4),reach,scaled.eventually_gt_atTop (|C|+1)] with i outside ci near path high
  have ai:=ap i
  have radius:0<r i:=div_pos (div_pos (by positivity:0<ρ/4) ci) ai
  have double:4*r i=(ρ/c i)/a i:=by dsimp only [r];ring
  have twice:6*r i=((6*(ρ/4))/c i)/a i:=by dsimp only [r];ring
  have remote:B+6*r i≤‖coordinateToEuclidean (s.position (p i))‖:=by
    change a i*B+(6*(ρ/4))/c i<‖a i • coordinateToEuclidean (s.position (p i))‖ at outside
    rw [norm_smul,Real.norm_of_nonneg ai.le] at outside
    apply (mul_le_mul_iff_right₀ ai).mp
    rw [twice,mul_add,mul_div_cancel₀ _ ai.ne'];exact outside.le
  have close:riemannianEDistOf s.physicalInducedMetric (p i) (q i)<ENNReal.ofReal (r i):=
    (a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ai path).trans_lt ((ENNReal.ofReal_lt_ofReal_iff radius).mpr (div_lt_div_of_pos_right (div_lt_div_of_pos_right near ci) ai))
  by_contra! low
  have mass:s.physicalRiemannianArea.real {v|riemannianEDistOf s.physicalInducedMetric (p i) v<ENNReal.ofReal (4*r i)}≤ max M 0*(4*r i)^2:=by
    rw [double];exact (div_le_iff₀ (sq_pos_of_pos (div_pos (div_pos rp ci) ai))).mp (low.le.trans (le_max_left _ _))
  have control:=estimate (p i) (r i) radius remote mass (q i) close
  have iden:r i*surfaceCurvatureScale s.position (q i)=(ρ/4)*((c i)⁻¹*κ i (q i)):=by
    have eq:κ i (q i)=surfaceCurvatureScale s.position (q i)/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ai 0 (q i)
    rw [eq];dsimp only [r];ring
  rw [iden] at control
  have positive:0≤|C|:=abs_nonneg _
  have upper:C≤|C|:=le_abs_self _
  nlinarith only [positive,upper,high,control,sq_nonneg ((ρ/4)*((c i)⁻¹*κ i (q i))-1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.much_higher_curvature_at_vanishing_normalized_true_path_length_forces_every_fixed_intrinsic_ball_about_the_same_remote_mark_to_have_divergent_actual_area_in_that_normalization
