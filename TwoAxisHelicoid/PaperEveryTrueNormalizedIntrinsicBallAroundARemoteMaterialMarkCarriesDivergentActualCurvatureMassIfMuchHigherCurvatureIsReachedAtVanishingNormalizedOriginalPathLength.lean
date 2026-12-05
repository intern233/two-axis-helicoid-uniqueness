import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasAnExactUnitCurvatureMarkOnAnExpandingTrueNormalExponentialDiskEntirelyBelowAVanishingNormalizedCeilingWithEscapingPositiveCurvatureAndIntrinsicallyConcentricStrongMacroscopicSpirals
import TwoAxisHelicoid.PaperEveryTrueIntrinsicBallOutsideTheFixedPhysicalGenusCoreHasInjectiveExponentialCoordinatesAndControlledCurvatureWheneverItsTotalCurvatureIsBounded
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem higher_curvature_at_vanishing_normalized_true_path_length_forces_divergent_actual_gaussian_curvature_mass_in_every_fixed_normalized_intrinsic_ball_about_the_same_remote_material_mark
    (s:PaperSurface){l:Filter ℕ}{a c δ:ℕ→ℝ}(p q:ℕ→s.carrier){w:E3}(nz:w≠0)(ap:∀i,0<a i)
    (az:Tendsto a l (𝓝 0))(grow:Tendsto c l atTop)(dz:Tendsto δ l (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    Tendsto (fun i=>X i (p i)) l (𝓝 w)→Tendsto (fun i=>(c i)⁻¹*κ i (q i)) l atTop→
    (∀ᶠ i in l,HasShortPhysicalPath (X i) (p i) (q i) (δ i/c i))→
    ∀ρ>0,Tendsto (fun i=>∫u in {v|riemannianEDistOf s.physicalInducedMetric (p i) v<ENNReal.ofReal ((ρ/c i)/a i)},
      -2*surfaceGaussianCurvature s.physicalInducedMetric u ∂s.physicalRiemannianArea) l atTop := by
  intro X κ pw hot reach ρ rp
  obtain ⟨B,_,bounds⟩:=bounded_total_curvature_on_a_remote_original_intrinsic_ball_controls_the_scale_invariant_curvature_on_its_concentric_half_ball s
  let r:=fun i=>((ρ/2)/c i)/a i
  have zero:Tendsto (fun i=>a i*B+ρ/c i) l (𝓝 0):=by simpa only [zero_mul,zero_add] using (az.mul_const B).add ((tendsto_const_nhds (x:=ρ)).div_atTop grow)
  have far:=zero.eventually_lt pw.norm (norm_pos_iff.mpr nz)
  have scaled:Tendsto (fun i=>(ρ/2)*((c i)⁻¹*κ i (q i))) l atTop:=hot.const_mul_atTop (half_pos rp)
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨C,estimate⟩:=bounds (max M 0) (le_max_right _ _)
  filter_upwards [far,grow.eventually_gt_atTop 0,dz.eventually_lt_const (half_pos rp),reach,scaled.eventually_gt_atTop (|C|+1)] with i outside ci near path high
  have ai:=ap i
  have radius:0<r i:=div_pos (div_pos (half_pos rp) ci) ai
  have double:2*r i=(ρ/c i)/a i:=by dsimp only [r];ring
  have remote:B+2*r i≤‖coordinateToEuclidean (s.position (p i))‖:=by
    change a i*B+ρ/c i<‖a i • coordinateToEuclidean (s.position (p i))‖ at outside
    rw [norm_smul,Real.norm_of_nonneg ai.le] at outside
    apply (mul_le_mul_iff_right₀ ai).mp
    rw [double,mul_add,mul_div_cancel₀ _ ai.ne'];exact outside.le
  have close:riemannianEDistOf s.physicalInducedMetric (p i) (q i)<ENNReal.ofReal (r i):=
    (a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ai path).trans_lt ((ENNReal.ofReal_lt_ofReal_iff radius).mpr (div_lt_div_of_pos_right (div_lt_div_of_pos_right near ci) ai))
  by_contra! low
  have mass:(∫u in {v|riemannianEDistOf s.physicalInducedMetric (p i) v<ENNReal.ofReal (2*r i)},-2*surfaceGaussianCurvature s.physicalInducedMetric u ∂s.physicalRiemannianArea)≤ max M 0:=by rw [double];exact low.le.trans (le_max_left _ _)
  have control:=estimate (p i) (r i) radius remote mass (q i) close
  have iden:r i*surfaceCurvatureScale s.position (q i)=(ρ/2)*((c i)⁻¹*κ i (q i)):=by
    have eq:κ i (q i)=surfaceCurvatureScale s.position (q i)/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ai 0 (q i)
    rw [eq];dsimp only [r];ring
  rw [iden] at control
  have positive:0≤|C|:=abs_nonneg _
  have upper:C≤|C|:=le_abs_self _
  nlinarith only [positive,upper,high,control,sq_nonneg ((ρ/2)*((c i)⁻¹*κ i (q i))-1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.higher_curvature_at_vanishing_normalized_true_path_length_forces_divergent_actual_gaussian_curvature_mass_in_every_fixed_normalized_intrinsic_ball_about_the_same_remote_material_mark
