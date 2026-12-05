import TwoAxisHelicoid.PaperARegularizedReciprocalCurvatureBoundOnFiveTimesARemoteOriginalBallBoundsItsTrueIntrinsicAreaByRadiusSquaredTimesTheLogarithmOfItsScaleRatio
import TwoAxisHelicoid.PaperEveryActualOffOriginCurvatureCoreWithGrowingIntrinsicControlHasSuperQuadraticLogarithmicTrueBallAreaAtAllLargeRadiiInItsOwnNormalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Filter Metric Topology MeasureTheory
open scoped ENNReal Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure

/-- Local dyadic half-stability and the area forced by the actual macroscopic graph
exclude a reciprocal bound on all of any growing sequence of curvature-normalized
spatial balls. For each desired violation there is a fixed spatial radius, before
taking the limit of the original sequence. -/
theorem every_growing_window_off_origin_curvature_core_has_arbitrarily_large_regularized_radius_times_curvature_on_a_fixed_normalized_spatial_window
    (s:PaperSurface){ι:Type*}{l:Filter ι}{a c:ι→ℝ}(ap:∀i,0<a i)(cp:∀i,0<c i)
    (shr:Tendsto a l (𝓝 0))(grow:Tendsto c l atTop)(q:ι→s.carrier){z:E3}(nz:z≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto (fun i=>W i (q i)) l (𝓝 z) →
    (∀ᶠ i in l,κ i (q i)=c i) →
    (∀M>0,∀ᶠ i in l,∀w:s.carrier,HasShortPhysicalPath (W i) (q i) w (M/c i)→κ i w≤2*c i) →
    let b:=fun i=>a i*c i
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let μ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    ∀C:ℝ,∀ᶠ T:ℝ in atTop,∀ᶠ i in l,∃v:s.carrier,‖Z i v‖≤5*T ∧ C<(1+‖Z i v‖)*μ i v := by
  intro X W κ loc equal cap b Z μ C
  obtain ⟨A,_,estimate⟩:=a_regularized_reciprocal_curvature_bound_on_five_times_one_remote_original_ball_bounds_its_true_intrinsic_area_by_its_squared_radius_times_the_logarithmic_scale_ratio s
  let H:=max 1 C
  have h1:1≤H:=le_max_left _ _
  obtain ⟨L,lp,upper⟩:=estimate h1
  have lower:=every_off_origin_curvature_core_with_growing_intrinsic_control_has_super_quadratic_logarithmic_concentration_in_true_balls_of_its_own_curvature_normalization s ap cp shr grow q nz loc equal cap (4*L) (by positivity)
  filter_upwards [lower,eventually_ge_atTop (16:ℝ),Real.tendsto_log_atTop (eventually_ge_atTop (1:ℝ))] with T high big logT
  change 1≤Real.log T at logT
  have tp:0<T:=by linarith only [big]
  have tiny:Tendsto (fun i=>a i*A+(3*T)/c i) l (𝓝 0):=by simpa only [zero_mul,add_zero] using (shr.mul_const A).add (tendsto_const_nhds.div_atTop grow)
  filter_upwards [high,tiny.eventually_lt loc.norm (norm_pos_iff.mpr nz)] with i mass far
  have ai:=ap i
  have ci:=cp i
  have bi:0<b i:=mul_pos ai ci
  let r:=T/b i
  let δ:=(b i)⁻¹
  have rp:0<r:=div_pos tp bi
  have dp:0<δ:=inv_pos.mpr bi
  have ratio:r/δ=T:=by dsimp only [r,δ];field_simp [bi.ne']
  have large:16*δ≤r:=by dsimp only [δ,r];rw [←div_eq_mul_inv];exact div_le_div_of_nonneg_right big bi.le
  have room:A+3*r≤‖X (q i)‖:=by
    change a i*A+(3*T)/c i<‖a i • X (q i)‖ at far
    rw [norm_smul,Real.norm_of_nonneg ai.le] at far
    apply (mul_le_mul_iff_right₀ ai).mp
    have eq:a i*(A+3*r)=a i*A+(3*T)/c i:=by dsimp only [r,b];field_simp [ai.ne',ci.ne']
    rw [eq]
    exact far.le
  have norm(v:s.carrier):‖Z i v‖=b i*dist (X v) (X (q i)):=by simp only [Z,norm_smul,Real.norm_of_nonneg bi.le,dist_eq_norm]
  have curve(v:s.carrier):μ i v=surfaceCurvatureScale s.position v/b i:=by
    simpa only [μ,sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal bi 0 v
  by_contra! no
  have localBound(x:s.carrier)(hx:dist (X x) (X (q i))≤5*r):(dist (X x) (X (q i))+δ)*surfaceCurvatureScale s.position x≤2*H:=by
    have reach:‖Z i x‖≤5*T:=by
      rw [norm];have d:=mul_le_mul_of_nonneg_left hx bi.le
      have eq:b i*(5*r)=5*T:=by dsimp only [r];field_simp [bi.ne']
      exact d.trans_eq eq
    have val:=no x reach
    rw [norm,curve] at val
    have eq:(1+b i*dist (X x) (X (q i)))*(surfaceCurvatureScale s.position x/b i)=(dist (X x) (X (q i))+δ)*surfaceCurvatureScale s.position x:=by dsimp only [δ];field_simp [bi.ne'];ring
    rw [eq] at val
    linarith only [val,le_max_right 1 C,h1]
  have low:=upper dp large (q i) room localBound
  rw [ratio] at low
  have nonneg:0≤L*r^2*(1+Real.log T):=by positivity
  have bad:4*L*r^2*Real.log T≤L*r^2*(1+Real.log T):=(ENNReal.ofReal_le_ofReal_iff nonneg).mp (mass.trans low)
  nlinarith only [bad,mul_pos lp (sq_pos_of_pos rp),mul_le_mul_of_nonneg_left logT (mul_nonneg lp.le (sq_nonneg r))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_growing_window_off_origin_curvature_core_has_arbitrarily_large_regularized_radius_times_curvature_on_a_fixed_normalized_spatial_window
