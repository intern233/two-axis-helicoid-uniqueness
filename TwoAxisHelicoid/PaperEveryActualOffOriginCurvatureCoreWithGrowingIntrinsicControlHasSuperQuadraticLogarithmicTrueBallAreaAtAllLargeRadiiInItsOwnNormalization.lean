import TwoAxisHelicoid.PaperEveryRemoteCurvatureControlledOriginalCenterForcesArbitrarilyLargeLogarithmicAreaInItsOwnTrueIntrinsicBallAtEveryEligibleIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Filter Metric Topology MeasureTheory
open scoped ENNReal Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure

/-- In the units of one fixed remote curvature core sequence, the normalized
intrinsic area divided by T² log T eventually exceeds every constant at every
sufficiently large T. The original sequence and the exact center are retained. -/
theorem every_off_origin_curvature_core_with_growing_intrinsic_control_has_super_quadratic_logarithmic_concentration_in_true_balls_of_its_own_curvature_normalization
    (s:PaperSurface){ι:Type*}{l:Filter ι}{a c:ι→ℝ}(ap:∀i,0<a i)(cp:∀i,0<c i)
    (shr:Tendsto a l (𝓝 0))(grow:Tendsto c l atTop)(q:ι→s.carrier){z:E3}(nz:z≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto (fun i=>W i (q i)) l (𝓝 z) →
    (∀ᶠ i in l,κ i (q i)=c i) →
    (∀M>0,∀ᶠ i in l,∀w:s.carrier,HasShortPhysicalPath (W i) (q i) w (M/c i)→κ i w≤2*c i) →
    let b:=fun i=>a i*c i
    ∀K>0,∀ᶠ T:ℝ in atTop,∀ᶠ i in l,
      ENNReal.ofReal (K*(T/b i)^2*Real.log T) ≤ s.physicalRiemannianArea
        {w|riemannianEDistOf s.physicalInducedMetric (q i) w < ENNReal.ofReal (T/b i)} := by
  intro X W κ loc equal control b K kp
  let H:=7*Real.exp 1+7
  have hp:0<H:=by dsimp only [H];positivity
  let K':=2*H^2*K
  have k'p:0<K':=by dsimp only [K'];positivity
  obtain ⟨M,mp,B,bp,D,dp,long⟩:=a_remote_original_curvature_core_forces_arbitrarily_large_logarithmic_area_in_its_own_true_intrinsic_ball_at_every_intermediate_scale s k'p
  let t:=fun T:ℝ=>Real.log T-Real.log (H*M)
  have large:Tendsto t atTop atTop:=tendsto_atTop.2 fun T=>by
    filter_upwards [Real.tendsto_log_atTop (eventually_ge_atTop (T+Real.log (H*M)))] with x hx
    change T+Real.log (H*M)≤Real.log x at hx;dsimp only [t];linarith only [hx]
  filter_upwards [large long,Real.tendsto_log_atTop (eventually_ge_atTop (2*Real.log (H*M))),eventually_gt_atTop (0:ℝ)] with T mass longT Tp
  have logT:Real.log T≤2*t T:=by change 2*Real.log (H*M)≤Real.log T at longT;dsimp only [t];linarith only [longT]
  have rlim:Tendsto (fun i=>a i*B+(D*T/H)/c i) l (𝓝 0):=by
    simpa only [zero_mul,add_zero] using (shr.mul_const B).add (tendsto_const_nhds.div_atTop grow)
  have clearance:∀ᶠ i in l,a i*B+(D*T/H)/c i<‖W i (q i)‖ := rlim.eventually_lt loc.norm (norm_pos_iff.mpr nz)
  filter_upwards [clearance,equal,control M mp] with i room atq cap
  have ai:=ap i
  have ci:=cp i
  have bi:0<b i:=mul_pos ai ci
  have cur(v:s.carrier):κ i v=surfaceCurvatureScale s.position v/a i:=by
    simpa only [κ,sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ai 0 v
  have orig:surfaceCurvatureScale s.position (q i)=b i := by
    rw [cur] at atq
    change _=a i*c i
    linarith only [(div_eq_iff ai.ne').mp atq,mul_comm (c i) (a i)]
  let r:=M/b i
  let R:=Real.exp (Real.log r+t T)
  have rp:0<r:=div_pos mp bi
  have HM:0<H*M:=mul_pos hp mp
  have fe:Real.exp (t T)=T/(H*M):=by dsimp only [t];rw [Real.exp_sub,Real.exp_log Tp,Real.exp_log HM]
  have outer:R=(T/b i)/H:=by
    dsimp only [R];rw [Real.exp_add,Real.exp_log rp,fe];dsimp only [r];field_simp [bi.ne',mp.ne',hp.ne']
  have far:B+D*R≤‖X (q i)‖:=by
    change a i*B+(D*T/H)/c i<‖a i • X (q i)‖ at room
    rw [norm_smul,Real.norm_of_nonneg ai.le] at room
    apply (mul_le_mul_iff_right₀ ai).mp
    rw [outer]
    have eq:(B+D*((T/b i)/H))*a i=a i*B+(D*T/H)/c i:=by dsimp only [b];field_simp [ai.ne',ci.ne',hp.ne']
    rw [mul_comm (a i) (B+D*(T/b i/H)),eq]
    exact room.le
  have good(v:s.carrier)(path:HasShortPhysicalPath X (q i) v r):surfaceCurvatureScale s.position v≤2*b i:=by
    have lift:=path.of_dist_scale ai (X:=W i) (fun v w=>by simp only [W,dist_smul₀,Real.norm_of_nonneg ai.le])
    have eq:a i*r=M/c i:=by dsimp only [r,b];field_simp [ai.ne',ci.ne']
    rw [eq] at lift
    have val:=cap v lift
    rw [cur] at val
    have bound:surfaceCurvatureScale s.position v≤2*c i*a i:=(div_le_iff₀ ai).mp val
    dsimp only [b]
    nlinarith only [bound]
  have get:=mass (q i)
  dsimp only at get
  rw [orig] at get
  have lower:=get bi far good
  have rad:H*R=T/b i:=by rw [outer];field_simp [hp.ne']
  change ENNReal.ofReal (K'*R^2*t T) ≤ s.physicalRiemannianArea {w|riemannianEDistOf s.physicalInducedMetric (q i) w<ENNReal.ofReal (H*R)} at lower
  rw [rad] at lower
  refine (ENNReal.ofReal_le_ofReal ?_).trans lower
  have coeff:K'*R^2=2*(K*(T/b i)^2):=by dsimp only [K'];rw [outer];field_simp [hp.ne']
  rw [coeff]
  nlinarith only [mul_le_mul_of_nonneg_left logT (mul_nonneg kp.le (sq_nonneg (T/b i)))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_off_origin_curvature_core_with_growing_intrinsic_control_has_super_quadratic_logarithmic_concentration_in_true_balls_of_its_own_curvature_normalization
