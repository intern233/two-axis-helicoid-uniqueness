import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.FiniteExponentialImmersionMetric
import TwoAxisHelicoid.PolarLocalDiffeomorph
import TwoAxisHelicoid.PolarLocalCurvature
import TwoAxisHelicoid.RadialExtensionJacobi
import TwoAxisHelicoid.GaussianCurvatureCoordinates

/-!
CM I §II.1, Package B1 (Corollary II.1.34): the exponential polar sector
chart `t + s i ↦ exp_y ((r₁ + t) e^{i (θ₁ + s)})` about a point `y` of a
nonpositively curved surface, on a compact intrinsic ball.

No completeness and no injectivity of the exponential map are assumed.
The chart is a local diffeomorphism on an open band `W ⊇ {0 ≤ t ≤ R}`; its
pullback metric is `dt² + J² ds²` for a globally smooth positive `J` that
equals the actual polar Jacobi density on `W`. On `W`, the coefficient
curvature of `dt² + J² ds²` is the actual Gaussian curvature at the image
point, `J` is convex in `t`, and the level circles satisfy
`J ≤ (r₁ + t) ∂ₜJ` (CM I l.1175: `k_g ≥ 1/r` on `∂B_r(y)`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Planar lemmas -/

/-- A smooth positive extension of a function that is smooth and positive on
the vertical band `α - δ < re < β + δ`; it agrees on `α - δ/2 < re < β + δ/2`. -/
theorem almost_flat_scale_band_extension {J₀ : ℂ → ℝ} {α β δ : ℝ}
    (positiveδ : 0<δ) (ordered : α≤β)
    (smooth : ContDiffOn ℝ ∞ J₀ {z : ℂ | α-δ<z.re ∧ z.re<β+δ})
    (positive : ∀ z : ℂ,α-δ<z.re → z.re<β+δ → 0<J₀ z) :
    ∃ J : ℂ → ℝ,ContDiff ℝ ∞ J ∧ (∀ z,0<J z) ∧
      ∀ z : ℂ,α-δ/2<z.re → z.re<β+δ/2 → J z=J₀ z := by
  let χ : ContDiffBump ((α+β)/2) := ⟨(β-α)/2+δ/2,(β-α)/2+3*δ/4,by linarith,by linarith⟩
  let J : ℂ → ℝ := fun z => χ z.re*J₀ z+(1-χ z.re)
  have openBand : IsOpen {z : ℂ | α-δ<z.re ∧ z.re<β+δ} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have band (t : ℝ) (ht : t∈tsupport χ) : α-δ<t ∧ t<β+δ := by
    rw [χ.tsupport_eq,mem_closedBall,Real.dist_eq,abs_le] at ht
    have hout : χ.rOut=(β-α)/2+3*δ/4 := rfl
    rw [hout] at ht
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨J,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    have hχ : ContDiffAt ℝ ∞ (fun w : ℂ => χ w.re) z :=
      (χ.contDiff.comp Complex.reCLM.contDiff).contDiffAt
    by_cases member : z.re∈tsupport χ
    · have hz := band z.re member
      have hJ₀ : ContDiffAt ℝ ∞ J₀ z := smooth.contDiffAt (openBand.mem_nhds hz)
      exact (hχ.mul hJ₀).add (contDiffAt_const.sub hχ)
    · have zero : ∀ᶠ t in 𝓝 z.re,χ t=0 := notMem_tsupport_iff_eventuallyEq.mp member
      have near : ∀ᶠ w in 𝓝 z,χ w.re=0 := (Complex.continuous_re.tendsto z).eventually zero
      apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [near] with w hw
      simp only [J,hw,zero_mul,sub_zero,zero_add]
  · intro z
    by_cases zero : χ z.re=0
    · simp only [J,zero,zero_mul,sub_zero,zero_add,zero_lt_one]
    · have support : z.re∈Function.support χ := zero
      have hz := band z.re (subset_tsupport _ support)
      have posχ : 0<χ z.re := lt_of_le_of_ne χ.nonneg (Ne.symm zero)
      have rest : 0≤1-χ z.re := sub_nonneg.mpr χ.le_one
      exact add_pos_of_pos_of_nonneg (mul_pos posχ (positive z hz.1 hz.2)) rest
  · intro z lower upper
    have one : χ z.re=1 := by
      apply χ.one_of_mem_closedBall
      have hin : χ.rIn=(β-α)/2+δ/2 := rfl
      rw [mem_closedBall,Real.dist_eq,abs_le,hin]
      constructor <;> linarith
    simp only [J,one,one_mul,sub_self,add_zero]

/-- The signed polar density of coefficients that are smooth and positive on a
disk is smooth on the corresponding band of signed radii. -/
theorem almost_flat_scale_density_contDiffOn {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {ρ : ℝ}
    (smooth : ContDiffOn ℝ ∞ b (ball (0:ℂ) ρ))
    (positive : ∀ z∈ball (0:ℂ) ρ,∀ v,v≠0 → 0<b z v v) :
    ContDiffOn ℝ ∞ (signedPolarDensity b) {w : ℂ | |w.re|<ρ} := by
  let : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  intro w hw
  have inside : polarCartesian w∈ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,polarCartesian_norm]
    exact hw
  have hb : ContDiffAt ℝ ∞ b (polarCartesian w) := smooth.contDiffAt (isOpen_ball.mem_nhds inside)
  have value : ContDiffAt ℝ ∞
      (fun z => b (polarCartesian z) (polarTransverse z) (polarTransverse z)) w :=
    ((hb.comp w polarCartesian_smooth.contDiffAt).clm_apply
      polarTransverse_smooth.contDiffAt).clm_apply polarTransverse_smooth.contDiffAt
  have factor : ContDiffAt ℝ ∞ (polarAngularFactor b) w :=
    value.sqrt (ne_of_gt (positive _ inside _ (polarTransverse_nonzero w)))
  exact (Complex.reCLM.contDiff.contDiffAt.mul factor).contDiffWithinAt

/-- Positivity of the signed polar density at positive radius inside the disk. -/
theorem almost_flat_scale_density_positive {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {ρ : ℝ}
    (positive : ∀ z∈ball (0:ℂ) ρ,∀ v,v≠0 → 0<b z v v)
    {z : ℂ} (radius : 0<z.re) (small : z.re<ρ) : 0<signedPolarDensity b z := by
  have point : polarCartesian z∈ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,polarCartesian_norm,abs_of_pos radius]
    exact small
  exact mul_pos radius (Real.sqrt_pos.mpr (positive _ point _ (polarTransverse_nonzero z)))

/-- The polar pullback is diagonal at every polar point inside the disk where
the coefficients are symmetric, positive and satisfy Gauss' radial identity. -/
theorem almost_flat_scale_polar_pullback_pointwise {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {ρ : ℝ}
    (positiveρ : 0<ρ)
    (symmetric : ∀ z∈ball (0:ℂ) ρ,∀ u v,b z u v=b z v u)
    (positive : ∀ z∈ball (0:ℂ) ρ,∀ v,v≠0 → 0<b z v v)
    (gauss : ∀ z∈ball (0:ℂ) ρ,∀ v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {w : ℂ} (inside : |w.re|<ρ) :
    polarMetricPullback b w=polarDiagonalBilinear (signedPolarDensity b) w := by
  classical
  let c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z => if z∈ball (0:ℂ) ρ then b z else innerSL ℝ
  have inBall (z : ℂ) (hz : z∈ball (0:ℂ) ρ) : c z=b z := ite_eq_left hz
  have outBall (z : ℂ) (hz : z∉ball (0:ℂ) ρ) : c z=innerSL ℝ := ite_eq_right hz
  have symmetricC (z u v : ℂ) : c z u v=c z v u := by
    by_cases hz : z∈ball (0:ℂ) ρ
    · rw [inBall z hz]
      exact symmetric z hz u v
    · rw [outBall z hz,innerSL_apply_apply,innerSL_apply_apply]
      exact real_inner_comm v u
  have positiveC (z v : ℂ) (hv : v≠0) : 0<c z v v := by
    by_cases hz : z∈ball (0:ℂ) ρ
    · rw [inBall z hz]
      exact positive z hz v hv
    · rw [outBall z hz,innerSL_apply_apply]
      exact real_inner_self_pos.mpr hv
  have gaussC (z v : ℂ) : c z z v=inner ℝ z v := by
    by_cases hz : z∈ball (0:ℂ) ρ
    · rw [inBall z hz]
      exact gauss z hz v
    · rw [outBall z hz,innerSL_apply_apply]
  have originC (u v : ℂ) : c 0 u v=inner ℝ u v := by
    rw [inBall 0 (mem_ball_self positiveρ)]
    exact origin u v
  have point : polarCartesian w∈ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,polarCartesian_norm]
    exact inside
  have diagonal := polarMetricPullback_eq_diagonal symmetricC positiveC gaussC originC w
  have metricSame : polarMetricPullback c w=polarMetricPullback b w := by
    simp only [polarMetricPullback,inBall _ point]
  have densitySame : signedPolarDensity c w=signedPolarDensity b w := by
    simp only [signedPolarDensity,polarAngularFactor,inBall _ point]
  rw [←metricSame,diagonal]
  simp only [polarDiagonalBilinear,densitySame]

/-- A convex ray function vanishing at the origin lies below its tangent
slope: `f r ≤ r f' r`. -/
theorem almost_flat_scale_convex_ray {f f' f'' : ℝ → ℝ} {r : ℝ} (positiveR : 0<r)
    (first : ∀ t∈Icc 0 r,HasDerivAt f (f' t) t)
    (second : ∀ t∈Icc 0 r,HasDerivAt f' (f'' t) t)
    (convex : ∀ t∈Ioo 0 r,0≤f'' t) (zero : f 0=0) : f r≤r*f' r := by
  let h : ℝ → ℝ := fun t => t*f' t-f t
  have derivative (t : ℝ) (ht : t∈Icc 0 r) : HasDerivAt h (t*f'' t) t := by
    have difference := ((hasDerivAt_id t).mul (second t ht)).sub (first t ht)
    exact difference.congr_deriv (by simp only [id_eq]; ring)
  have monotone : MonotoneOn h (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · intro t ht
      exact (derivative t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (derivative t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(derivative t (Ioo_subset_Icc_self ht)).deriv]
      exact mul_nonneg ht.1.le (convex t ht)
  have compare := monotone ⟨le_rfl,positiveR.le⟩ ⟨positiveR.le,le_rfl⟩ positiveR.le
  simp only [h,zero_mul,zero,sub_zero] at compare
  linarith

/-! ### The polar sector chart -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The exponential polar point `exp_y (r e^{iθ})`. CM I Cor II.1.34 uses the
curve `θ ↦ almostFlatScalePolarPoint g y r₁ θ` in `∂B_{r₁}(y)`. -/
def almostFlatScalePolarPoint (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) (r θ : ℝ) : M :=
  framedExpMap g y (polarCartesian (polarParameterCLM (r,θ)))

/-- The angular Jacobi density of the exponential polar coordinates about `y`
(`re` is the radius, `im` the angle). -/
def almostFlatScalePolarDensity (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) (z : ℂ) : ℝ :=
  signedPolarDensity (hadamardMetricCoefficients g y) z

/-- The sector chart `t + s i ↦ exp_y ((r₁ + t) e^{i (θ₁ + s)})`. -/
def almostFlatScalePolarChart (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M)
    (r₁ θ₁ : ℝ) (z : ℂ) : M :=
  almostFlatScalePolarPoint g y (r₁+z.re) (θ₁+z.im)

theorem almost_flat_scale_chart_shift (r₁ θ₁ : ℝ) (z : ℂ) :
    polarParameterCLM (r₁+z.re,θ₁+z.im)=z+((r₁:ℂ)+(θ₁:ℂ)*I) := by
  rw [polarParameterCLM_apply]
  apply Complex.ext <;> simp <;> ring

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
theorem almostFlatScalePolarChart_eq (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M)
    (r₁ θ₁ : ℝ) :
    almostFlatScalePolarChart g y r₁ θ₁=
      fun z => (framedExpMap g y ∘ polarCartesian) (z+((r₁:ℂ)+(θ₁:ℂ)*I)) := by
  funext z
  simp only [almostFlatScalePolarChart,almostFlatScalePolarPoint,Function.comp_apply,
    almost_flat_scale_chart_shift]

omit [SigmaCompactSpace M] in
/-- The polar pullback of the actual finite exponential map is diagonal at
every polar point of the finite domain. -/
theorem almost_flat_scale_exp_polar_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ : ℝ} (positiveρ : 0<ρ)
    (domain : ∀ z∈ball (0:ℂ) ρ,normalFrame g y z∈expDomain g y)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {w : ℂ} (inside : |w.re|<ρ) :
    pullbackMetricCoefficients g (framedExpMap g y ∘ polarCartesian) w=
      polarDiagonalBilinear (almostFlatScalePolarDensity g y) w := by
  have data := finite_exponential_metric_data g y isOpen_ball domain nonpositive
  have point : polarCartesian w∈ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,polarCartesian_norm]
    exact inside
  have chain : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g y ∘ polarCartesian) w=
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g y) (polarCartesian w)).comp
        (fderiv ℝ polarCartesian w) := by
    rw [mfderiv_comp w ((contMDiffAt_framedExpMap g y (domain _ point)).mdifferentiableAt
      (by simp)) ((polarCartesian_smooth.contMDiff).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    rfl
  have pullback : pullbackMetricCoefficients g (framedExpMap g y ∘ polarCartesian) w=
      polarMetricPullback (hadamardMetricCoefficients g y) w := by
    ext u v
    rw [pullbackMetricCoefficients_apply,chain]
    rfl
  rw [pullback]
  exact almost_flat_scale_polar_pullback_pointwise positiveρ data.2.1 data.2.2.1
    data.2.2.2.1 (hadamard_metric_at_origin g y) inside

omit [SigmaCompactSpace M] in
/-- Exponential polar coordinates are a local diffeomorphism at every polar
point of the finite domain off the radius-zero axis. -/
theorem almost_flat_scale_exp_polar_local
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ : ℝ}
    (domain : ∀ z∈ball (0:ℂ) ρ,normalFrame g y z∈expDomain g y)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {w : ℂ} (radius : w.re≠0) (inside : |w.re|<ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g y ∘ polarCartesian) w := by
  have data := finite_exponential_metric_data g y isOpen_ball domain nonpositive
  have point : polarCartesian w∈ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,polarCartesian_norm]
    exact inside
  exact (polarCartesian_local_diffeomorph radius).comp (K := 𝓘(ℝ,ℂ)) (P := M)
    (data.2.2.2.2 ⟨polarCartesian w,point⟩)

omit [SigmaCompactSpace M] in
/-- Nonpositive actual curvature makes the finite polar density convex along
every ray of the finite domain. -/
theorem almost_flat_scale_polar_density_convex
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ : ℝ}
    (domain : ∀ z∈ball (0:ℂ) ρ,normalFrame g y z∈expDomain g y)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {w : ℂ} (radius : 0<w.re) (small : w.re<ρ) :
    0≤radialPartial (radialPartial (almostFlatScalePolarDensity g y)) w := by
  have positiveρ : 0<ρ := radius.trans small
  have data := finite_exponential_metric_data g y isOpen_ball domain nonpositive
  let j := almostFlatScalePolarDensity g y
  have smoothJ : ContDiffOn ℝ ∞ j {z : ℂ | |z.re|<ρ} :=
    almost_flat_scale_density_contDiffOn data.1 data.2.2.1
  let δ := min w.re (ρ-w.re)
  have positiveδ : 0<δ := lt_min radius (by linarith)
  have δleft : δ≤w.re := min_le_left _ _
  have δright : δ≤ρ-w.re := min_le_right _ _
  obtain ⟨k,smoothK,positiveK,same⟩ := almost_flat_scale_band_extension (J₀ := j)
    (α := w.re) (β := w.re) positiveδ le_rfl
    (smoothJ.mono (fun z hz => show |z.re|<ρ by
      rw [abs_lt]
      constructor <;> linarith [hz.1,hz.2]))
    (fun z lower upper => almost_flat_scale_density_positive data.2.2.1
      (by linarith) (by linarith))
  have openInner : IsOpen {z : ℂ | w.re-δ/2<z.re ∧ z.re<w.re+δ/2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have germ : k=ᶠ[𝓝 w] j := by
    filter_upwards [openInner.mem_nhds (show w.re-δ/2<w.re ∧ w.re<w.re+δ/2 by
      constructor <;> linarith)] with z hz
    exact same z hz.1 hz.2
  have openBand : IsOpen {z : ℂ | |z.re|<ρ} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have bandW : |w.re|<ρ := by rw [abs_of_pos radius]; exact small
  have metricGerm : polarDiagonalBilinear k=ᶠ[𝓝 w]
      pullbackMetricCoefficients g (framedExpMap g y ∘ polarCartesian) := by
    filter_upwards [germ,openBand.mem_nhds bandW] with z hz hband
    rw [almost_flat_scale_exp_polar_pullback g y positiveρ domain nonpositive hband]
    simp only [polarDiagonalBilinear,hz]
    rfl
  have localP := almost_flat_scale_exp_polar_local g y domain nonpositive radius.ne' bandW
  have identity := polar_diagonal_curvature_density (smoothK.of_le (by simp)) positiveK w
  rw [coefficientSectional_germ metricGerm,local_diffeomorph_gaussian_curvature g localP]
    at identity
  have sign : surfaceGaussianCurvature g ((framedExpMap g y ∘ polarCartesian) w)≤0 := by
    unfold surfaceGaussianCurvature
    rw [rm04_eq_inner_riem,g.symm]
    exact nonpositive _ _ _
  have second : radialPartial (radialPartial k) w=radialPartial (radialPartial j) w :=
    (radialPartial_congr_germ (radialPartial_congr_germ germ)).self_of_nhds
  have unfolded : radialPartial (radialPartial k) w=fderiv ℝ (fun z => fderiv ℝ k z 1) w 1 := rfl
  have product := mul_nonpos_of_nonpos_of_nonneg sign (positiveK w).le
  rw [identity,←unfolded,second] at product
  linarith

omit [SigmaCompactSpace M] in
/-- The level circles of the finite exponential polar coordinates have
geodesic curvature at least `1/r` (CM I l.1175): `J ≤ r ∂ᵣJ`. -/
theorem almost_flat_scale_polar_geodesic_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ : ℝ}
    (domain : ∀ z∈ball (0:ℂ) ρ,normalFrame g y z∈expDomain g y)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {r : ℝ} (radius : 0<r) (small : r<ρ) (θ : ℝ) :
    almostFlatScalePolarDensity g y (polarParameterCLM (r,θ))≤
      r*radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r,θ)) := by
  have data := finite_exponential_metric_data g y isOpen_ball domain nonpositive
  let j := almostFlatScalePolarDensity g y
  have smoothJ : ContDiffOn ℝ ∞ j {z : ℂ | |z.re|<ρ} :=
    almost_flat_scale_density_contDiffOn data.1 data.2.2.1
  have openBand : IsOpen {z : ℂ | |z.re|<ρ} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have line (t : ℝ) : ((t:ℂ)+(θ:ℂ)*I).re=t := by simp
  have atLine (t : ℝ) (ht : t∈Icc 0 r) : ((t:ℂ)+(θ:ℂ)*I)∈{z : ℂ | |z.re|<ρ} := by
    show |((t:ℂ)+(θ:ℂ)*I).re|<ρ
    rw [line,abs_of_nonneg ht.1]
    linarith [ht.2]
  have contJ (t : ℝ) (ht : t∈Icc 0 r) : ContDiffAt ℝ ∞ j ((t:ℂ)+(θ:ℂ)*I) :=
    smoothJ.contDiffAt (openBand.mem_nhds (atLine t ht))
  have contDJ (t : ℝ) (ht : t∈Icc 0 r) : ContDiffAt ℝ 1 (radialPartial j) ((t:ℂ)+(θ:ℂ)*I) :=
    ((contJ t ht).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have slice {k : ℂ → ℝ} {t : ℝ} (hk : DifferentiableAt ℝ k ((t:ℂ)+(θ:ℂ)*I)) :
      HasDerivAt (fun s : ℝ => k ((s:ℂ)+(θ:ℂ)*I)) (radialPartial k ((t:ℂ)+(θ:ℂ)*I)) t := by
    have h := hk.hasFDerivAt.comp_hasDerivAt t
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.add_const ((θ:ℂ)*I))
    simpa [radialPartial,Function.comp_def] using h
  have bound := almost_flat_scale_convex_ray (f := fun s : ℝ => j ((s:ℂ)+(θ:ℂ)*I))
    (f' := fun s : ℝ => radialPartial j ((s:ℂ)+(θ:ℂ)*I))
    (f'' := fun s : ℝ => radialPartial (radialPartial j) ((s:ℂ)+(θ:ℂ)*I)) radius
    (fun t ht => slice ((contJ t ht).differentiableAt (by simp)))
    (fun t ht => slice ((contDJ t ht).differentiableAt (by simp)))
    (fun t ht => almost_flat_scale_polar_density_convex g y domain nonpositive
      (by rw [line]; exact ht.1) (by rw [line]; linarith [ht.2]))
    (by simp only [ofReal_zero,zero_add]; exact signedPolarDensity_axis _ θ)
  simpa only [polarParameterCLM_apply] using bound

/-- The data of the polar sector chart about `y`, at base radius `r₁`, base
angle `θ₁` and depth `R`. The chart is `almostFlatScalePolarChart g y r₁ θ₁`. -/
structure AlmostFlatScalePolarChartData (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M)
    (r₁ θ₁ R : ℝ) (W : Set ℂ) (J : ℂ → ℝ) : Prop where
  openW : IsOpen W
  band : ∀ z : ℂ,0≤z.re → z.re≤R → z∈W
  radius : ∀ z∈W,r₁/2<r₁+z.re ∧ r₁+z.re<2*r₁+R
  smoothJ : ContDiff ℝ ∞ J
  positiveJ : ∀ z,0<J z
  diffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatScalePolarChart g y r₁ θ₁) W
  metric : ∀ z∈W,pullbackMetricCoefficients g (almostFlatScalePolarChart g y r₁ θ₁) z=
    polarDiagonalBilinear J z
  density : ∀ z∈W,J z=almostFlatScalePolarDensity g y (polarParameterCLM (r₁+z.re,θ₁+z.im))
  radial : ∀ z∈W,radialPartial J z=
    radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁+z.re,θ₁+z.im))
  curvature : ∀ z∈W,coefficientSectional (polarDiagonalBilinear J) z 1 I=
    surfaceGaussianCurvature g (almostFlatScalePolarChart g y r₁ θ₁ z)
  convex : ∀ z∈W,0≤radialPartial (radialPartial J) z
  geodesic : ∀ z∈W,J z≤(r₁+z.re)*radialPartial J z
  distance : ∀ z∈W,riemannianEDistOf g y (almostFlatScalePolarChart g y r₁ θ₁ z)≤
    ENNReal.ofReal (r₁+z.re)

/-- **The polar sector chart (Package B1).** A compact intrinsic ball of radius
`2 r₁ + R` about `y` on a nonpositively curved surface gives the polar sector
chart about `y` with all its metric data on an open band containing
`{0 ≤ re ≤ R}`. No injectivity or completeness is assumed. -/
theorem almost_flat_scale_polar_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (y : M) {r₁ R : ℝ} (positiveR₁ : 0<r₁) (nonnegativeR : 0≤R) (θ₁ : ℝ)
    (compact : IsCompact {x | riemannianEDistOf g y x≤ENNReal.ofReal (2*r₁+R)}) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ),AlmostFlatScalePolarChartData g y r₁ θ₁ R W J := by
  let ρ := 2*r₁+R
  have hρ : ρ=2*r₁+R := rfl
  have positiveρ : 0<ρ := by positivity
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) ρ) : normalFrame g y z∈expDomain g y :=
    framed_exp_domain_of_compact_distance_ball g y compact hz
  have data := finite_exponential_metric_data g y isOpen_ball domain nonpositive
  let j := almostFlatScalePolarDensity g y
  let a : ℂ := (r₁:ℂ)+(θ₁:ℂ)*I
  have shiftRe (z : ℂ) : (z+a).re=r₁+z.re := by simp [a]; ring
  have smoothJ : ContDiffOn ℝ ∞ j {z : ℂ | |z.re|<ρ} :=
    almost_flat_scale_density_contDiffOn data.1 data.2.2.1
  have openBand : IsOpen {z : ℂ | |z.re|<ρ} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  -- the shifted density on the band `-r₁ < re < R + r₁`
  have smoothShift : ContDiffOn ℝ ∞ (fun z => j (z+a))
      {z : ℂ | -(r₁/2)-r₁/2<z.re ∧ z.re<(R+r₁/2)+r₁/2} := by
    apply smoothJ.comp (contDiff_id.add contDiff_const).contDiffOn
    intro z hz
    show |(z+a).re|<ρ
    rw [shiftRe,abs_lt]
    constructor <;> linarith [hz.1,hz.2,hρ]
  obtain ⟨J,smoothJJ,positiveJJ,same⟩ := almost_flat_scale_band_extension
    (J₀ := fun z => j (z+a)) (α := -(r₁/2)) (β := R+r₁/2) (δ := r₁/2) (by positivity)
    (by linarith) smoothShift
    (fun z lower upper => almost_flat_scale_density_positive data.2.2.1
      (by rw [shiftRe]; linarith) (by rw [shiftRe]; linarith))
  let W : Set ℂ := {z : ℂ | -(r₁/2)<z.re ∧ z.re<R+r₁/2}
  have openW : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have openInner : IsOpen {z : ℂ | -(r₁/2)-(r₁/2)/2<z.re ∧ z.re<(R+r₁/2)+(r₁/2)/2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have germ (z : ℂ) (hz : z∈W) : J=ᶠ[𝓝 z] fun w => j (w+a) := by
    filter_upwards [openInner.mem_nhds (show -(r₁/2)-(r₁/2)/2<z.re ∧ z.re<(R+r₁/2)+(r₁/2)/2 by
      constructor <;> linarith [hz.1,hz.2])] with w hw
    exact same w hw.1 hw.2
  have radiusW (z : ℂ) (hz : z∈W) : r₁/2<r₁+z.re ∧ r₁+z.re<2*r₁+R := by
    constructor <;> linarith [hz.1,hz.2]
  have bandPoint (z : ℂ) (hz : z∈W) : |(z+a).re|<ρ := by
    rw [shiftRe,abs_of_pos (by linarith [(radiusW z hz).1]),hρ]
    exact (radiusW z hz).2
  have chartEq := almostFlatScalePolarChart_eq g y r₁ θ₁
  have pointEq (z : ℂ) : polarParameterCLM (r₁+z.re,θ₁+z.im)=z+a :=
    almost_flat_scale_chart_shift r₁ θ₁ z
  -- translation
  have translateDiff (z : ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun w : ℂ => w+a) z := by
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
      (fun w : ℂ => w+a) (contDiff_id.add contDiff_const).contMDiff z
      (ContinuousLinearEquiv.refl ℝ ℂ)
    have derivative := ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun w : ℂ => w+a)).contMDiff.mdifferentiable
      (by simp) z).hasMFDerivAt
    have hT : HasFDerivAt (fun x : ℂ => id x+a) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).add_const a
    rw [mfderiv_eq_fderiv,hT.fderiv] at derivative
    exact derivative
  have localChart (z : ℂ) (hz : z∈W) :
      IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatScalePolarChart g y r₁ θ₁) z := by
    rw [chartEq]
    have composite := (translateDiff z).comp (K := 𝓘(ℝ,ℂ)) (P := M)
      (almost_flat_scale_exp_polar_local g y domain nonpositive
        (by rw [shiftRe]; linarith [(radiusW z hz).1]) (bandPoint z hz))
    exact composite
  have metricW (z : ℂ) (hz : z∈W) :
      pullbackMetricCoefficients g (almostFlatScalePolarChart g y r₁ θ₁) z=
        polarDiagonalBilinear J z := by
    have point : polarCartesian (z+a)∈ball (0:ℂ) ρ := by
      rw [mem_ball_zero_iff,polarCartesian_norm]
      exact bandPoint z hz
    have expDiff : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g y ∘ polarCartesian) (z+a) :=
      ((contMDiffAt_framedExpMap g y (domain _ point)).mdifferentiableAt (by simp)).comp
        (z+a) ((polarCartesian_smooth.contMDiff).mdifferentiableAt (by simp))
    have translate : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun w : ℂ => w+a) z :=
      mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.add_const a)
    have chain := mfderiv_comp (f := fun w : ℂ => w+a)
      (g := framedExpMap g y ∘ polarCartesian) z expDiff translate
    have linear : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun w : ℂ => w+a) z : ℂ →L[ℝ] ℂ)=
        ContinuousLinearMap.id ℝ ℂ := by
      rw [mfderiv_eq_fderiv]
      have hT : HasFDerivAt (fun w : ℂ => w+a) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).add_const a
      exact hT.fderiv
    rw [linear] at chain
    have pullback : pullbackMetricCoefficients g (almostFlatScalePolarChart g y r₁ θ₁) z=
        pullbackMetricCoefficients g (framedExpMap g y ∘ polarCartesian) (z+a) := by
      rw [chartEq]
      ext u v
      simp only [pullbackMetricCoefficients_apply]
      change g.inner ((framedExpMap g y ∘ polarCartesian) (z+a))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((framedExpMap g y ∘ polarCartesian) ∘ fun w : ℂ => w+a) z u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((framedExpMap g y ∘ polarCartesian) ∘ fun w : ℂ => w+a) z v)=_
      rw [chain]
      rfl
    rw [pullback,almost_flat_scale_exp_polar_pullback g y positiveρ domain nonpositive
      (bandPoint z hz)]
    have value : J z=j (z+a) := (germ z hz).self_of_nhds
    simp only [polarDiagonalBilinear,value]
    rfl
  have radialW (z : ℂ) (hz : z∈W) : radialPartial J z=radialPartial j (z+a) := by
    have first : radialPartial J z=radialPartial (fun w => j (w+a)) z :=
      (radialPartial_congr_germ (germ z hz)).self_of_nhds
    rw [first]
    unfold radialPartial
    rw [fderiv_comp_add_right]
  have curvatureW (z : ℂ) (hz : z∈W) :
      coefficientSectional (polarDiagonalBilinear J) z 1 I=
        surfaceGaussianCurvature g (almostFlatScalePolarChart g y r₁ θ₁ z) := by
    have metricGerm : polarDiagonalBilinear J=ᶠ[𝓝 z]
        pullbackMetricCoefficients g (almostFlatScalePolarChart g y r₁ θ₁) := by
      filter_upwards [openW.mem_nhds hz] with w hw
      exact (metricW w hw).symm
    rw [coefficientSectional_germ metricGerm]
    exact local_diffeomorph_gaussian_curvature g (localChart z hz)
  have convexW (z : ℂ) (hz : z∈W) : 0≤radialPartial (radialPartial J) z := by
    have identity := polar_diagonal_curvature_density (smoothJJ.of_le (by simp)) positiveJJ z
    rw [curvatureW z hz] at identity
    have sign : surfaceGaussianCurvature g (almostFlatScalePolarChart g y r₁ θ₁ z)≤0 := by
      unfold surfaceGaussianCurvature
      rw [rm04_eq_inner_riem,g.symm]
      exact nonpositive _ _ _
    have unfolded : radialPartial (radialPartial J) z=
        fderiv ℝ (fun w => fderiv ℝ J w 1) z 1 := rfl
    have product := mul_nonpos_of_nonpos_of_nonneg sign (positiveJJ z).le
    rw [identity,←unfolded] at product
    linarith
  refine ⟨W,J,openW,fun z lower upper => ⟨by linarith,by linarith⟩,radiusW,smoothJJ,
    positiveJJ,fun z => localChart z z.property,metricW,?_,?_,curvatureW,convexW,?_,?_⟩
  · intro z hz
    rw [pointEq]
    exact (germ z hz).self_of_nhds
  · intro z hz
    rw [pointEq]
    exact radialW z hz
  · intro z hz
    have value : J z=j (z+a) := (germ z hz).self_of_nhds
    rw [value,radialW z hz]
    have kg := almost_flat_scale_polar_geodesic_curvature g y domain nonpositive
      (show 0<r₁+z.re by linarith [(radiusW z hz).1]) (show r₁+z.re<ρ by
        rw [hρ]; exact (radiusW z hz).2) (θ₁+z.im)
    rw [pointEq] at kg
    exact kg
  · intro z hz
    have point : polarCartesian (z+a)∈ball (0:ℂ) ρ := by
      rw [mem_ball_zero_iff,polarCartesian_norm]
      exact bandPoint z hz
    have bound := finite_exponential_distance_le_norm g y domain point
    rw [polarCartesian_norm,shiftRe,abs_of_pos (by linarith [(radiusW z hz).1])] at bound
    rw [chartEq]
    exact bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_scale_band_extension
#print axioms TwoAxisHelicoid.almost_flat_scale_polar_density_convex
#print axioms TwoAxisHelicoid.almost_flat_scale_polar_geodesic_curvature
#print axioms TwoAxisHelicoid.almost_flat_scale_polar_chart
