import TwoAxisHelicoid.ChartGaussianShapeIdentity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Shape data of a regular immersion chart, in the form used by the
parallel-surface trace lemma and the normal-coordinate theorem.

For a chart `e` with `RegularImmersionChart Y e` and `z ∈ e.target`, with
Euclidean position `P = coordinateToEuclidean ∘ (Y ∘ e.symm)` and unit
normal `N = euclideanUnitChartNormal (Y ∘ e.symm)`:
`P` and `N` are `C^∞` at `z`, `N` is a unit normal, `DN` takes values in
the tangent plane, `⟪DN u, DP v⟫` is symmetric, it is trace free on
conformal pairs when the chart has zero mean curvature at `z`, and `DN`
is bounded by `DP` near `z`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Matrix Filter Set Topology Function
open scoped Topology ContDiff RealInnerProductSpace

theorem tube_coordinate_dot (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a,coordinateToEuclidean b⟫=a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,EuclideanSpace.inner_toLp_toLp,
    star_trivial,dotProduct_comm]

theorem tube_coordinate_injective : Injective coordinateToEuclidean := fun a b h => by
  have := congrArg surfaceCartesianEquiv h
  rwa [surfaceCartesian_toEuclidean,surfaceCartesian_toEuclidean] at this

theorem tube_tangent_cross_contDiffAt {X : ℂ → Fin 3 → ℝ} {z : ℂ} (hX : ContDiffAt ℝ ∞ X z) :
    ContDiffAt ℝ ∞ (surfaceTangentCross X) z := by
  have hd := hX.fderiv_right (m := ∞) (by simp)
  have hh (v : ℂ) (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ X w v j) z :=
    ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp _
      (hd.clm_apply contDiffAt_const)
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp only [surfaceTangentCross,cross_apply] <;>
    exact ((hh _ _).mul (hh _ _)).sub ((hh _ _).mul (hh _ _))

variable {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}

theorem tube_chart_position_hasFDerivAt (hr : RegularImmersionChart Y e) {z : ℂ}
    (hz : z∈e.target) :
    HasFDerivAt (coordinateToEuclidean ∘ (Y ∘ e.symm))
      (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) z)) z :=
  coordinateToEuclidean.hasFDerivAt.comp z (((hr z hz).1.differentiableAt (by simp)).hasFDerivAt)

theorem tube_chart_position_fderiv (hr : RegularImmersionChart Y e) {z : ℂ} (hz : z∈e.target) :
    fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z=
      coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) z) :=
  (tube_chart_position_hasFDerivAt hr hz).fderiv

theorem tube_chart_position_contDiffAt (hr : RegularImmersionChart Y e) {z : ℂ}
    (hz : z∈e.target) : ContDiffAt ℝ ∞ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z :=
  coordinateToEuclidean.contDiff.contDiffAt.comp z (hr z hz).1

theorem tube_chart_position_injective (hr : RegularImmersionChart Y e) {z : ℂ}
    (hz : z∈e.target) : Injective (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z) := by
  rw [tube_chart_position_fderiv hr hz]
  exact tube_coordinate_injective.comp (hr z hz).2

theorem tube_chart_normal_contDiffAt (hr : RegularImmersionChart Y e) {z : ℂ}
    (hz : z∈e.target) : ContDiffAt ℝ ∞ (euclideanUnitChartNormal (Y ∘ e.symm)) z := by
  have hc := coordinateToEuclidean.contDiff.contDiffAt.comp z
    (tube_tangent_cross_contDiffAt (hr z hz).1)
  have ne : coordinateToEuclidean (surfaceTangentCross (Y ∘ e.symm) z)≠0 := fun h =>
    surfaceTangentCross_ne_zero_of_injective (hr z hz).2 <|
      surfaceCartesianEquiv.symm.injective (h.trans coordinateToEuclidean.map_zero.symm)
  exact ((hc.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul hc

theorem tube_chart_normal_unit (hr : RegularImmersionChart Y e) {z : ℂ} (hz : z∈e.target) :
    ‖euclideanUnitChartNormal (Y ∘ e.symm) z‖=1 :=
  euclideanUnitChartNormal_unit (hr z hz).2

theorem tube_chart_normal_tangent (hr : RegularImmersionChart Y e) {z : ℂ} (hz : z∈e.target)
    (v : ℂ) :
    ⟪euclideanUnitChartNormal (Y ∘ e.symm) z,fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z v⟫=0 := by
  rw [tube_chart_position_fderiv hr hz,real_inner_comm]
  exact (chartEuclideanTangent_iff_unitNormal (hr z hz).2 _).mp ⟨v,rfl⟩

theorem tube_chart_normal_derivative_tangent (hr : RegularImmersionChart Y e) {z : ℂ}
    (hz : z∈e.target) (u : ℂ) :
    ∃ u',fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u'=
      fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z u := by
  obtain ⟨u',hu'⟩ := euclidean_normal_derivative_is_tangent hr hz u
  refine ⟨u',?_⟩
  rw [tube_chart_position_fderiv hr hz]
  exact hu'

theorem tube_chart_shape_symmetric (hr : RegularImmersionChart Y e) {z : ℂ} (hz : z∈e.target)
    (u v : ℂ) :
    ⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z u,
        fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z v⟫=
      ⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z v,
        fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u⟫ := by
  have w1 := chart_second_fundamental_weingarten_identity hr hz u v
  have w2 := chart_second_fundamental_weingarten_identity hr hz v u
  have sym : chartScalarSecondFundamentalForm (Y ∘ e.symm) z u v=
      chartScalarSecondFundamentalForm (Y ∘ e.symm) z v u := by
    unfold chartScalarSecondFundamentalForm
    rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
    exact congrArg (fun a => a ⬝ᵥ _) (((hr z hz).1.isSymmSndFDerivAt (by simp)) u v)
  rw [tube_chart_position_fderiv hr hz]
  change ⟪_,coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z v)⟫=
    ⟪_,coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u)⟫
  linarith

/-- Algebra of a trace-free quadratic form on a conformal pair. -/
theorem tube_conformal_pair_trace_algebra {g11 g12 g22 h11 h12 h22 a b c d : ℝ}
    (trace : g22*h11-2*g12*h12+g11*h22=0) (orth : a*c*g11+(a*d+b*c)*g12+b*d*g22=0)
    (equal : a^2*g11+2*a*b*g12+b^2*g22=c^2*g11+2*c*d*g12+d^2*g22) :
    (a^2*g11+2*a*b*g12+b^2*g22)*((a^2+c^2)*h11+2*(a*b+c*d)*h12+(b^2+d^2)*h22)=0 := by
  linear_combination (a*d-b*c)^2*trace+(2*a*c*h11+2*(a*d+b*c)*h12+2*b*d*h22)*orth+
    (a^2*h11+2*a*b*h12+b^2*h22)*equal

set_option maxHeartbeats 2000000 in
/-- Zero mean curvature makes `⟪DN u, DP u⟫` trace free on conformal pairs. -/
theorem tube_chart_shape_minimal (hr : RegularImmersionChart Y e) {z : ℂ} (hz : z∈e.target)
    (minimal : coordinateMeanCurvature (Y ∘ e.symm) z=0) (u₁ u₂ : ℂ)
    (orthogonal : ⟪fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u₁,
      fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u₂⟫=0)
    (equal : ‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u₁‖=
      ‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u₂‖) :
    ⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z u₁,
        fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u₁⟫+
      ⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z u₂,
        fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u₂⟫=0 := by
  rw [tube_chart_position_fderiv hr hz] at orthogonal equal ⊢
  simp only [ContinuousLinearMap.comp_apply] at orthogonal equal ⊢
  have wg (v w : ℂ) : ⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z v,
      coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z w)⟫=
        -chartScalarSecondFundamentalForm (Y ∘ e.symm) z v w := by
    rw [chart_second_fundamental_weingarten_identity hr hz v w,neg_neg]
  have symm : chartScalarSecondFundamentalForm (Y ∘ e.symm) z I 1=
      chartScalarSecondFundamentalForm (Y ∘ e.symm) z 1 I := by
    unfold chartScalarSecondFundamentalForm
    rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
    exact congrArg (fun a => a ⬝ᵥ _) (((hr z hz).1.isSymmSndFDerivAt (by simp)) I 1)
  have det : 0<(fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z 1)*
      (fderiv ℝ (Y ∘ e.symm) z I ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)-
        (fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)^2 := by
    have h := spatial_dot_self_pos (surfaceTangentCross_ne_zero_of_injective (hr z hz).2)
    unfold surfaceTangentCross at h
    rwa [cross_dot_cross,dotProduct_comm (fderiv ℝ (Y ∘ e.symm) z I)
      (fderiv ℝ (Y ∘ e.symm) z 1),← pow_two] at h
  have trace : (fderiv ℝ (Y ∘ e.symm) z I ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)*
        chartScalarSecondFundamentalForm (Y ∘ e.symm) z 1 1-
      2*(fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)*
        chartScalarSecondFundamentalForm (Y ∘ e.symm) z 1 I+
      (fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z 1)*
        chartScalarSecondFundamentalForm (Y ∘ e.symm) z I I=0 := by
    unfold coordinateMeanCurvature at minimal
    exact (div_eq_zero_iff.mp minimal).resolve_right (mul_ne_zero two_ne_zero det.ne')
  have dp (u : ℂ) : fderiv ℝ (Y ∘ e.symm) z u=
      u.re • fderiv ℝ (Y ∘ e.symm) z 1+u.im • fderiv ℝ (Y ∘ e.symm) z I :=
    real_linear_complex_expansion _ u
  have dn (u : ℂ) : fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z u=
      u.re • fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z 1+
        u.im • fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z I :=
    real_linear_complex_expansion _ u
  have shape (u : ℂ) : ⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z u,
      coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u)⟫=
        -(u.re^2*chartScalarSecondFundamentalForm (Y ∘ e.symm) z 1 1+
          2*u.re*u.im*chartScalarSecondFundamentalForm (Y ∘ e.symm) z 1 I+
          u.im^2*chartScalarSecondFundamentalForm (Y ∘ e.symm) z I I) := by
    rw [dn u,dp u,map_add,map_smul,map_smul]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,wg,symm]
    ring
  have gram (u v : ℂ) : ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u),
      coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z v)⟫=
        u.re*v.re*(fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z 1)+
          (u.re*v.im+u.im*v.re)*(fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)+
          u.im*v.im*(fderiv ℝ (Y ∘ e.symm) z I ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I) := by
    rw [tube_coordinate_dot,dp u,dp v]
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [dotProduct_comm (fderiv ℝ (Y ∘ e.symm) z I) (fderiv ℝ (Y ∘ e.symm) z 1)]
    ring
  have zeroOf (u : ℂ) (h : ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u)‖=0) : u=0 := by
    have h1 : coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u)=coordinateToEuclidean 0 := by
      rw [norm_eq_zero.mp h,map_zero]
    exact (hr z hz).2 ((tube_coordinate_injective h1).trans (map_zero _).symm)
  by_cases vanish : ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u₁)‖=0
  · have z1 := zeroOf u₁ vanish
    have z2 := zeroOf u₂ (by rw [← equal]; exact vanish)
    rw [z1,z2]
    simp
  have o := orthogonal
  rw [gram] at o
  have sq : ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u₁)‖^2=
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u₂)‖^2 := by rw [equal]
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,gram,gram] at sq
  have alg := tube_conformal_pair_trace_algebra (a := u₁.re) (b := u₁.im) (c := u₂.re)
    (d := u₂.im) trace (by linear_combination o) (by linear_combination sq)
  have pos : u₁.re^2*(fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z 1)+
      2*u₁.re*u₁.im*(fderiv ℝ (Y ∘ e.symm) z 1 ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)+
        u₁.im^2*(fderiv ℝ (Y ∘ e.symm) z I ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I)≠0 := by
    intro h0
    apply vanish
    have : ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z u₁)‖^2=0 := by
      rw [← real_inner_self_eq_norm_sq,gram]
      linear_combination h0
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have S := (mul_eq_zero.mp alg).resolve_left pos
  rw [shape,shape]
  linear_combination -S

/-- A bound of the normal derivative by the position derivative near a
regular point of the chart. -/
theorem tube_chart_shape_local_bound (hr : RegularImmersionChart Y e) {z : ℂ}
    (hz : z∈e.target) :
    ∃ K,0≤K ∧ ∀ᶠ w in 𝓝 z,∀ u,‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) w u‖≤
      K*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w u‖ := by
  obtain ⟨K₀,K₀pos,anti⟩ := (LinearMap.injective_iff_antilipschitz
    (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z : ℂ →ₗ[ℝ] SurfaceEuclideanSpace)).mp
      (tube_chart_position_injective hr hz)
  have hc (u : ℂ) : ‖u‖≤K₀*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u‖ :=
    anti.le_mul_norm (map_zero _) u
  have k0 : (0:ℝ)<K₀ := K₀pos
  have contP : ContinuousAt (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm))) z :=
    (tube_chart_position_contDiffAt hr hz).continuousAt_fderiv (by simp)
  have contN : ContinuousAt (fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm))) z :=
    (tube_chart_normal_contDiffAt hr hz).continuousAt_fderiv (by simp)
  have r0 : (0:ℝ)<1/(2*K₀) := by positivity
  refine ⟨2*K₀*(‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z‖+1),by positivity,?_⟩
  filter_upwards [contP (Metric.ball_mem_nhds _ r0),contN (Metric.ball_mem_nhds _ one_pos)]
    with w hP hN
  rw [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] at hP hN
  intro u
  have lower : ‖u‖≤2*K₀*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w u‖ := by
    have h1 := hc u
    have h2 : ‖(fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w-
        fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z) u‖≤1/(2*K₀)*‖u‖ :=
      ((ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right hP.le (norm_nonneg u)))
    have h3 : (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w-
        fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z) u=
          fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w u-
            fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u := rfl
    rw [h3] at h2
    have h4 := norm_sub_norm_le (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) z u)
      (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w u)
    rw [norm_sub_rev] at h4
    have h5 : K₀*(1/(2*K₀)*‖u‖)=‖u‖/2 := by field_simp
    nlinarith
  have upper : ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) w u‖≤
      (‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z‖+1)*‖u‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) w) u
    have h2 := norm_sub_norm_le (fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) w)
      (fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z)
    have h3 : ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) w‖≤
        ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z‖+1 := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg u))
  calc ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) w u‖
      ≤(‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z‖+1)*‖u‖ := upper
    _≤(‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) z‖+1)*
        (2*K₀*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) w u‖) :=
      mul_le_mul_of_nonneg_left lower (by positivity)
    _=_ := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_chart_normal_contDiffAt
#print axioms TwoAxisHelicoid.tube_chart_normal_derivative_tangent
#print axioms TwoAxisHelicoid.tube_chart_shape_symmetric
#print axioms TwoAxisHelicoid.tube_chart_shape_minimal
#print axioms TwoAxisHelicoid.tube_chart_shape_local_bound
