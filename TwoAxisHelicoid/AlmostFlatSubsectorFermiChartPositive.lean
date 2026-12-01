import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartInitial
import TwoAxisHelicoid.AlmostFlatSubsectorChart
import TwoAxisHelicoid.GaussianCurvatureCoordinates
import TwoAxisHelicoid.CoefficientCurvatureGerm
import TwoAxisHelicoid.PolarDiagonalCurvature
import TwoAxisHelicoid.RadialExtensionJacobi

/-!
# CM I §II.1, Package A11: positivity of the Fermi density (no focal points)

Let `G = g(∂_sΦ, ∂_sΦ)` for the Fermi map `Φ` along a unit-speed curve with unit
normal `ν`. Where `G > 0` the metric is `dt² + J² ds²` with `J = √G`, so the
Jacobi equation `∂_t² J = -K J` and `K ≤ 0` give `∂_t² J ≥ 0`. With `J = 1` and
`∂_t J = k_g ≥ 0` on the base curve, a continuity argument along each ray shows
`G ≥ 1` on every ray segment `[0, R] × {s}` inside the Fermi domain: the normal
geodesics of a curve with `k_g ≥ 0` have no focal points on a nonpositively
curved surface (CM I (II.1.26), first half).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A convex function with nonnegative initial slope does not decrease. -/
theorem almost_flat_fermi_chart_convex_lower {φ φ' φ'' : ℝ → ℝ} {T : ℝ}
    (first : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t)
    (second : ∀ t ∈ Icc 0 T, HasDerivAt φ' (φ'' t) t)
    (convex : ∀ t ∈ Icc 0 T, 0 ≤ φ'' t) (slope : 0 ≤ φ' 0) :
    ∀ t ∈ Icc 0 T, φ 0 ≤ φ t := by
  have mono' : MonotoneOn φ' (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · intro t ht
      exact (second t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (second t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(second t (Ioo_subset_Icc_self ht)).deriv]
      exact convex t (Ioo_subset_Icc_self ht)
  have mono : MonotoneOn φ (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · intro t ht
      exact (first t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (first t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htI := Ioo_subset_Icc_self ht
      rw [(first t htI).deriv]
      exact slope.trans (mono' ⟨le_rfl, (ht.1.trans ht.2).le⟩ htI ht.1.le)
  intro t ht
  exact mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

theorem almost_flat_fermi_chart_horizontal_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun τ : ℝ => polarParameterCLM (τ, s)) 1 t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((s : ℂ) * I)
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
  convert h using 1
  funext τ
  rw [polarParameterCLM_apply, Complex.ofRealCLM_apply]

/-- Along a horizontal line, the derivative of a differentiable function of the
strip is its radial partial derivative. -/
theorem almost_flat_fermi_chart_radial_line {f : ℂ → ℝ} {t s : ℝ}
    (hf : DifferentiableAt ℝ f (polarParameterCLM (t, s))) :
    HasDerivAt (fun τ : ℝ => f (polarParameterCLM (τ, s)))
      (radialPartial f (polarParameterCLM (t, s))) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t (almost_flat_fermi_chart_horizontal_hasDerivAt t s)
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The open part of the Fermi domain where `G > 0`. -/
def almostFlatFermiChartRegular (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) : Set ℂ :=
  almostFlatFermiChartDomain g ν ∩ almostFlatFermiChartLateralSquare g ν ⁻¹' Ioi 0

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
theorem almost_flat_fermi_chart_regular_open (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) :
    IsOpen (almostFlatFermiChartRegular g ν) :=
  (almost_flat_fermi_chart_lateral_square_smooth g smoothν).continuousOn.isOpen_inter_preimage
    (almost_flat_fermi_chart_domain_open g smoothν) isOpen_Ioi

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- `J = √G` is smooth where `G > 0`. -/
theorem almost_flat_fermi_chart_root_smooth (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) :
    ContDiffOn ℝ ∞ (fun z => Real.sqrt (almostFlatFermiChartLateralSquare g ν z))
      (almostFlatFermiChartRegular g ν) :=
  ((almost_flat_fermi_chart_lateral_square_smooth g smoothν).mono inter_subset_left).sqrt
    (fun _ hz => (show (0:ℝ) < _ from hz.2).ne')

/-- The Jacobi inequality `∂_t² √G ≥ 0` where `G > 0` (curvature `K ≤ 0`). -/
theorem almost_flat_fermi_chart_root_convex (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {z : ℂ}
    (hz : z ∈ almostFlatFermiChartRegular g ν) :
    0 ≤ radialPartial (radialPartial
      (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))) z := by
  have openU := almost_flat_fermi_chart_regular_open g curve.smooth
  obtain ⟨k, smoothK, positiveK, W', openW', zW', W'U, same⟩ :=
    almost_flat_density_extension openU (almost_flat_fermi_chart_root_smooth g curve.smooth)
      (fun w hw => Real.sqrt_pos.mpr hw.2) isCompact_singleton (singleton_subset_iff.mpr hz)
  have zW : z ∈ W' := zW' rfl
  have germ : k =ᶠ[𝓝 z] fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w) :=
    Filter.eventually_of_mem (openW'.mem_nhds zW) (fun w hw => same hw)
  have metricGerm : polarDiagonalBilinear k =ᶠ[𝓝 z]
      pullbackMetricCoefficients g (almostFlatFermiMap g ν) := by
    filter_upwards [openW'.mem_nhds zW] with w hw
    have hwU := W'U hw
    refine (almost_flat_fermi_chart_pullback_diagonal g curve hwU.1 ?_).symm
    rw [same hw]
    exact Real.sq_sqrt (show (0:ℝ) < _ from hwU.2).le
  have localAt := almost_flat_fermi_chart_local_diffeo g curve openU inter_subset_left
    (fun w hw => hw.2) ⟨z, hz⟩
  have identity := polar_diagonal_curvature_density (smoothK.of_le (by simp)) positiveK z
  rw [coefficientSectional_germ metricGerm, local_diffeomorph_gaussian_curvature g localAt]
    at identity
  have sign : surfaceGaussianCurvature g (almostFlatFermiMap g ν z) ≤ 0 := by
    unfold surfaceGaussianCurvature
    rw [rm04_eq_inner_riem, g.symm]
    exact nonpositive _ _ _
  have second : radialPartial (radialPartial k) z = radialPartial (radialPartial
      (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))) z :=
    (radialPartial_congr_germ (radialPartial_congr_germ germ)).self_of_nhds
  have unfolded : radialPartial (radialPartial k) z = fderiv ℝ (fun w => fderiv ℝ k w 1) z 1 := rfl
  have product := mul_nonpos_of_nonpos_of_nonneg sign (positiveK z).le
  rw [identity, ← unfolded, second] at product
  linarith

/-- The radial derivative of `√G` on the base curve is `k_g`. -/
theorem almost_flat_fermi_chart_root_slope (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) (s : ℝ) :
    radialPartial (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))
      (polarParameterCLM (0, s)) = almostFlatGeodesicCurvature Y ν s := by
  have hz : polarParameterCLM (0, s) ∈ almostFlatFermiChartDomain g ν := by
    rw [almost_flat_fermi_chart_mem_domain_iff, zero_smul]
    exact Exponential.zero_mem_expDomain g (ν s).proj
  have base := almost_flat_fermi_chart_lateral_square_base g curve s
  have hdiff : DifferentiableAt ℝ (almostFlatFermiChartLateralSquare g ν)
      (polarParameterCLM (0, s)) :=
    ((almost_flat_fermi_chart_lateral_square_smooth g curve.smooth).contDiffAt
      ((almost_flat_fermi_chart_domain_open g curve.smooth).mem_nhds hz)).differentiableAt
      (by simp)
  have hroot := hdiff.hasFDerivAt.sqrt (by rw [base]; exact one_ne_zero)
  have slope := almost_flat_fermi_chart_initial_slope g smooth isometric curve s
  unfold radialPartial at slope ⊢
  rw [hroot.fderiv, _root_.smul_apply, smul_eq_mul, slope, base, Real.sqrt_one]
  ring

/-- **No focal points.** On every ray segment `[0, R] × {s}` of the Fermi domain
over a point with `k_g(s) ≥ 0`, the Fermi density satisfies `G ≥ 1`. -/
theorem almost_flat_fermi_chart_ray_lower (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {s R : ℝ}
    (domain : polarParameterCLM (R, s) ∈ almostFlatFermiChartDomain g ν)
    (convex : 0 ≤ almostFlatGeodesicCurvature Y ν s) :
    ∀ t ∈ Icc 0 R, 1 ≤ almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s)) := by
  let f : ℝ → ℝ := fun t => almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s))
  have inD (t : ℝ) (ht : t ∈ Icc 0 R) : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν :=
    almost_flat_fermi_chart_domain_uIcc g ν domain (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht)
  have smoothG := almost_flat_fermi_chart_lateral_square_smooth g curve.smooth
  have openD := almost_flat_fermi_chart_domain_open g curve.smooth
  have fcont : ContinuousOn f (Icc 0 R) := fun t ht =>
    (((smoothG.contDiffAt (openD.mem_nhds (inD t ht))).continuousAt).comp
      (f := fun τ : ℝ => polarParameterCLM (τ, s)) (x := t)
      (almost_flat_fermi_chart_horizontal_hasDerivAt t s).continuousAt).continuousWithinAt
  have f0 : f 0 = 1 := almost_flat_fermi_chart_lateral_square_base g curve s
  have openU := almost_flat_fermi_chart_regular_open g curve.smooth
  have rootSmooth := almost_flat_fermi_chart_root_smooth g curve.smooth
  -- on an initial segment where `G > 0`, convexity of `√G` gives `G ≥ 1`
  have claim (T : ℝ) (hTR : T ≤ R) (pos : ∀ t ∈ Icc 0 T, 0 < f t) :
      ∀ t ∈ Icc 0 T, 1 ≤ f t := by
    have inU (t : ℝ) (ht : t ∈ Icc 0 T) :
        polarParameterCLM (t, s) ∈ almostFlatFermiChartRegular g ν :=
      ⟨inD t ⟨ht.1, ht.2.trans hTR⟩, pos t ht⟩
    have rootAt (t : ℝ) (ht : t ∈ Icc 0 T) :=
      rootSmooth.contDiffAt (openU.mem_nhds (inU t ht))
    have first (t : ℝ) (ht : t ∈ Icc 0 T) := almost_flat_fermi_chart_radial_line
      ((rootAt t ht).differentiableAt (by simp))
    have second (t : ℝ) (ht : t ∈ Icc 0 T) := almost_flat_fermi_chart_radial_line
      (f := radialPartial (fun z => Real.sqrt (almostFlatFermiChartLateralSquare g ν z)))
      ((((rootAt t ht).fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℂ)))).differentiableAt (by simp))
    have lower := almost_flat_fermi_chart_convex_lower first second
      (fun t ht => almost_flat_fermi_chart_root_convex g nonpositive curve (inU t ht))
      (by rw [almost_flat_fermi_chart_root_slope g smooth isometric curve s]; exact convex)
    intro t ht
    have h := lower t ht
    have base1 : Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s))) = 1 := by
      rw [almost_flat_fermi_chart_lateral_square_base g curve s, Real.sqrt_one]
    change Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s))) ≤
      Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s))) at h
    rw [base1] at h
    exact Real.one_le_sqrt.mp h
  -- `G > 0` on the whole segment
  have pos : ∀ t ∈ Icc 0 R, 0 < f t := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t₁, ht₁, hf₁⟩ := hneg
    let B : Set ℝ := Icc 0 R ∩ f ⁻¹' Iic 0
    have closedB : IsClosed B := fcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have neB : B.Nonempty := ⟨t₁, ht₁, hf₁⟩
    have bddB : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    have memT₀ : sInf B ∈ B := closedB.csInf_mem neB bddB
    have before (t : ℝ) (ht : t ∈ Ico 0 (sInf B)) : 0 < f t := by
      by_contra hle
      push Not at hle
      have : sInf B ≤ t := csInf_le bddB ⟨⟨ht.1, ht.2.le.trans memT₀.1.2⟩, hle⟩
      linarith [ht.2]
    have positiveT₀ : 0 < sInf B := by
      rcases eq_or_lt_of_le memT₀.1.1 with h | h
      · have h' : f (sInf B) ≤ 0 := memT₀.2
        rw [← h, f0] at h'
        linarith
      · exact h
    have lower (t : ℝ) (ht : t ∈ Ioo 0 (sInf B)) : 1 ≤ f t :=
      claim t (ht.2.le.trans memT₀.1.2)
        (fun τ hτ => before τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩) t ⟨ht.1.le, le_rfl⟩
    have tendsto : Tendsto f (𝓝[Ioo 0 (sInf B)] (sInf B)) (𝓝 (f (sInf B))) :=
      (fcont (sInf B) memT₀.1).tendsto.mono_left
        (nhdsWithin_mono _ (fun t ht => ⟨ht.1.le, ht.2.le.trans memT₀.1.2⟩))
    have : (𝓝[Ioo 0 (sInf B)] (sInf B)).NeBot := right_nhdsWithin_Ioo_neBot positiveT₀
    have limit : 1 ≤ f (sInf B) := ge_of_tendsto tendsto (eventually_nhdsWithin_of_forall lower)
    have h' : f (sInf B) ≤ 0 := memT₀.2
    linarith
  exact claim R le_rfl pos

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_convex_lower
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_root_convex
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_root_slope
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_ray_lower
