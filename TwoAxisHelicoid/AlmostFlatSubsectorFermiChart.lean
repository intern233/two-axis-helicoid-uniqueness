import TwoAxisHelicoid.AlmostFlatSubsectorStrip
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.FiniteMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.FiniteMetric.SmoothAgreement
import TwoAxisHelicoid.Vendor.Plateau.Bundle.Section

/-!
# CM I §II.1, Package A11: the Fermi chart along a curve — definitions and domain

CM I (II.0.22) builds the sector `S_R(γ)` from the normal geodesics `γ_x` of a
curve `γ`. Here the curve is a smooth family `ν : ℝ → TM` of unit normal
vectors along the unit-speed base curve `γ = proj ∘ ν`, and the Fermi map is

  `almostFlatFermiMap g ν (t + s i) = exp_{γ(s)} (t ν(s))`,

with the convention of the strip (`re = t` the normal distance, `im = s` the
arc length of `γ`).

This module contains the definitions, the open parameter domain on which the
normal geodesics exist, its horizontal star shape, the smoothness of the Fermi
map on that domain, and the domain estimate from compact intrinsic balls.
No injectivity of the exponential map, completeness or embeddedness is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- The velocity of the base curve `γ = proj ∘ ν`. -/
def almostFlatCurveVelocity (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (s : ℝ) :
    TangentSpace 𝓘(ℝ,ℂ) (ν s).proj :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ => (ν σ).proj) s 1

/-- A smooth unit normal field `ν` along a unit-speed curve `γ = proj ∘ ν`
(CM I §II.0: `γ` is parametrized by arc length, `ν = n_γ`). -/
structure AlmostFlatNormalCurve (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) : Prop where
  smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν
  speed : ∀ s, g.inner (ν s).proj (almostFlatCurveVelocity ν s) (almostFlatCurveVelocity ν s) = 1
  unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1
  normal : ∀ s, g.inner (ν s).proj (almostFlatCurveVelocity ν s) (ν s).snd = 0

/-- The geodesic curvature `k_g` of `γ = proj ∘ ν` with respect to `ν`, in
Euclidean form `k_g = -⟨(Y ∘ γ)'', dY ν⟩` (CM's sign: `k_g = 1/r > 0` for a
circle of radius `r` with outward normal). -/
def almostFlatGeodesicCurvature (Y : M → Fin 3 → ℝ) (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M)
    (s : ℝ) : ℝ :=
  -inner ℝ (coordinateToEuclidean (deriv (deriv (fun σ => Y (ν σ).proj)) s))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj (ν s).snd)

/-- The Fermi map `t + s i ↦ exp_{γ(s)} (t ν(s))` (CM I (II.0.22)). -/
def almostFlatFermiMap (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (z : ℂ) : M :=
  Exponential.expMap g (ν z.im).proj (z.re • (ν z.im).snd)

/-- The launching tangent vector `t ν(s)` of the Fermi geodesic. -/
def almostFlatFermiChartLaunch (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (z : ℂ) :
    TangentBundle 𝓘(ℝ,ℂ) M :=
  ⟨(ν z.im).proj, z.re • (ν z.im).snd⟩

/-- The parameters `t + s i` for which the geodesic `exp_{γ(s)} (τ ν(s))` exists
up to time `τ = t`. -/
def almostFlatFermiChartDomain (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) : Set ℂ :=
  {z | z.re • (ν z.im).snd ∈ Exponential.expDomain g (ν z.im).proj}

theorem almost_flat_fermi_chart_map_apply (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (t s : ℝ) :
    almostFlatFermiMap g ν (polarParameterCLM (t, s)) =
      Exponential.expMap g (ν s).proj (t • (ν s).snd) := by
  unfold almostFlatFermiMap
  rw [polarParameterCLM_re, polarParameterCLM_im]

theorem almost_flat_fermi_chart_mem_domain_iff (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (t s : ℝ) :
    polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν ↔
      t • (ν s).snd ∈ Exponential.expDomain g (ν s).proj := by
  simp only [almostFlatFermiChartDomain, mem_ofPred_eq, polarParameterCLM_re]
  rw [polarParameterCLM_im]

/-- The launching vectors form a smooth map into the tangent bundle. -/
theorem almost_flat_fermi_chart_launch_smooth {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M}
    (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ).tangent ∞ (almostFlatFermiChartLaunch ν) := by
  have hre : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun z : ℂ => z.re) :=
    Complex.reCLM.contDiff.contMDiff
  have him : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun z : ℂ => z.im) :=
    Complex.imCLM.contDiff.contMDiff
  have hs : ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun z : ℂ => TotalSpace.mk' ℂ (ν z.im).proj (ν z.im).snd) :=
    smoothν.comp him
  exact ContMDiff.smul_bundle (b := fun z : ℂ => (ν z.im).proj)
    (s := fun z : ℂ => (ν z.im).snd) hre hs

variable [T2Space M]

theorem almost_flat_fermi_chart_domain_iff_launch (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (z : ℂ) :
    z ∈ almostFlatFermiChartDomain g ν ↔
      almostFlatFermiChartLaunch ν z ∈ Bundle.ContMDiffRiemannianMetric.expDomain g :=
  (Bundle.ContMDiffRiemannianMetric.mem_expDomain_iff_mem_smooth_expDomain).symm

/-- The Fermi domain is open. -/
theorem almost_flat_fermi_chart_domain_open (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) :
    IsOpen (almostFlatFermiChartDomain g ν) := by
  have same : almostFlatFermiChartDomain g ν =
      almostFlatFermiChartLaunch ν ⁻¹' Bundle.ContMDiffRiemannianMetric.expDomain g := by
    ext z
    exact almost_flat_fermi_chart_domain_iff_launch g ν z
  rw [same]
  exact (Bundle.ContMDiffRiemannianMetric.isOpen_expDomain g (r := ⊤) le_top).preimage
    (almost_flat_fermi_chart_launch_smooth smoothν).continuous

/-- On its domain the Fermi map is the tangent-bundle exponential map. -/
theorem almost_flat_fermi_chart_eq_bundle_exp (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) {z : ℂ} (hz : z ∈ almostFlatFermiChartDomain g ν) :
    Bundle.ContMDiffRiemannianMetric.expMap g (almostFlatFermiChartLaunch ν z) =
      almostFlatFermiMap g ν z :=
  Bundle.ContMDiffRiemannianMetric.expMap_eq_smooth_expMap g (ν z.im).proj
    (z.re • (ν z.im).snd) ((almost_flat_fermi_chart_domain_iff_launch g ν z).mp hz)

/-- The Fermi map is smooth on its domain. -/
theorem almost_flat_fermi_chart_smooth (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν) (almostFlatFermiChartDomain g ν) := by
  have hexp := Bundle.ContMDiffRiemannianMetric.contMDiffOn_expMap g (r := ⊤) le_top
  have hcomp := hexp.comp (almost_flat_fermi_chart_launch_smooth smoothν).contMDiffOn
    (fun z hz => (almost_flat_fermi_chart_domain_iff_launch g ν z).mp hz)
  exact hcomp.congr (fun z hz => (almost_flat_fermi_chart_eq_bundle_exp g ν hz).symm)

omit [T2Space M] in
/-- The Fermi domain is star-shaped along each horizontal line about `re = 0`. -/
theorem almost_flat_fermi_chart_domain_segment (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) {t s : ℝ}
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) {c : ℝ}
    (hc : c ∈ Icc 0 1) : polarParameterCLM (c * t, s) ∈ almostFlatFermiChartDomain g ν := by
  rw [almost_flat_fermi_chart_mem_domain_iff] at hz ⊢
  rw [mul_smul]
  exact Exponential.smul_mem_expDomain hz hc

omit [T2Space M] in
/-- The segment `[0, t] × {s}` lies in the Fermi domain. -/
theorem almost_flat_fermi_chart_domain_uIcc (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) {t s : ℝ}
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) {τ : ℝ}
    (hτ : τ ∈ uIcc 0 t) : polarParameterCLM (τ, s) ∈ almostFlatFermiChartDomain g ν := by
  rcases le_total 0 t with nonneg | nonpos
  · rw [uIcc_of_le nonneg] at hτ
    rcases eq_or_lt_of_le nonneg with zero | positive
    · have hτ0 : τ = 0 := le_antisymm (zero ▸ hτ.2) hτ.1
      have h := almost_flat_fermi_chart_domain_segment g ν hz (c := 0) ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, ← hτ0] at h
    · have h := almost_flat_fermi_chart_domain_segment g ν hz (c := τ / t)
        ⟨div_nonneg hτ.1 positive.le, (div_le_one positive).mpr hτ.2⟩
      rwa [div_mul_cancel₀ τ positive.ne'] at h
  · rw [uIcc_of_ge nonpos] at hτ
    rcases eq_or_lt_of_le nonpos with zero | negative
    · have hτ0 : τ = 0 := le_antisymm hτ.2 (zero ▸ hτ.1)
      have h := almost_flat_fermi_chart_domain_segment g ν hz (c := 0) ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, ← hτ0] at h
    · have h := almost_flat_fermi_chart_domain_segment g ν hz (c := τ / t)
        ⟨div_nonneg_of_nonpos hτ.2 negative.le, (div_le_one_of_neg negative).mpr hτ.1⟩
      rwa [div_mul_cancel₀ τ negative.ne] at h

omit [T2Space M] in
/-- The base curve: `Φ(0 + s i) = γ(s)`. -/
theorem almost_flat_fermi_chart_base [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (s : ℝ) :
    almostFlatFermiMap g ν (polarParameterCLM (0, s)) = (ν s).proj := by
  rw [almost_flat_fermi_chart_map_apply, zero_smul]
  exact Exponential.expMap_zero g (ν s).proj

/-- A compact closed intrinsic ball of radius `ρ` about `γ(s)` puts all
parameters `|t| < ρ` over `s` into the Fermi domain. -/
theorem almost_flat_fermi_chart_domain_of_compact [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M}
    (unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1) {s ρ : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal ρ})
    {t : ℝ} (ht : |t| < ρ) : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν := by
  rw [almost_flat_fermi_chart_mem_domain_iff]
  let fermiChartLocallyCompact : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let fermiChartRiemannianBundle : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let fermiChartContinuousBundle :
      IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let fermiChartEMetric : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ,ℂ) M
  have metricNorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g := by
    intro x v
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  have speed : Real.sqrt (g.inner (ν s).proj (t • (ν s).snd) (t • (ν s).snd)) = |t| := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, unit s, mul_one]
    exact Real.sqrt_mul_self_eq_abs t
  apply Exponential.mem_expDomain_of_isCompact_closedEBall g metricNorm (ν s).proj _
    (by rw [speed]; exact ht)
  convert compact using 1
  ext q
  change riemannianEDist 𝓘(ℝ,ℂ) q (ν s).proj ≤ ENNReal.ofReal ρ ↔
    riemannianEDist 𝓘(ℝ,ℂ) (ν s).proj q ≤ ENNReal.ofReal ρ
  rw [riemannianEDist_comm]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_launch_smooth
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_domain_open
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_smooth
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_domain_uIcc
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_base
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_domain_of_compact
