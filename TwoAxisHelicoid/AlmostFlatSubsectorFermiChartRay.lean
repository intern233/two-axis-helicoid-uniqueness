import TwoAxisHelicoid.AlmostFlatSubsectorFermiChart
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.GaussLemma.Pullback
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Comparison.Variation.FirstVariation.Basic

/-!
# CM I §II.1, Package A11: the normal rays of the Fermi chart

For the Fermi map `Φ(t + s i) = exp_{γ(s)} (t ν(s))` of
`TwoAxisHelicoid.AlmostFlatSubsectorFermiChart`:
* each ray `t ↦ Φ(t + s i)` is a geodesic on the Fermi domain;
* its speed is constant, hence `g(∂_tΦ, ∂_tΦ) = |ν(s)|² = 1` on the whole
  Fermi domain (no completeness is used: the rays stay in the domain by its
  horizontal star shape);
* along the base curve, `∂_tΦ(0 + s i) = ν(s)` and `∂_sΦ(0 + s i) = γ'(s)`;
* the intrinsic distance from `γ(s)` to `Φ(t + s i)` is at most `t`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A real function with zero derivative on a closed interval is constant there. -/
theorem almost_flat_fermi_chart_eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (deriv : ∀ τ ∈ uIcc a b, HasDerivAt f 0 τ) : f b = f a := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [uIcc_of_le hab.le] at deriv
    obtain ⟨c, -, slope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (fun τ hτ => (deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => deriv τ (Ioo_subset_Icc_self hτ))
    have zero : (0 : ℝ) = (f b - f a) / (b - a) := slope
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne'), zero_mul] at zero
    linarith
  · rw [hab]
  · rw [uIcc_of_ge hab.le] at deriv
    obtain ⟨c, -, slope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (fun τ hτ => (deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => deriv τ (Ioo_subset_Icc_self hτ))
    have zero : (0 : ℝ) = (f a - f b) / (a - b) := slope
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne'), zero_mul] at zero
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- The metric only depends on the base point through its value. -/
theorem almost_flat_fermi_chart_inner_congr (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {x y : M} (same : x = y) (a b : ℂ) : g.inner x a b = g.inner y a b := by
  subst same
  rfl

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- The `t`-derivative of a map of the strip, read along a horizontal line. -/
theorem almost_flat_fermi_chart_radial_mfderiv {F : ℂ → M} {t s : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s))) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => F (polarParameterCLM (τ, s))) t (1 : ℝ) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s)) (1 : ℂ) := by
  have hderiv : HasDerivAt (fun τ : ℝ => polarParameterCLM (τ, s)) 1 t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((s : ℂ) * I)
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
    convert h using 1
    funext τ
    rw [polarParameterCLM_apply, Complex.ofRealCLM_apply]
  have hline : HasFDerivAt (fun τ : ℝ => polarParameterCLM (τ, s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ)) t := hderiv.hasFDerivAt
  have inner : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => polarParameterCLM (τ, s)) t (1 : ℝ) =
      (1 : ℂ) := by
    rw [mfderiv_eq_fderiv, hline.fderiv]
    change (1 : ℝ) • (1 : ℂ) = (1 : ℂ)
    exact one_smul ℝ (1 : ℂ)
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ))
    (f := fun τ : ℝ => polarParameterCLM (τ, s)) (g := F) (x := t) hF
    hline.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [inner] at hcomp
  exact hcomp

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- The `s`-derivative of a map of the strip, read along a vertical line. -/
theorem almost_flat_fermi_chart_lateral_mfderiv {F : ℂ → M} {t s : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s))) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ => F (polarParameterCLM (t, σ))) s (1 : ℝ) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s)) I := by
  have hderiv : HasDerivAt (fun σ : ℝ => polarParameterCLM (t, σ)) I s := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (t : ℂ)
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
    convert h using 1
    funext σ
    rw [polarParameterCLM_apply, Complex.ofRealCLM_apply]
  have hline : HasFDerivAt (fun σ : ℝ => polarParameterCLM (t, σ))
      ((1 : ℝ →L[ℝ] ℝ).smulRight I) s := hderiv.hasFDerivAt
  have inner : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ : ℝ => polarParameterCLM (t, σ)) s (1 : ℝ) = I := by
    rw [mfderiv_eq_fderiv, hline.fderiv]
    change (1 : ℝ) • I = I
    exact one_smul ℝ I
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ))
    (f := fun σ : ℝ => polarParameterCLM (t, σ)) (g := F) (x := s) hF
    hline.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [inner] at hcomp
  exact hcomp

/-- The speed of a `C²` geodesic is locally constant. -/
theorem almost_flat_fermi_chart_speed_hasDerivAt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (γ : ℝ → M) {t₀ : ℝ} (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 γ t₀)
    (hgeo : Geodesic.HasGeodesicEquationAt g γ t₀) :
    HasDerivAt (fun t => g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : ℝ))) 0 t₀ := by
  have hV := CovariantDerivativeAlong.differentiableAt_chartRepAt_curveVelocity hγ
  have hmc := Variation.inner_deriv_at (n := 2) (by norm_num) g γ
    (fun u => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ u (1 : ℝ)) (fun u => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ u (1 : ℝ))
    t₀ hγ hV hV
  have hzero : CovariantDerivativeAlong.covDerivAlong g γ
      (fun u => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ u (1 : ℝ)) t₀ = 0 :=
    CovariantDerivativeAlong.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
      g γ t₀ hγ hgeo
  rw [hzero] at hmc
  simpa using hmc

variable [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The ray `t ↦ Φ(t + s i)` is the radial geodesic `t ↦ exp_{γ(s)} (t ν(s))`. -/
theorem almost_flat_fermi_chart_ray_eq (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (s : ℝ) :
    (fun t : ℝ => almostFlatFermiMap g ν (polarParameterCLM (t, s))) =
      fun t => Exponential.expMap g (ν s).proj (t • (ν s).snd) := by
  funext t
  exact almost_flat_fermi_chart_map_apply g ν t s

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The Fermi map is smooth at the points of its domain. -/
theorem almost_flat_fermi_chart_mdifferentiableAt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    {z : ℂ} (hz : z ∈ almostFlatFermiChartDomain g ν) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν) z :=
  (almost_flat_fermi_chart_smooth g smoothν).contMDiffAt
    ((almost_flat_fermi_chart_domain_open g smoothν).mem_nhds hz)

omit [T2Space M] in
/-- The rays of the Fermi map are geodesics on the Fermi domain. -/
theorem almost_flat_fermi_chart_ray_geodesic (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) {t s : ℝ}
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    Geodesic.HasGeodesicEquationAt g
      (fun τ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (τ, s))) t := by
  rw [almost_flat_fermi_chart_ray_eq]
  exact Exponential.hasGeodesicEquationAt_expMap_smul g (ν s).proj (ν s).snd
    ((almost_flat_fermi_chart_mem_domain_iff g ν t s).mp hz)

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The rays of the Fermi map are smooth on the Fermi domain. -/
theorem almost_flat_fermi_chart_ray_smooth (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    {t s : ℝ} (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞
      (fun τ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (τ, s))) t := by
  have hline : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun τ : ℝ => polarParameterCLM (τ, s)) t :=
    (polarParameterCLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
  exact (almost_flat_fermi_chart_mdifferentiableAt g smoothν hz).comp t hline

omit [T2Space M] in
/-- The initial velocity of the ray over `s` is `ν(s)`. -/
theorem almost_flat_fermi_chart_ray_launch (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (s : ℝ) :
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (τ, s))) 0 :
      ℝ →L[ℝ] ℂ) 1 = (ν s).snd := by
  have h := congrArg (fun F : ℝ → M => (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) F 0 : ℝ →L[ℝ] ℂ) 1)
    (almost_flat_fermi_chart_ray_eq g ν s)
  exact h.trans (radialCurve_launch_velocity g (ν s).proj (ν s).snd)

/-- The rays of the Fermi map have unit speed on the whole Fermi domain. -/
theorem almost_flat_fermi_chart_ray_speed (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    (unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1) {t s : ℝ}
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    g.inner (almostFlatFermiMap g ν (polarParameterCLM (t, s)))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (τ, s))) t
        (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (τ, s)))
        t (1 : ℝ)) = 1 := by
  let γ : ℝ → M := fun τ => almostFlatFermiMap g ν (polarParameterCLM (τ, s))
  have constant := almost_flat_fermi_chart_eq_of_hasDerivAt_zero
    (f := fun τ => g.inner (γ τ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ τ (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ τ (1 : ℝ)))
    (a := 0) (b := t) (fun τ hτ => by
      have hτD := almost_flat_fermi_chart_domain_uIcc g ν hz hτ
      exact almost_flat_fermi_chart_speed_hasDerivAt g γ
        ((almost_flat_fermi_chart_ray_smooth g smoothν hτD).of_le (by simp))
        (almost_flat_fermi_chart_ray_geodesic g ν hτD))
  change g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : ℝ))
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : ℝ)) = 1
  rw [constant]
  have launch : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 : ℝ →L[ℝ] ℂ) 1 = (ν s).snd :=
    almost_flat_fermi_chart_ray_launch g ν s
  have base : γ 0 = (ν s).proj := almost_flat_fermi_chart_base g ν s
  calc g.inner (γ 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 (1 : ℝ))
        = g.inner (γ 0) (ν s).snd (ν s).snd := by
          change g.inner (γ 0) ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 : ℝ →L[ℝ] ℂ) 1)
            ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 : ℝ →L[ℝ] ℂ) 1) = _
          rw [launch]
    _ = g.inner (ν s).proj (ν s).snd (ν s).snd := almost_flat_fermi_chart_inner_congr g base _ _
    _ = 1 := unit s

/-- `g(∂_tΦ, ∂_tΦ) = 1` on the Fermi domain. -/
theorem almost_flat_fermi_chart_radial_unit (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    (unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1) {t s : ℝ}
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    g.inner (almostFlatFermiMap g ν (polarParameterCLM (t, s)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s)) (1 : ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s)) (1 : ℂ)) =
        1 := by
  rw [← almost_flat_fermi_chart_radial_mfderiv
    ((almost_flat_fermi_chart_mdifferentiableAt g smoothν hz).mdifferentiableAt (by simp))]
  exact almost_flat_fermi_chart_ray_speed g smoothν unit hz

/-- Along the base curve, `∂_tΦ = ν`. -/
theorem almost_flat_fermi_chart_radial_base (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) (s : ℝ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (0, s)) (1 : ℂ) =
      (ν s).snd := by
  have hz : polarParameterCLM (0, s) ∈ almostFlatFermiChartDomain g ν := by
    rw [almost_flat_fermi_chart_mem_domain_iff, zero_smul]
    exact Exponential.zero_mem_expDomain g (ν s).proj
  exact (almost_flat_fermi_chart_radial_mfderiv
    ((almost_flat_fermi_chart_mdifferentiableAt g smoothν hz).mdifferentiableAt (by simp))).symm.trans
    (almost_flat_fermi_chart_ray_launch g ν s)

/-- Along the base curve, `∂_sΦ = γ'`. -/
theorem almost_flat_fermi_chart_lateral_base (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) (s : ℝ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (0, s)) I =
      almostFlatCurveVelocity ν s := by
  have hz : polarParameterCLM (0, s) ∈ almostFlatFermiChartDomain g ν := by
    rw [almost_flat_fermi_chart_mem_domain_iff, zero_smul]
    exact Exponential.zero_mem_expDomain g (ν s).proj
  have curve : (fun σ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (0, σ))) =
      fun σ => (ν σ).proj := by
    funext σ
    exact almost_flat_fermi_chart_base g ν σ
  have h := congrArg (fun F : ℝ → M => (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) F s : ℝ →L[ℝ] ℂ) 1) curve
  exact (almost_flat_fermi_chart_lateral_mfderiv
    ((almost_flat_fermi_chart_mdifferentiableAt g smoothν hz).mdifferentiableAt (by simp))).symm.trans h

/-- The intrinsic distance from `γ(s)` to `Φ(t + s i)` is at most `t`. -/
theorem almost_flat_fermi_chart_distance (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    (unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1) {t s : ℝ} (ht : 0 ≤ t)
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    riemannianEDistOf g (ν s).proj (almostFlatFermiMap g ν (polarParameterCLM (t, s))) ≤
      ENNReal.ofReal t := by
  let γ : ℝ → M := fun τ => almostFlatFermiMap g ν (polarParameterCLM (τ, s))
  have domain (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
      polarParameterCLM (τ, s) ∈ almostFlatFermiChartDomain g ν :=
    almost_flat_fermi_chart_domain_uIcc g ν hz (by rw [uIcc_of_le ht]; exact hτ)
  have smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 t) := fun τ hτ =>
    ((almost_flat_fermi_chart_ray_smooth g smoothν (domain τ hτ)).of_le
      (by simp)).contMDiffWithinAt
  have speed (τ : ℝ) (hτ : τ ∈ Icc 0 t) : riemannianCurveSpeed g γ τ ≤ ((1 : ℝ≥0) : ℝ) := by
    have h := almost_flat_fermi_chart_ray_speed g smoothν unit (domain τ hτ)
    change Real.sqrt (g.inner (γ τ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ τ (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ τ (1 : ℝ))) ≤ ((1 : ℝ≥0) : ℝ)
    rw [h, Real.sqrt_one, NNReal.coe_one]
  have length := riemannianCurveELength_le g (C := 1) speed
  let fermiChartDistanceBundle : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) (ν s).proj (γ t) ≤ _
  have start : γ 0 = (ν s).proj := almost_flat_fermi_chart_base g ν s
  have distance := riemannianEDist_le_pathELength smooth start rfl ht
  rw [← riemannianCurveELength_eq_pathELength] at distance
  apply distance.trans
  convert length using 1
  simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_eq_of_hasDerivAt_zero
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_radial_mfderiv
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_lateral_mfderiv
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_speed_hasDerivAt
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_ray_geodesic
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_ray_speed
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_radial_unit
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_radial_base
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_lateral_base
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_distance
