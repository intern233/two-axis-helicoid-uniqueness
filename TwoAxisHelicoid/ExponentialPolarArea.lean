import TwoAxisHelicoid.ExponentialPolarLength

/-!
# CM II Lemma 1.1 (1.3) and Corollary 1.7 for the finite exponential map

For the exponential pullback `b` of a nonpositively curved surface (curvature mass
`P = exponentialDiskPotential g p`):

* (1.3) `Area(D_r) = π r² + ½ ∫₀^r ∫₀^τ P` (`exponential_polar_area_formula`);
* the first inequality of (1.8), `t² P(r - 2t) ≤ ∫₀^r ∫₀^τ P`
  (`exponential_polar_caccioppoli`), hence Corollary 1.7,
  `t² P(r - 2t) ≤ 2 (Area(D_r) - π r²)` (`exponential_disk_area_curvature_bound`);
* the weighted identity `∫₀^r ∫₀^τ P = ∫_{D_r} (r - |z|)²/2 · |A|²` used in CM II Lemma 3.1
  (`exponential_iterated_potential_eq_weighted`).

The global F5 statements (`polar_disk_area_gauss_bonnet`, `polar_potential_caccioppoli`) are
applied to the radial extension of `b` (`radialMetricExtension`), exactly as for the length
formula `exponential_polar_length_formula`; the weighted identity comes from the polar form of
the potential (`polarDiskPotential_eq_integral`) and Cauchy's formula for repeated integrals
(`iterated_integral_cauchy_two`, `iterated_integral_cauchy_three`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Cauchy's formula for a double integral. -/
theorem iterated_integral_cauchy_two {m : ℝ → ℝ} (hm : Continuous m) (R : ℝ) :
    (∫ ρ in (0:ℝ)..R, ∫ r in (0:ℝ)..ρ, m r) = ∫ r in (0:ℝ)..R, (R - r) * m r := by
  have hM0 : Continuous (fun ρ => ∫ r in (0:ℝ)..ρ, m r) :=
    intervalIntegral.continuous_primitive (fun a b => hm.intervalIntegrable a b) 0
  have hm1 : Continuous (fun r => r * m r) := continuous_id.mul hm
  have dA (x : ℝ) : HasDerivAt (fun R => ∫ ρ in (0:ℝ)..R, ∫ r in (0:ℝ)..ρ, m r)
      (∫ r in (0:ℝ)..x, m r) x := (hM0.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dM0 (x : ℝ) : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, m r) (m x) x :=
    (hm.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dM1 (x : ℝ) : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, r * m r) (x * m x) x :=
    (hm1.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dB (x : ℝ) : HasDerivAt (fun R => R * (∫ r in (0:ℝ)..R, m r) - ∫ r in (0:ℝ)..R, r * m r)
      (∫ r in (0:ℝ)..x, m r) x := by
    have h1 : HasDerivAt (fun R => R * (∫ r in (0:ℝ)..R, m r))
        (1 * (∫ r in (0:ℝ)..x, m r) + x * m x) x := (hasDerivAt_id' x).mul (dM0 x)
    have h2 : HasDerivAt (fun R => R * (∫ r in (0:ℝ)..R, m r) - ∫ r in (0:ℝ)..R, r * m r)
        (1 * (∫ r in (0:ℝ)..x, m r) + x * m x - x * m x) x := h1.sub (dM1 x)
    convert h2 using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (f := fun x => (∫ ρ in (0:ℝ)..x, ∫ r in (0:ℝ)..ρ, m r) -
      (x * (∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, r * m r))
    (fun x => ((dA x).sub (dB x)).differentiableAt)
    (fun x => by
      have hD : HasDerivAt (fun x => (∫ ρ in (0:ℝ)..x, ∫ r in (0:ℝ)..ρ, m r) -
          (x * (∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, r * m r))
          ((∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, m r) x := (dA x).sub (dB x)
      rw [hD.deriv, sub_self])
  have key := hconst R 0
  simp only [intervalIntegral.integral_same, zero_mul, sub_zero] at key
  have i1 : IntervalIntegrable (fun r => R * m r) MeasureTheory.volume 0 R :=
    (continuous_const.mul hm).intervalIntegrable 0 R
  have i2 : IntervalIntegrable (fun r => r * m r) MeasureTheory.volume 0 R :=
    hm1.intervalIntegrable 0 R
  have split : (∫ r in (0:ℝ)..R, (R - r) * m r) =
      R * (∫ r in (0:ℝ)..R, m r) - ∫ r in (0:ℝ)..R, r * m r := by
    have e : (fun r => (R - r) * m r) = fun r => R * m r - r * m r := by
      funext r
      ring
    rw [e, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
  rw [split]
  linarith

/-- Cauchy's formula for a triple integral. -/
theorem iterated_integral_cauchy_three {m : ℝ → ℝ} (hm : Continuous m) (R : ℝ) :
    (∫ τ in (0:ℝ)..R, ∫ ρ in (0:ℝ)..τ, ∫ r in (0:ℝ)..ρ, m r) =
      ∫ r in (0:ℝ)..R, (R - r) ^ 2 / 2 * m r := by
  have hm1 : Continuous (fun r => r * m r) := continuous_id.mul hm
  have hm2 : Continuous (fun r => r ^ 2 * m r) := (continuous_id.pow 2).mul hm
  have inner (τ : ℝ) : (∫ ρ in (0:ℝ)..τ, ∫ r in (0:ℝ)..ρ, m r) =
      τ * (∫ r in (0:ℝ)..τ, m r) - ∫ r in (0:ℝ)..τ, r * m r := by
    rw [iterated_integral_cauchy_two hm τ]
    have i1 : IntervalIntegrable (fun r => τ * m r) MeasureTheory.volume 0 τ :=
      (continuous_const.mul hm).intervalIntegrable 0 τ
    have i2 : IntervalIntegrable (fun r => r * m r) MeasureTheory.volume 0 τ :=
      hm1.intervalIntegrable 0 τ
    have e : (fun r => (τ - r) * m r) = fun r => τ * m r - r * m r := by
      funext r
      ring
    rw [e, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
  simp_rw [inner]
  have hM0 : Continuous (fun ρ => ∫ r in (0:ℝ)..ρ, m r) :=
    intervalIntegral.continuous_primitive (fun a b => hm.intervalIntegrable a b) 0
  have hM1 : Continuous (fun ρ => ∫ r in (0:ℝ)..ρ, r * m r) :=
    intervalIntegral.continuous_primitive (fun a b => hm1.intervalIntegrable a b) 0
  have dM0 (x : ℝ) : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, m r) (m x) x :=
    (hm.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dM1 (x : ℝ) : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, r * m r) (x * m x) x :=
    (hm1.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dM2 (x : ℝ) : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, r ^ 2 * m r) (x ^ 2 * m x) x :=
    (hm2.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hT : Continuous (fun τ => τ * (∫ r in (0:ℝ)..τ, m r) - ∫ r in (0:ℝ)..τ, r * m r) :=
    (continuous_id.mul hM0).sub hM1
  have dL (x : ℝ) : HasDerivAt (fun R => ∫ τ in (0:ℝ)..R,
      (τ * (∫ r in (0:ℝ)..τ, m r) - ∫ r in (0:ℝ)..τ, r * m r))
      (x * (∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, r * m r) x :=
    (hT.integral_hasStrictDerivAt 0 x).hasDerivAt
  have dG (x : ℝ) : HasDerivAt (fun R => R ^ 2 / 2 * (∫ r in (0:ℝ)..R, m r) -
      R * (∫ r in (0:ℝ)..R, r * m r) + 1/2 * ∫ r in (0:ℝ)..R, r ^ 2 * m r)
      (x * (∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, r * m r) x := by
    have hsq : HasDerivAt (fun R : ℝ => R ^ 2 / 2) (↑2 * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have h1 : HasDerivAt (fun R => R ^ 2 / 2 * (∫ r in (0:ℝ)..R, m r))
        (↑2 * x ^ (2 - 1) / 2 * (∫ r in (0:ℝ)..x, m r) + x ^ 2 / 2 * m x) x := hsq.mul (dM0 x)
    have h2 : HasDerivAt (fun R => R * (∫ r in (0:ℝ)..R, r * m r))
        (1 * (∫ r in (0:ℝ)..x, r * m r) + x * (x * m x)) x := (hasDerivAt_id' x).mul (dM1 x)
    have h3 : HasDerivAt (fun R => 1/2 * ∫ r in (0:ℝ)..R, r ^ 2 * m r) (1/2 * (x ^ 2 * m x)) x :=
      (dM2 x).const_mul (1/2)
    have h4 : HasDerivAt (fun R => R ^ 2 / 2 * (∫ r in (0:ℝ)..R, m r) -
        R * (∫ r in (0:ℝ)..R, r * m r) + 1/2 * ∫ r in (0:ℝ)..R, r ^ 2 * m r)
        (↑2 * x ^ (2 - 1) / 2 * (∫ r in (0:ℝ)..x, m r) + x ^ 2 / 2 * m x -
          (1 * (∫ r in (0:ℝ)..x, r * m r) + x * (x * m x)) + 1/2 * (x ^ 2 * m x)) x :=
      (h1.sub h2).add h3
    convert h4 using 1
    push_cast
    ring
  have hconst := is_const_of_deriv_eq_zero
    (f := fun x => (∫ τ in (0:ℝ)..x, (τ * (∫ r in (0:ℝ)..τ, m r) - ∫ r in (0:ℝ)..τ, r * m r)) -
      (x ^ 2 / 2 * (∫ r in (0:ℝ)..x, m r) - x * (∫ r in (0:ℝ)..x, r * m r) +
        1/2 * ∫ r in (0:ℝ)..x, r ^ 2 * m r))
    (fun x => ((dL x).sub (dG x)).differentiableAt)
    (fun x => by
      have hD : HasDerivAt (fun x => (∫ τ in (0:ℝ)..x,
          (τ * (∫ r in (0:ℝ)..τ, m r) - ∫ r in (0:ℝ)..τ, r * m r)) -
          (x ^ 2 / 2 * (∫ r in (0:ℝ)..x, m r) - x * (∫ r in (0:ℝ)..x, r * m r) +
            1/2 * ∫ r in (0:ℝ)..x, r ^ 2 * m r))
          ((x * (∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, r * m r) -
            (x * (∫ r in (0:ℝ)..x, m r) - ∫ r in (0:ℝ)..x, r * m r)) x := (dL x).sub (dG x)
      rw [hD.deriv, sub_self])
  have key := hconst R 0
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero, add_zero] at key
  have i1 : IntervalIntegrable (fun r => R ^ 2 / 2 * m r - R * (r * m r)) MeasureTheory.volume 0 R :=
    ((continuous_const.mul hm).sub (continuous_const.mul hm1)).intervalIntegrable 0 R
  have i2 : IntervalIntegrable (fun r => 1/2 * (r ^ 2 * m r)) MeasureTheory.volume 0 R :=
    (continuous_const.mul hm2).intervalIntegrable 0 R
  have i3 : IntervalIntegrable (fun r => R ^ 2 / 2 * m r) MeasureTheory.volume 0 R :=
    (continuous_const.mul hm).intervalIntegrable 0 R
  have i4 : IntervalIntegrable (fun r => R * (r * m r)) MeasureTheory.volume 0 R :=
    (continuous_const.mul hm1).intervalIntegrable 0 R
  have split : (∫ r in (0:ℝ)..R, (R - r) ^ 2 / 2 * m r) =
      R ^ 2 / 2 * (∫ r in (0:ℝ)..R, m r) - R * (∫ r in (0:ℝ)..R, r * m r) +
        1/2 * ∫ r in (0:ℝ)..R, r ^ 2 * m r := by
    have e : (fun r => (R - r) ^ 2 / 2 * m r) =
        fun r => (R ^ 2 / 2 * m r - R * (r * m r)) + 1/2 * (r ^ 2 * m r) := by
      funext r
      ring
    rw [e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i3 i4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [split]
  linarith

/-- **The weighted identity** for a global Gauss metric:
`∫₀^R ∫₀^τ P = ∫_{D_R} (R - |z|)²/2 · V`. -/
theorem polar_iterated_potential_eq_weighted {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v) (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v) {V : ℂ → ℝ} (continuousV : Continuous V)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ τ in (0:ℝ)..R, ∫ ρ in (0:ℝ)..τ, polarDiskPotential b V ρ) =
      polarDiskPotential b (fun w => (R - ‖w‖) ^ 2 / 2 * V w) R := by
  have hm := polarPotentialIntegral_continuous smoothB positive continuousV
  have inner : ∀ τ ∈ uIcc (0:ℝ) R, (∫ ρ in (0:ℝ)..τ, polarDiskPotential b V ρ) =
      ∫ ρ in (0:ℝ)..τ, ∫ r in (0:ℝ)..ρ, polarPotentialIntegral b V r := by
    intro τ hτ
    rw [uIcc_of_le hR] at hτ
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hτ.1] at hρ
    exact polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousV hρ.1
  rw [intervalIntegral.integral_congr inner, iterated_integral_cauchy_three hm R]
  have continuousW : Continuous (fun w : ℂ => (R - ‖w‖) ^ 2 / 2 * V w) := by fun_prop
  rw [polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousW hR]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hR] at hr
  unfold polarPotentialIntegral
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have hnorm : ‖polarCartesian (polarParameterCLM (r, θ))‖ = r := by
    rw [polarCartesian_norm]
    simp [abs_of_nonneg hr.1]
  simp only [hnorm]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- The radial extension data of the exponential metric. -/
theorem exponential_radial_extension_data
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (positiveR : 0 < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    ContDiff ℝ ∞ (radialMetricExtension (hadamardMetricCoefficients g p) R) ∧
      (∀ z u v, radialMetricExtension (hadamardMetricCoefficients g p) R z u v =
        radialMetricExtension (hadamardMetricCoefficients g p) R z v u) ∧
      (∀ z v, v ≠ 0 → 0 < radialMetricExtension (hadamardMetricCoefficients g p) R z v v) ∧
      (∀ z v, radialMetricExtension (hadamardMetricCoefficients g p) R z z v = inner ℝ z v) ∧
      (∀ u v, radialMetricExtension (hadamardMetricCoefficients g p) R 0 u v = inner ℝ u v) := by
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  refine ⟨radialMetricExtension_smooth positiveR data.1,
    radialMetricExtension_symmetric positiveR data.2.1,
    radialMetricExtension_positive positiveR data.2.2.1,
    radialMetricExtension_gauss positiveR data.2.2.2.1, ?_⟩
  intro u v
  rw [radialMetricExtension_eq_on_inner _ positiveR (by simpa using positiveR.le)]
  exact hadamard_metric_at_origin g p u v

omit [T2Space M] in
/-- On the inner disk the radial extension and its curvature agree with the exponential metric. -/
theorem exponential_radial_extension_germ
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (positiveR : 0 < R) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) R) :
    radialMetricExtension (hadamardMetricCoefficients g p) R =ᶠ[𝓝 w]
      hadamardMetricCoefficients g p := by
  filter_upwards [isOpen_ball.mem_nhds hw] with q hq
  exact radialMetricExtension_eq_on_inner _ positiveR (mem_ball_zero_iff.mp hq).le

omit [T2Space M] in
/-- The curvature potentials agree up to radius `R`. -/
theorem exponential_radial_extension_potential
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R t : ℝ} (positiveR : 0 < R) (ht : t ≤ R)
    {W : ℂ → ℝ → ℝ} :
    polarDiskPotential (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun w => W w (coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I)) t =
      polarDiskPotential (hadamardMetricCoefficients g p)
        (fun w => W w (coefficientSectional (hadamardMetricCoefficients g p) w 1 I)) t := by
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  have hwR : w ∈ ball (0:ℂ) R := ball_subset_ball ht hw
  have germ := exponential_radial_extension_germ g p positiveR hwR
  dsimp only
  rw [coefficientSectional_germ germ 1 I]
  unfold metricCartesianAreaDensity
  rw [germ.eq_of_nhds]

/-- **CM II (1.3)** for the finite exponential map. -/
theorem exponential_polar_area_formula
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R r : ℝ} (positiveR : 0 < R) (hr : 0 ≤ r)
    (hrR : r < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    (∫ z in ball (0:ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) =
      Real.pi * r ^ 2 + (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g p ρ) / 2 := by
  obtain ⟨smoothC, symmetricC, positiveC, gaussC, originC⟩ :=
    exponential_radial_extension_data g p positiveR domain nonpositive
  have continuousV : Continuous (fun w => -2 * coefficientSectional
      (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) :=
    (planar_coefficientSectional_continuous smoothC symmetricC positiveC).const_mul (-2)
  have global := polar_disk_area_gauss_bonnet smoothC symmetricC positiveC gaussC originC continuousV
    (gauss_metric_jacobi smoothC symmetricC positiveC gaussC originC) hr
  have sameArea : (∫ z in ball (0:ℂ) r,
      metricCartesianAreaDensity (radialMetricExtension (hadamardMetricCoefficients g p) R) z) =
      ∫ z in ball (0:ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    unfold metricCartesianAreaDensity
    rw [(exponential_radial_extension_germ g p positiveR (ball_subset_ball hrR.le hw)).eq_of_nhds]
  have samePotential : ∀ τ ∈ uIcc (0:ℝ) r, (∫ ρ in (0:ℝ)..τ,
      polarDiskPotential (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun w => -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) ρ) =
      ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g p ρ := by
    intro τ hτ
    rw [uIcc_of_le hr] at hτ
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hτ.1] at hρ
    exact exponential_radial_extension_potential g p positiveR
      (hρ.2.trans (hτ.2.trans hrR.le)) (W := fun _ k => -2 * k)
  rw [sameArea, intervalIntegral.integral_congr samePotential] at global
  exact global

/-- The first inequality of CM II (1.8) for the finite exponential map. -/
theorem exponential_polar_caccioppoli
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R r t : ℝ} (positiveR : 0 < R)
    (hrR : r < R) (ht : 0 ≤ t) (fits : 2*t ≤ r)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    t ^ 2 * exponentialDiskPotential g p (r - 2*t) ≤
      ∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g p ρ := by
  obtain ⟨smoothC, symmetricC, positiveC, gaussC, originC⟩ :=
    exponential_radial_extension_data g p positiveR domain nonpositive
  have continuousV : Continuous (fun w => max (-2 * coefficientSectional
      (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) 0) :=
    ((planar_coefficientSectional_continuous smoothC symmetricC positiveC).const_mul (-2)).max
      continuous_const
  have global := polar_potential_caccioppoli smoothC symmetricC positiveC gaussC originC continuousV
    (fun w => le_max_right _ _) ht fits
  have inner : ball (0:ℂ) R ⊆ ball (0:ℂ) (3*R) := ball_subset_ball (by linarith)
  have nonneg (w : ℂ) (hw : w ∈ ball (0:ℂ) R) :
      0 ≤ -2 * coefficientSectional (hadamardMetricCoefficients g p) w 1 I :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive (inner hw))
  have same (ρ : ℝ) (hρ : ρ ≤ r) :
      polarDiskPotential (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun w => max (-2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) 0) ρ =
      exponentialDiskPotential g p ρ := by
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    have hwR : w ∈ ball (0:ℂ) R := ball_subset_ball (hρ.trans hrR.le) hw
    have germ := exponential_radial_extension_germ g p positiveR hwR
    dsimp only
    rw [coefficientSectional_germ germ 1 I, max_eq_left (nonneg w hwR)]
    unfold metricCartesianAreaDensity
    rw [germ.eq_of_nhds]
  have hr : 0 ≤ r := by linarith
  rw [same (r - 2*t) (by linarith)] at global
  have sameInt : (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ,
      polarDiskPotential (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun w => max (-2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) 0) ρ) =
      ∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g p ρ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hr] at hτ
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hτ.1] at hρ
    exact same ρ (hρ.2.trans hτ.2)
  rw [sameInt] at global
  exact global

/-- **CM II Corollary 1.7** in the exponential parameter plane. -/
theorem exponential_disk_area_curvature_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R r t : ℝ} (positiveR : 0 < R)
    (hrR : r < R) (ht : 0 ≤ t) (fits : 2*t ≤ r)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    t ^ 2 * exponentialDiskPotential g p (r - 2*t) ≤
      2 * ((∫ z in ball (0:ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) -
        Real.pi * r ^ 2) := by
  have area := exponential_polar_area_formula g p positiveR (by linarith) hrR domain nonpositive
  have cacc := exponential_polar_caccioppoli g p positiveR hrR ht fits domain nonpositive
  rw [area]
  linarith

/-- **The weighted identity of CM II (1.8)** in the exponential parameter plane. -/
theorem exponential_iterated_potential_eq_weighted
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R r : ℝ} (positiveR : 0 < R) (hr : 0 ≤ r)
    (hrR : r < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g p ρ) =
      polarDiskPotential (hadamardMetricCoefficients g p)
        (fun w => (r - ‖w‖) ^ 2 / 2 *
          (-2 * coefficientSectional (hadamardMetricCoefficients g p) w 1 I)) r := by
  obtain ⟨smoothC, symmetricC, positiveC, gaussC, originC⟩ :=
    exponential_radial_extension_data g p positiveR domain nonpositive
  have continuousV : Continuous (fun w => -2 * coefficientSectional
      (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) :=
    (planar_coefficientSectional_continuous smoothC symmetricC positiveC).const_mul (-2)
  have global := polar_iterated_potential_eq_weighted smoothC symmetricC positiveC gaussC originC
    continuousV hr
  have samePotential : ∀ τ ∈ uIcc (0:ℝ) r, (∫ ρ in (0:ℝ)..τ,
      polarDiskPotential (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun w => -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) ρ) =
      ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g p ρ := by
    intro τ hτ
    rw [uIcc_of_le hr] at hτ
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hτ.1] at hρ
    exact exponential_radial_extension_potential g p positiveR
      (hρ.2.trans (hτ.2.trans hrR.le)) (W := fun _ k => -2 * k)
  rw [intervalIntegral.integral_congr samePotential,
    exponential_radial_extension_potential g p positiveR hrR.le
      (W := fun w k => (r - ‖w‖) ^ 2 / 2 * (-2 * k))] at global
  exact global

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.iterated_integral_cauchy_three
#print axioms TwoAxisHelicoid.exponential_polar_area_formula
#print axioms TwoAxisHelicoid.exponential_disk_area_curvature_bound
#print axioms TwoAxisHelicoid.exponential_iterated_potential_eq_weighted
