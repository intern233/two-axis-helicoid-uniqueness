import TwoAxisHelicoid.CM2Thm04Sectors
import TwoAxisHelicoid.CM2Thm04RiccatiNet
import TwoAxisHelicoid.CM2Thm04SectorCurv
import TwoAxisHelicoid.CM2Cor213SheetPropagation

/-!
# CM II Theorem 0.4, Steps 5–9: sector pigeonhole, finite `ε`-net, and `½`-stability

Combines the equal-arc partition (`CM2Thm04Sectors`), two-mass pigeonhole, subsector curvature
and sheet construction (`CM2Thm04SectorCurv`), Riccati/Gronwall stretching and 2D finite `ε`-net
(`CM2Thm04RiccatiNet`), and matched-sheet normal-graph `δ`-stability (`CM2Cor213SheetPropagation`)
to produce a `½`-stable polar sector `U` containing the `R₃/4`-tube of a subsector
`[2 R₃, (B_hi - 1) R₃] × [θ₁, θ₂]` ready for CM II Corollary 4.2 (`CM2Thm04SectorGraph`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04Step9

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Periodicity, monotonicity, and arc-length derivative helpers -/

private theorem cm2_polarCartesian_sub_two_pi (r φ : ℝ) :
    polarCartesian (polarParameterCLM (r, φ - 2 * Real.pi)) =
      polarCartesian (polarParameterCLM (r, φ)) := by
  have h := polarUnitDirection_periodic (φ - 2 * Real.pi)
  have heq : φ - 2 * Real.pi + 2 * Real.pi = φ := by ring
  rw [heq] at h
  simp only [polarCartesian, polarParameterCLM_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]
  rw [h]

private theorem cm2_signedPolarDensity_sub_two_pi (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r φ : ℝ) :
    signedPolarDensity b (polarParameterCLM (r, φ - 2 * Real.pi)) =
      signedPolarDensity b (polarParameterCLM (r, φ)) := by
  have h := signedPolarDensity_angular_periodic b r (φ - 2 * Real.pi)
  have heq : φ - 2 * Real.pi + 2 * Real.pi = φ := by ring
  rw [heq] at h
  exact h.symm

private theorem cm2_sectorArcLength_sub_two_pi (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r a c : ℝ) :
    sectorArcLength b r (a - 2 * Real.pi) (c - 2 * Real.pi) = sectorArcLength b r a c := by
  unfold sectorArcLength
  rw [← intervalIntegral.integral_comp_sub_right
    (fun φ => signedPolarDensity b (polarParameterCLM (r, φ))) (2 * Real.pi)]
  exact intervalIntegral.integral_congr fun φ _ => cm2_signedPolarDensity_sub_two_pi b r φ

private theorem cm2_sectorPotentialMass_sub_two_pi (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (V : ℂ → ℝ)
    (R a c : ℝ) :
    sectorPotentialMass b V R (a - 2 * Real.pi) (c - 2 * Real.pi) =
      sectorPotentialMass b V R a c := by
  unfold sectorPotentialMass
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← intervalIntegral.integral_comp_sub_right
    (fun φ => V (polarCartesian (polarParameterCLM (r, φ))) *
      signedPolarDensity b (polarParameterCLM (r, φ))) (2 * Real.pi)]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [cm2_polarCartesian_sub_two_pi, cm2_signedPolarDensity_sub_two_pi]

private theorem cm2_polarSector_sub_two_pi (R a c : ℝ) :
    polarSector R (a - 2 * Real.pi) (c - 2 * Real.pi) = polarSector R a c := by
  ext z; constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    refine ⟨r, hr, θ + 2 * Real.pi, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    have h := cm2_polarCartesian_sub_two_pi r (θ + 2 * Real.pi)
    simpa only [add_sub_cancel_right] using h
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    refine ⟨r, hr, θ - 2 * Real.pi, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    exact (cm2_polarCartesian_sub_two_pi r θ).symm

private theorem cm2_sectorPotentialMass_mono {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (posB : ∀ z v, v ≠ 0 → 0 < b z v v)
    {V : ℂ → ℝ} (contV : Continuous V) {R_ext R₁ R₂ a₁ c₁ a₂ c₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR12 : R₁ ≤ R₂) (hR₂ : R₂ < R_ext)
    (hVnn : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ V z)
    (ha : a₂ ≤ a₁) (hac₁ : a₁ ≤ c₁) (hc : c₁ ≤ c₂) :
    sectorPotentialMass b V R₁ a₁ c₁ ≤ sectorPotentialMass b V R₂ a₂ c₂ := by
  let f : ℝ → ℝ → ℝ := fun r φ =>
    V (polarCartesian (polarParameterCLM (r, φ))) * signedPolarDensity b (polarParameterCLM (r, φ))
  have hfcont : Continuous (fun q : ℝ × ℝ => f q.1 q.2) :=
    (contV.comp (polarCartesian_smooth.continuous.comp polarParameterCLM.continuous)).mul
      ((signedPolarDensity_smooth smoothB posB).continuous.comp polarParameterCLM.continuous)
  have hfnn : ∀ r ∈ Icc (0 : ℝ) R₂, ∀ φ, 0 ≤ f r φ := fun r hr φ => by
    have hz : polarCartesian (polarParameterCLM (r, φ)) ∈ ball (0 : ℂ) R_ext := by
      rw [mem_ball_zero_iff, cm2_polarCartesian_norm hr.1 φ]; linarith [hr.2]
    exact mul_nonneg (hVnn _ hz) (signedPolarDensity_parameter_nonneg b hr.1 φ)
  have hinner : ∀ r ∈ Icc (0 : ℝ) R₂, (∫ φ in a₁..c₁, f r φ) ≤ ∫ φ in a₂..c₂, f r φ := by
    intro r hr
    have hcr : Continuous (f r) := hfcont.comp (continuous_const.prodMk continuous_id)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcr.intervalIntegrable a₂ a₁) (hcr.intervalIntegrable a₁ c₁)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcr.intervalIntegrable a₂ c₁) (hcr.intervalIntegrable c₁ c₂)
    have hL : 0 ≤ ∫ φ in a₂..a₁, f r φ := intervalIntegral.integral_nonneg ha fun φ _ => hfnn r hr φ
    have hR : 0 ≤ ∫ φ in c₁..c₂, f r φ := intervalIntegral.integral_nonneg hc fun φ _ => hfnn r hr φ
    linarith
  have hcontInt : ∀ u v, Continuous (fun r => ∫ φ in u..v, f r φ) := fun u v =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfcont u v
  have hstep1 : sectorPotentialMass b V R₁ a₁ c₁ ≤ sectorPotentialMass b V R₁ a₂ c₂ :=
    intervalIntegral.integral_mono_on hR₁ ((hcontInt a₁ c₁).intervalIntegrable 0 R₁)
      ((hcontInt a₂ c₂).intervalIntegrable 0 R₁) fun r hr => hinner r ⟨hr.1, hr.2.trans hR12⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcontInt a₂ c₂).intervalIntegrable 0 R₁) ((hcontInt a₂ c₂).intervalIntegrable R₁ R₂)
  have htail : 0 ≤ ∫ r in R₁..R₂, ∫ φ in a₂..c₂, f r φ :=
    intervalIntegral.integral_nonneg hR12 fun r hr =>
      intervalIntegral.integral_nonneg (by linarith) fun φ _ => hfnn r ⟨hR₁.trans hr.1, hr.2⟩ φ
  change sectorPotentialMass b V R₁ a₂ c₂ + (∫ r in R₁..R₂, ∫ φ in a₂..c₂, f r φ) =
    sectorPotentialMass b V R₂ a₂ c₂ at hsplit
  linarith

private theorem cm2_sectorArcLength_hasDerivAt {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (posB : ∀ z v, v ≠ 0 → 0 < b z v v) (a c r : ℝ) :
    HasDerivAt (fun t => sectorArcLength b t a c)
      (∫ θ in a..c, radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))) r := by
  let j := signedPolarDensity b
  have hsmJ : ContDiff ℝ ∞ j := signedPolarDensity_smooth smoothB posB
  let G : ℝ × ℝ → ℝ := j ∘ polarParameterCLM
  have hsmG : ContDiff ℝ ∞ G := hsmJ.comp polarParameterCLM.contDiff
  let D := fun θ : ℝ => (fderiv ℝ G (r, θ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hcontD : Continuous D :=
    (((contDiff_infty_iff_fderiv.mp hsmG).2).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hder := (compact_interval_integral_hasFDerivAt (hsmG.of_le (by simp)) a c r).hasDerivAt
  have hval : (∫ θ in a..c, D θ) 1 =
      ∫ θ in a..c, radialPartial j (polarParameterCLM (r, θ)) := by
    rw [ContinuousLinearMap.intervalIntegral_apply (hcontD.intervalIntegrable a c)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hchain : fderiv ℝ G (r, θ) =
        (fderiv ℝ j (polarParameterCLM (r, θ))).comp polarParameterCLM :=
      (((hsmJ.differentiable (by simp)) _).hasFDerivAt.comp (r, θ)
        polarParameterCLM.hasFDerivAt).fderiv
    change (fderiv ℝ G (r, θ)) (1, 0) = radialPartial j (polarParameterCLM (r, θ))
    rw [hchain]
    have h10 : polarParameterCLM (1, 0) = (1 : ℂ) := by simp [polarParameterCLM_apply]
    simp [radialPartial, h10]
  rw [← hval]
  exact hder

private theorem cm2_sectorArcLength_two_R3_le {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (symmB : ∀ z u v, b z u v = b z v u)
    (posB : ∀ z v, v ≠ 0 → 0 < b z v v) (gaussB : ∀ z v, b z z v = ⟪z, v⟫)
    (originB : ∀ u v, b 0 u v = ⟪u, v⟫)
    {R_ext R₃ C₂ : ℝ} {m₁ : ℕ} (hR₃ : 0 < R₃) (h3R : 3 * R₃ < R_ext)
    (hnonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ -2 * coefficientSectional b z 1 I)
    {a a' c' c : ℝ} (ha : -Real.pi ≤ a) (haa' : a ≤ a') (ha'c' : a' ≤ c')
    (hc'c : c' ≤ c) (hc : c ≤ Real.pi)
    (hLR3 : sectorArcLength b R₃ a c ≤ 14 * (m₁ : ℝ) * R₃)
    (hPot1 : sectorPotentialMass b (fun w => -2 * coefficientSectional b w 1 I) (3 * R₃) a c ≤
      28 * C₂ * (m₁ : ℝ)) :
    sectorArcLength b (2 * R₃) a' c' ≤ (14 * (m₁ : ℝ) + 7 + 14 * C₂ * (m₁ : ℝ)) * R₃ := by
  let V : ℂ → ℝ := fun w => -2 * coefficientSectional b w 1 I
  have hcontV : Continuous V := (planar_coefficientSectional_continuous smoothB symmB posB).const_mul (-2)
  have hjac : ∀ z : ℂ, 0 < z.re → V (polarCartesian z) * signedPolarDensity b z =
      2 * radialPartial (radialPartial (signedPolarDensity b)) z :=
    gauss_metric_jacobi smoothB symmB posB gaussB originB
  have hLR3' : sectorArcLength b R₃ a' c' ≤ sectorArcLength b R₃ a c := by
    have h1 := cm2_sectorArcLength_add_adjacent smoothB posB R₃ a a' c'
    have h2 := cm2_sectorArcLength_add_adjacent smoothB posB R₃ a c' c
    have hnn1 := cm2_sectorArcLength_nonneg b hR₃.le haa'
    have hnn2 := cm2_sectorArcLength_nonneg b hR₃.le hc'c
    linarith
  have hder : ∀ r ∈ Icc R₃ (2 * R₃),
      HasDerivAt (fun t => sectorArcLength b t a' c')
        (∫ θ in a'..c', radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))) r :=
    fun r _ => cm2_sectorArcLength_hasDerivAt smoothB posB a' c' r
  have hcontDer : Continuous (fun r =>
      ∫ θ in a'..c', radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))) := by
    have hsm : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
        radialPartial (signedPolarDensity b) (polarParameterCLM q)) :=
      (radialPartial_smooth (signedPolarDensity_smooth smoothB posB)).comp polarParameterCLM.contDiff
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsm.continuous a' c'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hder r (by rwa [uIcc_of_le (by linarith)] at hr))
    (hcontDer.intervalIntegrable (μ := volume) R₃ (2 * R₃))
  have hbound : ∀ r ∈ Icc R₃ (2 * R₃),
      (∫ θ in a'..c', radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))) ≤
        7 + 14 * C₂ * (m₁ : ℝ) := by
    intro r hr
    rw [cm2_sector_arcLength_radial_derivative_gauss_bonnet smoothB posB originB hjac
      (by linarith [hr.1]) a' c']
    have hwidth : c' - a' ≤ 7 := by linarith [Real.pi_lt_d2, ha, haa', hc'c, hc]
    have hpm := cm2_sectorPotentialMass_mono smoothB posB hcontV (R₁ := r) (R₂ := 3 * R₃)
      (by linarith [hr.1]) (by linarith [hr.2]) h3R hnonposK haa' ha'c' hc'c
    linarith
  have hint := intervalIntegral.integral_mono_on (by linarith : R₃ ≤ 2 * R₃)
    (hcontDer.intervalIntegrable (μ := volume) R₃ (2 * R₃)) intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

/-! ### Helper 1: Steps 5–6 good non-wrap-around sectors in `[-π, π]` -/

private theorem cm2_thm04_step5_to_step6_good_sectors
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R_ext R₃ C₂ β' : ℝ} {m₁ n₀ : ℕ}
    (hRext : 0 < R_ext) (hR₃ : 0 < R₃) (hC₂ : 0 < C₂) (hβ' : 2 ≤ β')
    (h2βR : 2 * β' * R₃ < R_ext) (hm₁ : 0 < m₁)
    (domain3 : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpos : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hinj : InjOn (framedExpMap g p) (ball (0 : ℂ) (3 * R_ext)))
    (hLen : 2 * ((m₁ : ℝ) + 6) * ((n₀ : ℝ) + 2) * R₃ ≤
      polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃)
    (hDoub : exponentialDiskPotential g p (3 * R₃) +
        β'⁻¹ ^ 10 * exponentialDiskPotential g p (2 * β' * R₃) ≤
      C₂ / (2 * R₃) * polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃) :
    let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
    let V : ℂ → ℝ := fun w => -2 * coefficientSectional b w 1 I
    ∃ (N_sec : ℕ) (G' : Finset (Fin N_sec)) (aOf cOf : Fin N_sec → ℝ),
      n₀ ≤ G'.card ∧
      (∀ i ∈ G',
        -Real.pi ≤ aOf i ∧ aOf i < cOf i ∧ cOf i ≤ Real.pi ∧
        ((m₁ : ℝ) + 6) * R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ (aOf i) (cOf i) ∧
        sectorArcLength b R₃ (aOf i) (cOf i) ≤ 14 * (m₁ : ℝ) * R₃ ∧
        sectorPotentialMass b V (3 * R₃) (aOf i) (cOf i) ≤ 28 * C₂ * (m₁ : ℝ) ∧
        sectorPotentialMass b V (2 * β' * R₃) (aOf i) (cOf i) ≤ 28 * C₂ * (m₁ : ℝ) * β' ^ 10) ∧
      (∀ i₁ ∈ G', ∀ i₂ ∈ G', i₁ ≠ i₂ →
        Disjoint (intrinsicSector g p (2 * β' * R₃) (aOf i₁) (cOf i₁))
          (intrinsicSector g p (2 * β' * R₃) (aOf i₂) (cOf i₂))) := by
  classical
  intro b V
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain3 nonpos
  have hcontV : Continuous V := (planar_coefficientSectional_continuous smoothB symmB posB).const_mul (-2)
  have hnonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ V z := fun z hz => by
    dsimp only [V]
    rw [coefficientSectional_germ (exponential_radial_extension_germ g p hRext hz) 1 I]
    linarith [finite_exponential_gaussian_nonpositive g p isOpen_ball domain3 nonpos
      (ball_subset_ball (by linarith) hz)]
  have hm1ge1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hβ'pos : 0 < β' := by linarith
  have hR₃ltExt : R₃ < R_ext := by nlinarith
  have h3RltExt : 3 * R₃ < R_ext := by nlinarith
  set L_unit : ℝ := (m₁ : ℝ) + 6
  set L_tot : ℝ := polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃
  have hLtotEq : polarLength (signedPolarDensity b) R₃ = L_tot := by
    apply intervalIntegral.integral_congr
    intro φ _
    have hre : |(polarParameterCLM (R₃, φ)).re| < R_ext := by simp [abs_of_pos hR₃, hR₃ltExt]
    exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
  set n : ℕ := Nat.floor (L_tot / (2 * L_unit * R₃)) with hndef
  have hdiv_ge : (n₀ : ℝ) + 2 ≤ L_tot / (2 * L_unit * R₃) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hn_ge : n₀ + 2 ≤ n := Nat.le_floor (by push_cast; exact hdiv_ge)
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set L_arc : ℝ := L_tot / (2 * (n : ℝ)) with hLarcdef
  have hLtot_pos : 0 < L_tot := lt_of_lt_of_le (by positivity) hLen
  have hLarc_pos : 0 < L_arc := div_pos hLtot_pos (by positivity)
  have h2nLarc : ((2 * n : ℕ) : ℝ) * L_arc = L_tot := by
    rw [hLarcdef]; push_cast; field_simp [hn_posR.ne']
  have hLarc_ge : L_unit * R₃ ≤ L_arc := by
    have hfl : (n : ℝ) ≤ L_tot / (2 * L_unit * R₃) :=
      Nat.floor_le (div_nonneg hLtot_pos.le (by positivity))
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * L_unit * R₃)).mp hfl
    rw [hLarcdef, le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
    linarith
  have hLarc_le : L_arc ≤ 14 * (m₁ : ℝ) * R₃ := by
    have hlt := Nat.lt_floor_add_one (L_tot / (2 * L_unit * R₃))
    rw [← hndef] at hlt
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * L_unit * R₃)).mp hlt
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hLtot_le : L_tot ≤ 28 * (n : ℝ) * (m₁ : ℝ) * R₃ := by
      have h1 : ((n : ℝ) + 1) * (2 * L_unit * R₃) ≤ (2 * (n : ℝ)) * (2 * L_unit * R₃) :=
        mul_le_mul_of_nonneg_right hn1 (by positivity)
      have h2 : (2 * (n : ℝ)) * (2 * L_unit * R₃) ≤ (2 * (n : ℝ)) * (2 * (7 * (m₁ : ℝ)) * R₃) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    rw [hLarcdef, div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
    linarith
  obtain ⟨θ, hθ0, hθlast, hθmono, hθlen⟩ :=
    cm2_exists_equal_arc_partition smoothB posB hLarc_pos (2 * n) (le_of_eq (h2nLarc.trans hLtotEq.symm))
  -- Two-mass pigeonhole on `Fin (2 * n)`
  let W₁ : Fin (2 * n) → ℝ := fun i => sectorPotentialMass b V (3 * R₃) (θ i.castSucc) (θ i.succ)
  let W₂ : Fin (2 * n) → ℝ := fun i => sectorPotentialMass b V (2 * β' * R₃) (θ i.castSucc) (θ i.succ)
  let Vpos : ℂ → ℝ := fun w => max (V w) 0
  have hcontVpos : Continuous Vpos := hcontV.max continuous_const
  have hVposNN : ∀ w, 0 ≤ Vpos w := fun w => le_max_right _ _
  have hVeqBall : ∀ w ∈ ball (0 : ℂ) R_ext, Vpos w = V w := fun w hw => max_eq_left (hnonposK w hw)
  have hSamePot : ∀ (R : ℝ), 0 ≤ R → R < R_ext → ∀ u v,
      sectorPotentialMass b V R u v = sectorPotentialMass b Vpos R u v := by
    intro R hR0 hRlt u v
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hR0] at hr
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hz : polarCartesian (polarParameterCLM (r, φ)) ∈ ball (0 : ℂ) R_ext := by
      rw [mem_ball_zero_iff, cm2_polarCartesian_norm hr.1 φ]; linarith [hr.2]
    rw [hVeqBall _ hz]
  have hDiskEq : ∀ (R : ℝ), 0 ≤ R → R < R_ext →
      polarDiskPotential b Vpos R = exponentialDiskPotential g p R := by
    intro R hR0 hRlt
    have h1 : polarDiskPotential b Vpos R = polarDiskPotential b V R := by
      rw [polarDiskPotential_eq_integral smoothB.continuous symmB gaussB originB hcontVpos hR0,
        polarDiskPotential_eq_integral smoothB.continuous symmB gaussB originB hcontV hR0]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hR0] at hr
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hz : polarCartesian (polarParameterCLM (r, φ)) ∈ ball (0 : ℂ) R_ext := by
        rw [mem_ball_zero_iff, cm2_polarCartesian_norm hr.1 φ]; linarith [hr.2]
      rw [hVeqBall _ hz]
    rw [h1]
    exact exponential_radial_extension_potential g p hRext hRlt.le (W := fun _ k => -2 * k)
  have hP1nn : 0 ≤ exponentialDiskPotential g p (3 * R₃) := by
    rw [← hDiskEq (3 * R₃) (by positivity) h3RltExt,
      polarDiskPotential_eq_integral smoothB.continuous symmB gaussB originB hcontVpos (by positivity)]
    exact intervalIntegral.integral_nonneg (by positivity) fun r hr =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ _ =>
        mul_nonneg (hVposNN _) (signedPolarDensity_parameter_nonneg b hr.1 φ)
  have hP2nn : 0 ≤ exponentialDiskPotential g p (2 * β' * R₃) := by
    rw [← hDiskEq (2 * β' * R₃) (by positivity) h2βR,
      polarDiskPotential_eq_integral smoothB.continuous symmB gaussB originB hcontVpos (by positivity)]
    exact intervalIntegral.integral_nonneg (by positivity) fun r hr =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ _ =>
        mul_nonneg (hVposNN _) (signedPolarDensity_parameter_nonneg b hr.1 φ)
  have hW₁nn : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n))), 0 ≤ W₁ i := fun i _ => by
    dsimp only [W₁]; rw [hSamePot (3 * R₃) (by positivity) h3RltExt]
    exact intervalIntegral.integral_nonneg (by positivity) fun r hr =>
      intervalIntegral.integral_nonneg (hθmono i.castSucc_lt_succ).le fun φ _ =>
        mul_nonneg (hVposNN _) (signedPolarDensity_parameter_nonneg b hr.1 φ)
  have hW₂nn : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n))), 0 ≤ W₂ i := fun i _ => by
    dsimp only [W₂]; rw [hSamePot (2 * β' * R₃) (by positivity) h2βR]
    exact intervalIntegral.integral_nonneg (by positivity) fun r hr =>
      intervalIntegral.integral_nonneg (hθmono i.castSucc_lt_succ).le fun φ _ =>
        mul_nonneg (hVposNN _) (signedPolarDensity_parameter_nonneg b hr.1 φ)
  have hW₁sum : ∑ i ∈ (Finset.univ : Finset (Fin (2 * n))), W₁ i ≤ C₂ / (2 * R₃) * L_tot := by
    have hsum := cm2_sectorPotentialMass_sum_le_polarDiskPotential smoothB symmB posB gaussB originB
      hcontVpos hVposNN (R := 3 * R₃) (by positivity) (by rw [hθ0]) hθlast
    have hcongr : ∑ i : Fin (2 * n), W₁ i =
        ∑ i : Fin (2 * n), sectorPotentialMass b Vpos (3 * R₃) (θ i.castSucc) (θ i.succ) :=
      Finset.sum_congr rfl fun i _ => hSamePot (3 * R₃) (by positivity) h3RltExt _ _
    rw [hcongr]
    refine hsum.trans ?_
    rw [hDiskEq (3 * R₃) (by positivity) h3RltExt]
    have hterm : 0 ≤ β'⁻¹ ^ 10 * exponentialDiskPotential g p (2 * β' * R₃) := by positivity
    linarith only [hDoub, hterm]
  have hW₂sum : ∑ i ∈ (Finset.univ : Finset (Fin (2 * n))), W₂ i ≤
      C₂ * β' ^ 10 / (2 * R₃) * L_tot := by
    have hsum := cm2_sectorPotentialMass_sum_le_polarDiskPotential smoothB symmB posB gaussB originB
      hcontVpos hVposNN (R := 2 * β' * R₃) (by positivity) (by rw [hθ0]) hθlast
    have hcongr : ∑ i : Fin (2 * n), W₂ i =
        ∑ i : Fin (2 * n), sectorPotentialMass b Vpos (2 * β' * R₃) (θ i.castSucc) (θ i.succ) :=
      Finset.sum_congr rfl fun i _ => hSamePot (2 * β' * R₃) (by positivity) h2βR _ _
    rw [hcongr]
    refine hsum.trans ?_
    rw [hDiskEq (2 * β' * R₃) (by positivity) h2βR]
    have h1 : β'⁻¹ ^ 10 * exponentialDiskPotential g p (2 * β' * R₃) ≤ C₂ / (2 * R₃) * L_tot := by
      linarith only [hDoub, hP1nn]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ β' ^ 10)
    have hcancel : β' ^ 10 * (β'⁻¹ ^ 10 * exponentialDiskPotential g p (2 * β' * R₃)) =
        exponentialDiskPotential g p (2 * β' * R₃) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ'pos.ne', one_pow, one_mul]
    rw [hcancel] at hmul
    linarith only [hmul, show β' ^ 10 * (C₂ / (2 * R₃) * L_tot) = C₂ * β' ^ 10 / (2 * R₃) * L_tot by ring]
  obtain ⟨G, _, hGcard, hGgood⟩ := cm2_pigeonhole_two_masses (Finset.univ : Finset (Fin (2 * n)))
    hn_pos (by simp) W₁ W₂ hW₁nn hW₂nn hW₁sum hW₂sum
  -- Filter out at most one arc straddling `π`
  let G' : Finset (Fin (2 * n)) := G.filter fun i => θ i.succ ≤ Real.pi ∨ Real.pi ≤ θ i.castSucc
  have hG'card : n₀ ≤ G'.card := by
    have hbad : (G \ G').card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      have hiG : i ∈ G := (Finset.mem_sdiff.mp hi).1
      have hjG : j ∈ G := (Finset.mem_sdiff.mp hj).1
      have hiN : ¬(θ i.succ ≤ Real.pi ∨ Real.pi ≤ θ i.castSucc) :=
        fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiG, h⟩)
      have hjN : ¬(θ j.succ ≤ Real.pi ∨ Real.pi ≤ θ j.castSucc) :=
        fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjG, h⟩)
      push Not at hiN hjN
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := hθmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith only [hle, hiN.1, hjN.2]
      · have hle := hθmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        linarith only [hle, hjN.1, hiN.2]
    have hadd : (G \ G').card + G'.card = G.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ G)
    omega
  let aOf : Fin (2 * n) → ℝ := fun i =>
    if Real.pi ≤ θ i.castSucc then θ i.castSucc - 2 * Real.pi else θ i.castSucc
  let cOf : Fin (2 * n) → ℝ := fun i =>
    if Real.pi ≤ θ i.castSucc then θ i.succ - 2 * Real.pi else θ i.succ
  have hSectEq : ∀ i : Fin (2 * n),
      intrinsicSector g p (2 * β' * R₃) (aOf i) (cOf i) =
        intrinsicSector g p (2 * β' * R₃) (θ i.castSucc) (θ i.succ) := fun i => by
    by_cases hpi : Real.pi ≤ θ i.castSucc
    · simp only [aOf, cOf, hpi, ↓reduceIte, intrinsicSector, cm2_polarSector_sub_two_pi]
    · simp only [aOf, cOf, hpi, ↓reduceIte]
  refine ⟨2 * n, G', aOf, cOf, hG'card, ?_, ?_⟩
  · intro i hi
    have hiG : i ∈ G := (Finset.mem_filter.mp hi).1
    have hstrad : θ i.succ ≤ Real.pi ∨ Real.pi ≤ θ i.castSucc := (Finset.mem_filter.mp hi).2
    have h0le : 0 ≤ θ i.castSucc := by rw [← hθ0]; exact hθmono.monotone (Fin.zero_le _)
    have hle2pi : θ i.succ ≤ 2 * Real.pi := (hθmono.monotone (Fin.le_last _)).trans hθlast
    have hlt : θ i.castSucc < θ i.succ := hθmono i.castSucc_lt_succ
    have hSameR3 : ∀ u v, sectorArcLength b R₃ u v =
        sectorArcLength (hadamardMetricCoefficients g p) R₃ u v := fun u v => by
      apply intervalIntegral.integral_congr
      intro φ _
      have hre : |(polarParameterCLM (R₃, φ)).re| < R_ext := by simp [abs_of_pos hR₃, hR₃ltExt]
      exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
    have hW₁bound : W₁ i ≤ 28 * C₂ * (m₁ : ℝ) := by
      have h1 := (hGgood i hiG).1
      have h2 : 2 * (C₂ / (2 * R₃) * L_tot) / (n : ℝ) = 2 * C₂ * L_arc / R₃ := by
        rw [← h2nLarc]; push_cast; field_simp [hR₃.ne', hn_posR.ne']
      rw [h2] at h1
      have h3 : 2 * C₂ * L_arc / R₃ ≤ 2 * C₂ * (14 * (m₁ : ℝ) * R₃) / R₃ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLarc_le (by positivity)) hR₃.le
      have h4 : 2 * C₂ * (14 * (m₁ : ℝ) * R₃) / R₃ = 28 * C₂ * (m₁ : ℝ) := by
        field_simp [hR₃.ne']; ring
      linarith only [h1, h3, h4]
    have hW₂bound : W₂ i ≤ 28 * C₂ * (m₁ : ℝ) * β' ^ 10 := by
      have h1 := (hGgood i hiG).2
      have h2 : 2 * (C₂ * β' ^ 10 / (2 * R₃) * L_tot) / (n : ℝ) =
          2 * C₂ * β' ^ 10 * L_arc / R₃ := by
        rw [← h2nLarc]; push_cast; field_simp [hR₃.ne', hn_posR.ne']
      rw [h2] at h1
      have h3 : 2 * C₂ * β' ^ 10 * L_arc / R₃ ≤ 2 * C₂ * β' ^ 10 * (14 * (m₁ : ℝ) * R₃) / R₃ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLarc_le (by positivity)) hR₃.le
      have h4 : 2 * C₂ * β' ^ 10 * (14 * (m₁ : ℝ) * R₃) / R₃ = 28 * C₂ * (m₁ : ℝ) * β' ^ 10 := by
        field_simp [hR₃.ne']; ring
      linarith only [h1, h3, h4]
    by_cases hpi : Real.pi ≤ θ i.castSucc
    · simp only [aOf, cOf, hpi, ↓reduceIte]
      refine ⟨by linarith only [hpi], by linarith only [hlt], by linarith only [hle2pi, Real.pi_pos], ?_, ?_, ?_, ?_⟩
      · rw [← hSameR3, cm2_sectorArcLength_sub_two_pi, hθlen i]; exact hLarc_ge
      · rw [cm2_sectorArcLength_sub_two_pi, hθlen i]; exact hLarc_le
      · rw [cm2_sectorPotentialMass_sub_two_pi]; exact hW₁bound
      · rw [cm2_sectorPotentialMass_sub_two_pi]; exact hW₂bound
    · simp only [aOf, cOf, hpi, ↓reduceIte]
      have hsuccLe : θ i.succ ≤ Real.pi := hstrad.resolve_right hpi
      refine ⟨by linarith only [h0le, Real.pi_pos], hlt, hsuccLe, ?_, ?_, hW₁bound, hW₂bound⟩
      · rw [← hSameR3, hθlen i]; exact hLarc_ge
      · rw [hθlen i]; exact hLarc_le
  · intro i₁ _ i₂ _ hne12
    rw [hSectEq i₁, hSectEq i₂]
    have h0le : ∀ i : Fin (2 * n), 0 ≤ θ i.castSucc := fun i => by
      rw [← hθ0]; exact hθmono.monotone (Fin.zero_le _)
    have hle2pi : ∀ i : Fin (2 * n), θ i.succ ≤ 2 * Real.pi := fun i =>
      (hθmono.monotone (Fin.le_last _)).trans hθlast
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · exact cm2_intrinsicSector_disjoint g p (by linarith) hinj
        (h0le i₁) (hθmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)) (hle2pi i₂)
    · exact (cm2_intrinsicSector_disjoint g p (by linarith) hinj
        (h0le i₂) (hθmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)) (hle2pi i₁)).symm

/-! ### Helper 2: Step 9b `½`-stability on the matched polar annulus -/

private theorem cm2_thm04_step9_half_stable_annulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ q : M, ∀ y ∈ (chartAt ℂ q).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ q).symm) y)
    (hM : M ≃ₜ ℂ)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R_ext R₃ B_hi B_sheet r_sheet a₁' c₁' a₂' c₂' : ℝ} {S₁ S₂ : Set M}
    (hRext : 0 < R_ext) (hR₃ : 0 < R₃) (hBhi : 3 ≤ B_hi) (hBhiExt : B_hi * R₃ < R_ext)
    (hBsheet : 0 < B_sheet) (hrsheet : 0 < r_sheet) (h200Br : 200 * B_sheet * r_sheet ≤ 1)
    (ha₁' : -Real.pi ≤ a₁') (_ha₁'c₁' : a₁' < c₁') (hc₁' : c₁' ≤ Real.pi)
    (compact : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (normal : IsNormalIntrinsicBall g p (3 * R_ext))
    (hDisj : Disjoint S₁ S₂)
    {τ₁ θ₁ θ₂ : ℝ → ℝ}
    (hτ₁Cont : ContinuousOn τ₁ (Icc a₁' c₁'))
    (hτ₁Maps : MapsTo τ₁ (Icc a₁' c₁') (Icc 0 1))
    (hθ₁Inv : ∀ φ ∈ Icc a₁' c₁', θ₁ (τ₁ φ) = φ)
    (hθ₂Cont : ContinuousOn θ₂ (Icc 0 1))
    (hθ₂Maps : MapsTo θ₂ (Icc 0 1) (Icc a₂' c₂'))
    (hPt1 : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ φ ∈ Icc a₁' c₁',
      let y := framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))
      surfaceCurvatureScale Y y ≤ B_sheet ∧
      Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) ∧
      ∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
        ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet, G.parameter v ∈ S₁)
    (hPt2 : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ φ ∈ Icc a₂' c₂',
      let y := framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))
      Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) ∧
      ∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
        ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet, G.parameter v ∈ S₂)
    (hClose : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ₂ τ))))) -
        coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ₁ τ)))))‖ ≤
          cm2MatchedSheetRho r_sheet (1 / 2))
    {f : M → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compactf : HasCompactSupport f)
    (supportf : tsupport f ⊆ framedExpMap g p '' polarSectorAnnulus (3 / 2 * R₃) (B_hi * R₃) a₁' c₁') :
    0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f := by
  classical
  have : Nonempty M := ⟨p⟩
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain3 : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  let A_ann : Set ℂ := polarSectorAnnulus (3 / 2 * R₃) (B_hi * R₃) a₁' c₁'
  let U : Set M := framedExpMap g p '' A_ann
  have hAopen : IsOpen A_ann :=
    cm2_polarSectorAnnulus_isOpen (by positivity) ha₁' hc₁'
  have hAconn : IsPreconnected A_ann := cm2_polarSectorAnnulus_isPreconnected
  have hAsub3 : A_ann ⊆ ball (0 : ℂ) (3 * R_ext) := by
    rintro z ⟨r, hr, φ, _, rfl⟩
    rw [mem_ball_zero_iff, cm2_polarCartesian_norm (by linarith [hr.1]) φ]
    nlinarith [hr.2]
  have hcompB : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (B_hi * R₃)} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  obtain ⟨X, hXdata, hinjX, honY, hcoverK⟩ := minimal_surface_conformal_disk_cover embedded regular
    minimal conformalAtlas hM hcompB
  have hXan : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X z := fun z hz =>
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hXdata z hz).1 j)
  let D : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  obtain ⟨Φ, hΦsrc, hYΦ, hisoΦ⟩ := cm2_conformal_disk_partialDiffeomorph g embedded smoothY
    isometric regular D honY (fun z hz => (hXan z hz).contDiffAt)
    (fun z hz => (hXdata z hz).2.2) hinjX
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * R_ext), isOpen_ball⟩
  have hlocExp : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) Uexp :=
    (finite_exponential_metric_data g p isOpen_ball domain3 nonpos).2.2.2.2
  let Echart := injectiveLocalPartialChart Uexp hlocExp normal.injective
  have hUopen : IsOpen U := by
    change IsOpen (framedExpMap g p '' A_ann)
    rw [← injectiveLocalPartialChart_coe Uexp hlocExp normal.injective]
    have hsub : A_ann ⊆ Echart.source := by rw [injectiveLocalPartialChart_source]; exact hAsub3
    exact (Echart.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hsub).mpr hAopen
  have hUsubTgt : U ⊆ Φ.target := by
    rintro q ⟨z, hz, rfl⟩
    obtain ⟨r, hr, φ, _, rfl⟩ := hz
    have hdist : riemannianEDistOf g p
        (framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))) ≤
        ENNReal.ofReal (B_hi * R₃) := by
      have hnorm : ‖polarCartesian (polarParameterCLM (r, φ))‖ = r :=
        cm2_polarCartesian_norm (by linarith [hr.1]) φ
      have hz3 : polarCartesian (polarParameterCLM (r, φ)) ∈ ball (0 : ℂ) (3 * R_ext) := by
        rw [mem_ball_zero_iff, hnorm]; nlinarith [hr.2]
      exact (finite_exponential_distance_le_norm g p domain3 hz3).trans
        (ENNReal.ofReal_le_ofReal (by rw [hnorm]; exact hr.2.le))
    obtain ⟨w, hw, hwY⟩ := hcoverK _ hdist
    have hΦw : Φ w = framedExpMap g p (polarCartesian (polarParameterCLM (r, φ))) :=
      embedded.injective ((hYΦ w hw).trans hwY)
    rw [← hΦw]
    exact Φ.map_source (by rw [hΦsrc]; exact hw)
  have hUconn : IsPreconnected U := by
    have hcont : ContinuousOn (framedExpMap g p) A_ann := fun z hz =>
      (contMDiffAt_framedExpMap g p (domain3 z (hAsub3 hz))).continuousAt.continuousWithinAt
    exact hAconn.image _ hcont
  let Ωset : Set ℂ := Φ.source ∩ Φ ⁻¹' U
  have hΩopen : IsOpen Ωset :=
    Φ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Φ.open_source hUopen
  let Ω : TopologicalSpace.Opens ℂ := ⟨Ωset, hΩopen⟩
  have hΩsubD : (Ω : Set ℂ) ⊆ D := by rw [← hΦsrc]; exact inter_subset_left
  have hΩeqImg : Ωset = Φ.symm '' U := by
    ext z; constructor
    · rintro ⟨hzs, hzU⟩; exact ⟨Φ z, hzU, Φ.left_inv hzs⟩
    · rintro ⟨q, hqU, rfl⟩
      have hqt := hUsubTgt hqU
      have hri : Φ (Φ.symm q) = q := Φ.right_inv hqt
      refine ⟨Φ.map_target hqt, ?_⟩
      change Φ (Φ.symm q) ∈ U
      rw [hri]; exact hqU
  have hΩconn : IsPreconnected (Ω : Set ℂ) := by
    change IsPreconnected Ωset
    rw [hΩeqImg]
    exact hUconn.image _ (Φ.toOpenPartialHomeomorph.continuousOn_symm.mono hUsubTgt)
  have hΦimgΩ : Φ '' (Ω : Set ℂ) = U := by
    ext q; constructor
    · rintro ⟨z, ⟨_, hzU⟩, rfl⟩; exact hzU
    · intro hqU
      have hqt := hUsubTgt hqU
      have hri : Φ (Φ.symm q) = q := Φ.right_inv hqt
      refine ⟨Φ.symm q, ⟨Φ.map_target hqt, ?_⟩, hri⟩
      change Φ (Φ.symm q) ∈ U
      rw [hri]; exact hqU
  let ζ : ℂ → ℂ := fun z => Echart.symm (Φ z)
  have hζProp : ∀ z ∈ Ω, ζ z ∈ Complex.slitPlane ∧
      ‖ζ z‖ ∈ Ioo (3 / 2 * R₃) (B_hi * R₃) ∧ Complex.arg (ζ z) ∈ Ioo a₁' c₁' ∧
      polarCartesian (polarParameterCLM (‖ζ z‖, Complex.arg (ζ z))) = ζ z ∧
      framedExpMap g p (ζ z) = Φ z := fun z hz => by
    obtain ⟨w, hwA, hwEq⟩ := hz.2
    have hwSrc : w ∈ Echart.source := by rw [injectiveLocalPartialChart_source]; exact hAsub3 hwA
    have hζw : ζ z = w := by dsimp only [ζ]; rw [← hwEq]; exact Echart.left_inv hwSrc
    rw [hζw]
    obtain ⟨r, hr, φ, hφ, rfl⟩ := hwA
    have hrpos : 0 < r := by linarith only [hr.1, hR₃]
    obtain ⟨hslit, hnorm, harg⟩ := cm2_polarCartesian_norm_arg hrpos
      (lt_of_le_of_lt ha₁' hφ.1) (lt_of_lt_of_le hφ.2 hc₁')
    refine ⟨hslit, by rw [hnorm]; exact hr, by rw [harg]; exact hφ, ?_, hwEq⟩
    rw [hnorm, harg]
  have hζCont : ContinuousOn ζ Ω := by
    have hΦsubEtgt : Φ '' (Ω : Set ℂ) ⊆ Echart.target := by
      rw [hΦimgΩ]
      rintro _ ⟨w, hwA, rfl⟩
      exact Echart.map_source (by rw [injectiveLocalPartialChart_source]; exact hAsub3 hwA)
    exact Echart.toOpenPartialHomeomorph.continuousOn_symm.comp
      (Φ.toOpenPartialHomeomorph.continuousOn.mono inter_subset_left) fun z hz =>
        hΦsubEtgt ⟨z, hz, rfl⟩
  let matchMap : ℂ → M := fun z =>
    framedExpMap g p (polarCartesian (polarParameterCLM (‖ζ z‖, θ₂ (τ₁ (Complex.arg (ζ z))))))
  have hmatchCont : ContinuousOn matchMap Ω := by
    have hnormCont : ContinuousOn (fun z => ‖ζ z‖) Ω := continuous_norm.comp_continuousOn hζCont
    have hargCont : ContinuousOn (fun z => Complex.arg (ζ z)) Ω := fun z hz =>
      (Complex.continuousAt_arg (hζProp z hz).1).comp_continuousWithinAt (hζCont z hz)
    have hτCont : ContinuousOn (fun z => τ₁ (Complex.arg (ζ z))) Ω :=
      hτ₁Cont.comp hargCont fun z hz => Ioo_subset_Icc_self (hζProp z hz).2.2.1
    have hθ2Cont : ContinuousOn (fun z => θ₂ (τ₁ (Complex.arg (ζ z)))) Ω :=
      hθ₂Cont.comp hτCont fun z hz => hτ₁Maps (Ioo_subset_Icc_self (hζProp z hz).2.2.1)
    have hpolCont : ContinuousOn (fun z => polarCartesian (polarParameterCLM
        (‖ζ z‖, θ₂ (τ₁ (Complex.arg (ζ z)))))) Ω :=
      (polarCartesian_smooth.continuous.comp polarParameterCLM.continuous).comp_continuousOn
        (hnormCont.prodMk hθ2Cont)
    have hexpCont : ContinuousOn (framedExpMap g p) (ball (0 : ℂ) (3 * R_ext)) := fun w hw =>
      (contMDiffAt_framedExpMap g p (domain3 w hw)).continuousAt.continuousWithinAt
    exact hexpCont.comp hpolCont fun z hz => by
      rw [mem_ball_zero_iff, cm2_polarCartesian_norm (norm_nonneg _)]
      nlinarith [(hζProp z hz).2.1.2]
  have hPoint1 : ∀ z ∈ Ω, surfaceCurvatureScale Y (Φ z) ≤ B_sheet ∧
      Nonempty (UniformTangentGraph Y N (Φ z) B_sheet r_sheet) ∧
      ∀ G : UniformTangentGraph Y N (Φ z) B_sheet r_sheet,
        ∀ v ∈ ball (0 : normalReferencePlane (N (Φ z))) r_sheet, G.parameter v ∈ S₁ := fun z hz => by
    have hpz := hζProp z hz
    have hpp := hPt1 ‖ζ z‖ (Ioo_subset_Icc_self hpz.2.1) (Complex.arg (ζ z)) (Ioo_subset_Icc_self hpz.2.2.1)
    have hyeq : framedExpMap g p (polarCartesian (polarParameterCLM (‖ζ z‖, Complex.arg (ζ z)))) = Φ z := by
      rw [hpz.2.2.2.1, hpz.2.2.2.2]
    rwa [hyeq] at hpp
  have hPoint2 : ∀ z ∈ Ω, Nonempty (UniformTangentGraph Y N (matchMap z) B_sheet r_sheet) ∧
      ∀ G : UniformTangentGraph Y N (matchMap z) B_sheet r_sheet,
        ∀ v ∈ ball (0 : normalReferencePlane (N (matchMap z))) r_sheet, G.parameter v ∈ S₂ := fun z hz => by
    have hpz := hζProp z hz
    exact hPt2 ‖ζ z‖ (Ioo_subset_Icc_self hpz.2.1) _ (hθ₂Maps (hτ₁Maps (Ioo_subset_Icc_self hpz.2.2.1)))
  let G₁ : ∀ z ∈ Ω, UniformTangentGraph Y N (Φ z) B_sheet r_sheet :=
    fun z hz => Classical.choice (hPoint1 z hz).2.1
  let G₂ : ∀ z ∈ Ω, UniformTangentGraph Y N (matchMap z) B_sheet r_sheet :=
    fun z hz => Classical.choice (hPoint2 z hz).1
  have hcloseΩ : ∀ z ∈ Ω,
      ‖coordinateToEuclidean (Y (matchMap z)) - coordinateToEuclidean (Y (Φ z))‖ ≤
        cm2MatchedSheetRho r_sheet (1 / 2) := fun z hz => by
    have hpz := hζProp z hz
    have hcl := hClose ‖ζ z‖ (Ioo_subset_Icc_self hpz.2.1) (τ₁ (Complex.arg (ζ z)))
      (hτ₁Maps (Ioo_subset_Icc_self hpz.2.2.1))
    rw [hθ₁Inv _ (Ioo_subset_Icc_self hpz.2.2.1), hpz.2.2.2.1, hpz.2.2.2.2] at hcl
    exact hcl
  have hhalf := cm2_matched_sheet_normal_graph_delta_stable g embedded embedded smoothY isometric
    regular regular minimal minimal unit unit perpendicular perpendicular Ω hΩconn Φ
    inter_subset_left (fun z hz => hYΦ z (hΩsubD hz)) (fun z hz => hXan z (hΩsubD hz))
    (fun z hz => (hXdata z (hΩsubD hz)).2.1) (fun z hz => (hXdata z (hΩsubD hz)).2.2)
    (hinjX.mono hΩsubD) (fun z hz => hisoΦ z (hΩsubD hz)) hBsheet.le hrsheet
    (by norm_num : (0 : ℝ) < 1 / 2) h200Br (fun z hz => (hPoint1 z hz).1)
    matchMap hmatchCont G₁ G₂
    (fun z hz a ha b hb heq =>
      Set.disjoint_left.mp hDisj ((hPoint1 z hz).2.2 (G₁ z hz) a ha)
        ((embedded.injective heq) ▸ (hPoint2 z hz).2 (G₂ z hz) b hb))
    hcloseΩ smoothf compactf (by rw [hΦimgΩ]; exact supportf)
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hhalf

/-! ### Step 5–9 quantitative threshold and main theorem -/

/-- Explicit lower-bound factor `L(R₃) ≥ cm2Step9LengthLowerConst C₂ m₁ B_hi β' * R₃` required to
guarantee `n₀` non-wrap-around good sectors for the 2D finite `ε`-net pigeonhole. -/
def cm2Step9LengthLowerConst (C₂ : ℝ) (m₁ : ℕ) (B_hi β' : ℝ) : ℝ :=
  let M_pot2 : ℝ := 28 * C₂ * (m₁ : ℝ) * β' ^ 10
  let C_curv : ℝ := 128 * max (lemma110AssemblyCorollaryConstant 3072 M_pot2) 1
  let ρ_fac : ℝ := cm2Step9SheetRadiusFactor C_curv
  let C_lip : ℝ := cm2SectorStretchConst (2 * C_curv) B_hi
  let M_arc : ℝ := 14 * (m₁ : ℝ) + 7 + 14 * C₂ * (m₁ : ℝ)
  let L_lip : ℝ := max 1 (C_lip * M_arc)
  let α_net : ℝ := cm2MatchedSheetRho ρ_fac (1 / 2)
  let n₀ : ℕ := cm2FiniteNetCard (3 / 2) B_hi 1 B_hi L_lip α_net
  2 * ((m₁ : ℝ) + 6) * ((n₀ : ℝ) + 2)

theorem cm2Step9LengthLowerConst_pos {C₂ B_hi β' : ℝ} {m₁ : ℕ} (hm₁ : 0 < m₁) :
    0 < cm2Step9LengthLowerConst C₂ m₁ B_hi β' := by
  dsimp only [cm2Step9LengthLowerConst]
  have : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  positivity

/-- **CM II Theorem 0.4, Steps 5–9**: given an embedded minimal topological plane `M ≃ₜ ℂ` and
radius `R₃` satisfying the Step 3 length lower bound and Step 4 curvature-mass doubling bound,
produces a `½`-stable open set `U` and a polar subsector `[2 R₃, (B_hi - 1) R₃] × [θ₁, θ₂]`
with exact arc length `m₁ * (2 R₃)`, turning bound `≤ (14 C₂ + 7) m₁`, and `R₃/4`-tube inside `U`. -/
theorem cm2_thm04_step5_to_step9
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ q : M, ∀ y ∈ (chartAt ℂ q).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ q).symm) y)
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R_ext R₃ C₂ B_hi β' : ℝ} {m₁ : ℕ}
    (hRext : 0 < R_ext) (hR₃ : 0 < R₃) (hC₂ : 0 < C₂) (hBhi : 3 ≤ B_hi)
    (hβ' : B_hi + 1 ≤ 2 * β') (h2βR : 2 * β' * R₃ < R_ext) (hm₁ : 0 < m₁)
    (compact : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (proper : IsClosed (range Y ∩ closedBall (Y p) (3 * R_ext)))
    (normal : IsNormalIntrinsicBall g p (3 * R_ext))
    (hLen : cm2Step9LengthLowerConst C₂ m₁ B_hi β' * R₃ ≤
      polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃)
    (hDoub : exponentialDiskPotential g p (3 * R₃) +
        β'⁻¹ ^ 10 * exponentialDiskPotential g p (2 * β' * R₃) ≤
      C₂ / (2 * R₃) * polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃) :
    ∃ (U : Set M) (θ₁ θ₂ : ℝ),
      θ₁ < θ₂ ∧ θ₂ - θ₁ ≤ 2 * Real.pi ∧
      (∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f) ∧
      (∫ θ in θ₁..θ₂, signedPolarDensity (hadamardMetricCoefficients g p)
        (polarParameterCLM (2 * R₃, θ)) = (m₁ : ℝ) * (2 * R₃)) ∧
      (∫ θ in θ₁..θ₂, radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))
        (polarParameterCLM (2 * R₃, θ)) ≤ (14 * C₂ + 7) * (m₁ : ℝ)) ∧
      (∀ r ∈ Icc (2 * R₃) ((B_hi - 1) * R₃), ∀ θ ∈ Icc θ₁ θ₂,
        {x | riemannianEDistOf g (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ)))) x ≤
          ENNReal.ofReal (R₃ / 4)} ⊆ U) := by
  classical
  -- Unpack constants matching `cm2Step9LengthLowerConst`
  set M_pot2 : ℝ := 28 * C₂ * (m₁ : ℝ) * β' ^ 10 with hMpot2def
  set C_curv : ℝ := 128 * max (lemma110AssemblyCorollaryConstant 3072 M_pot2) 1 with hCcurvdef
  set ρ_fac : ℝ := cm2Step9SheetRadiusFactor C_curv with hρfacdef
  set B_sheet : ℝ := Real.sqrt C_curv / R₃ with hBsheetdef
  set r_sheet : ℝ := R₃ * ρ_fac with hrsheetdef
  set C_lip : ℝ := cm2SectorStretchConst (2 * C_curv) B_hi with hClipdef
  set M_arc : ℝ := 14 * (m₁ : ℝ) + 7 + 14 * C₂ * (m₁ : ℝ) with hMarcdef
  set L_lip : ℝ := max 1 (C_lip * M_arc) with hLlipdef
  set α_net : ℝ := cm2MatchedSheetRho ρ_fac (1 / 2) with hαnetdef
  set n₀ : ℕ := cm2FiniteNetCard (3 / 2) B_hi 1 B_hi L_lip α_net with hn₀def
  have hm1pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm1ge1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hβ'ge2 : 2 ≤ β' := by linarith only [hBhi, hβ']
  have hMpot2nn : 0 ≤ M_pot2 := by positivity
  have hCcurv_pos : 0 < C_curv := by
    have : (1 : ℝ) ≤ max (lemma110AssemblyCorollaryConstant 3072 M_pot2) 1 := le_max_right _ _
    linarith only [hCcurvdef, this]
  have hρfac_pos : 0 < ρ_fac := cm2Step9SheetRadiusFactor_pos C_curv
  have hBsheet_pos : 0 < B_sheet := by positivity
  have hrsheet_pos : 0 < r_sheet := by positivity
  have h200Br : 200 * B_sheet * r_sheet ≤ 1 := by
    have hsq : 0 < Real.sqrt C_curv := Real.sqrt_pos.mpr hCcurv_pos
    have hmax : max C_curv 1 = C_curv := max_eq_left (by
      have : (1 : ℝ) ≤ max (lemma110AssemblyCorollaryConstant 3072 M_pot2) 1 := le_max_right _ _
      linarith only [hCcurvdef, this])
    have h1 : ρ_fac ≤ 1 / (200 * Real.sqrt C_curv) := by
      rw [hρfacdef, cm2Step9SheetRadiusFactor, hmax]; exact min_le_right _ _
    have h2 : 200 * B_sheet * r_sheet = 200 * Real.sqrt C_curv * ρ_fac := by
      rw [hBsheetdef, hrsheetdef]; field_simp [hR₃.ne']
    rw [h2]
    calc 200 * Real.sqrt C_curv * ρ_fac
        ≤ 200 * Real.sqrt C_curv * (1 / (200 * Real.sqrt C_curv)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp [hsq.ne']
  have hαnet_pos : 0 < α_net := cm2MatchedSheetRho_pos hρfac_pos (by norm_num)
  have hClip_pos : 0 < C_lip := lt_of_lt_of_le zero_lt_one (cm2SectorStretchConst_ge_one _ _)
  have hLlip_pos : 0 < L_lip := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₃ltExt : R₃ < R_ext := by nlinarith only [hR₃, hBhi, hβ', h2βR]
  have h3RltExt : 3 * R₃ < R_ext := by nlinarith only [hR₃, hBhi, hβ', h2βR]
  have hBhiExt : B_hi * R₃ < R_ext := by nlinarith only [hR₃, hBhi, hβ', h2βR]
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain3 : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain3 nonpos
  let V : ℂ → ℝ := fun w => -2 * coefficientSectional b w 1 I
  have hcontV : Continuous V := (planar_coefficientSectional_continuous smoothB symmB posB).const_mul (-2)
  have hnonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ V z := fun z hz => by
    dsimp only [V]
    rw [coefficientSectional_germ (exponential_radial_extension_germ g p hRext hz) 1 I]
    linarith [finite_exponential_gaussian_nonpositive g p isOpen_ball domain3 nonpos
      (ball_subset_ball (by linarith) hz)]
  -- Steps 5–6: Extract `G'` of size `≥ n₀` in `[-π, π]` with pairwise disjoint sectors
  obtain ⟨N_sec, G', aOf, cOf, hG'card, hGood, hDisj⟩ :=
    cm2_thm04_step5_to_step6_good_sectors g p hRext hR₃ hC₂ hβ'ge2 h2βR hm₁
      domain3 nonpos normal.injective hLen hDoub
  -- Carve nested subsectors + curvature/sheet data on every `i ∈ G'`
  have hCarveEx : ∀ i ∈ G',
      ∃ a' a'' c'' c' : ℝ,
        aOf i < a' ∧ a' < a'' ∧ a'' < c'' ∧ c'' < c' ∧ c' < cOf i ∧
        sectorArcLength (hadamardMetricCoefficients g p) R₃ (aOf i) a' = R₃ ∧
        sectorArcLength (hadamardMetricCoefficients g p) R₃ c' (cOf i) = R₃ ∧
        sectorArcLength (hadamardMetricCoefficients g p) R₃ a' a'' = R₃ ∧
        sectorArcLength (hadamardMetricCoefficients g p) R₃ c'' c' = R₃ ∧
        ((m₁ : ℝ) + 2) * R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ a'' c'' ∧
        (∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ φ ∈ Icc a' c',
          let y := framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))
          (∀ q, riemannianEDistOf g y q < ENNReal.ofReal (R₃ / 2) →
            q ∈ intrinsicSector g p (2 * β' * R₃) (aOf i) (cOf i)) ∧
          (∀ y', riemannianEDistOf g y y' ≤ ENNReal.ofReal (R₃ / 4) →
            surfaceCurvatureScale Y y' ≤ B_sheet) ∧
          Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) ∧
          (∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
            ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet,
              G.parameter v ∈ intrinsicSector g p (2 * β' * R₃) (aOf i) (cOf i))) ∧
        (∀ φ ∈ Icc a' c', ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃),
          signedPolarDensity b (polarParameterCLM (r, φ)) ≤
            C_lip * signedPolarDensity b (polarParameterCLM (2 * R₃, φ))) := fun i hi => by
    obtain ⟨ha, hac, hc, hLmin, _, _, hPot2⟩ := hGood i hi
    exact cm2_sector_subsector_curvature_and_sheets g embedded smoothY isometric regular minimal hM
      continuousN unit perpendicular p hRext hR₃ (by linarith only [hBhi]) hβ' h2βR hMpot2nn hm₁
      compact proper normal ha hac hc hLmin hPot2
  let a'Of : Fin N_sec → ℝ := fun i => if h : i ∈ G' then (hCarveEx i h).choose else 0
  let a''Of : Fin N_sec → ℝ := fun i => if h : i ∈ G' then (hCarveEx i h).choose_spec.choose else 0
  let c''Of : Fin N_sec → ℝ := fun i =>
    if h : i ∈ G' then (hCarveEx i h).choose_spec.choose_spec.choose else 0
  let c'Of : Fin N_sec → ℝ := fun i =>
    if h : i ∈ G' then (hCarveEx i h).choose_spec.choose_spec.choose_spec.choose else 0
  have hCarveSpec : ∀ i ∈ G',
      aOf i < a'Of i ∧ a'Of i < a''Of i ∧ a''Of i < c''Of i ∧ c''Of i < c'Of i ∧ c'Of i < cOf i ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ (aOf i) (a'Of i) = R₃ ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ (c'Of i) (cOf i) = R₃ ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ (a'Of i) (a''Of i) = R₃ ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ (c''Of i) (c'Of i) = R₃ ∧
      ((m₁ : ℝ) + 2) * R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ (a''Of i) (c''Of i) ∧
      (∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ φ ∈ Icc (a'Of i) (c'Of i),
        let y := framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))
        (∀ q, riemannianEDistOf g y q < ENNReal.ofReal (R₃ / 2) →
          q ∈ intrinsicSector g p (2 * β' * R₃) (aOf i) (cOf i)) ∧
        (∀ y', riemannianEDistOf g y y' ≤ ENNReal.ofReal (R₃ / 4) →
          surfaceCurvatureScale Y y' ≤ B_sheet) ∧
        Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) ∧
        (∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
          ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet,
            G.parameter v ∈ intrinsicSector g p (2 * β' * R₃) (aOf i) (cOf i))) ∧
      (∀ φ ∈ Icc (a'Of i) (c'Of i), ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃),
        signedPolarDensity b (polarParameterCLM (r, φ)) ≤
          C_lip * signedPolarDensity b (polarParameterCLM (2 * R₃, φ))) := fun i hi => by
    simpa only [a'Of, a''Of, c''Of, c'Of, hi, ↓reduceDIte] using
      (hCarveEx i hi).choose_spec.choose_spec.choose_spec.choose_spec
  -- Normalized arclength homeomorphism at `2 * R₃` on `[a'Of i, c'Of i]`
  let J2 : ℝ → ℝ := fun φ => signedPolarDensity b (polarParameterCLM (2 * R₃, φ))
  have hJ2cont : Continuous J2 :=
    (signedPolarDensity_smooth smoothB posB).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
  have hJ2pos : ∀ φ, 0 < J2 φ := fun φ => by
    have h2 := (cm2_signedPolarDensity_convex_monotone smoothB symmB posB gaussB originB
      hRext.le hnonposK φ).2.1 (2 * R₃) ⟨by positivity, by linarith only [h3RltExt, hR₃]⟩
    linarith only [h2, hR₃]
  let τOfMap : Fin N_sec → ℝ → ℝ := fun i φ =>
    (∫ ψ in (a'Of i)..φ, J2 ψ) / (∫ ψ in (a'Of i)..(c'Of i), J2 ψ)
  have hHomeoEx : ∀ i ∈ G',
      ∃ θOf : ℝ → ℝ,
        ContinuousOn θOf (Icc 0 1) ∧
        ContinuousOn (τOfMap i) (Icc (a'Of i) (c'Of i)) ∧
        MapsTo θOf (Icc 0 1) (Icc (a'Of i) (c'Of i)) ∧
        MapsTo θOf (Ioo 0 1) (Ioo (a'Of i) (c'Of i)) ∧
        MapsTo (τOfMap i) (Icc (a'Of i) (c'Of i)) (Icc 0 1) ∧
        MapsTo (τOfMap i) (Ioo (a'Of i) (c'Of i)) (Ioo 0 1) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, τOfMap i (θOf τ) = τ) ∧
        (∀ φ ∈ Icc (a'Of i) (c'Of i), θOf (τOfMap i φ) = φ) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1,
          sectorArcLength b (2 * R₃) (a'Of i) (θOf τ) =
            τ * sectorArcLength b (2 * R₃) (a'Of i) (c'Of i)) := fun i hi => by
    obtain ⟨_, h1, h2, h3, _⟩ := hCarveSpec i hi
    have hlt : a'Of i < c'Of i := by linarith only [h1, h2, h3]
    obtain ⟨_, θOf, hrest⟩ := cm2_sector_arclength_homeo hlt hJ2cont (fun φ _ => hJ2pos φ)
    exact ⟨θOf, hrest⟩
  let θOfMap : Fin N_sec → ℝ → ℝ := fun i => if h : i ∈ G' then (hHomeoEx i h).choose else fun _ => 0
  have hHomeoSpec : ∀ i ∈ G',
      ContinuousOn (θOfMap i) (Icc 0 1) ∧
      ContinuousOn (τOfMap i) (Icc (a'Of i) (c'Of i)) ∧
      MapsTo (θOfMap i) (Icc 0 1) (Icc (a'Of i) (c'Of i)) ∧
      MapsTo (θOfMap i) (Ioo 0 1) (Ioo (a'Of i) (c'Of i)) ∧
      MapsTo (τOfMap i) (Icc (a'Of i) (c'Of i)) (Icc 0 1) ∧
      MapsTo (τOfMap i) (Ioo (a'Of i) (c'Of i)) (Ioo 0 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, τOfMap i (θOfMap i τ) = τ) ∧
      (∀ φ ∈ Icc (a'Of i) (c'Of i), θOfMap i (τOfMap i φ) = φ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        sectorArcLength b (2 * R₃) (a'Of i) (θOfMap i τ) =
          τ * sectorArcLength b (2 * R₃) (a'Of i) (c'Of i)) := fun i hi => by
    simpa only [θOfMap, hi, ↓reduceDIte] using (hHomeoEx i hi).choose_spec
  -- Step 9a: Apply the 2D finite `ε`-net pigeonhole on `G'`
  let ΦMap : Fin N_sec → ℝ × ℝ → SurfaceEuclideanSpace := fun i q =>
    R₃⁻¹ • (coordinateToEuclidean (Y (framedExpMap g p
      (polarCartesian (polarParameterCLM (q.1 * R₃, θOfMap i q.2))))) - coordinateToEuclidean (Y p))
  have hΦProps : ∀ i ∈ G',
      (∀ q ∈ Icc (3 / 2) B_hi ×ˢ Icc (0 : ℝ) 1, ‖ΦMap i q‖ ≤ B_hi) ∧
      (∀ q₁ ∈ Icc (3 / 2) B_hi ×ˢ Icc (0 : ℝ) 1, ∀ q₂ ∈ Icc (3 / 2) B_hi ×ˢ Icc (0 : ℝ) 1,
        ‖ΦMap i q₁ - ΦMap i q₂‖ ≤ L_lip * (|q₁.1 - q₂.1| + |q₁.2 - q₂.2|)) := fun i hi => by
    obtain ⟨ha, _, hc, _, hLmax, hPot1, _⟩ := hGood i hi
    obtain ⟨haa', ha'a'', ha''c'', hc''c', hc'c, _, _, _, _, _, _, hRat⟩ := hCarveSpec i hi
    obtain ⟨_, _, hθMaps, _, _, _, _, _, hθArc⟩ := hHomeoSpec i hi
    have hL2le : sectorArcLength b (2 * R₃) (a'Of i) (c'Of i) ≤ M_arc * R₃ :=
      cm2_sectorArcLength_two_R3_le smoothB symmB posB gaussB originB hR₃ h3RltExt hnonposK
        ha haa'.le (by linarith only [ha'a'', ha''c'', hc''c']) hc'c.le hc hLmax hPot1
    exact cm2_sector_rescaled_map_lipschitz g smoothY isometric p hRext hR₃
      (by linarith only [hBhi]) hBhiExt (by linarith only [ha'a'', ha''c'', hc''c'])
      hClip_pos.le (by positivity) domain3 nonpos hθMaps hθArc hL2le hRat
  obtain ⟨i₁, hi₁, i₂, hi₂, hne12, hClose12⟩ := cm2_finite_net_lipschitz_maps_2d
    (U_lo := 3 / 2) (U_hi := B_hi) (T_hi := 1) (M_bd := B_hi) (L_lip := L_lip) (α := α_net)
    (by linarith only [hBhi]) zero_lt_one (by linarith only [hBhi]) hLlip_pos hαnet_pos
    G' hG'card ΦMap (fun i hi => (hΦProps i hi).1) (fun i hi => (hΦProps i hi).2)
  -- Unpack matched sectors `i₁, i₂` cleanly
  obtain ⟨ha1, _, hc1, _, _, hPot1_1, _⟩ := hGood i₁ hi₁
  obtain ⟨haa'1, ha'a''1, ha''c''1, hc''c'1, hc'c1, _, _, hLa'a''1, hLc''c'1, hLmid1, hPP1, _⟩ :=
    hCarveSpec i₁ hi₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPP2, _⟩ := hCarveSpec i₂ hi₂
  obtain ⟨_, hτ1Cont, _, _, hτ1Maps, _, _, hθ1Inv, _⟩ := hHomeoSpec i₁ hi₁
  obtain ⟨hθ2Cont, _, hθ2Maps, _, _, _, _, _, _⟩ := hHomeoSpec i₂ hi₂
  -- Step 9b: `½`-stability on `U`
  let U : Set M := framedExpMap g p '' polarSectorAnnulus (3 / 2 * R₃) (B_hi * R₃) (a'Of i₁) (c'Of i₁)
  have hCloseRaw : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₂ τ))))) -
        coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₁ τ)))))‖ ≤
          cm2MatchedSheetRho r_sheet (1 / 2) := by
    intro r hr τ hτ
    set u : ℝ := r / R₃ with hudef
    have huMem : u ∈ Icc (3 / 2) B_hi :=
      ⟨(le_div_iff₀ hR₃).mpr hr.1, (div_le_iff₀ hR₃).mpr hr.2⟩
    have hcl := hClose12 (u, τ) ⟨huMem, hτ⟩
    have huR : u * R₃ = r := div_mul_cancel₀ r hR₃.ne'
    have hdiff : ΦMap i₁ (u, τ) - ΦMap i₂ (u, τ) =
        R₃⁻¹ • (coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₁ τ))))) -
          coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₂ τ)))))) := by
      dsimp only [ΦMap]; rw [huR, ← smul_sub]; congr 1; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR₃), norm_sub_rev] at hcl
    have hmul := mul_le_mul_of_nonneg_left hcl hR₃.le
    have hsimp : R₃ * (R₃⁻¹ * ‖coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₂ τ))))) -
        coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₁ τ)))))‖) =
        ‖coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₂ τ))))) -
        coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θOfMap i₁ τ)))))‖ := by
      field_simp [hR₃.ne']
    rw [hsimp] at hmul
    have hrhoEq : R₃ * α_net = cm2MatchedSheetRho r_sheet (1 / 2) := by
      rw [hαnetdef, hrsheetdef]; unfold cm2MatchedSheetRho; ring
    linarith only [hmul, hrhoEq]
  have hUhalfStable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f :=
    fun _ smoothf compactf supportf =>
      cm2_thm04_step9_half_stable_annulus g embedded smoothY isometric regular minimal conformalAtlas
        hM unit perpendicular p hRext hR₃ hBhi hBhiExt hBsheet_pos hrsheet_pos h200Br
        (by linarith only [ha1, haa'1]) (by linarith only [ha'a''1, ha''c''1, hc''c'1])
        (by linarith only [hc1, hc'c1]) compact normal (hDisj i₁ hi₁ i₂ hi₂ hne12)
        hτ1Cont hτ1Maps hθ1Inv hθ2Cont hθ2Maps
        (fun r hr φ hφ => ⟨(hPP1 r hr φ hφ).2.1 _ (by rw [riemannianEDistOf_self]; exact bot_le),
          (hPP1 r hr φ hφ).2.2.1, (hPP1 r hr φ hφ).2.2.2⟩)
        (fun r hr φ hφ => ⟨(hPP2 r hr φ hφ).2.2.1, (hPP2 r hr φ hφ).2.2.2⟩)
        hCloseRaw smoothf compactf supportf
  -- Carve `[θ₁, θ₂] ⊆ [a''Of i₁, c''Of i₁]` with exact arc length `m₁ * (2 * R₃)` at `2 * R₃`
  have hSame2R3 : ∀ u v, sectorArcLength b (2 * R₃) u v =
      sectorArcLength (hadamardMetricCoefficients g p) (2 * R₃) u v := fun u v => by
    apply intervalIntegral.integral_congr
    intro φ _
    have hre : |(polarParameterCLM (2 * R₃, φ)).re| < R_ext := by
      simp [abs_of_pos (by positivity : (0 : ℝ) < 2 * R₃)]; linarith only [h3RltExt, hR₃]
    exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
  have hL2mid : ((m₁ : ℝ) + 2) * (2 * R₃) ≤ sectorArcLength b (2 * R₃) (a''Of i₁) (c''Of i₁) := by
    have hrat := cm2_sectorArcLength_ratio_monotone smoothB symmB posB gaussB originB
      (r₁ := R₃) (r₂ := 2 * R₃) hR₃ (by linarith only [hR₃]) (by linarith only [h3RltExt, hR₃])
      ha''c''1.le hnonposK
    have hSameR3 : sectorArcLength b R₃ (a''Of i₁) (c''Of i₁) =
        sectorArcLength (hadamardMetricCoefficients g p) R₃ (a''Of i₁) (c''Of i₁) := by
      apply intervalIntegral.integral_congr
      intro φ _
      have hre : |(polarParameterCLM (R₃, φ)).re| < R_ext := by simp [abs_of_pos hR₃, hR₃ltExt]
      exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
    rw [hSameR3] at hrat
    have hmul : 2 * (((m₁ : ℝ) + 2) * R₃) ≤
        (2 * R₃ / R₃) * sectorArcLength (hadamardMetricCoefficients g p) R₃ (a''Of i₁) (c''Of i₁) := by
      rw [show 2 * R₃ / R₃ = 2 by field_simp [hR₃.ne']]
      linarith only [hLmid1]
    linarith only [hrat, hmul]
  let F2 : ℝ → ℝ := fun φ => sectorArcLength b (2 * R₃) (a''Of i₁) φ
  have hF2cont : Continuous F2 :=
    intervalIntegral.continuous_primitive (fun u v => hJ2cont.intervalIntegrable u v) (a''Of i₁)
  have hF20 : F2 (a''Of i₁) = 0 := by simp [F2, sectorArcLength]
  have hF2mem : (m₁ : ℝ) * (2 * R₃) ∈ Icc (F2 (a''Of i₁)) (F2 (c''Of i₁)) := by
    refine ⟨by rw [hF20]; positivity, ?_⟩
    dsimp only [F2]
    nlinarith only [hL2mid, hR₃]
  obtain ⟨θ₂, hθ₂Icc, hF2θ₂⟩ := intermediate_value_Icc ha''c''1.le hF2cont.continuousOn hF2mem
  have hθ₁ltθ₂ : a''Of i₁ < θ₂ := by
    refine lt_of_le_of_ne hθ₂Icc.1 ?_
    intro heq; rw [← heq, hF20] at hF2θ₂; nlinarith only [hF2θ₂, hm1pos, hR₃]
  have hwidth : θ₂ - a''Of i₁ ≤ 2 * Real.pi := by
    linarith only [ha1, hc1, haa'1, ha'a''1, hc''c'1, hc'c1, hθ₂Icc.2]
  have hTurn : (∫ φ in (a''Of i₁)..θ₂,
      radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))
        (polarParameterCLM (2 * R₃, φ))) ≤ (14 * C₂ + 7) * (m₁ : ℝ) := by
    have hSameRad : (∫ φ in (a''Of i₁)..θ₂,
        radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))
          (polarParameterCLM (2 * R₃, φ))) =
        ∫ φ in (a''Of i₁)..θ₂,
          radialPartial (signedPolarDensity b) (polarParameterCLM (2 * R₃, φ)) := by
      apply intervalIntegral.integral_congr
      intro φ _
      have hre : |(polarParameterCLM (2 * R₃, φ)).re| < R_ext := by
        simp [abs_of_pos (by positivity : (0 : ℝ) < 2 * R₃)]; linarith only [h3RltExt, hR₃]
      have hgerm := radialMetricExtension_density_germ (hadamardMetricCoefficients g p) hRext hre
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hgerm.fderiv_eq).symm
    have hjac : ∀ z : ℂ, 0 < z.re → V (polarCartesian z) * signedPolarDensity b z =
        2 * radialPartial (radialPartial (signedPolarDensity b)) z :=
      gauss_metric_jacobi smoothB symmB posB gaussB originB
    rw [hSameRad, cm2_sector_arcLength_radial_derivative_gauss_bonnet smoothB posB originB
      hjac (by positivity) (a''Of i₁) θ₂]
    have hpm := cm2_sectorPotentialMass_mono smoothB posB hcontV
      (R₁ := 2 * R₃) (R₂ := 3 * R₃) (a₁ := a''Of i₁) (c₁ := θ₂) (a₂ := aOf i₁) (c₂ := cOf i₁)
      (by positivity) (by linarith only [hR₃]) h3RltExt hnonposK
      (by linarith only [haa'1, ha'a''1]) hθ₁ltθ₂.le
      (by linarith only [hθ₂Icc.2, hc''c'1, hc'c1])
    have h2pi7 : θ₂ - a''Of i₁ ≤ 7 := by linarith only [hwidth, Real.pi_lt_d2]
    nlinarith only [hpm, hPot1_1, h2pi7, hm1ge1]
  -- Tube containment `B̄_{R₃/4}(exp_p(r e^{iθ})) ⊆ U`
  have hTube : ∀ r ∈ Icc (2 * R₃) ((B_hi - 1) * R₃), ∀ φ ∈ Icc (a''Of i₁) θ₂,
      {x | riemannianEDistOf g (framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))) x ≤
        ENNReal.ofReal (R₃ / 4)} ⊆ U := by
    intro r hr φ hφ q hq
    have hnormalExt : IsNormalIntrinsicBall g p R_ext := normal.mono (by linarith only [hRext])
    have hSameR3' : ∀ u v, sectorArcLength b R₃ u v =
        sectorArcLength (hadamardMetricCoefficients g p) R₃ u v := fun u v => by
      apply intervalIntegral.integral_congr
      intro ψ _
      have hre : |(polarParameterCLM (R₃, ψ)).re| < R_ext := by simp [abs_of_pos hR₃, hR₃ltExt]
      exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
    have hLeft : R₃ / 3 ≤ ((r - R₃ / 3) / R₃) *
        sectorArcLength (hadamardMetricCoefficients g p) R₃ (a'Of i₁) φ := by
      have hsub : R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ (a'Of i₁) φ := by
        rw [← hSameR3', ← cm2_sectorArcLength_add_adjacent smoothB posB R₃ (a'Of i₁) (a''Of i₁) φ,
          hSameR3', hLa'a''1]
        have hnn := cm2_sectorArcLength_nonneg b hR₃.le hφ.1
        linarith only [hnn]
      have hrat : 1 ≤ (r - R₃ / 3) / R₃ := (one_le_div hR₃).mpr (by linarith only [hr.1, hR₃])
      have hmul := mul_le_mul hrat hsub hR₃.le (by linarith only [hrat])
      linarith only [hmul, hR₃]
    have hRight : R₃ / 3 ≤ ((r - R₃ / 3) / R₃) *
        sectorArcLength (hadamardMetricCoefficients g p) R₃ φ (c'Of i₁) := by
      have hsub : R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ φ (c'Of i₁) := by
        rw [← hSameR3', ← cm2_sectorArcLength_add_adjacent smoothB posB R₃ φ (c''Of i₁) (c'Of i₁),
          hSameR3', hSameR3', hLc''c'1]
        have hnn := cm2_sectorArcLength_nonneg (hadamardMetricCoefficients g p) hR₃.le (hφ.2.trans hθ₂Icc.2)
        linarith only [hnn]
      have hrat : 1 ≤ (r - R₃ / 3) / R₃ := (one_le_div hR₃).mpr (by linarith only [hr.1, hR₃])
      have hmul := mul_le_mul hrat hsub hR₃.le (by linarith only [hrat])
      linarith only [hmul, hR₃]
    have hlt3 : riemannianEDistOf g
        (framedExpMap g p (polarCartesian (polarParameterCLM (r, φ)))) q <
        ENNReal.ofReal (R₃ / 3) :=
      lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hR₃]))
    have hinSect := cm2_intrinsic_ball_subset_sector_of_ref_radius g p hRext
      (R := r + R₃ / 3) (by nlinarith only [hr.2, hBhiExt, hR₃]) hR₃ (by linarith only [hr.1, hR₃])
      (by positivity) (by linarith only [hr.1, hR₃]) le_rfl (lt_of_lt_of_le ha'a''1 hφ.1)
      (lt_of_le_of_lt (hφ.2.trans hθ₂Icc.2) hc''c'1) domain3 nonpos hnormalExt
      hLeft hRight q hlt3
    obtain ⟨z, ⟨r', hr', φ', hφ', rfl⟩, rfl⟩ := hinSect
    refine ⟨polarCartesian (polarParameterCLM (r', φ')), ⟨r', ⟨?_, ?_⟩, φ', hφ', rfl⟩, rfl⟩
    · have hnorm1 : ‖polarCartesian (polarParameterCLM (r, φ))‖ = r :=
        cm2_polarCartesian_norm (by linarith only [hr.1, hR₃]) φ
      have hnorm2 : ‖polarCartesian (polarParameterCLM (r', φ'))‖ = r' :=
        cm2_polarCartesian_norm hr'.1.le φ'
      have hz1 : polarCartesian (polarParameterCLM (r, φ)) ∈ ball (0 : ℂ) (3 * R_ext) := by
        rw [mem_ball_zero_iff, hnorm1]; nlinarith only [hr.2, hBhiExt, hR₃, hRext]
      have hz2 : polarCartesian (polarParameterCLM (r', φ')) ∈ ball (0 : ℂ) (3 * R_ext) := by
        rw [mem_ball_zero_iff, hnorm2]; nlinarith only [hr'.2, hr.2, hBhiExt, hR₃, hRext]
      have hd1 := normal.distance _ hz1
      have hd2 := normal.distance _ hz2
      rw [hnorm1] at hd1; rw [hnorm2] at hd2
      have htri := riemannianEDistOf_triangle g p
        (framedExpMap g p (polarCartesian (polarParameterCLM (r', φ'))))
        (framedExpMap g p (polarCartesian (polarParameterCLM (r, φ))))
      rw [hd1, hd2, riemannianEDistOf_comm] at htri
      have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (r' + R₃ / 4) := by
        rw [ENNReal.ofReal_add hr'.1.le (by positivity)]
        exact htri.trans (add_le_add le_rfl hq)
      have hrle := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hr'.1.le (by positivity))).mp hle
      linarith only [hrle, hr.1, hR₃]
    · nlinarith only [hr'.2, hr.2, hR₃]
  refine ⟨U, a''Of i₁, θ₂, hθ₁ltθ₂, hwidth, hUhalfStable, ?_, hTurn, hTube⟩
  change sectorArcLength (hadamardMetricCoefficients g p) (2 * R₃) (a''Of i₁) θ₂ = _
  rw [← hSame2R3]
  exact hF2θ₂

end CM2Thm04Step9
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_thm04_step5_to_step9
