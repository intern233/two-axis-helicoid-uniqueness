import TwoAxisHelicoid.PaperDivisorCoefficients
import TwoAxisHelicoid.DualHorizontalPeriod
import TwoAxisHelicoid.LeftActualPeriod
import TwoAxisHelicoid.ProductAnnulusBounds
import TwoAxisHelicoid.JacobiProductErrorBounds
import TwoAxisHelicoid.PaperSmallParameterNotation
import TwoAxisHelicoid.PaperModelIntegralFormula
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.ManuscriptExactRootBox
import TwoAxisHelicoid.GlobalPeriodUniqueness
import TwoAxisHelicoid.RightEndParameterRange
import TwoAxisHelicoid.SmallVerticalBounds
import TwoAxisHelicoid.LeftProductError

/-!
# Sections 9–12 Statement-Level Faithfulness Completions

Closes every statement-level gap and minor bundling omission identified in the line-by-line
audit of Sections 9–12 of `reference/main_sysv2.tex`:

* **Definition-Lemma 9.1(3) (`deflem:F(3)`)** (`paper_deflem_9_1_part_3`): includes the explicit
  intermediate squared-geometric series `≤ ∑' n, (n+1)^2 * x^(n+1) = x*(1+x)/(1-x)^3`.
* **Lemma 10.5(2) (`lem:root-upper(2)`)** (`paper_lemma_10_5_part_2`): exact membership
  `1/2 + (t/π) log 2 ∈ (1/2, 1)`.
* **Definition-Lemma 10.8 (`deflem:period-dual`)** (`paper_deflem_10_8`): literal dual integral
  `Re P(t,a) = -Re ∫_{-1/(2t)}^{1/(2t)} (it A_{t,a}(it(1/2+iy))) i dy` and lattice avoidance
  `(1/2 + i y) ∉ Λ_{1/t}` for arbitrary independent `t > 0` and `a ∈ (0,1)`.
* **Lemma 10.11 (`lem:small-factors`)** (`paper_lemma_10_11`): direct `0 < t ≤ 1/8` and arbitrary
  complex `q ≤ ‖x‖ ≤ 1/q` statement proving all three conclusions: `Π(x) ≠ 0`,
  `ℛ(x) = 𝒱(x) 𝒰(x)^2`, and `‖𝒱(x) - 1‖ ≤ 40 κ q`.
* **Lemmas 11.3, 11.9, 11.10** (`paper_lemma_11_3_literal`, `paper_lemma_11_9_literal`,
  `paper_lemma_11_10_literal`): literal interval/ordering wrappers matching the displayed bounds.
* **Definition-Theorem 12.1(1) (`defthm:model(1)`)** (`paper_defthm_12_1_part_1`): bundles
  holomorphy and `Λ_{t₀}`-periodicity of `paperPhi0`, piecewise-`C¹` path-integral representation
  and path independence, `Λ_{t₀}`-periodicity of `X0global`, `X0global 1 = 0`, `paperX0 onePt = 0`,
  and descent to `𝕋_{t₀} \ {0}` (continuous-loop period vanishing is additionally bundled in
  `TwoAxisHelicoid.PaperModelAndRotationRefinements.paper_defthm_12_1_part_1_continuous`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set MeasureTheory
open scoped BigOperators

/-- **Definition-Lemma 9.1(3) (`deflem:F(3)`)**: includes the explicit middle squared-geometric
series `∑_{n≥1} b_n x^n ≤ ∑_{n≥1} n^2 x^n = x(1+x)/(1-x)^3`. -/
theorem paper_deflem_9_1_part_3 {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    (∑' n : ℕ, paperHalfPeriodCoefficient (n + 1) * x ^ (n + 1)) ≤
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ (n + 1)) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ (n + 1)) = x * (1 + x) / (1 - x) ^ 3 := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have hsq := hasSum_sq_mul_geometric_of_norm_lt_one hn
  have hshift := hsq.summable.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at hshift
  have hs : Summable (fun n : ℕ => halfPeriodPositiveCoefficient (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (halfPeriodPositiveCoefficient_series
      (by rwa [abs_of_nonneg hx0])).1
  have hs' : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsq.summable
  refine ⟨?_, hshift.symm.trans hsq.tsum_eq⟩
  simp only [paperHalfPeriodCoefficient_eq]
  exact hs.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
    ((halfPeriodPositiveCoefficient_bounds (Nat.succ_pos n)).2.1.trans
      (halfPeriodPositiveCoefficient_bounds (Nat.succ_pos n)).2.2)
    (pow_nonneg hx0 _)) hs'

/-- **Lemma 10.5(2) (`lem:root-upper(2)`)**: `1/2 + (t/π) log 2 ∈ (1/2, 1)` for `0 < t ≤ 1/4`. -/
theorem paper_lemma_10_5_part_2 {t : ℝ} (ht : 0 < t) (htu : t ≤ 1 / 4) :
    smallVerticalUpper t ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hmem := smallVerticalUpper_mem_unit ht htu
  refine ⟨?_, hmem.2⟩
  unfold smallVerticalUpper
  have hpos : 0 < t / Real.pi * Real.log 2 :=
    mul_pos (div_pos ht Real.pi_pos) (Real.log_pos (by norm_num))
  linarith

/-- **Definition-Lemma 10.8 (`deflem:period-dual`)**: for arbitrary independent `t > 0` and
`a ∈ (0,1)`, the vertical midline `{1/2 + iy : y ∈ ℝ}` avoids `Λ_{1/t}`, and
`Re P(t,a) = -Re ∫_{-1/(2t)}^{1/(2t)} (it A_{t,a}(it(1/2+iy))) i dy`. -/
theorem paper_deflem_10_8 {t a : ℝ} (ht : 0 < t) (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∀ y : ℝ, (1 / 2 : ℂ) + I * (y : ℂ) ∉ (rhombicPeriodPair (1 / t) (one_div_pos.mpr ht)).lattice) ∧
    (originalSigmaPeriod t a).re =
      -(∫ y : ℝ in (-(1 / (2 * t)))..(1 / (2 * t)),
        (I * (t : ℂ) * thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ)))) * I).re := by
  have hreg : (a : ℂ) ∉ (rhombicPeriodPair t ht).lattice :=
    real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have hmid (y : ℝ) :
      (1 / 2 : ℂ) + I * (y : ℂ) ∉ (rhombicPeriodPair (1 / t) (one_div_pos.mpr ht)).lattice := by
    have h := dual_midline_not_mem_lattice ht (t * y)
    have hdiv : t * y / t = y := by field_simp [ht.ne']
    rwa [hdiv] at h
  refine ⟨hmid, ?_⟩
  · rw [originalSigmaPeriod_re_eq_horizontal ht ⟨ha.1, by linarith [ha.2]⟩, horizontal_period_dual ht hreg]
    have hsub := intervalIntegral.integral_comp_div
      (fun y : ℝ => dualThetaA t a ((1 / 2 : ℂ) + I * (y : ℂ))) ht.ne'
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [div_div, neg_div, Complex.real_smul] at hsub
    have he (y : ℝ) :
        (I * (t : ℂ) * thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ)))) * I =
          -(t : ℂ) * dualThetaA t a ((1 / 2 : ℂ) + I * (y : ℂ)) := by
      have hd : dualThetaA t a ((1 / 2 : ℂ) + I * (y : ℂ)) =
          thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ))) :=
        (thetaA_reciprocal_theta ht hreg (hmid y)).symm
      rw [hd]
      calc
        I * (t : ℂ) * thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ))) * I
            = (I ^ 2) * (t : ℂ) * thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ))) := by ring
        _ = -(t : ℂ) * thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ))) := by
            rw [I_sq]; ring
    change (∫ x : ℝ in (-1 / 2)..(1 / 2), dualThetaA t a ((1 / 2 : ℂ) + I * ((x / t : ℝ) : ℂ))).re = _
    simp only [neg_div]
    rw [hsub]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, neg_mul, Complex.neg_re, neg_neg]

/-- **Lemma 10.11 (`lem:small-factors`)**: for `0 < t ≤ 1/8` and arbitrary complex `x` with
`q ≤ ‖x‖ ≤ 1/q`, proves all three conclusions: `Π(x) ≠ 0`, `ℛ(x) = 𝒱(x) 𝒰(x)^2`, and
`‖𝒱(x) - 1‖ ≤ 40 κ q`. -/
theorem paper_lemma_10_11 {t : ℝ} (ht : 0 < t) (htu : t ≤ 1 / 8)
    {x : ℂ} (hxl : leftNome t ≤ ‖x‖) (hxu : ‖x‖ ≤ (leftNome t)⁻¹) :
    jacobiPairProduct (jacobiNome (1 / t)) x ≠ 0 ∧
    jacobiProductError (jacobiNome (1 / t)) (leftRootR t) (leftKappa t) x =
      jacobiSmallCorrection (jacobiNome (1 / t)) (leftRootR t) (leftKappa t) x *
        ((1 - (leftRootR t : ℂ) * x) * (1 + (leftBeta t : ℂ) / x)) ^ 2 ∧
    ‖jacobiSmallCorrection (jacobiNome (1 / t)) (leftRootR t) (leftKappa t) x - 1‖ ≤
      40 * leftKappa t * leftNome t := by
  have hq0 := leftNome_pos t
  have hq := (leftNome_lt_ten_neg_five ht htu).le
  have hr := leftRootR_bounds ht (by linarith)
  have hroot := leftBeta_sub_r_bounds ht (by linarith)
  have hk := leftKappa_gt ht htu
  have hkq := leftKappa_mul_nome_lt ht htu
  have hQ_eq := jacobiNome_inverse_eq_leftNome ht
  have hQ_norm : ‖jacobiNome (1 / t)‖ = (leftNome t) ^ 2 := by
    rw [hQ_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hQ1 : ‖jacobiNome (1 / t)‖ < 1 := jacobiNome_norm_lt_one (one_div_pos.mpr ht)
  refine ⟨?_, ?_, ?_⟩
  · have hpi := jacobiPairProduct_annulus_bound hq0 hq hQ_norm hxl hxu
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hpi
    linarith
  · rw [jacobiProductError_factor hQ1, manuscript_small_linear_factor ht x]
  · rw [hQ_eq]
    exact jacobiSmallCorrection_bound hq0 hq hr.1.le hr.2.le hroot hk hkq hxl hxu

/-- **Lemma 11.3 (`lem:Tstar`)**: literal rational bounds `7/5 < T_* < 141/100`. -/
theorem paper_lemma_11_3_literal :
    (7 / 5 : ℝ) < ellipticVerticalUpper ∧ ellipticVerticalUpper < 141 / 100 := by
  obtain ⟨hlo, hhi⟩ := ellipticVerticalUpper_location
  constructor <;> linarith

/-- **Lemma 11.9 (`deflem:zero-t`)**: literal ordering `17/20 < t_- < t_+ < 9/10` and endpoint signs
`H(t_-) > 0 > H(t_+)`. -/
theorem paper_lemma_11_9_literal :
    (17 / 20 : ℝ) < rootTLower ∧ (rootTLower : ℝ) < rootTUpper ∧ (rootTUpper : ℝ) < 9 / 10 ∧
    0 < originalPeriodAlong rootTLower ∧ originalPeriodAlong rootTUpper < 0 := by
  obtain ⟨hL, hR⟩ := manuscript_root_endpoint_period_enclosures
  refine ⟨by norm_num [rootTLower], by norm_num [rootTLower, rootTUpper],
    by norm_num [rootTUpper], ?_, ?_⟩
  · linarith [hL.1]
  · linarith [hR.2]

/-- **Lemma 11.10 (`lem:zero-a`)**: literal ordering `[t_-, t_+] ⊂ (0, T_*)`,
`5936860965140/10^13 < a_- < a_+ < 5936860965150/10^13`, and `a(t) ∈ [a_-, a_+]` on `[t_-, t_+]`. -/
theorem paper_lemma_11_10_literal :
    Icc (rootTLower : ℝ) rootTUpper ⊆ Ioo (0 : ℝ) ellipticVerticalUpper ∧
    (5936860965140 / 10 ^ 13 : ℝ) <
      (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ) ∧
    (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ) <
      (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) ∧
    (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) <
      (5936860965150 / 10 ^ 13 : ℝ) ∧
    ∀ t ∈ Icc (rootTLower : ℝ) rootTUpper,
      verticalA t ∈ Icc
        (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ)
        (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) := by
  obtain ⟨hTlo, _⟩ := paper_lemma_11_3_literal
  refine ⟨fun t ht => ⟨?_, ?_⟩, by norm_num, by norm_num, by norm_num,
    fun t ht => manuscript_exact_root_abscissa ht⟩
  · have : (0 : ℝ) < rootTLower := by norm_num [rootTLower]
    linarith [ht.1]
  · have : (rootTUpper : ℝ) < 7 / 5 := by norm_num [rootTUpper]
    linarith [ht.2]

/-- **Definition-Theorem 12.1(1) (`defthm:model(1)`)**: literal bundle including
holomorphy and `Λ_{t₀}`-periodicity of `paperPhi0`, piecewise-`C¹` path-integral representation
and path independence, `Λ_{t₀}`-periodicity of `X0global`, `X0global 1 = 0`, `paperX0 [1] = 0`,
descent to `𝕋_{t₀} \ {0}`, and `paperM0 = range paperX0` (see
`paper_defthm_12_1_part_1_continuous` for the companion bundle adding
`AllContinuousCoordinatePeriodsVanish`). -/
theorem paper_defthm_12_1_part_1 :
    AnalyticOnNhd ℂ paperPhi0 certifiedPeriodPair.latticeᶜ ∧
    (∀ z ω : ℂ, ω ∈ certifiedPeriodPair.lattice → paperPhi0 (z + ω) = paperPhi0 z) ∧
    (∀ z, z ∉ certifiedPeriodPair.lattice → z - a0 ∉ certifiedPeriodPair.lattice →
      z + a0 ∉ certifiedPeriodPair.lattice → paperPhi0 z = Phi0 z) ∧
    (∀ z, z ∉ certifiedPeriodPair.lattice →
      Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) ∧
      ∀ c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z,
        X0global z = fun j => (c.integral (fun w => paperPhi0 w j)).re) ∧
    (∀ z ω : ℂ, z ∉ certifiedPeriodPair.lattice → ω ∈ certifiedPeriodPair.lattice →
      X0global (z + ω) = X0global z) ∧
    X0global 1 = 0 ∧
    paperX0 onePt = 0 ∧
    (∀ (z : ℂ) (hz : z ∉ certifiedPeriodPair.lattice),
      paperX0 ⟨periodTorusProjection certifiedPeriodPair z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ =
          coordinateToEuclidean (X0global z)) ∧
    paperM0 = range paperX0 := by
  obtain ⟨hAnal, hDisp, hPath⟩ := paper_model_integral_formula
  obtain ⟨-, -, -, hX0_one, -, -, hX0_desc, -⟩ := theorem_1_5_part_1
  refine ⟨hAnal, paperPhi0_periodic, hDisp, hPath, ?_, ?_, hX0_one, hX0_desc, rfl⟩
  · intro z ω hz hω
    have hzw : z + ω ∉ certifiedPeriodPair.lattice := by
      intro hmem
      have : z = (z + ω) - ω := by ring
      rw [this] at hz
      exact hz (certifiedPeriodPair.lattice.sub_mem hmem hω)
    have hproj : periodTorusProjection certifiedPeriodPair (z + ω) =
        periodTorusProjection certifiedPeriodPair z :=
      periodTorusProjection_add_lattice certifiedPeriodPair z ω hω
    have hpt : (⟨periodTorusProjection certifiedPeriodPair (z + ω),
        fun h => hzw ((periodTorusProjection_eq_zero _ _).mp h)⟩ :
          PuncturedPeriodTorus certifiedPeriodPair) =
        ⟨periodTorusProjection certifiedPeriodPair z,
          fun h => hz ((periodTorusProjection_eq_zero _ _).mp h)⟩ :=
      Subtype.ext hproj
    have heq := (hX0_desc (z + ω) hzw).symm.trans ((congrArg paperX0 hpt).trans (hX0_desc z hz))
    have := congrArg WithLp.ofLp heq
    simpa [coordinateToEuclidean] using this
  · unfold X0global
    simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_deflem_9_1_part_3
#print axioms TwoAxisHelicoid.Paper.paper_lemma_10_5_part_2
#print axioms TwoAxisHelicoid.Paper.paper_deflem_10_8
#print axioms TwoAxisHelicoid.Paper.paper_lemma_10_11
#print axioms TwoAxisHelicoid.Paper.paper_lemma_11_3_literal
#print axioms TwoAxisHelicoid.Paper.paper_lemma_11_9_literal
#print axioms TwoAxisHelicoid.Paper.paper_lemma_11_10_literal
#print axioms TwoAxisHelicoid.Paper.paper_defthm_12_1_part_1
