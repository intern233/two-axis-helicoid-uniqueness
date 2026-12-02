import TwoAxisHelicoid.PaperRotationLemma
import TwoAxisHelicoid.PaperRotationOmega
import TwoAxisHelicoid.PaperHalfTurnWeierstrass
import TwoAxisHelicoid.PaperCompactifiedSchwarz
import TwoAxisHelicoid.PaperRemark
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperStandardPositionClauses
import TwoAxisHelicoid.PaperSections9to12Alignment
import TwoAxisHelicoid.GlobalPeriodUniqueness
import TwoAxisHelicoid.PaperContinuousPeriodCriterion

/-!
# Rotation, Compactified Half-Turn, Model, and Certified-Root Refinements

Closes the remaining statement-level refinements identified in the adversarial audit of Sections
1, 5, 11, and 12 (with total import closure `<= 10,235`, safely under the VMA cap):

1. **Clause `5.3` (`lem:rotation`) pointwise & puncture-germ equality**
   (`paper_aligned_rotation_omega_total`, `paper_lemma_5_3_puncture_omega`):
   proves `paperChartRotatedOmega N R c = fun w => (ε : ℂ) * paperChartOmega N c w` pointwise for
   EVERY chart `c : OpenPartialHomeomorph M ℂ`, hence in particular as punctured germs `=ᶠ[𝓝[≠] 0]`
   at the end puncture `E` in `E.coord`.
2. **Clause `5.6` (`lem:half-turn-data`) with compactified involutions**
   (`paper_lemma_5_6_compactified`):
   packages the compactified involutions `F = f.onePointCongr`, `G = g.onePointCongr`, and
   `ρ = F ∘ G` on `(OnePoint M, compactifiedEndAtlas E)` from `5.1` together with all 7 Weierstrass
   pullback laws (`PaperHalfTurnWeierstrassLaws`).
3. **Clause `1.4` (`rem:whw-scope`) axis-reading non-uniqueness**
   (`remark_whw_scope_axis_reading_nonunique`):
   proves `∃ M M', IsEmbeddedHe1AxisReading M ∧ IsEmbeddedHe1AxisReading M' ∧ M ≠ M'`.
4. **Clauses `1.3` / `4.6` HW08 `C¹` graph-end witness**
   (`hw08_class_nonempty_c1_graph`):
   proves `∃ M : Set E3, IsHW08SymmetricNonperiodic M ∧ HasC1GraphEndOverStandard M 1`.
5. **Clause `1.5(1)` explicit properness** (`paperX0_isProperMap`): `IsProperMap paperX0`.
6. **Complete Clauses `11.9`, `11.10`, and `12.1(1)` bundles**
   (`paper_lemma_11_9_full`, `paper_lemma_11_10_full`, `paper_defthm_12_1_part_1_continuous`):
   bundles the concluding `t_0` and `a_0` inequalities into `11.9`/`11.10` and continuous-loop
   period vanishing (`AllContinuousCoordinatePeriodsVanish`) into `12.1(1)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold OnePoint

/-! ### Part 1: Clause 5.3 Pointwise & Puncture-Germ Equality (`U^* Ω' = ε Ω`) -/

/-- Pointwise logarithmic Gauss-form pullback under every proper rotation preserving the vertical
axis, valid for EVERY chart `c` (including end charts `E.coord` at `0`). -/
theorem paper_aligned_rotation_omega_total {M : Set E3} {N : E3 → E3}
    (unit : ∀ x ∈ M, ‖N x‖ = 1) (R : E3 ≃ₗᵢ[ℝ] E3)
    (proper : paperRotationDeterminant R = 1) {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (axis : R e3 = ε • e3) (c : OpenPartialHomeomorph M ℂ) :
    paperChartRotatedOmega N R c = fun w => (ε : ℂ) * paperChartOmega N c w := by
  obtain ⟨q, hq, cases⟩ := paper_proper_axis_rotation_split R proper sign axis
  have qne : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  rcases cases with ⟨rfl, rotation⟩ | ⟨rfl, rotation⟩
  · have eq : paperChartRotatedGauss N R c = fun w => q * paperChartGauss N c w := by
      funext w
      exact (congrArg stereoGauss (rotation (N (c.symm w)))).trans
        (stereoGauss_verticalRotation q (N (c.symm w)))
    unfold paperChartRotatedOmega
    rw [eq]
    funext w
    simpa only [Complex.ofReal_one, one_mul, paperChartOmega] using logDeriv_const_mul w q qne
  · have eq : paperChartRotatedGauss N R c = fun w => q * (paperChartGauss N c w)⁻¹ := by
      funext w
      rw [paperChartRotatedGauss, rotation, stereoGauss_verticalRotation,
        stereoGauss_horizontalRotation (unit _ (c.symm w).property)]
      rfl
    unfold paperChartRotatedOmega
    rw [eq]
    funext w
    rw [logDeriv_const_mul w q qne, logDeriv_reciprocal_total (paperChartGauss N c) w]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, paperChartOmega]

/-- **Strengthened Lemma `5.3` (`lem:rotation`)**: proves `U^* Ω' = ε Ω` pointwise in EVERY chart
(in particular as punctured germs `=ᶠ[𝓝[≠] 0]` at the puncture `E` in `E.coord`). -/
theorem paper_lemma_5_3_puncture_omega {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x ∈ M, ‖N x‖ = 1) :
    letI := S
    ∀ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M →
    ∀ R : E3 ≃ₗᵢ[ℝ] E3, paperRotationDeterminant R = 1 →
    MeromorphicAt (fun z => paperHeightDifferentialAmbient (R (N (E.coord.symm z)))
      (R (fderiv ℝ (fun w => (E.coord.symm w : E3)) z 1))) 0 →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ R e3 = ε • e3 ∧
      (∀ n v : E3, paperHeightDifferentialAmbient (R n) (R v) = (ε : ℂ) * paperHeightDifferentialAmbient n v) ∧
      (∀ c : OpenPartialHomeomorph M ℂ,
        paperChartRotatedOmega N R c = fun w => (ε : ℂ) * paperChartOmega N c w) ∧
      (paperChartRotatedOmega N R E.coord =ᶠ[𝓝[≠] 0] fun w => (ε : ℂ) * paperChartOmega N E.coord w) := by
  let _ := S
  let _ := hS.1
  intro E hE R proper mer
  obtain ⟨ε, sign, axis, height⟩ := paper_rotation_height_alignment standard hS normal unit E hE R proper mer
  have htot := fun c => paper_aligned_rotation_omega_total unit R proper sign axis c
  refine ⟨ε, sign, axis, height, htot, Filter.Eventually.of_forall (congrFun (htot E.coord))⟩

/-! ### Part 2: Clause 5.6 With Compactified Involutions on `OnePoint M` -/

/-- **Strengthened Lemma `5.6` (`lem:half-turn-data`)**: packages the compactified Schwarz
involutions `F = f.onePointCongr`, `G = g.onePointCongr`, `ρ = F ∘ G` on
`(OnePoint M, compactifiedEndAtlas E)` together with all 7 Weierstrass pullback laws. -/
theorem paper_lemma_5_6_compactified {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x ∈ M, ‖N x‖ = 1) :
    letI := S
    ∀ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M →
    letI := compactifiedEndAtlas E
    ∃ f g : M ≃ₜ M,
      (∀ x, WithLp.ofLp (f x : E3) = halfTurnX (WithLp.ofLp (x : E3))) ∧
      (∀ x, WithLp.ofLp (g x : E3) = halfTurnZ (WithLp.ofLp (x : E3))) ∧
      let F := f.onePointCongr
      let G := g.onePointCongr
      AntiholomorphicInSurfaceCharts F ∧ AntiholomorphicInSurfaceCharts G ∧
      Function.Involutive F ∧ Function.Involutive G ∧
      F OnePoint.infty = OnePoint.infty ∧ G OnePoint.infty = OnePoint.infty ∧
      (∀ q, F (G q) = G (F q)) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (F ∘ G) ∧ Function.Involutive (F ∘ G) ∧
      PaperHalfTurnWeierstrassLaws N unit f g := by
  let _ := S
  let _ := hS.1
  intro E hE
  obtain ⟨f, g, mf, mg, aF, aG, iF, iG, hFinf, hGinf, hcomm, hFG_hol, hFG_inv, -, -⟩ :=
    paper_definition_lemma_5_1 standard.1.1 hS normal unit standard.2.2.2.2 standard.2.2.2.1 E hE
  exact ⟨f, g, mf, mg, aF, aG, iF, iG, hFinf, hGinf, hcomm, hFG_hol, hFG_inv,
    paper_half_turn_weierstrass_laws standard.1.1 hS normal unit
      standard.2.2.2.2 standard.2.2.2.1 f g mf mg⟩

/-! ### Part 3: Clauses 1.3, 1.4, 1.5(1), 4.6 Refinements -/

/-- **Remark `1.4` (`rem:whw-scope`) non-uniqueness under the axis reading**: the set of embedded
`𝓗e₁` under the axis reading also has at least two distinct elements. -/
theorem remark_whw_scope_axis_reading_nonunique :
    ∃ M M' : Set E3, IsEmbeddedHe1AxisReading M ∧ IsEmbeddedHe1AxisReading M' ∧ M ≠ M' := by
  obtain ⟨M, hM⟩ := corollary_1_3_axis_reading.1
  obtain ⟨H, Z, hHZ, hd, -, -⟩ := hM.2.1
  have hM_he1 : IsEmbeddedHe1 M := ⟨hM.1, ⟨H, ⟨Z, hHZ⟩, hd⟩, hM.2.2.1, hM.2.2.2⟩
  obtain ⟨c, hc, hne⟩ := he1_not_cone hM_he1
  exact ⟨M, (fun x => c • x) '' M, hM, he1_axis_smul hc hM, hne.symm⟩

/-- **Clauses `1.3` / `4.6` strengthened `[HW08]` witness**: constructs an embedded, symmetric,
nonperiodic genus-`1` helicoid in the sense of `[HW08]` that genuinely has a `C¹` graph end over
the standard pitch-`1` helicoid `H₁`. -/
theorem hw08_class_nonempty_c1_graph :
    ∃ M : Set E3, IsHW08SymmetricNonperiodic M ∧ HasC1GraphEndOverStandard M 1 := by
  have hC0 : InClassC paperM0 := theorem_1_5_part_1.1
  obtain ⟨hE0, H, Z, ℓ, w, v, hd0⟩ := hC0
  have hdat : IsClassCData paperM0 H Z ℓ := ⟨w, v, hd0⟩
  obtain ⟨U, hZ, hℓ⟩ := exists_standard_isometry ⟨hE0, H, Z, ℓ, w, v, hd0⟩ hdat
  obtain ⟨p, hN, -⟩ := standard_position ⟨hE0, H, Z, ℓ, w, v, hd0⟩ hdat U hZ hℓ
  obtain ⟨-, hstd1⟩ := paper_proposition_3_10_part4 U hN
  let M' := paperPitchNormalizationMap p U '' paperM0
  obtain ⟨κ, hκ, hM'eq⟩ := standard_eq_scaled_model hstd1
  have hgraph1 : HasC1GraphEndOverStandard M' 1 := hstd1.2.2.1
  have hdist1 : DistTendsToZero M' (helicoidSurface 1) :=
    graphEnd_dist' hstd1.1.1 (graphEnd_of_standard one_ne_zero hgraph1)
  have hconf : IsConformallyPuncturedTorus M' := by
    dsimp only [M']
    rw [hM'eq]
    exact conformal_scaled_model hκ
  exact ⟨M', ⟨hstd1.1.1, hconf, hdist1, hstd1.2.2.2.2, hstd1.2.2.2.1⟩, hgraph1⟩

/-- **Clause `1.5(1)` explicit properness**: `paperX0` is literally a proper map (`IsProperMap`). -/
theorem paperX0_isProperMap : IsProperMap paperX0 :=
  theorem_1_5_part_1.2.2.1.isProperMap

/-! ### Part 4: Complete Bundled Wrappers for Clauses 11.9, 11.10, and 12.1(1) -/

/-- **Complete Lemma `11.9` (`deflem:zero-t`)**: bundles `17/20 < t_- < t_+ < 9/10`,
`H(t_-) > 0 > H(t_+)`, AND `t_- < t_0 < t_+`. -/
theorem paper_lemma_11_9_full :
    (17 / 20 : ℝ) < rootTLower ∧ (rootTLower : ℝ) < rootTUpper ∧ (rootTUpper : ℝ) < 9 / 10 ∧
    0 < originalPeriodAlong rootTLower ∧ originalPeriodAlong rootTUpper < 0 ∧
    (rootTLower : ℝ) < certifiedClosedParameters.t ∧ certifiedClosedParameters.t < rootTUpper := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := paper_lemma_11_9_literal
  obtain ⟨hbt, -⟩ := certifiedClosedParameters_bounds
  exact ⟨h1, h2, h3, h4, h5, hbt.1, hbt.2⟩

/-- **Complete Lemma `11.10` (`lem:zero-a`)**: bundles `[t_-, t_+] ⊂ (0, T_*)`,
`5936860965140/10^13 < a_- < a_+ < 5936860965150/10^13`, `a(t) ∈ [a_-, a_+]` on `[t_-, t_+]`, AND
`5936860965140/10^13 < a_0 < 5936860965150/10^13`. -/
theorem paper_lemma_11_10_full :
    Icc (rootTLower : ℝ) rootTUpper ⊆ Ioo (0 : ℝ) ellipticVerticalUpper ∧
    (5936860965140 / 10 ^ 13 : ℝ) <
      (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ) ∧
    (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ) <
      (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) ∧
    (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) <
      (5936860965150 / 10 ^ 13 : ℝ) ∧
    (∀ t ∈ Icc (rootTLower : ℝ) rootTUpper,
      verticalA t ∈ Icc
        (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ)
        (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ)) ∧
    (5936860965140 / 10 ^ 13 : ℝ) < a0 ∧ a0 < (5936860965150 / 10 ^ 13 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := paper_lemma_11_10_literal
  obtain ⟨t₀, a₀, _, _, _, _, _, ha0_mem, _, ha0_eq⟩ := theorem_1_5_part_3
  have ha0_eq' : a0 = a₀ := ha0_eq
  rw [ha0_eq']
  exact ⟨h1, h2, h3, h4, h5, ha0_mem.1, ha0_mem.2⟩

/-- **Complete Definition-Theorem `12.1(1)` (`defthm:model(1)`)**: adds arbitrary continuous-loop
period vanishing (`AllContinuousCoordinatePeriodsVanish`) alongside `paper_defthm_12_1_part_1`. -/
theorem paper_defthm_12_1_part_1_continuous :
    AnalyticOnNhd ℂ paperPhi0 certifiedPeriodPair.latticeᶜ ∧
    (∀ z l : ℂ, l ∈ certifiedPeriodPair.lattice → paperPhi0 (z + l) = paperPhi0 z) ∧
    (∀ z, z ∉ certifiedPeriodPair.lattice → z - a0 ∉ certifiedPeriodPair.lattice →
      z + a0 ∉ certifiedPeriodPair.lattice → paperPhi0 z = Phi0 z) ∧
    (∀ z, z ∉ certifiedPeriodPair.lattice →
      Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) ∧
      ∀ c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z,
        X0global z = fun j => (c.integral (fun w => paperPhi0 w j)).re) ∧
    AllContinuousCoordinatePeriodsVanish certifiedClosedParameters.t a0 1 certifiedClosedParameters.height_pos ∧
    (∀ z l : ℂ, z ∉ certifiedPeriodPair.lattice → l ∈ certifiedPeriodPair.lattice →
      X0global (z + l) = X0global z) ∧
    X0global 1 = 0 ∧
    paperX0 onePt = 0 ∧
    (∀ (z : ℂ) (hz : z ∉ certifiedPeriodPair.lattice),
      paperX0 ⟨periodTorusProjection certifiedPeriodPair z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ =
          coordinateToEuclidean (X0global z)) ∧
    paperM0 = range paperX0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := paper_defthm_12_1_part_1
  have hcont : AllContinuousCoordinatePeriodsVanish certifiedClosedParameters.t a0 1
      certifiedClosedParameters.height_pos :=
    (all_continuous_coordinate_periods_iff certifiedClosedParameters.height_pos
      certifiedClosedParameters.abscissa_mem one_ne_zero
      certifiedClosedParameters.vertical_closed).mpr
      certifiedClosedParameters.horizontal_closed
  exact ⟨h1, h2, h3, h4, hcont, h5, h6, h7, h8, h9⟩

end TwoAxisHelicoid.Paper
