import TwoAxisHelicoid.HalfStableDecompositionArea

/-!
# CM II Lemma 2.15: the cutoff from a finite family of bumps

The cutoff of CM II Lemma 2.15 vanishes near the set `V_B` (points with no sheet above), equals
`1` away from the balls `B_{3ρ}(y_i)` of a maximal separated family `{y_i}` of `V_B`, and has
gradient `≲ 1/ρ`. Here it is assembled, in Gauss coordinates, as the product

  `χ = ∏ᵢ (1 - ηᵢ)`

of finitely many C¹ bumps `0 ≤ ηᵢ ≤ 1` (`halfStableProductCutoff`):

* `{χ < 1} ⊆ ⋃ᵢ supp ηᵢ`, so `Area({χ < 1} ∩ D_R) ≤ ν a` if each bump support has area `≤ a`
  (`halfStableProductCutoff_area`, (2.16));
* `|∇χ|² ≤ m Σᵢ |∇ηᵢ|²` where `m` bounds the number of bumps whose support contains a point
  (`planarCovectorEnergy_finset_sum_le`), so `∫_{D_R} |∇χ|² ≤ m ν e` if each bump has energy
  `≤ e` (`halfStableProductCutoff_energy`, (2.17));
* if every point of `D_R \ U` has a bump that is `≡ 1` near it, the support of `χ` meets `D_R`
  only inside `U`.

`half_stable_decomposition_of_bumps` turns this, together with the `½`-stability of `U`
(supplied by `exponential_lemma_two_six_stable`), into `HalfStableDecomposition`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry.Analysis
open scoped Classical

/-! ### Quadratic-form inequalities for `planarCovectorEnergy` -/

theorem planarCovectorEnergy_smul {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (z : ℂ) (c : ℝ)
    (L : ℂ →L[ℝ] ℝ) :
    planarCovectorEnergy b z (c • L) = c ^ 2 * planarCovectorEnergy b z L := by
  simp only [planarCovectorEnergy, Fin.sum_univ_two, _root_.smul_apply, smul_eq_mul]
  ring

theorem planarCovectorEnergy_zero {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (z : ℂ) :
    planarCovectorEnergy b z 0 = 0 := by
  simp only [planarCovectorEnergy, Fin.sum_univ_two, _root_.zero_apply, mul_zero, add_zero]

/-- `t |L₁ + L₂|² ≤ t (1 + t) |L₁|² + (1 + t) |L₂|²` for `t > 0`. -/
theorem planarCovectorEnergy_add_le_weighted {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (z : ℂ) (L₁ L₂ : ℂ →L[ℝ] ℝ) {t : ℝ} :
    t * planarCovectorEnergy b z (L₁ + L₂) ≤
      t * (1 + t) * planarCovectorEnergy b z L₁ + (1 + t) * planarCovectorEnergy b z L₂ := by
  have nn := planarCovectorEnergy_nonneg symmetric positive z (t • L₁ - L₂)
  have identity : t * planarCovectorEnergy b z (L₁ + L₂) +
      planarCovectorEnergy b z (t • L₁ - L₂) =
      t * (1 + t) * planarCovectorEnergy b z L₁ + (1 + t) * planarCovectorEnergy b z L₂ := by
    simp only [planarCovectorEnergy, Fin.sum_univ_two, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul]
    ring
  linarith

/-- `|Σ_{i ∈ S} Lᵢ|² ≤ #S · Σ_{i ∈ S} |Lᵢ|²`. -/
theorem planarCovectorEnergy_finset_sum_le {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (z : ℂ) {ι : Type*} (S : Finset ι) (L : ι → ℂ →L[ℝ] ℝ) :
    planarCovectorEnergy b z (∑ i ∈ S, L i) ≤
      (S.card : ℝ) * ∑ i ∈ S, planarCovectorEnergy b z (L i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, planarCovectorEnergy_zero, mul_zero]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have nnS : 0 ≤ ∑ i ∈ S, planarCovectorEnergy b z (L i) :=
      Finset.sum_nonneg (fun i _ => planarCovectorEnergy_nonneg symmetric positive z (L i))
    have nnj := planarCovectorEnergy_nonneg symmetric positive z (L j)
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, Finset.card_empty]
      norm_num
    · have hn : (0:ℝ) < S.card := by exact_mod_cast hpos
      have key := planarCovectorEnergy_add_le_weighted symmetric positive z (L j)
        (∑ i ∈ S, L i) (t := (S.card : ℝ))
      have ih' := mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1 + S.card)
      have step : (S.card : ℝ) * planarCovectorEnergy b z (L j + ∑ i ∈ S, L i) ≤
          (S.card : ℝ) * (((S.card : ℝ) + 1) *
            (planarCovectorEnergy b z (L j) + ∑ i ∈ S, planarCovectorEnergy b z (L i))) := by
        nlinarith
      have := le_of_mul_le_mul_left step hn
      push_cast
      linarith

/-! ### The product cutoff -/

/-- The product cutoff `∏ᵢ (1 - ηᵢ)`. -/
def halfStableProductCutoff {ι : Type*} [Fintype ι] (η : ι → ℂ → ℝ) (z : ℂ) : ℝ :=
  ∏ i, (1 - η i z)

theorem halfStableProductCutoff_c1 {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ}
    (smooth : ∀ i, ContDiff ℝ 1 (η i)) : ContDiff ℝ 1 (halfStableProductCutoff η) :=
  contDiff_prod (fun i _ => contDiff_const.sub (smooth i))

theorem halfStableProductCutoff_bounds {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ}
    (bounds : ∀ i z, 0 ≤ η i z ∧ η i z ≤ 1) (z : ℂ) :
    0 ≤ halfStableProductCutoff η z ∧ halfStableProductCutoff η z ≤ 1 := by
  unfold halfStableProductCutoff
  constructor
  · exact Finset.prod_nonneg (fun i _ => by linarith [(bounds i z).2])
  · exact Finset.prod_le_one₀ (fun i _ => by linarith [(bounds i z).2])
      (fun i _ => by linarith [(bounds i z).1])

/-- `{χ < 1} ⊆ ⋃ᵢ supp ηᵢ`. -/
theorem halfStableProductCutoff_lt_one {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ} {z : ℂ}
    (lt : halfStableProductCutoff η z < 1) : ∃ i, η i z ≠ 0 := by
  by_contra hnone
  have hall : ∀ i, η i z = 0 := fun i => by
    by_contra h
    exact hnone ⟨i, h⟩
  have : halfStableProductCutoff η z = 1 := by
    unfold halfStableProductCutoff
    exact Finset.prod_eq_one (fun i _ => by rw [hall i, sub_zero])
  linarith

/-- The cutoff vanishes near every point where one bump is `≡ 1`. -/
theorem halfStableProductCutoff_not_mem_tsupport {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ}
    {z : ℂ} {i : ι} (one : η i =ᶠ[𝓝 z] fun _ => 1) :
    z ∉ tsupport (halfStableProductCutoff η) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [one] with w hw
  unfold halfStableProductCutoff
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hw, sub_self])

/-- The differential of the product cutoff. -/
theorem halfStableProductCutoff_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : ι → ℂ → ℝ} (smooth : ∀ i, ContDiff ℝ 1 (η i)) (z : ℂ) :
    fderiv ℝ (halfStableProductCutoff η) z =
      ∑ i, (-∏ j ∈ Finset.univ.erase i, (1 - η j z)) • fderiv ℝ (η i) z := by
  have differentiable (i : ι) : DifferentiableAt ℝ (fun w => 1 - η i w) z :=
    (differentiableAt_const _).sub ((smooth i).differentiable one_ne_zero z)
  have h := fderiv_finsetProd (u := Finset.univ) (x := z) (fun i _ => differentiable i)
  calc fderiv ℝ (halfStableProductCutoff η) z
      = fderiv ℝ (∏ i ∈ Finset.univ, (fun w => 1 - η i w) ·) z := rfl
    _ = ∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, (fun w => 1 - η j w) z) •
          fderiv ℝ (fun w => 1 - η i w) z := h
    _ = ∑ i, (-∏ j ∈ Finset.univ.erase i, (1 - η j z)) • fderiv ℝ (η i) z := by
        apply Finset.sum_congr rfl
        intro i _
        rw [fderiv_const_sub, neg_smul, smul_neg]

/-- **Pointwise energy of the product cutoff**: `|∇χ|² ≤ m Σᵢ |∇ηᵢ|²` when at most `m` bump
supports contain the point. -/
theorem halfStableProductCutoff_energy_le {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ}
    (smooth : ∀ i, ContDiff ℝ 1 (η i)) (bounds : ∀ i z, 0 ≤ η i z ∧ η i z ≤ 1)
    {m : ℕ} {z : ℂ}
    (multiplicity : (Finset.univ.filter (fun i => z ∈ tsupport (η i))).card ≤ m) :
    planarCovectorEnergy b z (fderiv ℝ (halfStableProductCutoff η) z) ≤
      m * ∑ i, planarCovectorEnergy b z (fderiv ℝ (η i) z) := by
  rw [halfStableProductCutoff_fderiv smooth z]
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = Finset.univ.filter (fun i => z ∈ tsupport (η i)) :=
    ⟨_, rfl⟩
  rw [← hS] at multiplicity
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, c = fun i => -∏ j ∈ Finset.univ.erase i, (1 - η j z) :=
    ⟨_, rfl⟩
  have hc1 (i : ι) : c i ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, (1 - η j z) :=
      Finset.prod_nonneg (fun j _ => by linarith [(bounds j z).2])
    have h1 : ∏ j ∈ Finset.univ.erase i, (1 - η j z) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => by linarith [(bounds j z).2])
        (fun j _ => by linarith [(bounds j z).1])
    have hci : c i = -∏ j ∈ Finset.univ.erase i, (1 - η j z) := by rw [hc]
    rw [hci]
    nlinarith
  have restrict : (∑ i, (-∏ j ∈ Finset.univ.erase i, (1 - η j z)) • fderiv ℝ (η i) z) =
      ∑ i ∈ S, c i • fderiv ℝ (η i) z := by
    rw [hc, hS]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have outside : z ∉ tsupport (η i) := by
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have germ := notMem_tsupport_iff_eventuallyEq.mp outside
    have derivative : fderiv ℝ (η i) z = 0 := by simpa using germ.fderiv_eq
    rw [derivative, smul_zero]
  rw [restrict]
  have sumBound := planarCovectorEnergy_finset_sum_le symmetric positive z S
    (fun i => c i • fderiv ℝ (η i) z)
  have termBound : ∑ i ∈ S, planarCovectorEnergy b z (c i • fderiv ℝ (η i) z) ≤
      ∑ i, planarCovectorEnergy b z (fderiv ℝ (η i) z) := by
    calc ∑ i ∈ S, planarCovectorEnergy b z (c i • fderiv ℝ (η i) z)
        ≤ ∑ i ∈ S, planarCovectorEnergy b z (fderiv ℝ (η i) z) := by
          apply Finset.sum_le_sum
          intro i _
          rw [planarCovectorEnergy_smul]
          have nn := planarCovectorEnergy_nonneg symmetric positive z (fderiv ℝ (η i) z)
          nlinarith [hc1 i]
      _ ≤ ∑ i, planarCovectorEnergy b z (fderiv ℝ (η i) z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun i _ _ => planarCovectorEnergy_nonneg symmetric positive z _)
  have card : (S.card : ℝ) ≤ m := by exact_mod_cast multiplicity
  have nnSum : 0 ≤ ∑ i ∈ S, planarCovectorEnergy b z (c i • fderiv ℝ (η i) z) :=
    Finset.sum_nonneg (fun i _ => planarCovectorEnergy_nonneg symmetric positive z _)
  calc planarCovectorEnergy b z (∑ i ∈ S, c i • fderiv ℝ (η i) z)
      ≤ (S.card : ℝ) * ∑ i ∈ S, planarCovectorEnergy b z (c i • fderiv ℝ (η i) z) := sumBound
    _ ≤ (m : ℝ) * ∑ i ∈ S, planarCovectorEnergy b z (c i • fderiv ℝ (η i) z) :=
        mul_le_mul_of_nonneg_right card nnSum
    _ ≤ (m : ℝ) * ∑ i, planarCovectorEnergy b z (fderiv ℝ (η i) z) :=
        mul_le_mul_of_nonneg_left termBound (Nat.cast_nonneg m)

/-- **(2.17) for the product cutoff.** -/
theorem halfStableProductCutoff_energy {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (continuousB : Continuous b)
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ}
    (smooth : ∀ i, ContDiff ℝ 1 (η i)) (bounds : ∀ i z, 0 ≤ η i z ∧ η i z ≤ 1)
    {R : ℝ} {m : ℕ}
    (multiplicity : ∀ z ∈ ball (0:ℂ) R,
      (Finset.univ.filter (fun i => z ∈ tsupport (η i))).card ≤ m)
    {e : ℝ} (energy : ∀ i, (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ (η i) z)) ≤ e) :
    (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ (halfStableProductCutoff η) z)) ≤
      m * (Fintype.card ι * e) := by
  classical
  have integrableBall {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (ball (0:ℂ) R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set
      ball_subset_closedBall
  have contη (i : ι) := planarCovectorEnergy_continuous continuousB symmetric positive (smooth i)
  have contχ := planarCovectorEnergy_continuous continuousB symmetric positive
    (halfStableProductCutoff_c1 smooth)
  have hg : IntegrableOn (fun z => (m : ℝ) * ∑ i, planarCovectorEnergy b z (fderiv ℝ (η i) z))
      (ball (0:ℂ) R) :=
    integrableBall (continuous_const.mul (continuous_finsetSum _ (fun i _ => contη i)))
  have mono := setIntegral_mono_on (integrableBall contχ) hg measurableSet_ball
    (fun z hz => halfStableProductCutoff_energy_le symmetric positive smooth bounds
      (multiplicity z hz))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrableBall (contη i))] at mono
  have sumBound : ∑ i, (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ (η i) z)) ≤
      Fintype.card ι * e := by
    calc ∑ i, (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ (η i) z))
        ≤ ∑ _i : ι, e := Finset.sum_le_sum (fun i _ => energy i)
      _ = Fintype.card ι * e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc _ ≤ (m : ℝ) * ∑ i, (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ (η i) z)) :=
        mono
    _ ≤ m * (Fintype.card ι * e) := mul_le_mul_of_nonneg_left sumBound (Nat.cast_nonneg m)

/-- **(2.16) for the product cutoff.** -/
theorem halfStableProductCutoff_area {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (continuousB : Continuous b)
    {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ} (smooth : ∀ i, ContDiff ℝ 1 (η i))
    {R a : ℝ}
    (area : ∀ i, (∫ z in ball (0:ℂ) R ∩ Function.support (η i),
      metricCartesianAreaDensity b z) ≤ a) :
    (∫ z in ball (0:ℂ) R ∩ {z | halfStableProductCutoff η z < 1},
      metricCartesianAreaDensity b z) ≤ Fintype.card ι * a := by
  classical
  have contArea : Continuous (metricCartesianAreaDensity b) :=
    metricCartesianAreaDensity_continuous continuousB
  have areaNonneg (z : ℂ) : 0 ≤ metricCartesianAreaDensity b z := Real.sqrt_nonneg _
  have intBall : IntegrableOn (metricCartesianAreaDensity b) (ball (0:ℂ) R) :=
    (contArea.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set
      ball_subset_closedBall
  have measLt : MeasurableSet {z | halfStableProductCutoff η z < 1} :=
    (isOpen_lt (halfStableProductCutoff_c1 smooth).continuous continuous_const).measurableSet
  have measSupp (i : ι) : MeasurableSet (Function.support (η i)) :=
    (isClosed_singleton.isOpen_compl.preimage (smooth i).continuous).measurableSet
  have toIndicator {A : Set ℂ} (hA : MeasurableSet A) :
      (∫ z in ball (0:ℂ) R ∩ A, metricCartesianAreaDensity b z) =
        ∫ z in ball (0:ℂ) R, A.indicator (metricCartesianAreaDensity b) z := by
    rw [integral_indicator hA, Measure.restrict_restrict hA, inter_comm]
  rw [toIndicator measLt]
  have pointwise : ∀ z ∈ ball (0:ℂ) R,
      {z | halfStableProductCutoff η z < 1}.indicator (metricCartesianAreaDensity b) z ≤
        ∑ i, (Function.support (η i)).indicator (metricCartesianAreaDensity b) z := by
    intro z _
    by_cases hz : halfStableProductCutoff η z < 1
    · rw [indicator_of_mem (show z ∈ {z | halfStableProductCutoff η z < 1} from hz)]
      obtain ⟨i, hi⟩ := halfStableProductCutoff_lt_one hz
      calc metricCartesianAreaDensity b z =
            (Function.support (η i)).indicator (metricCartesianAreaDensity b) z := by
            rw [indicator_of_mem (show z ∈ Function.support (η i) from hi)]
        _ ≤ ∑ j, (Function.support (η j)).indicator (metricCartesianAreaDensity b) z :=
            Finset.single_le_sum (f := fun j =>
              (Function.support (η j)).indicator (metricCartesianAreaDensity b) z)
              (fun j _ => indicator_nonneg (fun w _ => areaNonneg w) z) (Finset.mem_univ i)
    · rw [indicator_of_notMem (show z ∉ {z | halfStableProductCutoff η z < 1} from hz)]
      exact Finset.sum_nonneg (fun j _ => indicator_nonneg (fun w _ => areaNonneg w) z)
  have intInd (A : Set ℂ) (hA : MeasurableSet A) :
      IntegrableOn (A.indicator (metricCartesianAreaDensity b)) (ball (0:ℂ) R) :=
    intBall.indicator hA
  have hg : IntegrableOn
      (fun z => ∑ i, (Function.support (η i)).indicator (metricCartesianAreaDensity b) z)
      (ball (0:ℂ) R) :=
    integrable_finsetSum _ (fun i _ => intInd _ (measSupp i))
  have mono := setIntegral_mono_on (intInd _ measLt) hg measurableSet_ball pointwise
  rw [integral_finsetSum _ (fun i _ => intInd _ (measSupp i))] at mono
  have each (i : ι) : (∫ z in ball (0:ℂ) R,
      (Function.support (η i)).indicator (metricCartesianAreaDensity b) z) ≤ a := by
    rw [← toIndicator (measSupp i)]
    exact area i
  calc _ ≤ ∑ i, (∫ z in ball (0:ℂ) R,
        (Function.support (η i)).indicator (metricCartesianAreaDensity b) z) := mono
    _ ≤ ∑ _i : ι, a := Finset.sum_le_sum (fun i _ => each i)
    _ = Fintype.card ι * a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **CM II Lemma 2.15 from bumps**: a `½`-stable open set `U` and a finite family of C¹ bumps,
`≡ 1` near every point of `D_R \ U`, with support areas `≤ a`, energies `≤ e` and overlap
multiplicity `≤ m`, give the decomposition of Lemma 3.1 with `C₁ R³ ≥ max (ν a) (m ν e)`. -/
theorem half_stable_decomposition_of_bumps {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (continuousB : Continuous b)
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    {R C₁ : ℝ} {U : Set ℂ} (openU : IsOpen U)
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      0 ≤ planarMetricJacobiEnergy b (fun z => -coefficientSectional b z 1 I) f)
    {ι : Type*} [Fintype ι] {η : ι → ℂ → ℝ}
    (smooth : ∀ i, ContDiff ℝ 1 (η i)) (bounds : ∀ i z, 0 ≤ η i z ∧ η i z ≤ 1)
    (cover : ∀ z ∈ ball (0:ℂ) R, z ∉ U → ∃ i, η i =ᶠ[𝓝 z] fun _ => 1)
    {m : ℕ} (multiplicity : ∀ z ∈ ball (0:ℂ) R,
      (Finset.univ.filter (fun i => z ∈ tsupport (η i))).card ≤ m)
    {a e : ℝ}
    (area : ∀ i, (∫ z in ball (0:ℂ) R ∩ Function.support (η i),
      metricCartesianAreaDensity b z) ≤ a)
    (energy : ∀ i, (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ (η i) z)) ≤ e)
    (areaConstant : Fintype.card ι * a ≤ C₁ * R ^ 3)
    (energyConstant : m * (Fintype.card ι * e) ≤ C₁ * R ^ 3) :
    HalfStableDecomposition b R C₁ U (halfStableProductCutoff η) where
  isOpen := openU
  stable := stable
  smooth := halfStableProductCutoff_c1 smooth
  bounds := halfStableProductCutoff_bounds bounds
  support := by
    rintro z ⟨hz, hzR⟩
    by_contra hU
    obtain ⟨i, hi⟩ := cover z hzR hU
    exact halfStableProductCutoff_not_mem_tsupport hi hz
  area := (halfStableProductCutoff_area continuousB smooth area).trans areaConstant
  energy := (halfStableProductCutoff_energy continuousB symmetric positive smooth bounds
    multiplicity energy).trans energyConstant

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.half_stable_decomposition_of_bumps
