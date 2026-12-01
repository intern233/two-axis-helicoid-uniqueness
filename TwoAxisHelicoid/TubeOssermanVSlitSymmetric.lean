import TwoAxisHelicoid.TubeOssermanVSlitModel
import TwoAxisHelicoid.TubeSheetExchange

/-!
# Osserman's V-slit competitor in the symmetric model (vslit2)

Let `U : ℂ → M` be metric-Lipschitz with symmetric double points `U x = U (-x)` for
`0 ≤ x ≤ 1`. Then `U ∘ tubeVSlitModel` (TwoAxisHelicoid/TubeOssermanVSlitModel.lean) is Osserman's
reglued competitor: the upper sides of `x` and `-x` are glued, and so are the lower sides.
`tube_vslit_model_competitor` proves:
* it is metric-Lipschitz on all of `ℂ` (closed cover by the four closed quadrants,
  `riemannian_lipschitz_of_closed_cover`; on the imaginary axis the branches differ by the fold
  `x ↔ -x`, which `U` does not see);
* it equals `U` off `ball 0 3` (`tube_vslit_model_of_three_le`) and maps every `closedBall 0 R`
  (`R ≥ 3`) into itself;
* it has the same area as `U` on every `closedBall 0 R`, `R ≥ 3`: on each open quadrant it is
  `U ∘ (bi-Lipschitz bijection of that quadrant)` (`riemannianArea_precomp_on`), and the axes are
  null.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

/-! ### Edist forms of the planar bounds -/

theorem tube_vslit_edist_of_norm {a b c d : ℂ} {K : ℝ≥0} (h : ‖a - b‖ ≤ K * ‖c - d‖) :
    edist a b ≤ (K : ℝ≥0∞) * edist c d := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-! ### Null axes and the quadrant decomposition -/

theorem tube_vslit_null_re : volume {z : ℂ | z.re = 0} = 0 := by
  have hker : LinearMap.ker (Complex.reCLM : ℂ →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have hm : (1 : ℂ) ∈ LinearMap.ker (Complex.reCLM : ℂ →L[ℝ] ℝ).toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    have := LinearMap.mem_ker.mp hm
    simp at this
  have null := Measure.addHaar_submodule volume _ hker
  convert null using 2
  ext z
  simp [LinearMap.mem_ker]

theorem tube_vslit_null_im : volume {z : ℂ | z.im = 0} = 0 := by
  have hker : LinearMap.ker (Complex.imCLM : ℂ →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have hm : I ∈ LinearMap.ker (Complex.imCLM : ℂ →L[ℝ] ℝ).toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    have := LinearMap.mem_ker.mp hm
    simp at this
  have null := Measure.addHaar_submodule volume _ hker
  convert null using 2
  ext z
  simp [LinearMap.mem_ker]

/-- The open quadrant `q⁻¹ (open first quadrant)`. -/
def tubeVSlitOpenQuadrant (q : ℂ → ℂ) : Set ℂ := {s | 0 < (q s).re ∧ 0 < (q s).im}

theorem tube_vslit_openQuadrant_isOpen {q : ℂ → ℂ} (hq : Continuous q) :
    IsOpen (tubeVSlitOpenQuadrant q) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp hq)).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp hq))

/-- **Quadrant decomposition of an integral over a ball.** -/
theorem tube_vslit_integral_quadrants {f : ℂ → ℝ} {R : ℝ} (hf : IntegrableOn f (ball 0 R)) :
    ∫ z in ball (0 : ℂ) R, f z =
      ((∫ z in ball 0 R ∩ tubeVSlitOpenQuadrant id, f z) +
        ∫ z in ball 0 R ∩ tubeVSlitOpenQuadrant (fun z => -conj z), f z) +
      ((∫ z in ball 0 R ∩ tubeVSlitOpenQuadrant (fun z => -z), f z) +
        ∫ z in ball 0 R ∩ tubeVSlitOpenQuadrant (fun z => conj z), f z) := by
  set b := ball (0 : ℂ) R
  set O₁ := b ∩ tubeVSlitOpenQuadrant id
  set O₂ := b ∩ tubeVSlitOpenQuadrant (fun z => -conj z)
  set O₃ := b ∩ tubeVSlitOpenQuadrant (fun z => -z)
  set O₄ := b ∩ tubeVSlitOpenQuadrant (fun z => conj z)
  have m₁ : MeasurableSet O₁ := isOpen_ball.measurableSet.inter
    (tube_vslit_openQuadrant_isOpen continuous_id).measurableSet
  have m₂ : MeasurableSet O₂ := isOpen_ball.measurableSet.inter
    (tube_vslit_openQuadrant_isOpen (Complex.continuous_conj.neg)).measurableSet
  have m₃ : MeasurableSet O₃ := isOpen_ball.measurableSet.inter
    (tube_vslit_openQuadrant_isOpen continuous_neg).measurableSet
  have m₄ : MeasurableSet O₄ := isOpen_ball.measurableSet.inter
    (tube_vslit_openQuadrant_isOpen Complex.continuous_conj).measurableSet
  have d12 : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1, -⟩ ⟨-, h2, -⟩
    simp at h1 h2
    linarith
  have d34 : Disjoint O₃ O₄ := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1, -⟩ ⟨-, h2, -⟩
    simp at h1 h2
    linarith
  have d1234 : Disjoint (O₁ ∪ O₂) (O₃ ∪ O₄) := by
    rw [Set.disjoint_left]
    rintro z (⟨-, -, h1⟩ | ⟨-, -, h1⟩) (⟨-, -, h2⟩ | ⟨-, -, h2⟩) <;> simp at h1 h2 <;> linarith
  have hnull : volume ({z : ℂ | z.re = 0} ∪ {z : ℂ | z.im = 0}) = 0 :=
    measure_union_null tube_vslit_null_re tube_vslit_null_im
  have hae : b =ᵐ[volume] (O₁ ∪ O₂) ∪ (O₃ ∪ O₄) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
    have hre : z.re ≠ 0 := fun h => hz (Or.inl h)
    have him : z.im ≠ 0 := fun h => hz (Or.inr h)
    constructor
    · intro hb
      rcases lt_or_gt_of_ne hre with hr | hr <;> rcases lt_or_gt_of_ne him with hi | hi
      · exact Or.inr (Or.inl ⟨hb, by simp; linarith, by simp; linarith⟩)
      · exact Or.inl (Or.inr ⟨hb, by simp; linarith, by simpa using hi⟩)
      · exact Or.inr (Or.inr ⟨hb, by simpa using hr, by simp; linarith⟩)
      · exact Or.inl (Or.inl ⟨hb, by simpa using hr, by simpa using hi⟩)
    · rintro ((h | h) | (h | h)) <;> exact h.1
  have i₁ : IntegrableOn f O₁ := hf.mono_set inter_subset_left
  have i₂ : IntegrableOn f O₂ := hf.mono_set inter_subset_left
  have i₃ : IntegrableOn f O₃ := hf.mono_set inter_subset_left
  have i₄ : IntegrableOn f O₄ := hf.mono_set inter_subset_left
  rw [setIntegral_congr_set hae, setIntegral_union d1234 (m₃.union m₄) (i₁.union i₂) (i₃.union i₄),
    setIntegral_union d12 m₂ i₁ i₂, setIntegral_union d34 m₄ i₃ i₄]

/-! ### The branches on their quadrants -/

section Branch

variable {q : ℂ → ℂ} (iso : ∀ a b, ‖q a - q b‖ = ‖a - b‖) (invol : ∀ a, q (q a) = a)
  (zero : q 0 = 0)
include iso invol zero

omit invol in
theorem tube_vslit_reflection_norm (a : ℂ) : ‖q a‖ = ‖a‖ := by
  have := iso a 0
  rwa [zero, sub_zero, sub_zero] at this

/-- **Each branch maps its open quadrant, cut to `ball 0 R`, onto itself** (`R ≥ 3`). -/
theorem tube_vslit_branch_image {R : ℝ} (hR : 3 ≤ R) :
    tubeVSlitBranch q '' (ball 0 R ∩ tubeVSlitOpenQuadrant q) = ball 0 R ∩ tubeVSlitOpenQuadrant q := by
  have hnorm := tube_vslit_reflection_norm iso zero
  ext t
  constructor
  · rintro ⟨s, ⟨hb, hre, him⟩, rfl⟩
    have hq : q s ∈ tubeVSlitQuadrant := ⟨hre.le, him.le⟩
    have hb' : ‖q s‖ < R := by
      rw [hnorm]
      simpa using hb
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, tubeVSlitBranch, hnorm]
      exact tube_vslit_quarter_norm_lt_of_lt hq hR hb'
    · change 0 < (q (q (tubeVSlitQuarter (q s)))).re ∧ 0 < (q (q (tubeVSlitQuarter (q s)))).im
      rw [invol]
      exact tube_vslit_quarter_pos hre him
  · rintro ⟨hb, hre, him⟩
    obtain ⟨x, hxre, hxim, hx⟩ := tube_vslit_quarter_surj hre him
    have hxR : ‖x‖ < R := by
      by_contra hge
      have hge' : R ≤ ‖x‖ := not_lt.mp hge
      have fix := tube_vslit_quarter_of_three_le ⟨hxre.le, hxim.le⟩ (hR.trans hge')
      rw [fix] at hx
      have : ‖q t‖ < R := by
        rw [hnorm]
        simpa using hb
      rw [← hx] at this
      linarith
    refine ⟨q x, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_zero_right, hnorm]
      exact hxR
    · change 0 < (q (q x)).re ∧ 0 < (q (q x)).im
      rw [invol]
      exact ⟨hxre, hxim⟩
    · rw [tubeVSlitBranch, invol, hx, invol]

omit invol zero in
theorem tube_vslit_branch_lipschitzOn :
    LipschitzOnWith 3 (tubeVSlitBranch q) {s | q s ∈ tubeVSlitQuadrant} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have := tube_vslit_branch_lipschitz iso hx hy
  exact_mod_cast this

omit invol zero in
theorem tube_vslit_branch_reverse_edist {x y : ℂ} (hx : q x ∈ tubeVSlitQuadrant)
    (hy : q y ∈ tubeVSlitQuadrant) :
    edist x y ≤ (4 : ℝ≥0∞) * edist (tubeVSlitBranch q x) (tubeVSlitBranch q y) := by
  have h := tube_vslit_edist_of_norm (K := 4) (by exact_mod_cast tube_vslit_branch_reverse iso hx hy)
  exact_mod_cast h

/-- **Area of a branch over its quadrant.** -/
theorem tube_vslit_branch_area {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U : ℂ → M} {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (C : ℝ≥0∞) * edist x y)
    (hq : Continuous q) {R : ℝ} (hR : 3 ≤ R) :
    riemannianArea g (U ∘ tubeVSlitBranch q) (ball 0 R ∩ tubeVSlitOpenQuadrant q) =
      riemannianArea g U (ball 0 R ∩ tubeVSlitOpenQuadrant q) := by
  have hopen : IsOpen (ball (0 : ℂ) R ∩ tubeVSlitOpenQuadrant q) :=
    isOpen_ball.inter (tube_vslit_openQuadrant_isOpen hq)
  have sub : ball (0 : ℂ) R ∩ tubeVSlitOpenQuadrant q ⊆ {s | q s ∈ tubeVSlitQuadrant} :=
    fun s hs => ⟨hs.2.1.le, hs.2.2.le⟩
  rw [riemannianArea_precomp_on g hU hopen ((tube_vslit_branch_lipschitzOn iso).mono sub)
    (fun x hx y hy => tube_vslit_branch_reverse_edist iso (sub hx) (sub hy)),
    tube_vslit_branch_image iso invol zero hR]

end Branch

theorem tube_vslit_invol_id : ∀ a : ℂ, id (id a) = a := fun _ => rfl
theorem tube_vslit_invol_conj : ∀ a : ℂ, conj (conj a) = a := Complex.conj_conj
theorem tube_vslit_invol_negConj : ∀ a : ℂ, -conj (-conj a) = a := by
  intro a
  rw [map_neg, Complex.conj_conj, neg_neg]
theorem tube_vslit_invol_neg : ∀ a : ℂ, -(-a) = a := neg_neg

/-! ### The competitor -/

section Competitor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
theorem tube_vslit_comp_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M}
    {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (C : ℝ≥0∞) * edist x y)
    {q : ℂ → ℂ} (iso : ∀ a b, ‖q a - q b‖ = ‖a - b‖) (x y : ℂ) :
    riemannianEDistOf g (U (tubeVSlitBranchExt q x)) (U (tubeVSlitBranchExt q y)) ≤
      ((C * 3 : ℝ≥0) : ℝ≥0∞) * edist x y := by
  have h3 : edist (tubeVSlitBranchExt q x) (tubeVSlitBranchExt q y) ≤ (3 : ℝ≥0∞) * edist x y := by
    have h := tube_vslit_edist_of_norm (K := 3)
      (by exact_mod_cast tube_vslit_branchExt_lipschitz iso x y)
    exact_mod_cast h
  calc riemannianEDistOf g (U (tubeVSlitBranchExt q x)) (U (tubeVSlitBranchExt q y))
      ≤ (C : ℝ≥0∞) * edist (tubeVSlitBranchExt q x) (tubeVSlitBranchExt q y) := hU _ _
    _ ≤ (C : ℝ≥0∞) * ((3 : ℝ≥0∞) * edist x y) := by gcongr
    _ = ((C * 3 : ℝ≥0) : ℝ≥0∞) * edist x y := by
      rw [ENNReal.coe_mul, mul_assoc]
      norm_num

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- **The symmetric competitor is metric-Lipschitz on `ℂ`.** -/
theorem tube_vslit_model_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M}
    {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (C : ℝ≥0∞) * edist x y)
    (double : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → U x = U (-(x : ℂ))) (x y : ℂ) :
    riemannianEDistOf g (U (tubeVSlitModel x)) (U (tubeVSlitModel y)) ≤
      ((C * 3 : ℝ≥0) : ℝ≥0∞) * edist x y := by
  let qs : Fin 4 → ℂ → ℂ := ![id, fun z => -conj z, fun z => -z, fun z => conj z]
  have isos : ∀ i a b, ‖qs i a - qs i b‖ = ‖a - b‖ := by
    intro i
    fin_cases i
    · exact tube_vslit_iso_id
    · exact tube_vslit_iso_negConj
    · exact tube_vslit_iso_neg
    · exact tube_vslit_iso_conj
  have conts : ∀ i, Continuous (qs i) := by
    intro i
    fin_cases i
    · exact continuous_id
    · exact Complex.continuous_conj.neg
    · exact continuous_neg
    · exact Complex.continuous_conj
  have closed : ∀ i, IsClosed {s : ℂ | qs i s ∈ tubeVSlitQuadrant} := fun i =>
    (isClosed_le continuous_const (Complex.continuous_re.comp (conts i))).inter
      (isClosed_le continuous_const (Complex.continuous_im.comp (conts i)))
  have cover : ∀ z, ∃ i, z ∈ {s : ℂ | qs i s ∈ tubeVSlitQuadrant} := by
    intro z
    rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
    · exact ⟨0, ⟨hr, hi⟩⟩
    · exact ⟨3, ⟨by simpa [qs] using hr, by simpa [qs] using hi⟩⟩
    · exact ⟨1, ⟨by simpa [qs] using hr, by simpa [qs] using hi⟩⟩
    · exact ⟨2, ⟨by simpa [qs] using hr, by simpa [qs] using hi⟩⟩
  have agree : ∀ i, ∀ z ∈ {s : ℂ | qs i s ∈ tubeVSlitQuadrant},
      U (tubeVSlitModel z) = U (tubeVSlitBranchExt (qs i) z) := by
    intro i z hz
    rw [tube_vslit_branchExt_eq hz]
    fin_cases i
    · exact congrArg U (tube_vslit_model_one hz.1 hz.2)
    · exact tube_vslit_model_two double (by simpa [qs] using hz.1) (by simpa [qs] using hz.2)
    · exact tube_vslit_model_three double (by simpa [qs] using hz.1) (by simpa [qs] using hz.2)
    · exact congrArg U (tube_vslit_model_four (by simpa [qs] using hz.1) (by simpa [qs] using hz.2))
  exact riemannian_lipschitz_of_closed_cover g closed cover (f := fun z => U (tubeVSlitModel z))
    (F := fun i z => U (tubeVSlitBranchExt (qs i) z)) agree
    (fun i x y => tube_vslit_comp_lipschitz g hU (isos i) x y) x y

/-- **Osserman's competitor in the symmetric model has the same area** on every `closedBall 0 R`,
`R ≥ 3`. -/
theorem tube_vslit_model_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M}
    {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U x) (U y) ≤ (C : ℝ≥0∞) * edist x y)
    (double : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → U x = U (-(x : ℂ))) {R : ℝ} (hR : 3 ≤ R) :
    riemannianArea g (U ∘ tubeVSlitModel) (closedBall 0 R) = riemannianArea g U (closedBall 0 R) := by
  have vLip := tube_vslit_model_lipschitz g hU double
  have fin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  rw [riemannianArea_closedBall_eq_ball, riemannianArea_closedBall_eq_ball]
  have iv := integrableOn_riemannianAreaDensity_of_lipschitz g (u := U ∘ tubeVSlitModel)
    vLip (ball 0 R)
  have iu := integrableOn_riemannianAreaDensity_of_lipschitz g hU (ball 0 R)
  -- on each open quadrant the competitor is `U ∘ branch`
  have piece : ∀ (q : ℂ → ℂ), Continuous q → (∀ a b, ‖q a - q b‖ = ‖a - b‖) →
      (∀ a, q (q a) = a) → q 0 = 0 →
      (∀ s ∈ tubeVSlitOpenQuadrant q, tubeVSlitModel s = tubeVSlitBranch q s) →
      riemannianArea g (U ∘ tubeVSlitModel) (ball 0 R ∩ tubeVSlitOpenQuadrant q) =
        riemannianArea g U (ball 0 R ∩ tubeVSlitOpenQuadrant q) := by
    intro q hq iso invol zero heq
    rw [riemannianArea_congr_on_open g (isOpen_ball.inter (tube_vslit_openQuadrant_isOpen hq))
      (u := U ∘ tubeVSlitModel) (v := U ∘ tubeVSlitBranch q) (fun s hs => congrArg U (heq s hs.2))]
    exact tube_vslit_branch_area iso invol zero g hU hq hR
  have p₁ := piece id continuous_id tube_vslit_iso_id tube_vslit_invol_id rfl
    (fun s hs => tube_vslit_model_one hs.1.le hs.2.le)
  have p₂ := piece (fun z => -conj z) Complex.continuous_conj.neg tube_vslit_iso_negConj
    tube_vslit_invol_negConj (by simp) (fun s hs => by
      have h1 : s.re < 0 := by simpa using hs.1
      have h2 : 0 < s.im := by simpa using hs.2
      simp [tubeVSlitModel, tubeVSlitBranch, not_le.mpr h1, h2.le])
  have p₃ := piece (fun z => -z) continuous_neg tube_vslit_iso_neg tube_vslit_invol_neg neg_zero
    (fun s hs => by
      have h1 : s.re < 0 := by simpa using hs.1
      have h2 : s.im < 0 := by simpa using hs.2
      simp [tubeVSlitModel, tubeVSlitBranch, not_le.mpr h1, not_le.mpr h2])
  have p₄ := piece (fun z => conj z) Complex.continuous_conj tube_vslit_iso_conj
    tube_vslit_invol_conj (by simp) (fun s hs => by
      have h1 : 0 < s.re := by simpa using hs.1
      have h2 : s.im < 0 := by simpa using hs.2
      simp [tubeVSlitModel, tubeVSlitBranch, h1.le, not_le.mpr h2])
  unfold riemannianArea at p₁ p₂ p₃ p₄ ⊢
  rw [tube_vslit_integral_quadrants iv, tube_vslit_integral_quadrants iu, p₁, p₂, p₃, p₄]

end Competitor

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_vslit_integral_quadrants
#print axioms TwoAxisHelicoid.tube_vslit_branch_image
#print axioms TwoAxisHelicoid.tube_vslit_branch_area
#print axioms TwoAxisHelicoid.tube_vslit_model_lipschitz
#print axioms TwoAxisHelicoid.tube_vslit_model_area
