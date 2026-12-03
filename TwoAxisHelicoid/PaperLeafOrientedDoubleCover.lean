import TwoAxisHelicoid.PaperActualLeafSmoothManifold
import TwoAxisHelicoid.PaperActualLeafIntrinsicConnected
import TwoAxisHelicoid.PaperActualLeafIntrinsicTopology
import TwoAxisHelicoid.PaperActualLeafRadialMetric
import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.ConformalChartIntrinsicStability
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic

/-! Oriented double cover of an arbitrary regular blowdown leaf `IntrinsicBlowdownLeaf A x`.
Any conformal harmonic immersion atlas determines a 2-sheeted smooth covering space carrying
the two choices of unit normal at each point. Equipping the positive sheet with original
charts and the negative sheet with conjugated charts makes every chart transition satisfy
the Cauchy-Riemann equations, yielding a genuine complex-analytic Riemann surface structure
`IsManifold 𝓘(ℂ, ℂ) ω` whose connected components are smooth covering spaces of the leaf. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Matrix InnerProductSpace Function
open scoped Topology ContDiff Manifold Matrix RealInnerProductSpace
set_option maxHeartbeats 1200000

section ConformalTransitionHolomorphic

private theorem cross_linear_comb (A B : Fin 3 → ℝ) (a b c d : ℝ) :
    (a • A + b • B) ⨯₃ (c • A + d • B) = (a * d - b * c) • (A ⨯₃ B) := by
  funext i
  fin_cases i <;>
    simp [crossProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring

private theorem dot_linear_comb (A B : Fin 3 → ℝ) (hAA : A ⬝ᵥ A = B ⬝ᵥ B) (hAB : A ⬝ᵥ B = 0)
    (a b c d : ℝ) :
    (a • A + b • B) ⬝ᵥ (c • A + d • B) = (a * c + b * d) * (A ⬝ᵥ A) := by
  have hBA : B ⬝ᵥ A = 0 := by rw [dotProduct_comm, hAB]
  calc (a • A + b • B) ⬝ᵥ (c • A + d • B)
      = a * c * (A ⬝ᵥ A) + a * d * (A ⬝ᵥ B) + b * c * (B ⬝ᵥ A) + b * d * (B ⬝ᵥ B) := by
        simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
    _ = (a * c + b * d) * (A ⬝ᵥ A) := by rw [hAB, hBA, ← hAA]; ring

private theorem complex_decompose (w : ℂ) : w = w.re • (1 : ℂ) + w.im • I := by
  apply Complex.ext <;> simp

private theorem planePartial_comp {φ : ℂ → ℂ} {f : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f (φ z)) (v : ℂ) :
    planePartial v (f ∘ φ) z =
      (fderiv ℝ φ z v).re • planePartial 1 f (φ z) +
      (fderiv ℝ φ z v).im • planePartial I f (φ z) := by
  unfold planePartial
  rw [fderiv_comp z hf hφ, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [complex_decompose (fderiv ℝ φ z v)]
  rw [map_add, map_smul, map_smul]

/-- For two conformal immersions related by a smooth reparametrization `g = f ∘ φ`, the
unit cross normals agree up to a sign. -/
theorem conformal_reparam_normal_eq_or_neg {φ : ℂ → ℂ} {f : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f (φ z))
    (hcf : ConformalCoordinateDerivatives f (φ z)) (hif : Injective (fderiv ℝ f (φ z)))
    (hcg : ConformalCoordinateDerivatives (f ∘ φ) z) (hig : Injective (fderiv ℝ (f ∘ φ) z)) :
    harmonicChartNormal (f ∘ φ) z = harmonicChartNormal f (φ z) ∨
      harmonicChartNormal (f ∘ φ) z = -harmonicChartNormal f (φ z) := by
  let A := planePartial 1 f (φ z)
  let B := planePartial I f (φ z)
  let Ag := planePartial 1 (f ∘ φ) z
  let Bg := planePartial I (f ∘ φ) z
  have hA_ne : A ≠ 0 := fun h => one_ne_zero (hif (h.trans (fderiv ℝ f (φ z)).map_zero.symm))
  have hlam : 0 < A ⬝ᵥ A := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    (fun h => hA_ne (dotProduct_self_eq_zero.mp h.symm))
  have hAg_ne : Ag ≠ 0 := fun h => one_ne_zero (hig (h.trans (fderiv ℝ (f ∘ φ) z).map_zero.symm))
  have hmu : 0 < Ag ⬝ᵥ Ag := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    (fun h => hAg_ne (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨hAA, hAB⟩ := (conformalCoordinateDerivatives_iff_dot hf).mp hcf
  obtain ⟨hAgAg, hAgBg⟩ := (conformalCoordinateDerivatives_iff_dot (hf.comp z hφ)).mp hcg
  change A ⬝ᵥ A = B ⬝ᵥ B at hAA; change A ⬝ᵥ B = 0 at hAB
  change Ag ⬝ᵥ Ag = Bg ⬝ᵥ Bg at hAgAg; change Ag ⬝ᵥ Bg = 0 at hAgBg
  set a := (fderiv ℝ φ z 1).re
  set b := (fderiv ℝ φ z 1).im
  set c := (fderiv ℝ φ z I).re
  set d := (fderiv ℝ φ z I).im
  have hAg_eq : Ag = a • A + b • B := planePartial_comp hφ hf 1
  have hBg_eq : Bg = c • A + d • B := planePartial_comp hφ hf I
  have h1 : Ag ⬝ᵥ Ag = (a ^ 2 + b ^ 2) * (A ⬝ᵥ A) := by
    rw [hAg_eq, dot_linear_comb A B hAA hAB]; ring
  have h2 : Bg ⬝ᵥ Bg = (c ^ 2 + d ^ 2) * (A ⬝ᵥ A) := by
    rw [hBg_eq, dot_linear_comb A B hAA hAB]; ring
  have h3 : Ag ⬝ᵥ Bg = (a * c + b * d) * (A ⬝ᵥ A) := by
    rw [hAg_eq, hBg_eq, dot_linear_comb A B hAA hAB]
  have hab_pos : 0 < a ^ 2 + b ^ 2 := pos_of_mul_pos_left (h1 ▸ hmu) hlam.le
  have hcd_eq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
    have : (a ^ 2 + b ^ 2) * (A ⬝ᵥ A) = (c ^ 2 + d ^ 2) * (A ⬝ᵥ A) := by rw [← h1, ← h2, hAgAg]
    exact mul_right_cancel₀ hlam.ne' this
  have horth : a * c + b * d = 0 := by
    have : (a * c + b * d) * (A ⬝ᵥ A) = 0 := by rw [← h3, hAgBg]
    exact (mul_eq_zero.mp this).resolve_right hlam.ne'
  have hdet_sq : (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
    linear_combination -(a ^ 2 + b ^ 2) * hcd_eq - (a * c + b * d) * horth
  have hcross : Ag ⨯₃ Bg = (a * d - b * c) • (A ⨯₃ B) := by
    rw [hAg_eq, hBg_eq, cross_linear_comb]
  have hN_eq : harmonicChartNormal (f ∘ φ) z =
      ((a * d - b * c) / (a ^ 2 + b ^ 2)) • harmonicChartNormal f (φ z) := by
    unfold harmonicChartNormal
    change (Ag ⬝ᵥ Ag)⁻¹ • (Ag ⨯₃ Bg) = ((a * d - b * c) / (a ^ 2 + b ^ 2)) • ((A ⬝ᵥ A)⁻¹ • (A ⨯₃ B))
    rw [h1, hcross, smul_smul, smul_smul, _root_.mul_inv_rev]
    congr 1
    field_simp [hab_pos.ne', hlam.ne']
  have hpm : a * d - b * c = a ^ 2 + b ^ 2 ∨ a * d - b * c = -(a ^ 2 + b ^ 2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq
  rcases hpm with hpos | hneg
  · left
    rw [hN_eq, hpos, div_self hab_pos.ne', one_smul]
  · right
    rw [hN_eq, hneg, neg_div, div_self hab_pos.ne', neg_one_smul]

/-- If a smooth reparametrization `g = f ∘ φ` between two regular conformal immersions preserves
the oriented unit cross normal at `z`, then `φ` is complex-differentiable at `z`. -/
theorem conformal_same_normal_differentiableAt {φ : ℂ → ℂ} {f : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f (φ z))
    (hcf : ConformalCoordinateDerivatives f (φ z)) (hif : Injective (fderiv ℝ f (φ z)))
    (hcg : ConformalCoordinateDerivatives (f ∘ φ) z) (hig : Injective (fderiv ℝ (f ∘ φ) z))
    (hsame : harmonicChartNormal (f ∘ φ) z = harmonicChartNormal f (φ z)) :
    DifferentiableAt ℂ φ z := by
  let A := planePartial 1 f (φ z)
  let B := planePartial I f (φ z)
  let Ag := planePartial 1 (f ∘ φ) z
  let Bg := planePartial I (f ∘ φ) z
  have hA_ne : A ≠ 0 := fun h => one_ne_zero (hif (h.trans (fderiv ℝ f (φ z)).map_zero.symm))
  have hlam : 0 < A ⬝ᵥ A := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    (fun h => hA_ne (dotProduct_self_eq_zero.mp h.symm))
  have hAg_ne : Ag ≠ 0 := fun h => one_ne_zero (hig (h.trans (fderiv ℝ (f ∘ φ) z).map_zero.symm))
  have hmu : 0 < Ag ⬝ᵥ Ag := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    (fun h => hAg_ne (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨hAA, hAB⟩ := (conformalCoordinateDerivatives_iff_dot hf).mp hcf
  obtain ⟨hAgAg, _⟩ := (conformalCoordinateDerivatives_iff_dot (hf.comp z hφ)).mp hcg
  change A ⬝ᵥ A = B ⬝ᵥ B at hAA; change A ⬝ᵥ B = 0 at hAB
  change Ag ⬝ᵥ Ag = Bg ⬝ᵥ Bg at hAgAg
  set a := (fderiv ℝ φ z 1).re
  set b := (fderiv ℝ φ z 1).im
  set c := (fderiv ℝ φ z I).re
  set d := (fderiv ℝ φ z I).im
  have hAg_eq : Ag = a • A + b • B := planePartial_comp hφ hf 1
  have hBg_eq : Bg = c • A + d • B := planePartial_comp hφ hf I
  have h1 : Ag ⬝ᵥ Ag = (a ^ 2 + b ^ 2) * (A ⬝ᵥ A) := by
    rw [hAg_eq, dot_linear_comb A B hAA hAB]; ring
  have h2 : Bg ⬝ᵥ Bg = (c ^ 2 + d ^ 2) * (A ⬝ᵥ A) := by
    rw [hBg_eq, dot_linear_comb A B hAA hAB]; ring
  have hab_pos : 0 < a ^ 2 + b ^ 2 := pos_of_mul_pos_left (h1 ▸ hmu) hlam.le
  have hcd_eq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
    have : (a ^ 2 + b ^ 2) * (A ⬝ᵥ A) = (c ^ 2 + d ^ 2) * (A ⬝ᵥ A) := by rw [← h1, ← h2, hAgAg]
    exact mul_right_cancel₀ hlam.ne' this
  have hcross : Ag ⨯₃ Bg = (a * d - b * c) • (A ⨯₃ B) := by
    rw [hAg_eq, hBg_eq, cross_linear_comb]
  have hN_eq : harmonicChartNormal (f ∘ φ) z =
      ((a * d - b * c) / (a ^ 2 + b ^ 2)) • harmonicChartNormal f (φ z) := by
    unfold harmonicChartNormal
    change (Ag ⬝ᵥ Ag)⁻¹ • (Ag ⨯₃ Bg) = ((a * d - b * c) / (a ^ 2 + b ^ 2)) • ((A ⬝ᵥ A)⁻¹ • (A ⨯₃ B))
    rw [h1, hcross, smul_smul, smul_smul, _root_.mul_inv_rev]
    congr 1
    field_simp [hab_pos.ne', hlam.ne']
  have hN_dot : harmonicChartNormal f (φ z) ⬝ᵥ harmonicChartNormal f (φ z) = 1 := by
    unfold harmonicChartNormal
    change ((A ⬝ᵥ A)⁻¹ • (A ⨯₃ B)) ⬝ᵥ ((A ⬝ᵥ A)⁻¹ • (A ⨯₃ B)) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cross_dot_cross,
      ← hAA, hAB, zero_mul, sub_zero]
    field_simp [hlam.ne']
  have hratio_one : (a * d - b * c) / (a ^ 2 + b ^ 2) = 1 := by
    have hdot := congrArg (fun v => v ⬝ᵥ harmonicChartNormal f (φ z)) (hN_eq.symm.trans hsame)
    rw [smul_dotProduct, smul_eq_mul, hN_dot, mul_one] at hdot
    exact hdot
  have hdet : a * d - b * c = a ^ 2 + b ^ 2 := (div_eq_one_iff_eq hab_pos.ne').mp hratio_one
  have hcr : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by linear_combination -hcd_eq - 2 * hdet
  have had : a = d := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a - d), sq_nonneg (b + c)]))
  have hbc : c = -b := by have h0 := sq_eq_zero_iff.mp (show (b + c) ^ 2 = 0 by linarith [sq_nonneg (a - d), sq_nonneg (b + c)]); linarith
  let α : ℂ := ⟨a, b⟩
  have hL : ∀ w : ℂ, fderiv ℝ φ z w = α * w := by
    intro w
    conv_lhs => rw [complex_decompose w]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [α, a, b, c, d, had, hbc] <;> ring
  have hderiv : HasDerivAt φ α z := by
    have hfd := hφ.hasFDerivAt
    have hclm : fderiv ℝ φ z = (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α).restrictScalars ℝ := by
      ext w
      change fderiv ℝ φ z w = w • α
      rw [hL w, smul_eq_mul, mul_comm]
    rw [hclm] at hfd
    have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd
    refine hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    refine hlo.congr' (.of_forall fun w => ?_) (.of_forall fun _ => rfl)
    change φ (z + w) - φ z - w • α = φ (z + w) - φ z - w * α
    rw [smul_eq_mul]
  exact hderiv.differentiableAt

/-- Conjugating a regular conformal immersion preserves conformality and injectivity while
reversing the oriented unit cross normal. -/
theorem conformal_conj_data {f : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (star z)) (hcf : ConformalCoordinateDerivatives f (star z))
    (hif : Injective (fderiv ℝ f (star z))) :
    ConformalCoordinateDerivatives (f ∘ star) z ∧ Injective (fderiv ℝ (f ∘ star) z) ∧
      harmonicChartNormal (f ∘ star) z = -harmonicChartNormal f (star z) := by
  have hstar : DifferentiableAt ℝ (star : ℂ → ℂ) z := Complex.conjCLE.differentiableAt
  have hfd_star : fderiv ℝ (star : ℂ → ℂ) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.hasFDerivAt.fderiv
  have h1 : planePartial 1 (f ∘ star) z = planePartial 1 f (star z) := by
    rw [planePartial_comp hstar hf 1, hfd_star]
    simp
  have hI : planePartial I (f ∘ star) z = -planePartial I f (star z) := by
    rw [planePartial_comp hstar hf I, hfd_star]
    simp
  obtain ⟨hAA, hAB⟩ := (conformalCoordinateDerivatives_iff_dot hf).mp hcf
  refine ⟨?_, ?_, ?_⟩
  · apply (conformalCoordinateDerivatives_iff_dot (hf.comp z hstar)).mpr
    change planePartial 1 (f ∘ star) z ⬝ᵥ planePartial 1 (f ∘ star) z = planePartial I (f ∘ star) z ⬝ᵥ planePartial I (f ∘ star) z ∧ planePartial 1 (f ∘ star) z ⬝ᵥ planePartial I (f ∘ star) z = 0
    change planePartial 1 f (star z) ⬝ᵥ planePartial 1 f (star z) = planePartial I f (star z) ⬝ᵥ planePartial I f (star z) at hAA
    change planePartial 1 f (star z) ⬝ᵥ planePartial I f (star z) = 0 at hAB
    rw [h1, hI, neg_dotProduct, dotProduct_neg, dotProduct_neg, neg_neg, hAB, neg_zero]
    exact ⟨hAA, rfl⟩
  · rw [fderiv_comp z hf hstar, hfd_star]
    exact hif.comp Complex.conjCLE.injective
  · unfold harmonicChartNormal
    change (planePartial 1 (f ∘ star) z ⬝ᵥ planePartial 1 (f ∘ star) z)⁻¹ • (planePartial 1 (f ∘ star) z ⨯₃ planePartial I (f ∘ star) z) = -
      ((planePartial 1 f (star z) ⬝ᵥ planePartial 1 f (star z))⁻¹ • (planePartial 1 f (star z) ⨯₃ planePartial I f (star z)))
    rw [h1, hI]
    have hcr : planePartial 1 f (star z) ⨯₃ (-planePartial I f (star z)) =
        -(planePartial 1 f (star z) ⨯₃ planePartial I f (star z)) :=
      map_neg (crossProduct (planePartial 1 f (star z))) _
    rw [hcr, smul_neg]

end ConformalTransitionHolomorphic


section OrientedDoubleCover
open scoped Classical

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
  (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S)

/-- Helper predicate defining when `(q, n)` lies in the oriented unit-normal double cover. -/
private def IsLeafOrientedNormal (q : IntrinsicBlowdownLeaf A x) (n : Fin 3 → ℝ) : Prop :=
  letI := A.intrinsicLeafTopology reg
  letI := A.intrinsicLeafChartedSpace reg
  n = harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ (chartAt ℂ q).symm)
        (chartAt ℂ q q) ∨
  n = -harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ (chartAt ℂ q).symm)
        (chartAt ℂ q q)

/-- The oriented unit-normal double cover of a regular blowdown leaf: pairs `(q, n)` where `n`
is one of the two unit normals to the leaf at `q`. -/
@[ext]
structure LeafOrientedDoubleCover where
  point : IntrinsicBlowdownLeaf A x
  normal : Fin 3 → ℝ
  mem : IsLeafOrientedNormal A reg point normal

/-- Projection from the oriented double cover down to the blowdown leaf. -/
def LeafOrientedDoubleCover.proj (p : LeafOrientedDoubleCover A reg) : IntrinsicBlowdownLeaf A x :=
  p.point

/-- Base point in the oriented double cover lying over `⟨x, A.mem_leaf_self x⟩`. -/
def LeafOrientedDoubleCover.basePoint : LeafOrientedDoubleCover A reg :=
  letI := A.intrinsicLeafTopology reg
  letI := A.intrinsicLeafChartedSpace reg
  let q₀ : IntrinsicBlowdownLeaf A x := ⟨x, A.mem_leaf_self x⟩
  ⟨q₀, harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ (chartAt ℂ q₀).symm)
        (chartAt ℂ q₀ q₀), Or.inl rfl⟩

/-- Embedding of `LeafOrientedDoubleCover A reg` into `IntrinsicBlowdownLeaf A x × (Fin 3 → ℝ)`. -/
private def LeafOrientedDoubleCover.toProd (p : LeafOrientedDoubleCover A reg) :
    IntrinsicBlowdownLeaf A x × (Fin 3 → ℝ) :=
  (p.point, p.normal)

/-- Induced topology inherited from `IntrinsicBlowdownLeaf A x × (Fin 3 → ℝ)`. -/
@[instance_reducible] def LeafOrientedDoubleCover.topology :
    TopologicalSpace (LeafOrientedDoubleCover A reg) :=
  letI := A.intrinsicLeafTopology reg
  TopologicalSpace.induced (LeafOrientedDoubleCover.toProd A reg) inferInstance

private theorem LeafOrientedDoubleCover.isEmbedding_toProd :
    letI := A.intrinsicLeafTopology reg
    letI := LeafOrientedDoubleCover.topology A reg
    Topology.IsEmbedding (LeafOrientedDoubleCover.toProd A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := LeafOrientedDoubleCover.topology A reg
  exact ⟨⟨rfl⟩, fun p q h => LeafOrientedDoubleCover.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

theorem LeafOrientedDoubleCover.t2Space :
    letI := LeafOrientedDoubleCover.topology A reg
    T2Space (LeafOrientedDoubleCover A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeaf_hausdorff reg
  let _ := LeafOrientedDoubleCover.topology A reg
  exact (LeafOrientedDoubleCover.isEmbedding_toProd A reg).t2Space

theorem LeafOrientedDoubleCover.secondCountable :
    letI := LeafOrientedDoubleCover.topology A reg
    SecondCountableTopology (LeafOrientedDoubleCover A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := (A.intrinsicLeaf_countability reg).2
  let _ := LeafOrientedDoubleCover.topology A reg
  exact (LeafOrientedDoubleCover.isEmbedding_toProd A reg).secondCountableTopology

theorem LeafOrientedDoubleCover.continuous_proj :
    letI := A.intrinsicLeafTopology reg
    letI := LeafOrientedDoubleCover.topology A reg
    Continuous (LeafOrientedDoubleCover.proj A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := LeafOrientedDoubleCover.topology A reg
  exact continuous_fst.comp (LeafOrientedDoubleCover.isEmbedding_toProd A reg).continuous

theorem LeafOrientedDoubleCover.continuous_normal :
    letI := LeafOrientedDoubleCover.topology A reg
    Continuous (LeafOrientedDoubleCover.normal (A := A) (reg := reg)) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := LeafOrientedDoubleCover.topology A reg
  exact continuous_snd.comp (LeafOrientedDoubleCover.isEmbedding_toProd A reg).continuous

private theorem leaf_chart_normal_continuous :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    ∀ {e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ},
      e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) →
      ContinuousOn (fun z => harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) z) e.target := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  intro e he z hz
  obtain ⟨_, hinj⟩ := (A.intrinsicLeaf_chart_geometry reg e he).1 z hz
  obtain ⟨hharm, hconf, _⟩ := (A.intrinsicLeaf_chart_geometry reg e he).2 z hz
  have han : AnalyticAt ℝ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hharm j)
  exact (harmonicChartNormal_data han hconf hinj).1.continuousAt.continuousWithinAt

private theorem leaf_chart_normal_eq_or_neg :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    ∀ {e₁ e₂ : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ},
      e₁ ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) → e₂ ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) →
      ∀ {q : IntrinsicBlowdownLeaf A x}, q ∈ e₁.source → q ∈ e₂.source →
      harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e₁.symm) (e₁ q) =
        harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e₂.symm) (e₂ q) ∨
      harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e₁.symm) (e₁ q) =
        -harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e₂.symm) (e₂ q) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  intro e₁ e₂ he₁ he₂ q hq₁ hq₂
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  let f₁ := Y ∘ e₁.symm
  let f₂ := Y ∘ e₂.symm
  let φ := e₁.symm.trans e₂
  have hz₁ : e₁ q ∈ e₁.target := e₁.map_source hq₁
  have hz₂ : e₂ q ∈ e₂.target := e₂.map_source hq₂
  have hsrc : e₁ q ∈ φ.source := ⟨hz₁, by change e₁.symm (e₁ q) ∈ e₂.source; rwa [e₁.left_inv hq₁]⟩
  have hφ_cd : ContDiffAt ℝ ∞ φ (e₁ q) :=
    regularImmersionChart_transition (A.intrinsicLeaf_chart_geometry reg e₁ he₁).1
      (A.intrinsicLeaf_chart_geometry reg e₂ he₂).1 hsrc
  have hφ_eq : φ (e₁ q) = e₂ q := by change e₂ (e₁.symm (e₁ q)) = e₂ q; rw [e₁.left_inv hq₁]
  have hgerm : f₁ =ᶠ[𝓝 (e₁ q)] f₂ ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hsrc] with z hz
    have h2 : e₁.symm z ∈ e₂.source := hz.2
    change Y (e₁.symm z) = Y (e₂.symm (e₂ (e₁.symm z)))
    rw [e₂.left_inv h2]
  obtain ⟨hcd₁, hinj₁⟩ := (A.intrinsicLeaf_chart_geometry reg e₁ he₁).1 (e₁ q) hz₁
  obtain ⟨_, hconf₁, _⟩ := (A.intrinsicLeaf_chart_geometry reg e₁ he₁).2 (e₁ q) hz₁
  obtain ⟨hcd₂, hinj₂⟩ := (A.intrinsicLeaf_chart_geometry reg e₂ he₂).1 (e₂ q) hz₂
  obtain ⟨_, hconf₂, _⟩ := (A.intrinsicLeaf_chart_geometry reg e₂ he₂).2 (e₂ q) hz₂
  have hf₂_diff : DifferentiableAt ℝ f₂ (φ (e₁ q)) := hφ_eq ▸ hcd₂.differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ (e₁ q) := hφ_cd.differentiableAt (by simp)
  have hcomp_conf : ConformalCoordinateDerivatives (f₂ ∘ φ) (e₁ q) := by
    apply (conformalCoordinateDerivatives_iff_dot (hf₂_diff.comp (e₁ q) hφ_diff)).mpr
    rw [← hgerm.fderiv_eq]
    exact (conformalCoordinateDerivatives_iff_dot (hcd₁.differentiableAt (by simp))).mp hconf₁
  have hcomp_inj : Injective (fderiv ℝ (f₂ ∘ φ) (e₁ q)) := by
    rw [← hgerm.fderiv_eq]; exact hinj₁
  have hrel := conformal_reparam_normal_eq_or_neg hφ_diff hf₂_diff
    (hφ_eq ▸ hconf₂) (hφ_eq ▸ hinj₂) hcomp_conf hcomp_inj
  have hnorm_eq : harmonicChartNormal f₁ (e₁ q) = harmonicChartNormal (f₂ ∘ φ) (e₁ q) := by
    unfold harmonicChartNormal planePartial; rw [hgerm.fderiv_eq]
  rw [← hnorm_eq, hφ_eq] at hrel
  exact hrel

private theorem leaf_chart_normal_unit :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    ∀ {e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ},
      e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) →
      ∀ {z : ℂ}, z ∈ e.target →
      harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) z ⬝ᵥ
        harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) z = 1 := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  intro e he z hz
  obtain ⟨_, hinj⟩ := (A.intrinsicLeaf_chart_geometry reg e he).1 z hz
  obtain ⟨hharm, hconf, _⟩ := (A.intrinsicLeaf_chart_geometry reg e he).2 z hz
  have han : AnalyticAt ℝ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hharm j)
  exact (harmonicChartNormal_data han hconf hinj).2.2.2.2.2.1

private def leafOrientedFlip (σ : Bool) : ℂ ≃ₜ ℂ :=
  if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph

private def leafOrientedSign (σ : Bool) : ℝ :=
  if σ then 1 else -1

private theorem leafOrientedChart_source_open :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ),
      e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) → ∀ (σ : Bool),
      IsOpen { p : LeafOrientedDoubleCover A reg |
        p.point ∈ e.source ∧
        p.normal = leafOrientedSign σ •
          harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point) } := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  intro e he σ
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  let N_e : IntrinsicBlowdownLeaf A x → Fin 3 → ℝ :=
    fun q => leafOrientedSign σ • harmonicChartNormal (Y ∘ e.symm) (e q)
  have hN_cont : ContinuousOn N_e e.source :=
    (continuousOn_const (c := leafOrientedSign σ)).smul
      ((leaf_chart_normal_continuous A reg he).comp e.continuousOn (fun _ hq => e.map_source hq))
  let U := LeafOrientedDoubleCover.proj A reg ⁻¹' e.source
  have hU_open : IsOpen U := e.open_source.preimage (LeafOrientedDoubleCover.continuous_proj A reg)
  let g : LeafOrientedDoubleCover A reg → ℝ := fun p => p.normal ⬝ᵥ N_e p.point
  have hg_cont : ContinuousOn g U := by
    intro p hp
    have h1 : ContinuousWithinAt (fun q : LeafOrientedDoubleCover A reg => q.normal) U p :=
      (LeafOrientedDoubleCover.continuous_normal A reg).continuousWithinAt
    have h2 : ContinuousWithinAt (fun q : LeafOrientedDoubleCover A reg => N_e q.point) U p :=
      (hN_cont p.point hp).comp (LeafOrientedDoubleCover.continuous_proj A reg).continuousWithinAt (fun _ hq => hq)
    have hc (i : Fin 3) : ContinuousWithinAt (fun q : LeafOrientedDoubleCover A reg => q.normal i * N_e q.point i) U p :=
      ((continuous_apply i).continuousAt.comp_continuousWithinAt h1).mul
        ((continuous_apply i).continuousAt.comp_continuousWithinAt h2)
    have hsum : ContinuousWithinAt (fun q => q.normal 0 * N_e q.point 0 + q.normal 1 * N_e q.point 1 + q.normal 2 * N_e q.point 2) U p :=
      ((hc 0).add (hc 1)).add (hc 2)
    refine hsum.congr (fun q _ => ?_) ?_
    · simp [g, dotProduct, Fin.sum_univ_three]
    · simp [g, dotProduct, Fin.sum_univ_three]
  have heq : { p : LeafOrientedDoubleCover A reg | p.point ∈ e.source ∧ p.normal = N_e p.point } =
      U ∩ g ⁻¹' Ioi (0 : ℝ) := by
    ext p
    constructor
    · rintro ⟨hp, hnorm⟩
      refine ⟨hp, ?_⟩
      change 0 < p.normal ⬝ᵥ N_e p.point
      rw [hnorm]
      have hu := leaf_chart_normal_unit A reg he (e.map_source hp)
      have hs2 : leafOrientedSign σ * leafOrientedSign σ = 1 := by cases σ <;> norm_num [leafOrientedSign]
      change 0 < (leafOrientedSign σ • harmonicChartNormal (Y ∘ e.symm) (e p.point)) ⬝ᵥ
        (leafOrientedSign σ • harmonicChartNormal (Y ∘ e.symm) (e p.point))
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu, mul_one, hs2]
      norm_num
    · rintro ⟨hp, hpos⟩
      refine ⟨hp, ?_⟩
      have hrel := leaf_chart_normal_eq_or_neg A reg (chart_mem_atlas ℂ p.point) he (mem_chart_source ℂ p.point) hp
      have hpn : p.normal = N_e p.point ∨ p.normal = -N_e p.point := by
        have hpm : p.normal = harmonicChartNormal (Y ∘ (chartAt ℂ p.point).symm) (chartAt ℂ p.point p.point) ∨ p.normal = -harmonicChartNormal (Y ∘ (chartAt ℂ p.point).symm) (chartAt ℂ p.point p.point) := p.mem
        rcases hpm with h1 | h1 <;> rcases hrel with h2 | h2 <;> cases σ
        · right; simp [N_e, leafOrientedSign, Y, h1, h2]
        · left; simp [N_e, leafOrientedSign, Y, h1, h2]
        · left; simp [N_e, leafOrientedSign, Y, h1, h2]
        · right; simp [N_e, leafOrientedSign, Y, h1, h2]
        · left; simp [N_e, leafOrientedSign, Y, h1, h2]
        · right; simp [N_e, leafOrientedSign, Y, h1, h2]
        · right; simp [N_e, leafOrientedSign, Y, h1, h2]
        · left; simp [N_e, leafOrientedSign, Y, h1, h2]
      rcases hpn with hok | hbad
      · exact hok
      · exfalso
        have hpos' : 0 < (-N_e p.point) ⬝ᵥ N_e p.point := hbad ▸ hpos
        have hu := leaf_chart_normal_unit A reg he (e.map_source hp)
        have hs2 : leafOrientedSign σ * leafOrientedSign σ = 1 := by cases σ <;> norm_num [leafOrientedSign]
        have hval : (-N_e p.point) ⬝ᵥ N_e p.point = -1 := by
          rw [neg_dotProduct]
          change -((leafOrientedSign σ • harmonicChartNormal (Y ∘ e.symm) (e p.point)) ⬝ᵥ
            (leafOrientedSign σ • harmonicChartNormal (Y ∘ e.symm) (e p.point))) = -1
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hu' : harmonicChartNormal (Y ∘ e.symm) (e p.point) ⬝ᵥ harmonicChartNormal (Y ∘ e.symm) (e p.point) = 1 := hu
          rw [hu', mul_one, hs2]
        linarith
  rw [heq]
  exact hg_cont.isOpen_inter_preimage hU_open isOpen_Ioi

private theorem leafOrientedChart_mem_cover :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ),
      e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) → ∀ (σ : Bool) (z : ℂ),
      (leafOrientedFlip σ).symm z ∈ e.target →
      IsLeafOrientedNormal A reg (e.symm ((leafOrientedFlip σ).symm z))
        (leafOrientedSign σ •
          harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) ((leafOrientedFlip σ).symm z)) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  intro e he σ z hz
  have hq : e.symm ((leafOrientedFlip σ).symm z) ∈ e.source := e.map_target hz
  have hrel := leaf_chart_normal_eq_or_neg A reg he (chart_mem_atlas ℂ _) hq (mem_chart_source ℂ _)
  rw [e.right_inv hz] at hrel
  cases σ
  · simp only [IsLeafOrientedNormal, leafOrientedSign, Bool.false_eq_true, ↓reduceIte, neg_one_smul]
    rcases hrel with h1 | h1
    · exact Or.inr (congrArg Neg.neg h1)
    · exact Or.inl (by rw [h1, neg_neg])
  · simp only [IsLeafOrientedNormal, leafOrientedSign, ↓reduceIte, one_smul]
    exact hrel

private theorem leafOrientedChart_continuousOn_invFun :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool),
      ContinuousOn
        (fun z : ℂ =>
          if hz : (leafOrientedFlip σ).symm z ∈ e.target then
            ⟨e.symm ((leafOrientedFlip σ).symm z),
              leafOrientedSign σ • harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) ((leafOrientedFlip σ).symm z),
              leafOrientedChart_mem_cover A reg e he σ z hz⟩
          else LeafOrientedDoubleCover.basePoint A reg)
        ((leafOrientedFlip σ).symm ⁻¹' e.target) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  intro e he σ
  let N_e : ℂ → Fin 3 → ℝ :=
    fun z => leafOrientedSign σ • harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) z
  have hN_cont : ContinuousOn N_e e.target :=
    (continuousOn_const (c := leafOrientedSign σ)).smul (leaf_chart_normal_continuous A reg he)
  have hbase : ContinuousOn (fun z => (e.symm ((leafOrientedFlip σ).symm z), N_e ((leafOrientedFlip σ).symm z)))
      ((leafOrientedFlip σ).symm ⁻¹' e.target) :=
    (e.symm.continuousOn.comp (leafOrientedFlip σ).symm.continuous.continuousOn (fun _ hz => hz)).prodMk
      (hN_cont.comp (leafOrientedFlip σ).symm.continuous.continuousOn (fun _ hz => hz))
  intro z hz
  rw [(LeafOrientedDoubleCover.isEmbedding_toProd A reg).isInducing.continuousWithinAt_iff]
  have htgt_open : IsOpen ((leafOrientedFlip σ).symm ⁻¹' e.target) :=
    e.open_target.preimage (leafOrientedFlip σ).symm.continuous
  refine (hbase z hz).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (htgt_open.mem_nhds hz)] with w hw
    have hw' : (leafOrientedFlip σ).symm w ∈ e.target := hw
    change LeafOrientedDoubleCover.toProd A reg (if h : (leafOrientedFlip σ).symm w ∈ e.target then _ else _) = _
    simp only [hw', ↓reduceDIte, LeafOrientedDoubleCover.toProd, N_e]
  · have hz' : (leafOrientedFlip σ).symm z ∈ e.target := hz
    change LeafOrientedDoubleCover.toProd A reg (if h : (leafOrientedFlip σ).symm z ∈ e.target then _ else _) = _
    simp only [hz', ↓reduceDIte, LeafOrientedDoubleCover.toProd, N_e]

/-- An oriented chart on one of the two normal sheets over a base leaf chart `e`. -/
def leafOrientedChart :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ),
      e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) → Bool →
      OpenPartialHomeomorph (LeafOrientedDoubleCover A reg) ℂ :=
  letI := A.intrinsicLeafTopology reg
  letI := A.intrinsicLeafChartedSpace reg
  letI := LeafOrientedDoubleCover.topology A reg
  fun e he σ =>
  { toFun := fun p => leafOrientedFlip σ (e p.point)
    invFun := fun z =>
      if hz : (leafOrientedFlip σ).symm z ∈ e.target then
        ⟨e.symm ((leafOrientedFlip σ).symm z),
          leafOrientedSign σ • harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) ((leafOrientedFlip σ).symm z),
          leafOrientedChart_mem_cover A reg e he σ z hz⟩
      else LeafOrientedDoubleCover.basePoint A reg
    source := { p | p.point ∈ e.source ∧
      p.normal = leafOrientedSign σ • harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point) }
    target := (leafOrientedFlip σ).symm ⁻¹' e.target
    map_source' := fun p hp => by
      change (leafOrientedFlip σ).symm (leafOrientedFlip σ (e p.point)) ∈ e.target
      rw [(leafOrientedFlip σ).symm_apply_apply]
      exact e.map_source hp.1
    map_target' := fun z hz => by
      have hz' : (leafOrientedFlip σ).symm z ∈ e.target := hz
      simp only [hz', ↓reduceDIte]
      exact ⟨e.map_target hz', by rw [e.right_inv hz']⟩
    left_inv' := fun p hp => by
      have hz' : (leafOrientedFlip σ).symm (leafOrientedFlip σ (e p.point)) ∈ e.target := by
        rw [(leafOrientedFlip σ).symm_apply_apply]; exact e.map_source hp.1
      simp only [hz', ↓reduceDIte]
      apply LeafOrientedDoubleCover.ext
      · change e.symm ((leafOrientedFlip σ).symm (leafOrientedFlip σ (e p.point))) = p.point
        rw [(leafOrientedFlip σ).symm_apply_apply, e.left_inv hp.1]
      · change leafOrientedSign σ • harmonicChartNormal _ ((leafOrientedFlip σ).symm (leafOrientedFlip σ (e p.point))) = p.normal
        rw [(leafOrientedFlip σ).symm_apply_apply, hp.2]
    right_inv' := fun z hz => by
      have hz' : (leafOrientedFlip σ).symm z ∈ e.target := hz
      simp only [hz', ↓reduceDIte]
      change leafOrientedFlip σ (e (e.symm ((leafOrientedFlip σ).symm z))) = z
      rw [e.right_inv hz', (leafOrientedFlip σ).apply_symm_apply]
    open_source := leafOrientedChart_source_open A reg e he σ
    open_target := e.open_target.preimage (leafOrientedFlip σ).symm.continuous
    continuousOn_toFun := (leafOrientedFlip σ).continuous.comp_continuousOn
      (e.continuousOn.comp (LeafOrientedDoubleCover.continuous_proj A reg).continuousOn (fun _ hp => hp.1))
    continuousOn_invFun := leafOrientedChart_continuousOn_invFun A reg e he σ }

private theorem leafOrientedChart_source :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) (p : LeafOrientedDoubleCover A reg),
      p ∈ (leafOrientedChart A reg e he σ).source ↔
        p.point ∈ e.source ∧
          p.normal = (if σ then (1 : ℝ) else -1) •
            harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point) := by
  intro e he σ p; rfl

private theorem leafOrientedChart_target :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) (z : ℂ),
      z ∈ (leafOrientedChart A reg e he σ).target ↔
        (if σ then z else star z) ∈ e.target := by
  intro e he σ z; cases σ <;> rfl

private theorem leafOrientedChart_apply :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) (p : LeafOrientedDoubleCover A reg),
      leafOrientedChart A reg e he σ p = if σ then e p.point else star (e p.point) := by
  intro e he σ p; cases σ <;> rfl

private theorem leafOrientedChart_symm_proj :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) {z : ℂ},
      z ∈ (leafOrientedChart A reg e he σ).target →
      ((leafOrientedChart A reg e he σ).symm z).point = e.symm (if σ then z else star z) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  intro e he σ z hz
  have hz' : (leafOrientedFlip σ).symm z ∈ e.target := hz
  change (if h : (leafOrientedFlip σ).symm z ∈ e.target then
      (⟨e.symm ((leafOrientedFlip σ).symm z), _, _⟩ : LeafOrientedDoubleCover A reg)
    else _).point = _
  simp only [hz', ↓reduceDIte]
  cases σ <;> rfl

private theorem leafOrientedChart_symm_normal :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) {z : ℂ},
      z ∈ (leafOrientedChart A reg e he σ).target →
      ((leafOrientedChart A reg e he σ).symm z).normal =
        (if σ then (1 : ℝ) else -1) •
          harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)
            (if σ then z else star z) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  intro e he σ z hz
  have hz' : (leafOrientedFlip σ).symm z ∈ e.target := hz
  change (if h : (leafOrientedFlip σ).symm z ∈ e.target then
      (⟨_, leafOrientedSign σ • harmonicChartNormal _ ((leafOrientedFlip σ).symm z), _⟩ : LeafOrientedDoubleCover A reg)
    else _).normal = _
  simp only [hz', ↓reduceDIte]
  cases σ <;> rfl

/-- Complex `ChartedSpace ℂ` structure on `LeafOrientedDoubleCover A reg`. -/
@[instance_reducible] def LeafOrientedDoubleCover.chartedSpace :
    letI := LeafOrientedDoubleCover.topology A reg
    ChartedSpace ℂ (LeafOrientedDoubleCover A reg) :=
  letI := A.intrinsicLeafTopology reg
  letI := A.intrinsicLeafChartedSpace reg
  letI := LeafOrientedDoubleCover.topology A reg
  let σOf : LeafOrientedDoubleCover A reg → Bool := fun p =>
    decide (p.normal = harmonicChartNormal
      (IntrinsicBlowdownLeaf.cartesian A ∘ (chartAt ℂ p.point).symm) (chartAt ℂ p.point p.point))
  { atlas := { c | ∃ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
        (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool),
        c = leafOrientedChart A reg e he σ }
    chartAt := fun p => leafOrientedChart A reg (chartAt ℂ p.point) (chart_mem_atlas ℂ p.point) (σOf p)
    mem_chart_source := fun p => by
      rw [leafOrientedChart_source]
      refine ⟨mem_chart_source ℂ p.point, ?_⟩
      rcases p.mem with h | h
      · have hσ : σOf p = true := by simp [σOf, h]
        simp [hσ, h]
      · by_cases hpos : p.normal = harmonicChartNormal
            (IntrinsicBlowdownLeaf.cartesian A ∘ (chartAt ℂ p.point).symm) (chartAt ℂ p.point p.point)
        · have hσ : σOf p = true := by simp [σOf, hpos]
          simp [hσ, hpos]
        · have hσ : σOf p = false := by simp [σOf, hpos]
          simp [hσ, h]
    chart_mem_atlas := fun p => ⟨chartAt ℂ p.point, chart_mem_atlas ℂ p.point, σOf p, rfl⟩ }

/-- Every oriented chart gives a regular conformal immersion whose oriented cross normal
equals the sheet normal `p.normal`, hence all chart transitions are complex-analytic (`ContDiffOn ℂ ω`). -/
theorem LeafOrientedDoubleCover.isManifold_complex :
    letI := LeafOrientedDoubleCover.topology A reg
    letI := LeafOrientedDoubleCover.chartedSpace A reg
    IsManifold 𝓘(ℂ, ℂ) ω (LeafOrientedDoubleCover A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  have hchart_geom (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) {z : ℂ}
      (hz : z ∈ (leafOrientedChart A reg e he σ).target) :
      let c := leafOrientedChart A reg e he σ
      let f := Y ∘ LeafOrientedDoubleCover.proj A reg ∘ c.symm
      ContDiffAt ℝ ∞ f z ∧ ConformalCoordinateDerivatives f z ∧ Injective (fderiv ℝ f z) ∧
        harmonicChartNormal f z = (c.symm z).normal := by
    intro c f
    let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
    have hfz : flip.symm z ∈ e.target := by
      have h' := (leafOrientedChart_target A reg e he σ z).mp hz
      cases σ <;> exact h'
    obtain ⟨hcd, hinj⟩ := (A.intrinsicLeaf_chart_geometry reg e he).1 (flip.symm z) hfz
    obtain ⟨_, hconf, _⟩ := (A.intrinsicLeaf_chart_geometry reg e he).2 (flip.symm z) hfz
    have hgerm : f =ᶠ[𝓝 z] fun w => Y (e.symm (flip.symm w)) := by
      filter_upwards [c.open_target.mem_nhds hz] with w hw
      change Y (c.symm w).point = Y (e.symm (flip.symm w))
      rw [leafOrientedChart_symm_proj A reg e he σ hw]
      cases σ <;> rfl
    have hnorm_rhs : (c.symm z).normal = (if σ then (1 : ℝ) else -1) • harmonicChartNormal (Y ∘ e.symm) (flip.symm z) := by
      rw [leafOrientedChart_symm_normal A reg e he σ hz]
      cases σ <;> rfl
    cases σ
    · have hflip_eq : ∀ w : ℂ, flip.symm w = star w := fun _ => rfl
      have hcd' : ContDiffAt ℝ ∞ (Y ∘ e.symm) (star z) := hcd
      have hconf' : ConformalCoordinateDerivatives (Y ∘ e.symm) (star z) := hconf
      have hinj' : Injective (fderiv ℝ (Y ∘ e.symm) (star z)) := hinj
      have hconj := conformal_conj_data (f := Y ∘ e.symm) (z := z) (hcd'.differentiableAt (by simp)) hconf' hinj'
      have hcd_conj : ContDiffAt ℝ ∞ ((Y ∘ e.symm) ∘ (star : ℂ → ℂ)) z :=
        hcd'.comp z Complex.conjCLE.contDiff.contDiffAt
      have hgerm' : f =ᶠ[𝓝 z] (Y ∘ e.symm) ∘ (star : ℂ → ℂ) := hgerm.mono fun w hw => hw
      refine ⟨hcd_conj.congr_of_eventuallyEq hgerm', ?_, ?_, ?_⟩
      · apply (conformalCoordinateDerivatives_iff_dot ((hcd_conj.congr_of_eventuallyEq hgerm').differentiableAt (by simp))).mpr
        have hfdeq := hgerm'.fderiv_eq (𝕜 := ℝ)
        change (fderiv ℝ f z) 1 ⬝ᵥ (fderiv ℝ f z) 1 = (fderiv ℝ f z) I ⬝ᵥ (fderiv ℝ f z) I ∧
          (fderiv ℝ f z) 1 ⬝ᵥ (fderiv ℝ f z) I = 0
        rw [hfdeq]
        exact (conformalCoordinateDerivatives_iff_dot (hcd_conj.differentiableAt (by simp))).mp hconj.1
      · rw [hgerm'.fderiv_eq]; exact hconj.2.1
      · have heqN : harmonicChartNormal f z = harmonicChartNormal ((Y ∘ e.symm) ∘ (star : ℂ → ℂ)) z := by
          unfold harmonicChartNormal planePartial; rw [hgerm'.fderiv_eq]
        rw [heqN, hconj.2.2, hnorm_rhs]
        simp only [flip, Bool.false_eq_true, ↓reduceIte, neg_one_smul]
        rfl
    · have hcd' : ContDiffAt ℝ ∞ (Y ∘ e.symm) z := hcd
      have hconf' : ConformalCoordinateDerivatives (Y ∘ e.symm) z := hconf
      have hinj' : Injective (fderiv ℝ (Y ∘ e.symm) z) := hinj
      have hgerm' : f =ᶠ[𝓝 z] (Y ∘ e.symm) := hgerm.mono fun w hw => hw
      refine ⟨hcd'.congr_of_eventuallyEq hgerm', ?_, ?_, ?_⟩
      · apply (conformalCoordinateDerivatives_iff_dot ((hcd'.congr_of_eventuallyEq hgerm').differentiableAt (by simp))).mpr
        have hfdeq := hgerm'.fderiv_eq (𝕜 := ℝ)
        change (fderiv ℝ f z) 1 ⬝ᵥ (fderiv ℝ f z) 1 = (fderiv ℝ f z) I ⬝ᵥ (fderiv ℝ f z) I ∧
          (fderiv ℝ f z) 1 ⬝ᵥ (fderiv ℝ f z) I = 0
        rw [hfdeq]
        exact (conformalCoordinateDerivatives_iff_dot (hcd'.differentiableAt (by simp))).mp hconf'
      · rw [hgerm'.fderiv_eq]; exact hinj'
      · have heqN : harmonicChartNormal f z = harmonicChartNormal (Y ∘ e.symm) z := by
          unfold harmonicChartNormal planePartial; rw [hgerm'.fderiv_eq]
        rw [heqN, hnorm_rhs]
        simp only [flip, ↓reduceIte, one_smul]
        rfl
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e₁, he₁, σ₁, rfl⟩ ⟨e₂, he₂, σ₂, rfl⟩
  let c₁ := leafOrientedChart A reg e₁ he₁ σ₁
  let c₂ := leafOrientedChart A reg e₂ he₂ σ₂
  let φ := c₁.symm.trans c₂
  have hdiff : DifferentiableOn ℂ φ φ.source := by
    intro z hz
    have hz₁ : z ∈ c₁.target := hz.1
    have hq₂ : c₁.symm z ∈ c₂.source := hz.2
    have hz₂ : c₂ (c₁.symm z) ∈ c₂.target := c₂.map_source hq₂
    let flip₁ : ℂ ≃ₜ ℂ := if σ₁ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
    let flip₂ : ℂ ≃ₜ ℂ := if σ₂ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
    have hbase_src : flip₁.symm z ∈ (e₁.symm.trans e₂).source := by
      have hfz₁ : flip₁.symm z ∈ e₁.target := by
        have h' := (leafOrientedChart_target A reg e₁ he₁ σ₁ z).mp hz₁
        cases σ₁ <;> exact h'
      refine ⟨hfz₁, ?_⟩
      have hp : (c₁.symm z).point = e₁.symm (flip₁.symm z) := by
        rw [leafOrientedChart_symm_proj A reg e₁ he₁ σ₁ hz₁]
        cases σ₁ <;> rfl
      change e₁.symm (flip₁.symm z) ∈ e₂.source
      rw [← hp]
      exact ((leafOrientedChart_source A reg e₂ he₂ σ₂ _).mp hq₂).1
    have hbase_cd : ContDiffAt ℝ ∞ (e₁.symm.trans e₂) (flip₁.symm z) :=
      regularImmersionChart_transition (A.intrinsicLeaf_chart_geometry reg e₁ he₁).1
        (A.intrinsicLeaf_chart_geometry reg e₂ he₂).1 hbase_src
    have hflip₁_cd : ContDiff ℝ ∞ (flip₁.symm : ℂ → ℂ) := by
      cases σ₁
      · exact Complex.conjCLE.contDiff
      · exact contDiff_id
    have hflip₂_cd : ContDiff ℝ ∞ (flip₂ : ℂ → ℂ) := by
      cases σ₂
      · exact Complex.conjCLE.contDiff
      · exact contDiff_id
    have hφ_germ : φ =ᶠ[𝓝 z] fun w => flip₂ ((e₁.symm.trans e₂) (flip₁.symm w)) := by
      filter_upwards [c₁.open_target.mem_nhds hz₁] with w hw
      change c₂ (c₁.symm w) = flip₂ (e₂ (e₁.symm (flip₁.symm w)))
      rw [leafOrientedChart_apply A reg e₂ he₂ σ₂ (c₁.symm w), leafOrientedChart_symm_proj A reg e₁ he₁ σ₁ hw]
      cases σ₁ <;> cases σ₂ <;> rfl
    have hφ_cd : ContDiffAt ℝ ∞ φ z :=
      (hflip₂_cd.contDiffAt.comp (flip₁.symm z) hbase_cd |>.comp z hflip₁_cd.contDiffAt).congr_of_eventuallyEq hφ_germ
    obtain ⟨hcd₁, hconf₁, hinj₁, hnorm₁⟩ := hchart_geom e₁ he₁ σ₁ hz₁
    obtain ⟨hcd₂, hconf₂, hinj₂, hnorm₂⟩ := hchart_geom e₂ he₂ σ₂ hz₂
    let f₁ := Y ∘ LeafOrientedDoubleCover.proj A reg ∘ c₁.symm
    let f₂ := Y ∘ LeafOrientedDoubleCover.proj A reg ∘ c₂.symm
    have hcomp_germ : f₁ =ᶠ[𝓝 z] f₂ ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hz] with w hw
      have hw2 : c₁.symm w ∈ c₂.source := hw.2
      change Y (c₁.symm w).point = Y (c₂.symm (c₂ (c₁.symm w))).point
      rw [c₂.left_inv hw2]
    have hN_eq : harmonicChartNormal (f₂ ∘ φ) z = harmonicChartNormal f₂ (φ z) := by
      have h1 : harmonicChartNormal (f₂ ∘ φ) z = harmonicChartNormal f₁ z := by
        unfold harmonicChartNormal planePartial; rw [hcomp_germ.fderiv_eq]
      have hnorm₂' : harmonicChartNormal f₂ (φ z) = (c₂.symm (φ z)).normal := hnorm₂
      rw [h1, hnorm₁, hnorm₂']
      change (c₁.symm z).normal = (c₂.symm (c₂ (c₁.symm z))).normal
      rw [c₂.left_inv hq₂]
    have hconf_comp : ConformalCoordinateDerivatives (f₂ ∘ φ) z := by
      apply (conformalCoordinateDerivatives_iff_dot
        ((hcd₂.differentiableAt (by simp)).comp z (hφ_cd.differentiableAt (by simp)))).mpr
      rw [← hcomp_germ.fderiv_eq]
      exact (conformalCoordinateDerivatives_iff_dot (hcd₁.differentiableAt (by simp))).mp hconf₁
    have hinj_comp : Injective (fderiv ℝ (f₂ ∘ φ) z) := by
      rw [← hcomp_germ.fderiv_eq]; exact hinj₁
    exact (conformal_same_normal_differentiableAt
      (hφ_cd.differentiableAt (by simp)) (hcd₂.differentiableAt (by simp))
      hconf₂ hinj₂ hconf_comp hinj_comp hN_eq).differentiableWithinAt
  have hcd : ContDiffOn ℂ ω φ φ.source := hdiff.contDiffOn φ.open_source
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hcd

/-- The projection `LeafOrientedDoubleCover A reg → IntrinsicBlowdownLeaf A x` is a 2-sheeted
covering map. -/
theorem LeafOrientedDoubleCover.isCoveringMap_proj :
    letI := A.intrinsicLeafTopology reg
    letI := LeafOrientedDoubleCover.topology A reg
    IsCoveringMap (LeafOrientedDoubleCover.proj A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  intro q
  let e := chartAt ℂ q
  have he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) := chart_mem_atlas ℂ q
  have hq : q ∈ e.source := mem_chart_source ℂ q
  let cT := leafOrientedChart A reg e he true
  let cF := leafOrientedChart A reg e he false
  have hdisj : Disjoint cT.source cF.source := by
    rw [Set.disjoint_left]
    intro p hpT hpF
    have hpT' := (leafOrientedChart_source A reg e he true p).mp hpT
    have hpF' := (leafOrientedChart_source A reg e he false p).mp hpF
    have h1 : p.normal = harmonicChartNormal (Y ∘ e.symm) (e p.point) := by simpa [Y] using hpT'.2
    have h2 : p.normal = -harmonicChartNormal (Y ∘ e.symm) (e p.point) := by simpa [Y] using hpF'.2
    have h0 : harmonicChartNormal (Y ∘ e.symm) (e p.point) = 0 := by
      funext i
      have hi : harmonicChartNormal (Y ∘ e.symm) (e p.point) i = -(harmonicChartNormal (Y ∘ e.symm) (e p.point) i) :=
        congrFun (h1.symm.trans h2) i
      simp only [Pi.zero_apply]
      linarith
    have hu := leaf_chart_normal_unit A reg he (e.map_source hpT'.1)
    rw [h0, zero_dotProduct] at hu; norm_num at hu
  have hcov (p : LeafOrientedDoubleCover A reg) (hp : p.point ∈ e.source) :
      p ∈ cT.source ∨ p ∈ cF.source := by
    have hrel := leaf_chart_normal_eq_or_neg A reg (chart_mem_atlas ℂ p.point) he (mem_chart_source ℂ p.point) hp
    rcases p.mem with h1 | h1 <;> rcases hrel with h2 | h2
    · left; rw [leafOrientedChart_source]; refine ⟨hp, ?_⟩; simpa using h1.trans h2
    · right; rw [leafOrientedChart_source]; refine ⟨hp, ?_⟩; simpa using h1.trans h2
    · right; rw [leafOrientedChart_source]; refine ⟨hp, ?_⟩; simpa using h1.trans (congrArg Neg.neg h2)
    · left; rw [leafOrientedChart_source]; refine ⟨hp, ?_⟩; simpa using h1.trans (by rw [h2, neg_neg])
  have hT_mem (r : e.source) : (cT.symm (e r.1)) ∈ cT.source :=
    cT.map_target ((leafOrientedChart_target A reg e he true _).mpr (e.map_source r.2))
  have hF_mem (r : e.source) : (cF.symm (star (e r.1))) ∈ cF.source :=
    cF.map_target ((leafOrientedChart_target A reg e he false _).mpr (by simp [e.map_source r.2]))
  have hT_proj (r : e.source) : (cT.symm (e r.1)).point = r.1 := by
    have ht := (leafOrientedChart_target A reg e he true (e r.1)).mpr (e.map_source r.2)
    have hp := leafOrientedChart_symm_proj A reg e he true ht
    exact hp.trans (e.left_inv r.2)
  have hF_proj (r : e.source) : (cF.symm (star (e r.1))).point = r.1 := by
    have ht := (leafOrientedChart_target A reg e he false (star (e r.1))).mpr (by simp [e.map_source r.2])
    have hp := leafOrientedChart_symm_proj A reg e he false ht
    simpa [e.left_inv r.2] using hp
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
  refine ⟨inferInstance, e.source, hq, e.open_source, e.open_source.preimage (LeafOrientedDoubleCover.continuous_proj A reg), ?_⟩
  let H : (LeafOrientedDoubleCover.proj A reg ⁻¹' e.source) ≃ₜ (e.source × Bool) := {
    toFun := fun p => (⟨p.1.point, p.2⟩, decide (p.1 ∈ cT.source))
    invFun := fun rb =>
      if rb.2 then ⟨cT.symm (e rb.1.1), by change (cT.symm (e rb.1.1)).point ∈ e.source; rw [hT_proj rb.1]; exact rb.1.2⟩
      else ⟨cF.symm (star (e rb.1.1)), by change (cF.symm (star (e rb.1.1))).point ∈ e.source; rw [hF_proj rb.1]; exact rb.1.2⟩
    left_inv := fun ⟨p, hp⟩ => by
      apply Subtype.ext
      dsimp only
      by_cases hT : p ∈ cT.source
      · simp only [hT, decide_true, ↓reduceIte]
        have hcp : cT p = e p.point := leafOrientedChart_apply A reg e he true p
        rw [← hcp]; exact cT.left_inv hT
      · have hF : p ∈ cF.source := (hcov p hp).resolve_left hT
        simp only [hT, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hcp : cF p = star (e p.point) := leafOrientedChart_apply A reg e he false p
        rw [← hcp]; exact cF.left_inv hF
    right_inv := fun ⟨r, b⟩ => by
      cases b
      · dsimp only [Bool.false_eq_true, ↓reduceIte]
        have hnotT : cF.symm (star (e r.1)) ∉ cT.source := Set.disjoint_right.mp hdisj (hF_mem r)
        refine Prod.ext (Subtype.ext (hF_proj r)) ?_
        exact decide_eq_false hnotT
      · dsimp only [↓reduceIte]
        have hmT : cT.symm (e r.1) ∈ cT.source := hT_mem r
        refine Prod.ext (Subtype.ext (hT_proj r)) ?_
        exact decide_eq_true hmT
    continuous_toFun := by
      refine Continuous.prodMk (((LeafOrientedDoubleCover.continuous_proj A reg).comp continuous_subtype_val).subtype_mk _) ?_
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hT : p.1 ∈ cT.source
      · refine (continuousAt_const (y := true)).congr ?_
        filter_upwards [(cT.open_source.preimage continuous_subtype_val).mem_nhds hT] with w hw
        exact (decide_eq_true hw).symm
      · have hF : p.1 ∈ cF.source := (hcov p.1 p.2).resolve_left hT
        refine (continuousAt_const (y := false)).congr ?_
        filter_upwards [(cF.open_source.preimage continuous_subtype_val).mem_nhds hF] with w hw
        have hnotT : w.1 ∉ cT.source := Set.disjoint_right.mp hdisj hw
        exact (decide_eq_false hnotT).symm
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      rintro ⟨r, b⟩
      cases b
      · have hopen : IsOpen ((univ : Set e.source) ×ˢ ({false} : Set Bool)) := isOpen_univ.prod (isOpen_discrete _)
        have hcont : Continuous (fun r' : e.source => cF.symm (star (e r'.1))) := by
          refine cF.symm.continuousOn.comp_continuous
            (Complex.conjCLE.continuous.comp (e.continuousOn.comp_continuous continuous_subtype_val (fun r' => r'.2)))
            (fun r' => (leafOrientedChart_target A reg e he false _).mpr (by simp [e.map_source r'.2]))
        have hsub : Continuous (fun rb : e.source × Bool => (⟨cF.symm (star (e rb.1.1)), by change (cF.symm (star (e rb.1.1))).point ∈ e.source; rw [hF_proj rb.1]; exact rb.1.2⟩ :
            LeafOrientedDoubleCover.proj A reg ⁻¹' e.source)) :=
          (hcont.comp continuous_fst).subtype_mk _
        refine hsub.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds ⟨mem_univ r, rfl⟩] with rb hrb
        have hbf : rb.2 = false := hrb.2
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      · have hopen : IsOpen ((univ : Set e.source) ×ˢ ({true} : Set Bool)) := isOpen_univ.prod (isOpen_discrete _)
        have hcont : Continuous (fun r' : e.source => cT.symm (e r'.1)) := by
          refine cT.symm.continuousOn.comp_continuous
            (e.continuousOn.comp_continuous continuous_subtype_val (fun r' => r'.2))
            (fun r' => (leafOrientedChart_target A reg e he true _).mpr (e.map_source r'.2))
        have hsub : Continuous (fun rb : e.source × Bool => (⟨cT.symm (e rb.1.1), by change (cT.symm (e rb.1.1)).point ∈ e.source; rw [hT_proj rb.1]; exact rb.1.2⟩ :
            LeafOrientedDoubleCover.proj A reg ⁻¹' e.source)) :=
          (hcont.comp continuous_fst).subtype_mk _
        refine hsub.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds ⟨mem_univ r, rfl⟩] with rb hrb
        have hbt : rb.2 = true := hrb.2
        simp only [hbt, ↓reduceIte]
  }
  exact ⟨H, fun _ => rfl⟩

/-- The projection `LeafOrientedDoubleCover A reg → IntrinsicBlowdownLeaf A x` is a smooth
local diffeomorphism. -/
theorem LeafOrientedDoubleCover.isLocalDiffeomorph_proj :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    letI := LeafOrientedDoubleCover.topology A reg
    letI := LeafOrientedDoubleCover.chartedSpace A reg
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (LeafOrientedDoubleCover.proj A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  intro p
  let c := chartAt ℂ p
  have hc_mem : c ∈ atlas ℂ (LeafOrientedDoubleCover A reg) := chart_mem_atlas ℂ p
  obtain ⟨e₀, he₀, σ, hceq⟩ := chart_mem_atlas ℂ p
  have hceq' : c = leafOrientedChart A reg e₀ he₀ σ := hceq
  let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
  have hp_src : p ∈ c.source := mem_chart_source ℂ p
  have hp_e₀ : p.point ∈ e₀.source := by
    rw [hceq'] at hp_src; exact ((leafOrientedChart_source A reg e₀ he₀ σ p).mp hp_src).1
  let L : OpenPartialHomeomorph (LeafOrientedDoubleCover A reg) (IntrinsicBlowdownLeaf A x) :=
    (c.trans flip.symm.toOpenPartialHomeomorph).trans e₀.symm
  have hc_max : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (LeafOrientedDoubleCover A reg) :=
    IsManifold.subset_maximalAtlas hc_mem
  have he₀_max : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ (IntrinsicBlowdownLeaf A x) :=
    IsManifold.subset_maximalAtlas he₀
  have hc_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source := by
    intro q hq
    obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff.mp ((contMDiffOn_of_mem_maximalAtlas hc_max) q hq)
    exact contMDiffWithinAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have hc_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target := by
    intro z hz
    obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff.mp ((contMDiffOn_symm_of_mem_maximalAtlas hc_max) z hz)
    exact contMDiffWithinAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have hflip_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (flip.symm : ℂ → ℂ) := by
    cases σ
    · exact Complex.conjCLE.contDiff.contMDiff
    · exact contMDiff_id
  have hflip_fwd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (flip : ℂ → ℂ) := by
    cases σ
    · exact Complex.conjCLE.contDiff.contMDiff
    · exact contMDiff_id
  have he₀_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e₀.symm e₀.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he₀_max
  have he₀_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e₀ e₀.source :=
    contMDiffOn_of_mem_maximalAtlas he₀_max
  have hfwd_L : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L L.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun q => flip.symm (c q)) L.source :=
      hflip_symm.comp_contMDiffOn (hc_real.mono (fun _ hq => hq.1.1))
    exact he₀_inv.comp h1 (fun _ hq => hq.2)
  have hinv_L : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L.symm L.target := by
    have htarget_sub : L.target ⊆ e₀.source := fun _ hq => hq.1
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun q => flip (e₀ q)) L.target :=
      hflip_fwd.comp_contMDiffOn (he₀_cd.mono htarget_sub)
    have htarget_map : MapsTo (fun q => flip (e₀ q)) L.target c.target := fun q hq => by
      have h2 : e₀ q ∈ (c.trans flip.symm.toOpenPartialHomeomorph).target := hq.2
      exact h2.2
    exact hc_inv.comp h1 htarget_map
  refine ⟨PartialDiffeomorph.mk L.toPartialEquiv L.open_source L.open_target hfwd_L hinv_L, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hp_src, mem_univ _⟩, ?_⟩
    change flip.symm (c p) ∈ e₀.target
    rw [hceq', leafOrientedChart_apply]
    cases σ
    · simp only [flip, Bool.false_eq_true, ↓reduceIte]
      change star (star (e₀ p.point)) ∈ e₀.target
      rw [star_star]; exact e₀.map_source hp_e₀
    · simp only [flip, ↓reduceIte, Homeomorph.refl_symm, Homeomorph.refl_apply]
      exact e₀.map_source hp_e₀
  · intro q hq
    have hq_src : q ∈ c.source := hq.1.1
    change q.point = e₀.symm (flip.symm (c q))
    rw [hceq'] at hq_src ⊢
    have hqe := ((leafOrientedChart_source A reg e₀ he₀ σ q).mp hq_src).1
    rw [leafOrientedChart_apply]
    cases σ
    · simp only [flip, Bool.false_eq_true, ↓reduceIte]
      change q.point = e₀.symm (star (star (e₀ q.point)))
      rw [star_star, e₀.left_inv hqe]
    · simp only [flip, ↓reduceIte, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq, e₀.left_inv hqe]

/-- The connected component of `LeafOrientedDoubleCover A reg` containing `basePoint`.
Because `LeafOrientedDoubleCover` is a locally connected complex manifold, this connected component
is an open-and-closed subset inheriting a connected, Hausdorff, second-countable complex Riemann
surface structure and a 1- or 2-sheeted smooth covering projection onto the leaf. -/
def LeafOrientedComponent : Type :=
  letI := LeafOrientedDoubleCover.topology A reg
  connectedComponent (LeafOrientedDoubleCover.basePoint A reg)

def LeafOrientedComponent.proj (p : LeafOrientedComponent A reg) : IntrinsicBlowdownLeaf A x :=
  p.1.point

theorem LeafOrientedComponent.isOpen_set :
    letI := LeafOrientedDoubleCover.topology A reg
    IsOpen (connectedComponent (LeafOrientedDoubleCover.basePoint A reg)) := by
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  have _ : LocallyConnectedSpace (LeafOrientedDoubleCover A reg) :=
    ChartedSpace.locallyConnectedSpace ℂ (LeafOrientedDoubleCover A reg)
  exact isOpen_connectedComponent

@[instance_reducible] def LeafOrientedComponent.topology :
    TopologicalSpace (LeafOrientedComponent A reg) :=
  letI := LeafOrientedDoubleCover.topology A reg
  instTopologicalSpaceSubtype

/-- View `LeafOrientedComponent` as a `TopologicalSpace.Opens` of `LeafOrientedDoubleCover`. -/
def LeafOrientedComponent.asOpen :
    letI := LeafOrientedDoubleCover.topology A reg
    TopologicalSpace.Opens (LeafOrientedDoubleCover A reg) :=
  letI := LeafOrientedDoubleCover.topology A reg
  ⟨connectedComponent (LeafOrientedDoubleCover.basePoint A reg), LeafOrientedComponent.isOpen_set A reg⟩

@[instance_reducible] def LeafOrientedComponent.chartedSpace :
    letI := LeafOrientedComponent.topology A reg
    ChartedSpace ℂ (LeafOrientedComponent A reg) :=
  letI := LeafOrientedDoubleCover.topology A reg
  letI := LeafOrientedDoubleCover.chartedSpace A reg
  let U : TopologicalSpace.Opens (LeafOrientedDoubleCover A reg) := LeafOrientedComponent.asOpen A reg
  (inferInstance : ChartedSpace ℂ U)

theorem LeafOrientedComponent.isManifold_complex :
    letI := LeafOrientedComponent.topology A reg
    letI := LeafOrientedComponent.chartedSpace A reg
    IsManifold 𝓘(ℂ, ℂ) ω (LeafOrientedComponent A reg) := by
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  let U : TopologicalSpace.Opens (LeafOrientedDoubleCover A reg) := LeafOrientedComponent.asOpen A reg
  exact (inferInstance : IsManifold 𝓘(ℂ, ℂ) ω U)

theorem LeafOrientedComponent.t2Space :
    letI := LeafOrientedComponent.topology A reg
    T2Space (LeafOrientedComponent A reg) := by
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.t2Space A reg
  let _ := LeafOrientedComponent.topology A reg
  exact (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LeafOrientedComponent A reg → _)).t2Space

theorem LeafOrientedComponent.secondCountable :
    letI := LeafOrientedComponent.topology A reg
    SecondCountableTopology (LeafOrientedComponent A reg) := by
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.secondCountable A reg
  let _ := LeafOrientedComponent.topology A reg
  exact (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LeafOrientedComponent A reg → _)).secondCountableTopology

theorem LeafOrientedComponent.connectedSpace :
    letI := LeafOrientedComponent.topology A reg
    ConnectedSpace (LeafOrientedComponent A reg) := by
  let _ := LeafOrientedDoubleCover.topology A reg
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

theorem LeafOrientedComponent.pathConnectedSpace :
    letI := LeafOrientedComponent.topology A reg
    PathConnectedSpace (LeafOrientedComponent A reg) := by
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  have _ : ConnectedSpace (LeafOrientedComponent A reg) := LeafOrientedComponent.connectedSpace A reg
  have _ : LocallyPathConnectedSpace (LeafOrientedComponent A reg) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (LeafOrientedComponent A reg)
  have hcu : IsConnected (univ : Set (LeafOrientedComponent A reg)) := isConnected_univ
  obtain ⟨x₀, _, hx₀⟩ := isOpen_univ.isConnected_iff_isPathConnected.mp hcu
  exact ⟨⟨x₀⟩, fun a b => ((hx₀ (mem_univ a)).joined).symm.trans (hx₀ (mem_univ b)).joined⟩

theorem LeafOrientedComponent.isLocalDiffeomorph_proj :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    letI := LeafOrientedComponent.topology A reg
    letI := LeafOrientedComponent.chartedSpace A reg
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (LeafOrientedComponent.proj A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (LeafOrientedDoubleCover.proj A reg) :=
    LeafOrientedDoubleCover.isLocalDiffeomorph_proj A reg
  let U : TopologicalSpace.Opens (LeafOrientedDoubleCover A reg) := LeafOrientedComponent.asOpen A reg
  have _ : Nonempty U := ⟨⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩⟩
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : U → LeafOrientedDoubleCover A reg) := by
    intro p
    have hopen : IsOpen (U : Set (LeafOrientedDoubleCover A reg)) := U.isOpen
    let L : OpenPartialHomeomorph U (LeafOrientedDoubleCover A reg) := {
      toFun := Subtype.val
      invFun := fun y => if hy : y ∈ (U : Set _) then ⟨y, hy⟩ else p
      source := univ
      target := (U : Set _)
      map_source' := fun q _ => q.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by
        have hq2 : q.1 ∈ (U : Set _) := q.2
        exact Subtype.ext (by change (if h : q.1 ∈ (U : Set _) then (⟨q.1, h⟩ : U) else p).1 = q.1; simp only [hq2, ↓reduceDIte])
      right_inv' := fun y hy => by
        change (if h : y ∈ (U : Set _) then (⟨y, h⟩ : U) else p).1 = y
        simp only [hy, ↓reduceDIte]
      open_source := isOpen_univ
      open_target := hopen
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := by
        intro y hy
        rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hy)]
        have hy_val : (if h : y ∈ (U : Set _) then (⟨y, h⟩ : U) else p) = ⟨y, hy⟩ := by
          exact Subtype.ext (by change (if h : y ∈ (U : Set _) then (⟨y, h⟩ : U) else p).1 = y; simp only [hy, ↓reduceDIte])
        rw [ContinuousAt, hy_val, nhds_subtype_eq_comap, Filter.tendsto_comap_iff]
        have hid : Filter.Tendsto (id : LeafOrientedDoubleCover A reg → LeafOrientedDoubleCover A reg) (𝓝 y) (𝓝 y) := tendsto_id
        refine hid.congr' ?_
        filter_upwards [hopen.mem_nhds hy] with z hz
        change z = (if h : z ∈ (U : Set _) then (⟨z, h⟩ : U) else p).1
        simp only [hz, ↓reduceDIte]
    }
    have hfwd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (L : U → LeafOrientedDoubleCover A reg) L.source := by
      intro q _
      have hmd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Subtype.val : U → LeafOrientedDoubleCover A reg) q :=
        (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := U) q)
      obtain ⟨hcont, hd⟩ := contMDiffAt_iff.mp hmd
      exact (contMDiffAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩).contMDiffWithinAt
    have hinv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L.symm L.target := by
      intro y hy
      have hcont : ContinuousAt L.symm y :=
        (L.symm.continuousOn y hy).continuousAt (hopen.mem_nhds hy)
      have hq : L.symm y = ⟨y, hy⟩ :=
        Subtype.ext (by change (if h : y ∈ (U : Set _) then (⟨y, h⟩ : U) else p).1 = y; split_ifs; rfl; contradiction)
      have hcd : ContDiffAt ℝ ∞
          (extChartAt 𝓘(ℝ, ℂ) (L.symm y) ∘ L.symm ∘ (extChartAt 𝓘(ℝ, ℂ) y).symm)
          (extChartAt 𝓘(ℝ, ℂ) y y) := by
        have hbase : ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, ℂ) (⟨y, hy⟩ : U) ∘ L.symm ∘ (extChartAt 𝓘(ℝ, ℂ) y).symm)
            (extChartAt 𝓘(ℝ, ℂ) y y) := by
          have hev : (extChartAt 𝓘(ℝ, ℂ) (⟨y, hy⟩ : U) ∘ L.symm ∘ (extChartAt 𝓘(ℝ, ℂ) y).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) y y)] id := by
            have hmem : y ∈ (chartAt ℂ y).source ∩ (U : Set _) := ⟨mem_chart_source ℂ y, hy⟩
            have hback : Tendsto (chartAt ℂ y).symm (𝓝 (chartAt ℂ y y)) (𝓝 y) := by
              simpa only [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using
                ((chartAt ℂ y).symm.continuousAt ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).tendsto
            have hop : IsOpen ((chartAt ℂ y).source ∩ (U : Set _)) := (chartAt ℂ y).open_source.inter hopen
            filter_upwards [hback.eventually (hop.mem_nhds hmem),
              (chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source (mem_chart_source ℂ y))] with z hz hzt
            have hLz : L.symm ((chartAt ℂ y).symm z) = ⟨(chartAt ℂ y).symm z, hz.2⟩ := by
              change (if h : (chartAt ℂ y).symm z ∈ (U : Set _) then _ else p) = _
              simp only [hz.2, ↓reduceDIte]
            change (chartAt ℂ (⟨y, hy⟩ : U)) (L.symm ((chartAt ℂ y).symm z)) = z
            rw [hLz]
            exact (chartAt ℂ y).right_inv hzt
          exact contDiffAt_id.congr_of_eventuallyEq hev
        rw [hq]; exact hbase
      exact (contMDiffAt_iff.mpr ⟨hcont, hcd.contDiffWithinAt⟩).contMDiffWithinAt
    exact ⟨PartialDiffeomorph.mk L.toPartialEquiv L.open_source L.open_target hfwd hinv,
      mem_univ p, fun _ _ => rfl⟩
  intro p
  obtain ⟨Φ₁, hp₁, heq₁⟩ := h1 p.1
  obtain ⟨Φ₂, hp₂, heq₂⟩ := h2 p
  refine ⟨Φ₂.trans Φ₁, ⟨hp₂, ?_⟩, ?_⟩
  · change Φ₂ p ∈ Φ₁.source
    rw [← heq₂ hp₂]; exact hp₁
  · intro q hq
    change LeafOrientedDoubleCover.proj A reg q.1 = Φ₁ (Φ₂ q)
    rw [← heq₂ hq.1]
    have hq2 : Φ₂ q ∈ Φ₁.source := hq.2
    rw [← heq₂ hq.1] at hq2
    exact heq₁ hq2

theorem LeafOrientedComponent.isCoveringMap_proj :
    letI := A.intrinsicLeafTopology reg
    letI := LeafOrientedComponent.topology A reg
    IsCoveringMap (LeafOrientedComponent.proj A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedComponent.topology A reg
  have hcov := LeafOrientedDoubleCover.isCoveringMap_proj A reg
  have hclopen : IsClopen (connectedComponent (LeafOrientedDoubleCover.basePoint A reg)) :=
    ⟨isClosed_connectedComponent, LeafOrientedComponent.isOpen_set A reg⟩
  intro q
  obtain ⟨hdisc, U, hqU, hU_open, hpre_open, H, hHproj⟩ := hcov q
  let _ := A.intrinsicLeafChartedSpace reg
  have _ : LocallyConnectedSpace (IntrinsicBlowdownLeaf A x) :=
    ChartedSpace.locallyConnectedSpace ℂ (IntrinsicBlowdownLeaf A x)
  let V : Set (IntrinsicBlowdownLeaf A x) := connectedComponentIn U q
  have hVU : V ⊆ U := connectedComponentIn_subset U q
  have hV_open : IsOpen V := hU_open.connectedComponentIn
  have hqV : q ∈ V := mem_connectedComponentIn hqU
  have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hqU
  let I₀ := { i : (LeafOrientedDoubleCover.proj A reg ⁻¹' {q}) // (H.symm (⟨q, hqU⟩, i)).1 ∈ connectedComponent (LeafOrientedDoubleCover.basePoint A reg) }
  have hsheet_mem (i : I₀) (r : V) :
      (H.symm (⟨r.1, hVU r.2⟩, i.1)).1 ∈ connectedComponent (LeafOrientedDoubleCover.basePoint A reg) := by
    let φ : V → LeafOrientedDoubleCover A reg := fun r' => (H.symm (⟨r'.1, hVU r'.2⟩, i.1)).1
    have hφ_cont : Continuous φ :=
      continuous_subtype_val.comp (H.symm.continuous.comp ((Continuous.subtype_mk (continuous_subtype_val) (fun r' => hVU r'.2)).prodMk continuous_const))
    have hcl : IsClopen (φ ⁻¹' connectedComponent (LeafOrientedDoubleCover.basePoint A reg)) :=
      ⟨hclopen.1.preimage hφ_cont, hclopen.2.preimage hφ_cont⟩
    have _ : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV_conn.isPreconnected
    have hne : (φ ⁻¹' connectedComponent (LeafOrientedDoubleCover.basePoint A reg)).Nonempty := ⟨⟨q, hqV⟩, i.2⟩
    have hall := (isClopen_iff.mp hcl).resolve_left hne.ne_empty
    have hmem : r ∈ φ ⁻¹' connectedComponent (LeafOrientedDoubleCover.basePoint A reg) := by
      rw [hall]; exact mem_univ r
    exact hmem
  have hsheet_not (i : (LeafOrientedDoubleCover.proj A reg ⁻¹' {q}))
      (hi : (H.symm (⟨q, hqU⟩, i)).1 ∉ connectedComponent (LeafOrientedDoubleCover.basePoint A reg)) (r : V) :
      (H.symm (⟨r.1, hVU r.2⟩, i)).1 ∉ connectedComponent (LeafOrientedDoubleCover.basePoint A reg) := by
    let φ : V → LeafOrientedDoubleCover A reg := fun r' => (H.symm (⟨r'.1, hVU r'.2⟩, i)).1
    have hφ_cont : Continuous φ :=
      continuous_subtype_val.comp (H.symm.continuous.comp ((Continuous.subtype_mk (continuous_subtype_val) (fun r' => hVU r'.2)).prodMk continuous_const))
    have hcl : IsClopen (φ ⁻¹' connectedComponent (LeafOrientedDoubleCover.basePoint A reg)) :=
      ⟨hclopen.1.preimage hφ_cont, hclopen.2.preimage hφ_cont⟩
    have _ : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV_conn.isPreconnected
    have hemp : φ ⁻¹' connectedComponent (LeafOrientedDoubleCover.basePoint A reg) = ∅ :=
      (isClopen_iff.mp hcl).resolve_right (fun hall => by
        have hmem : (⟨q, hqV⟩ : V) ∈ φ ⁻¹' connectedComponent (LeafOrientedDoubleCover.basePoint A reg) := by
          rw [hall]; exact mem_univ _
        exact hi hmem)
    intro hm
    exact (Set.eq_empty_iff_forall_notMem.mp hemp) r hm
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I₀)
  refine ⟨inferInstance, V, hqV, hV_open,
    hV_open.preimage ((LeafOrientedDoubleCover.continuous_proj A reg).comp continuous_subtype_val), ?_⟩
  let H₀ : (LeafOrientedComponent.proj A reg ⁻¹' V) ≃ₜ (V × I₀) := {
    toFun := fun p =>
      let w : LeafOrientedDoubleCover.proj A reg ⁻¹' U := ⟨p.1.1, hVU p.2⟩
      let i := (H w).2
      have hi : (H.symm (⟨q, hqU⟩, i)).1 ∈ connectedComponent (LeafOrientedDoubleCover.basePoint A reg) := by
        by_contra hnot
        have h1 : (H.symm (⟨p.1.1.point, hVU p.2⟩, i)).1 = p.1.1 := by
          have hH1 : (H w).1 = ⟨p.1.1.point, hVU p.2⟩ := Subtype.ext (hHproj w)
          have hpair : (⟨p.1.1.point, hVU p.2⟩, i) = H w := Prod.ext hH1.symm rfl
          rw [hpair, H.symm_apply_apply]
        exact hsheet_not i hnot ⟨p.1.1.point, p.2⟩ (h1.symm ▸ p.1.2)
      (⟨p.1.1.point, p.2⟩, ⟨i, hi⟩)
    invFun := fun ri =>
      ⟨⟨(H.symm (⟨ri.1.1, hVU ri.1.2⟩, ri.2.1)).1, hsheet_mem ri.2 ri.1⟩, by
        have hproj : LeafOrientedDoubleCover.proj A reg (H.symm (⟨ri.1.1, hVU ri.1.2⟩, ri.2.1)).1 = ri.1.1 := by
          have h1 := hHproj (H.symm (⟨ri.1.1, hVU ri.1.2⟩, ri.2.1))
          rw [H.apply_symm_apply] at h1
          exact h1.symm
        change LeafOrientedDoubleCover.proj A reg _ ∈ V
        rw [hproj]; exact ri.1.2⟩
    left_inv := fun p => by
      apply Subtype.ext; apply Subtype.ext
      dsimp only
      let w : LeafOrientedDoubleCover.proj A reg ⁻¹' U := ⟨p.1.1, hVU p.2⟩
      have hH1 : (H w).1 = ⟨p.1.1.point, hVU p.2⟩ := Subtype.ext (hHproj w)
      have hpair : (⟨p.1.1.point, hVU p.2⟩, (H w).2) = H w := Prod.ext hH1.symm rfl
      rw [hpair, H.symm_apply_apply]
    right_inv := fun ⟨r, i⟩ => by
      dsimp only
      have hproj : LeafOrientedDoubleCover.proj A reg (H.symm (⟨r.1, hVU r.2⟩, i.1)).1 = r.1 := by
        have h1 := hHproj (H.symm (⟨r.1, hVU r.2⟩, i.1))
        rw [H.apply_symm_apply] at h1
        exact h1.symm
      refine Prod.ext (Subtype.ext hproj) (Subtype.ext ?_)
      change (H (H.symm (⟨r.1, hVU r.2⟩, i.1))).2 = i.1
      rw [H.apply_symm_apply]
    continuous_toFun := by
      refine Continuous.prodMk
        (((LeafOrientedDoubleCover.continuous_proj A reg).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) ?_
      have hmap : Continuous (fun p : (LeafOrientedComponent.proj A reg ⁻¹' V) =>
          (⟨p.1.1, hVU p.2⟩ : LeafOrientedDoubleCover.proj A reg ⁻¹' U)) :=
        ((continuous_subtype_val (p := fun y => y ∈ connectedComponent (LeafOrientedDoubleCover.basePoint A reg))).comp
          continuous_subtype_val).subtype_mk (fun p => hVU p.2)
      exact (continuous_snd.comp (H.continuous.comp hmap)).subtype_mk _
    continuous_invFun := by
      refine (((continuous_subtype_val.comp (H.symm.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).subtype_mk (fun ri => hVU ri.1.2)).prodMk
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
  }
  exact ⟨H₀, fun _ => rfl⟩

theorem LeafOrientedComponent.surjective_proj :
    Function.Surjective (LeafOrientedComponent.proj A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := A.intrinsicLeaf_pathConnected reg
  have hcov := LeafOrientedComponent.isCoveringMap_proj A reg
  have hopen : IsOpen (range (LeafOrientedComponent.proj A reg)) := hcov.isOpenMap.isOpen_range
  have hclosed : IsClosed (range (LeafOrientedComponent.proj A reg)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q hq
    obtain ⟨_, U, hqU, hU_open, _, H, hHproj⟩ := hcov q
    refine ⟨U, ?_, hU_open, hqU⟩
    intro r hrU ⟨p, hpr⟩
    have hpU : p ∈ LeafOrientedComponent.proj A reg ⁻¹' U := by
      change LeafOrientedComponent.proj A reg p ∈ U; rw [hpr]; exact hrU
    let i := (H ⟨p, hpU⟩).2
    let p₀ := (H.symm (⟨q, hqU⟩, i)).1
    have hp₀q : LeafOrientedComponent.proj A reg p₀ = q := by
      have h1 := hHproj (H.symm (⟨q, hqU⟩, i))
      rw [H.apply_symm_apply] at h1
      exact h1.symm
    exact hq ⟨p₀, hp₀q⟩
  have hne : (range (LeafOrientedComponent.proj A reg)).Nonempty :=
    ⟨⟨x, A.mem_leaf_self x⟩, ⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩, rfl⟩
  have hall := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  intro q
  have hmem : q ∈ range (LeafOrientedComponent.proj A reg) := by rw [hall]; exact mem_univ q
  exact hmem

theorem LeafOrientedComponent.noncompactSpace
    (hnc : letI := A.intrinsicLeafTopology reg; NoncompactSpace (IntrinsicBlowdownLeaf A x)) :
    letI := LeafOrientedComponent.topology A reg
    NoncompactSpace (LeafOrientedComponent A reg) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedComponent.topology A reg
  rw [← not_compactSpace_iff]
  intro hcomp
  have hbase : CompactSpace (IntrinsicBlowdownLeaf A x) :=
    ⟨by
      rw [← (LeafOrientedComponent.surjective_proj A reg).range_eq]
      exact isCompact_range ((LeafOrientedDoubleCover.continuous_proj A reg).comp continuous_subtype_val)⟩
  exact (not_compactSpace_iff.mpr hnc) hbase

end OrientedDoubleCover

end TwoAxisHelicoid.Paper
end
