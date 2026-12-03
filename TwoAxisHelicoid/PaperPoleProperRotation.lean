import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix Filter Topology
open scoped Topology

/-- The measured assertion in the supplied compactifying chart. -/
def HasDoublePolesWithDifference (Z : ℂ → Fin 3 → ℝ) (α : ℝ) : Prop :=
  MeromorphicAt (fun z => immersionComplexCoefficient Z z 2) 0 ∧
  meromorphicOrderAt (fun z => immersionComplexCoefficient Z z 2) 0 = -2 ∧
  MeromorphicAt (immersionGaussLogDerivative Z) 0 ∧
  meromorphicOrderAt (immersionGaussLogDerivative Z) 0 = -2 ∧
  ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    immersionGaussLogDerivative Z z - I * (α : ℂ) * immersionComplexCoefficient Z z 2 = Q z

theorem HasDoublePolesWithDifference.translate {Z : ℂ → Fin 3 → ℝ} {α : ℝ}
    (h : HasDoublePolesWithDifference Z α) (b : Fin 3 → ℝ) :
    HasDoublePolesWithDifference (fun w => b + Z w) α := by
  have coeff (w : ℂ) : immersionComplexCoefficient (fun u => b + Z u) w = immersionComplexCoefficient Z w := by
    funext j
    change scalarComplexCoefficient (fun u => b j + Z u j) w = scalarComplexCoefficient (fun u => Z u j) w
    unfold scalarComplexCoefficient
    rw [fderiv_const_add]
  have hg : immersionGaussMap (fun w => b + Z w) = immersionGaussMap Z := by
    funext z
    exact congrArg nullGauss (coeff z)
  have hl : immersionGaussLogDerivative (fun w => b + Z w) = immersionGaussLogDerivative Z := by
    funext w
    unfold immersionGaussLogDerivative
    rw [hg]
  simpa only [HasDoublePolesWithDifference,coeff,hl] using h

theorem HasDoublePolesWithDifference.neg {Z : ℂ → Fin 3 → ℝ} {α : ℝ}
    (h : HasDoublePolesWithDifference Z α) :
    HasDoublePolesWithDifference (fun w => -Z w) (-α) := by
  have coeff (w : ℂ) : immersionComplexCoefficient (fun u => -Z u) w = -immersionComplexCoefficient Z w := by
    funext j
    change scalarComplexCoefficient (fun u => -(Z u j)) w = -scalarComplexCoefficient (fun u => Z u j) w
    unfold scalarComplexCoefficient
    rw [fderiv_fun_neg]
    change ((-(fderiv ℝ (fun u => Z u j) w 1) : ℝ) : ℂ) -
      I * ((-(fderiv ℝ (fun u => Z u j) w I) : ℝ) : ℂ) = _
    push_cast
    ring
  have hg : immersionGaussMap (fun w => -Z w) = immersionGaussMap Z := by
    funext z
    change nullGauss _ = _
    rw [coeff]
    let v := immersionComplexCoefficient Z z
    change (-v 2) / (-v 0 - I * (-v 1)) = v 2 / (v 0 - I * v 1)
    rw [show -v 0 - I * (-v 1) = -(v 0 - I * v 1) by ring,neg_div_neg_eq]
  have hl : immersionGaussLogDerivative (fun w => -Z w) = immersionGaussLogDerivative Z := by
    funext w
    unfold immersionGaussLogDerivative
    rw [hg]
  obtain ⟨hm,ho,gm,go,Q,qa,remn⟩ := h
  have hH : (fun z => immersionComplexCoefficient (fun u => -Z u) z 2) =
      -(fun z => immersionComplexCoefficient Z z 2) := by funext z; rw [coeff]; rfl
  refine ⟨hH ▸ hm.neg,?_,hl ▸ gm,hl ▸ go,Q,qa,?_⟩
  · rw [hH,← meromorphicOrderAt_neg]
    exact ho
  · filter_upwards [remn] with w hw
    rw [hl,coeff]
    simpa only [Pi.neg_apply,ofReal_neg,mul_neg,neg_mul,neg_neg] using hw

private theorem orthogonal_det_sign (L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (orth : ∀ v w, L v ⬝ᵥ L w = v ⬝ᵥ w) :
    LinearMap.det L.toLinearMap = 1 ∨ LinearMap.det L.toLinearMap = -1 := by
  let D := LinearMap.toMatrix' L.toLinearMap
  have gram : D.transpose * D = 1 := by
    ext i j
    have c := orth (Pi.single i 1) (Pi.single j 1)
    change (fun k => D k i) ⬝ᵥ (fun k => D k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    simp only [D,LinearMap.toMatrix'_apply]
    change L (Pi.single i 1) ⬝ᵥ L (Pi.single j 1) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [c,single_dotProduct,one_mul,Matrix.one_apply,Pi.single_apply]
  have sq := congrArg Matrix.det gram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at sq
  rw [show D.det = LinearMap.det L.toLinearMap from LinearMap.det_toMatrix' _] at sq
  rcases mul_eq_zero.mp (show (LinearMap.det L.toLinearMap-1)*(LinearMap.det L.toLinearMap+1)=0 by nlinarith [sq]) with a|a
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The rigid frame in 2.9(3) can be chosen to be a proper origin-fixing rotation.
The compact model, marked point, and the supplied holomorphic chart stay the same. -/
theorem Construction29Parts23Model.rotation_in_original_chart {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (A : Construction29Parts23Model X) :
    ∃ (U : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (β : ℝ), (∀ v w, U v ⬝ᵥ U w = v ⬝ᵥ w) ∧
      LinearMap.det U.toLinearMap = 1 ∧ (β = A.pitch ∨ β = -A.pitch) ∧
      HasDoublePolesWithDifference (fun w => U (A.spatial (A.chart.symm w))) β := by
  let L := A.frame.linear.toLinearEquiv
  let Z := A.frame.homeo ∘ A.spatial ∘ A.chart.symm
  let Y := fun w => L (A.spatial (A.chart.symm w))
  have hz : HasDoublePolesWithDifference Z A.pitch :=
    ⟨A.height,A.heightOrder,A.gauss,A.gaussOrder,A.remainder⟩
  have heq : (fun w => -A.frame.offset + Z w) = Y := by
    funext w
    change -A.frame.offset + (A.frame.offset + _) = _
    abel
  have hy := heq ▸ hz.translate (-A.frame.offset)
  rcases orthogonal_det_sign L A.frame.orthogonal with hgood | hrev
  · exact ⟨L,A.pitch,A.frame.orthogonal,hgood,Or.inl rfl,hy⟩
  let J := L.trans (LinearEquiv.neg ℝ)
  have orth (v w) : J v ⬝ᵥ J w = v ⬝ᵥ w := by
    change (-L v) ⬝ᵥ (-L w) = _
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact A.frame.orthogonal v w
  have dJ : J.toLinearMap = (-1:ℝ) • L.toLinearMap := by
    apply LinearMap.ext
    intro v
    funext i
    change -(L v i) = (-1:ℝ)*(L v i)
    ring
  have det : LinearMap.det J.toLinearMap = 1 := by
    rw [dJ,LinearMap.det_smul,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hrev]
    norm_num
  exact ⟨J,-A.pitch,orth,det,Or.inr rfl,hy.neg⟩

end TwoAxisHelicoid.Paper
