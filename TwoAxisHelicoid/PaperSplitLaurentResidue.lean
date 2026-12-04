import TwoAxisHelicoid.PaperProductResidueJets
import TwoAxisHelicoid.PaperSplitSpinJetParity
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Laurent jets of a pair of half-differentials with pole order at most n. Their
residue pairing has the split symmetric form with poles dual to regular jets. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Complex

abbrev SpinJetSide (n : ℕ) := Fin n → ℂ

/-- The pole coefficients, reversed in order, are dual to regular Taylor
coefficients. The input list is the Taylor series of the pole-cleared section. -/
def splitLaurentJet (n : ℕ) (a : ℕ → ℂ) :
    SpinJetSide n × Module.Dual ℂ (SpinJetSide n) :=
  (fun i => a (n+i.val),
    { toFun := fun x => ∑ i : Fin n, a (n-1-i.val) * x i
      map_add' := fun x y => by simp [mul_add,Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring })

theorem splitLaurentJet_pair (n : ℕ) (a b : ℕ → ℂ) :
    ∑ i ∈ Finset.range (n+n), a i * b (n+n-1-i) =
       (splitLaurentJet n a).2 (splitLaurentJet n b).1 +
       (splitLaurentJet n b).2 (splitLaurentJet n a).1 := by
  change _ = (∑ i : Fin n, a (n-1-i.val) * b (n+i.val)) +
    (∑ i : Fin n, b (n-1-i.val) * a (n+i.val))
  rw [Fin.sum_univ_eq_sum_range (fun i => a (n-1-i) * b (n+i)),
      Fin.sum_univ_eq_sum_range (fun i => b (n-1-i) * a (n+i)), Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_range_reflect (fun j => a j * b (n+n-1-j)) n]
    apply Finset.sum_congr rfl
    intro i hi
    have less := Finset.mem_range.mp hi
    congr 2
    omega
  · apply Finset.sum_congr rfl
    intro i hi
    have less := Finset.mem_range.mp hi
    rw [show n+n-1-(n+i) = n-1-i by omega,mul_comm]

/-- The residue of the actual product of two germs with poles of order at most
n in a normalized spin frame is dual evaluation in the split Laurent space. -/
theorem product_germ_splitLaurentJet_residue (n : ℕ) (positive : 0 < n)
    (A B : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) :
    let a := splitLaurentJet n (spinTaylorCoefficient A)
    let b := splitLaurentJet n (spinTaylorCoefficient B)
    HasPunctureResidue (fun z => (A z/z^n) * (B z/z^n)) (a.2 b.1 + b.2 a.1) := by
  let N := n+n-1
  have bound : N+1=n+n := by dsimp [N]; omega
  have h := product_germ_puncture_residue A B hA hB N
  rw [bound,splitLaurentJet_pair] at h
  exact h.congr (Filter.Eventually.of_forall fun z => by simp [pow_add,div_mul_div_comm])

section General
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The split symmetric bilinear form in pole and regular coordinates. -/
def splitLaurentResidueForm : LinearMap.BilinForm ℂ (V × Module.Dual ℂ V) :=
  LinearMap.mk₂ ℂ (fun z w => z.2 w.1 + w.2 z.1)
    (by intros; simp; abel) (by intros; simp [mul_add])
    (by intros; simp; abel) (by intros; simp [mul_add])

private theorem splitLaurentResidueForm_nondegenerate : (splitLaurentResidueForm (V:=V)).Nondegenerate := by
  let Q := splitLaurentResidueForm (V:=V)
  have symm (z w : V × Module.Dual ℂ V) : Q z w = Q w z := add_comm _ _
  have left : Q.SeparatingLeft := by
    intro z hz
    apply Prod.ext
    · apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro ell
      simpa [Q,splitLaurentResidueForm] using hz (0,ell)
    · apply LinearMap.ext
      intro x
      simpa [Q,splitLaurentResidueForm] using hz (x,0)
  exact ⟨left,fun z hz => left z fun w => (symm z w).trans (hz w)⟩

/-- Isotropy already gives the upper half-dimensional bound. -/
theorem splitLaurentJet_finrank_le_half (F : Submodule ℂ (V × Module.Dual ℂ V))
    (isotropic : ∀ z ∈ F, ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) :
    finrank ℂ F ≤ finrank ℂ V := by
  let Q := splitLaurentResidueForm (V:=V)
  have incl : F ≤ Q.orthogonal F := fun z hz w hw => isotropic w hw z hz
  have dim := Submodule.finrank_mono incl
  have ortho := LinearMap.BilinForm.finrank_orthogonal (splitLaurentResidueForm_nondegenerate (V:=V)) F
  rw [Module.finrank_prod,Subspace.dual_finrank_eq] at ortho
  change finrank ℂ F ≤ finrank ℂ ((splitLaurentResidueForm (V:=V)).orthogonal F) at dim
  omega

/-- An isotropic half-dimensional subspace of the split Laurent space is
self-orthogonal. The only numerical input is the half-dimension. -/
theorem splitLaurentJet_selfOrth_of_half_finrank
    (F : Submodule ℂ (V × Module.Dual ℂ V))
    (isotropic : ∀ z ∈ F, ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0)
    (half : finrank ℂ F = finrank ℂ V) :
    ∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0 := by
  let Q := splitLaurentResidueForm (V:=V)
  have symm (z w : V × Module.Dual ℂ V) : Q z w = Q w z := add_comm _ _
  have incl : F ≤ Q.orthogonal F := fun z hz w hw => isotropic w hw z hz
  have nd : Q.Nondegenerate := splitLaurentResidueForm_nondegenerate
  have ortho := LinearMap.BilinForm.finrank_orthogonal nd F
  rw [Module.finrank_prod,Subspace.dual_finrank_eq,half] at ortho
  have eq := Submodule.eq_of_le_of_finrank_le incl (by omega)
  intro z
  constructor
  · exact fun hz => isotropic z hz
  · intro hz
    rw [eq]
    exact fun w hw => (symm w z).trans (hz w hw)

end General
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.splitLaurentJet_pair
#print axioms TwoAxisHelicoid.Paper.product_germ_splitLaurentJet_residue
#print axioms TwoAxisHelicoid.Paper.splitLaurentJet_finrank_le_half
#print axioms TwoAxisHelicoid.Paper.splitLaurentJet_selfOrth_of_half_finrank
