import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! A finite-dimensional reduction used in the deformation argument for the parity of
holomorphic spin sections. All vector spaces and pairings in this file are complex. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module
open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem even_finrank_of_separating_skew_form
    (B : BilinForm ℂ V) (skew : ∀ x y, B x y = -B y x) (sep : B.SeparatingLeft) :
    Even (finrank ℂ V) := by
  classical
  let b := Module.finBasis ℂ V
  let A := BilinForm.toMatrix b B
  have nonsing : A.det ≠ 0 :=
    (BilinForm.nondegenerate_iff_det_ne_zero b).mp (.ofSeparatingLeft sep)
  have tr : A.transpose = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, BilinForm.toMatrix_apply]
    exact skew _ _
  by_contra hn
  have odd : Odd (finrank ℂ V) := Nat.not_even_iff_odd.mp hn
  have e := Matrix.det_transpose A
  rw [tr, Matrix.det_neg, Fintype.card_fin, odd.neg_one_pow, neg_one_mul] at e
  exact nonsing (by linear_combination -e / 2)

/-- The nullity of a complex skew bilinear form has the parity of the ambient dimension. -/
theorem skew_form_kernel_finrank_mod_two
    (B : BilinForm ℂ V) (skew : ∀ x y, B x y = -B y x) :
    finrank ℂ (LinearMap.ker B) % 2 = finrank ℂ V % 2 := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  let F := B.restrict W
  have sep : F.SeparatingLeft := by
    intro x hx
    have hker : (x : V) ∈ LinearMap.ker B := by
      apply LinearMap.ext
      intro y
      obtain ⟨u, v, hu, hv, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hW.codisjoint y
      change B (x : V) (u + v) = 0
      rw [map_add, skew (x : V) u]
      have hz : B u = 0 := hu
      rw [hz, LinearMap.zero_apply, neg_zero, zero_add]
      exact hx ⟨v, hv⟩
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hW.disjoint) _ hker x.property
  obtain ⟨k, hk⟩ := even_finrank_of_separating_skew_form F (fun x y => skew x.val y.val) sep
  have dim := Submodule.finrank_add_eq_of_isCompl hW
  omega

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.skew_form_kernel_finrank_mod_two
