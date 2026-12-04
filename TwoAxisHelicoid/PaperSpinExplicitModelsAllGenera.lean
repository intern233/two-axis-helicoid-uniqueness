import TwoAxisHelicoid.PaperSpinMarkedGlobalDeformation
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Complex Set Module
open scoped Topology Manifold ContDiff

/-- The compactification of y²=∏_{k=0}^{2g}(x-k), for every natural g
(including g=0). -/
def standardReal (g:ℕ) : SpinOddBranchModel where
  S:=(Finset.range (2*g+1)).map ⟨fun k:ℕ=>(k:ℂ),Nat.cast_injective⟩
  g:=g
  size:=by simp

theorem standardReal_branches (g:ℕ) (e:ℂ) (he:e∈(standardReal g).S) : e.im=0 := by
  obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp he
  exact Complex.natCast_im k

/-- The first Betti number is computed from singular mod-two homology and the
real branch curves, independently of any surface classification theorem. -/
theorem real_compact_singular_homology_finrank (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0) :
    finrank (ZMod 2) (geometricSingularH1 B.Curve)=2*B.g := by
  let := compact_riemann_surface_singular_H1_finite (X:=B.Curve)
  have card:=B.real_compact_singular_homology_card rs
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_eq_fintype_card,ZMod.card] at card
  exact Nat.pow_right_injective (by decide : 2≤2) card

theorem standardReal_singular_homology (g:ℕ) :
    finrank (ZMod 2) (geometricSingularH1 (standardReal g).Curve)=2*g ∧
    Nat.card (geometricSingularH1 (standardReal g).Curve)=2^(2*g) :=
  ⟨(standardReal g).real_compact_singular_homology_finrank (standardReal_branches g),
   (standardReal g).real_compact_singular_homology_card (standardReal_branches g)⟩

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.standardReal_singular_homology
