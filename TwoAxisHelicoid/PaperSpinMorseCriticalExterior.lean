import TwoAxisHelicoid.PaperSpinActualSaddleExteriors
import TwoAxisHelicoid.PaperSpinMorseSquareNeighborhood

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Manifold Complex
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spinMorse_resolved_diagonal_iff {a e x y : ℝ} (ap : 0<a) (ep : 0<e) (ea : e≤a^2)
    (out : ¬ (|x|<3*a ∧ |y|<3*a)) : (x=spinSaddleGraph a e y ∨ x= -spinSaddleGraph a e y) ↔ x^2=y^2 := by
  have G := spin_saddle_graph_cut ap ep ea y
  constructor
  · intro H
    have absx : |x|=spinSaddleGraph a e y := by rcases H with rfl|rfl <;> simp [abs_of_pos G.1]
    have big : 3*a≤|y| := le_of_not_gt (fun m=>out ⟨absx ▸ G.2.mpr m,m⟩)
    exact (sq_eq_sq_iff_abs_eq_abs x y).mpr (absx.trans (spinSaddleGraph_tails ap (by linarith)))
  · intro H
    have same := (sq_eq_sq_iff_abs_eq_abs x y).mp H
    have big : 3*a≤|y| := le_of_not_gt (fun m=>out ⟨same ▸ m,m⟩)
    rw [spinSaddleGraph_tails ap (by linarith : 2*a≤|y|),←same]
    rcases le_or_gt 0 x with non|neg
    · exact Or.inl (abs_of_nonneg non).symm
    · exact Or.inr (by rw [abs_of_neg neg,neg_neg])

theorem spinMorse_level_outside_resolutions (f : Y→ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {h s a e : ℝ}
    (ap : 0<a) (ep : 0<e) (ea : e≤a^2) (sn : s≠0)
    (quadratic : ∀ y∈c.source,f y=h+s*((c y).re^2-(c y).im^2)) :
    (f ⁻¹' {h}) \ spinSaddleCutSquare c a = spinSaddleResolvedFiber f h c a e true \ spinSaddleCutSquare c a := by
  ext y
  apply and_congr_left
  intro out
  by_cases ys : y∈c.source
  · have away : ¬ (|(c y).re|<3*a ∧ |(c y).im|<3*a) := fun m=>out ⟨ys,m⟩
    have eq : f y=h ↔ (c y).re^2=(c y).im^2 := by
      rw [quadratic y ys,add_eq_left, mul_eq_zero,or_iff_right sn,sub_eq_zero]
    change f y=h ↔ (y∉c.source ∧ f y=h) ∨ (y∈c.source ∧ _)
    simp only [ys,not_true_eq_false,false_and,false_or,true_and,ite_true]
    exact eq.trans (spinMorse_resolved_diagonal_iff ap ep ea away).symm
  · change f y=h ↔ (y∉c.source ∧ f y=h) ∨ (y∈c.source ∧ _)
    simp [ys]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorse_level_outside_resolutions
