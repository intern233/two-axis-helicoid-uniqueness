import TwoAxisHelicoid.PaperProjectedSecantDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology
open scoped NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All straight lines joining a fixed point to one real projection chart
form a set of Hausdorff dimension at most two. -/
theorem dimH_lines_through_projected_piece (x : E) (U : Set E) (f : E →L[ℝ] ℝ)
    {K : ℝ≥0} (anti : AntilipschitzWith K (fun u : U => f u.val)) :
    dimH ((fun p : ℝ × E => x + p.1 • (p.2-x)) '' (univ ×ˢ U)) ≤ 2 := by
  let g : ℝ × U → ℝ × ℝ := fun p => (p.1,f p.2.val)
  have ha : AntilipschitzWith (max 1 K) g := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [Prod.dist_eq,Prod.dist_eq]
    apply max_le
    · change dist u.1 v.1 ≤ (max (1 : ℝ≥0) K : ℝ≥0) * max (dist u.1 v.1) (dist (f u.2.val) (f v.2.val))
      calc
        _ ≤ max (dist u.1 v.1) (dist (f u.2.val) (f v.2.val)) := le_max_left _ _
        _ ≤ _ := le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _))
          (by exact_mod_cast (le_max_left (1 : ℝ≥0) K))
    · have h := anti.le_mul_dist u.2 v.2
      exact h.trans (mul_le_mul (by exact_mod_cast (le_max_right (1 : ℝ≥0) K))
        (le_max_right _ _) dist_nonneg (by positivity))
  let e : ℝ × U → ℝ × E := Prod.map id Subtype.val
  have he : Isometry e := by intro p q; rfl
  have img : e '' univ = univ ×ˢ U := by
    ext p
    constructor
    · rintro ⟨u,_,rfl⟩
      exact ⟨mem_univ _,u.2.property⟩
    · rintro ⟨_,hp⟩
      exact ⟨(p.1,⟨p.2,hp⟩),mem_univ _,rfl⟩
  have diff : Differentiable ℝ (fun p : ℝ × E => x + p.1 • (p.2-x)) := by fun_prop
  calc
    _ ≤ dimH (univ ×ˢ U : Set (ℝ × E)) := diff.differentiableOn.dimH_image_le
    _ = dimH (univ : Set (ℝ × U)) := by rw [← img,he.dimH_image]
    _ ≤ dimH (g '' univ) := ha.le_dimH_image _
    _ ≤ dimH (univ : Set (ℝ × ℝ)) := dimH_mono (subset_univ _)
    _ = 2 := by simp [Real.dimH_univ_eq_finrank,Module.finrank_prod]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dimH_lines_through_projected_piece
