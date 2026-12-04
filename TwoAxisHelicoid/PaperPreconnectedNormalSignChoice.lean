import TwoAxisHelicoid.PaperUniformRawNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology

/-- A connected family of unoriented normals near a fixed normal line,
containing one positively oriented anchor, stays on that same signed side. -/
theorem preconnected_oriented_normal_choice {M : Type*} [TopologicalSpace M]
    {W : Set M} (connected : IsPreconnected W) {N : M → E3} (ct : Continuous N)
    {n : E3} (unit : ‖n‖ = 1) {r : ℝ} (bound : r ≤ 1)
    (close : ∀ p ∈ W, coreNormalDistance (N p) n < r)
    {q : M} (qw : q ∈ W) (anchor : dist (N q) n < r) :
    ∀ p ∈ W, dist (N p) n < r := by
  let U := ball n r
  let V := ball (-n) r
  have wb : N '' W ⊆ U ∪ V := by
    rintro _ ⟨p,pw,rfl⟩
    rcases min_lt_iff.mp (close p pw) with h|h
    · exact Or.inl (by simpa only [U,mem_ball,dist_eq_norm] using h)
    · exact Or.inr (by simpa only [V,mem_ball,dist_eq_norm,sub_neg_eq_add] using h)
  have gap : dist n (-n) = 2 := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ n,norm_smul,unit]
    norm_num
  have apart : Disjoint U V := Set.disjoint_left.mpr (fun z zu zv => by
    have hu : dist n z < r := (dist_comm n z).trans_lt zu
    have hv : dist z (-n) < r := zv
    have tri := dist_triangle n z (-n)
    linarith)
  have all := (connected.image N ct.continuousOn).subset_left_of_subset_union
    (isOpen_ball (x:=n) (ε:=r)) (isOpen_ball (x:=-n) (ε:=r)) apart wb
    (show (N '' W ∩ U).Nonempty from ⟨N q,⟨q,qw,rfl⟩,anchor⟩)
  exact fun p pw => all (mem_image_of_mem N pw)

theorem core_normal_distance_neg_right (m n : E3) :
    coreNormalDistance m (-n) = coreNormalDistance m n := by
  simp only [coreNormalDistance,sub_neg_eq_add,← sub_eq_add_neg,min_comm]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.preconnected_oriented_normal_choice

