import TwoAxisHelicoid.PaperAtAnyPositiveNonflatHeightNearANonzeroTrueCentralSingularityTheSamePrimaryLeafHasAnExactContactWithEverySufficientlyShallowConeWithinAUniversalSpatialMultipleOfTheSeedDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_fixed_positive_nonflat_gap_leaf_accumulating_at_a_nonzero_central_singularity_meets_every_sufficiently_shallow_cone_in_points_accumulating_at_that_same_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀ε>0,ε≤η → ∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 →
      ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      ∀{y:E3},y∈D.L\D.P →
      w∈closure {z∈D.atlas.leaf y|0< inner ℝ z n ∧ ¬IsFlatBlowdownPlane D.atlas n (inner ℝ z n)} →
      w∈closure {z∈D.atlas.leaf y|0<dist z w ∧ inner ℝ (z-w) n=ε*‖P (z-w)‖}:=by
  obtain ⟨η,ep,cone⟩:=every_positive_nonflat_height_mark_near_a_nonzero_central_singularity_forces_an_exact_conical_wall_contact_in_its_own_leaf_at_a_controlled_physical_distance D
  refine ⟨η,ep,?_⟩
  intro ε εp εs n w ws nz plane flat P y yr approach
  obtain ⟨A,Ap,forced⟩:=cone ε εp εs
  rw [Metric.mem_closure_iff] at approach ⊢
  intro r rp
  have wp:0<‖w‖:=norm_pos_iff.mpr nz
  obtain ⟨x,xl,near⟩:=approach (min r ‖w‖/A) (div_pos (lt_min rp wp) Ap)
  have small:A*dist x w< min r ‖w‖:=by rw [dist_comm] at near;simpa only [mul_comm] using (lt_div_iff₀ Ap).mp near
  obtain ⟨q,ql,qp,qb,eq⟩:=forced ws nz plane flat x (D.atlas.leaf_subset_regular yr xl.1) xl.2.2
    (small.trans_le (min_le_right _ _)) (by simpa only [inner_sub_left,plane,sub_zero] using xl.2.1)
  have leaf:D.atlas.leaf x=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) xl.1
  exact ⟨q,⟨leaf ▸ ql,qp,eq⟩,by rw [dist_comm];exact qb.trans_lt (small.trans_le (min_le_left _ _))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_positive_nonflat_gap_leaf_accumulating_at_a_nonzero_central_singularity_meets_every_sufficiently_shallow_cone_in_points_accumulating_at_that_same_singularity
