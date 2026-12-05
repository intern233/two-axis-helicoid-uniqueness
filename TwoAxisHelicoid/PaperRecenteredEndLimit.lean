import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralRegularFaceLifts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace
/-- The same physical blowdown, observed in spatial coordinates based at a chosen point. -/
structure RecenteredEndLimit (s:PaperSurface)(a:ℕ→ℝ) where
  raw : RawEndLimit s a
  center : E3
namespace RecenteredEndLimit
variable {s:PaperSurface}{a:ℕ→ℝ}
def L (D:RecenteredEndLimit s a):Set E3:=(fun x=>x+D.center) ⁻¹' D.raw.L
def P (D:RecenteredEndLimit s a):Set E3:=(fun x=>x+D.center) ⁻¹' D.raw.P
def leaf (D:RecenteredEndLimit s a)(x:E3):Set E3:=(fun y=>y+D.center) ⁻¹' D.raw.atlas.leaf (x+D.center)
def flatPlane (D:RecenteredEndLimit s a)(n:E3)(b:ℝ):Prop:=IsFlatBlowdownPlane D.raw.atlas n (b+inner ℝ D.center n)
abbrev tangentPlane (D:RecenteredEndLimit s a)(x:E3):=D.raw.atlas.tangentPlane (x+D.center)
theorem mem_leaf_self (D:RecenteredEndLimit s a)(x:E3):x∈D.leaf x:=D.raw.atlas.mem_leaf_self _
theorem leaf_eq_or_disjoint (D:RecenteredEndLimit s a)(x y:E3):D.leaf x=D.leaf y ∨ Disjoint (D.leaf x) (D.leaf y):=by
  rcases D.raw.atlas.leaf_eq_or_disjoint (x+D.center) (y+D.center) with e|e
  · left;unfold leaf;rw [e]
  · exact Or.inr (Set.disjoint_left.mpr (fun _ hx hy=>Set.disjoint_left.mp e hx hy))
theorem leaf_subset_regular (D:RecenteredEndLimit s a){x:E3}(xr:x∈D.L\D.P):D.leaf x⊆D.L\D.P:=fun _ hy=>D.raw.atlas.leaf_subset_regular xr hy
theorem original_height (D:RecenteredEndLimit s a)(n x:E3):inner ℝ (x+D.center) n-inner ℝ D.center n=inner ℝ x n:=by rw [inner_add_left,add_sub_cancel_right]
theorem nonflat_height (D:RecenteredEndLimit s a){x n:E3}(nf:¬D.flatPlane n (inner ℝ x n)):¬IsFlatBlowdownPlane D.raw.atlas n (inner ℝ (x+D.center) n):=by rwa [inner_add_left]
theorem original_central_plane_parallel_to_a_recentered_flat_face (D:RecenteredEndLimit s a){n:E3}(flat:D.flatPlane n 0):IsFlatBlowdownPlane D.raw.atlas n 0:=by
  obtain ⟨m,central,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s D.raw.finer D.raw.shrinks D.raw.atlas D.raw.singular D.raw.regular D.raw.hits D.raw.outside
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.raw.shrinks D.raw.finer D.raw.atlas D.raw.singular D.raw.regular D.raw.hits D.raw.outside central flat with yes|opp
  · exact yes ▸ central
  · have neg:=flat_plane_neg_normal D.raw.atlas central
    simpa only [opp,neg_neg,neg_zero] using neg
end RecenteredEndLimit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.original_central_plane_parallel_to_a_recentered_flat_face
