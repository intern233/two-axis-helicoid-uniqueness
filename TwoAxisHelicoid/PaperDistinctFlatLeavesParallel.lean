import TwoAxisHelicoid.PaperOriginPlanesRegularIntersection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

/-- If two affine planes have no common point outside a fixed singleton then their direction planes coincide. In particular every direction tangent to the first plane is tangent to the second. -/
theorem affine_plane_directions_parallel_of_no_regular_intersection
    (n m x y:E3) (un:‖n‖=1)
    (sep:∀ z:E3,inner ℝ z n=inner ℝ x n→inner ℝ z m=inner ℝ y m→z=0)
    (v:E3) (vn:inner ℝ v n=0):inner ℝ v m=0 := by
  by_contra nonzero
  let t:ℝ:=(inner ℝ y m-inner ℝ x m)/inner ℝ v m
  let z:=x+t • v
  have zn:inner ℝ z n=inner ℝ x n:=by simp [z,inner_add_left,real_inner_smul_left,vn]
  have zm:inner ℝ z m=inner ℝ y m:=by rw [show z=x+t • v from rfl,inner_add_left,real_inner_smul_left,show t*inner ℝ v m=inner ℝ y m-inner ℝ x m from div_mul_cancel₀ _ nonzero];ring
  have zz:=sep z zn zm
  obtain ⟨w,wn,hw,hm⟩:=origin_planes_intersect_outside_countable_slice n m un
    (S:={0}) ((countable_singleton (0:E3)).mono inter_subset_left)
  have second:=sep (z+w) (by simp only [inner_add_left,hw,add_zero,zn]) (by simp only [inner_add_left,hm,add_zero,zm])
  rw [zz,zero_add] at second
  exact wn second

/-- With at most an isolated origin deleted, two flat leaves that fill their respective planes are parallel; either leaf can be expressed using the other's fixed unit normal. -/
theorem BlowdownRegularAtlas.full_affine_leaves_share_plane_orientation
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    {x y n m:E3} (un:‖n‖=1) (um:‖m‖=1)
    (px:A.leaf x={z:E3|inner ℝ z n=inner ℝ x n} \ S)
    (py:A.leaf y={z:E3|inner ℝ z m=inner ℝ y m} \ S):
    A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ S := by
  rcases A.leaf_eq_or_disjoint x y with same|apart
  · have ey:y∈A.leaf x:=same.symm ▸ A.mem_leaf_self y
    rw [px] at ey
    rw [←same,px]
    exact congrArg (fun d:ℝ=>{z:E3|inner ℝ z n=d} \ S) ey.1.symm
  · have sep(z:E3)(hx:inner ℝ z n=inner ℝ x n)(hy':inner ℝ z m=inner ℝ y m):z=0:=by
      by_contra nz
      have ns:z∉S:=fun h=>nz (iso h)
      exact Set.disjoint_left.mp apart (by rw [px]; exact ⟨hx,ns⟩) (by rw [py]; exact ⟨hy',ns⟩)
    rw [py]
    ext z
    change (inner ℝ z m=inner ℝ y m ∧ z∉S) ↔ (inner ℝ z n=inner ℝ y n ∧ z∉S)
    constructor
    · rintro ⟨eq,ns⟩
      have d:=affine_plane_directions_parallel_of_no_regular_intersection m n y x um (fun w a b=>sep w b a) (z-y) (by rw [inner_sub_left,sub_eq_zero];exact eq)
      rw [inner_sub_left] at d
      exact ⟨sub_eq_zero.mp d,ns⟩
    · rintro ⟨eq,ns⟩
      have d:=affine_plane_directions_parallel_of_no_regular_intersection n m x y un sep (z-y) (by rw [inner_sub_left,sub_eq_zero];exact eq)
      rw [inner_sub_left] at d
      exact ⟨sub_eq_zero.mp d,ns⟩

end TwoAxisHelicoid.Paper
