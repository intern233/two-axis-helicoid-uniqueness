import TwoAxisHelicoid.PaperOriginalDeepComponentsYieldWholeOffsetLeaf
import TwoAxisHelicoid.PaperDistinctFlatLeavesParallel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- A single full regular offset leaf pins down the direction of every
leaf that covers its affine plane minus the raw singular set. -/
theorem ActualRegularOffsetPlane.reorient_affine_leaf
    {s:PaperSurface}{a:ℕ→ℝ}{n:E3}(B:ActualRegularOffsetPlane s a n)
    (un:‖n‖=1) {y m:E3} (um:‖m‖=1) (leaf:B.atlas.leaf y={z:E3|inner ℝ z m=inner ℝ y m} \ B.P):
    B.atlas.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ B.P:=by
  have self:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have ref:=B.planeLeaf n self
  rcases B.atlas.leaf_eq_or_disjoint n y with same|apart
  · have iny:y∈B.atlas.leaf n:=same.symm ▸ B.atlas.mem_leaf_self y
    have level:inner ℝ y n=1:=(Set.ext_iff.mp ref y).mp iny
    rw [←same,ref,level]
    ext z
    exact ⟨fun hz=>⟨hz,B.regularPlane z hz⟩,fun h=>h.1⟩
  · have sep(z:E3)(a:inner ℝ z n=inner ℝ n n)(b:inner ℝ z m=inner ℝ y m):z=0:=by
      have zn:=a.trans self
      exact False.elim (Set.disjoint_left.mp apart ((Set.ext_iff.mp ref z).mpr zn) ((Set.ext_iff.mp leaf z).mpr ⟨b,B.regularPlane z zn⟩))
    rw [leaf]
    ext z
    change (inner ℝ z m=inner ℝ y m ∧ z∉B.P) ↔ (inner ℝ z n=inner ℝ y n ∧ z∉B.P)
    constructor
    · rintro ⟨eq,ns⟩
      have d:=affine_plane_directions_parallel_of_no_regular_intersection m n y n um (fun w a b=>sep w b a) (z-y) (by rw [inner_sub_left,sub_eq_zero];exact eq)
      rw [inner_sub_left] at d
      exact ⟨sub_eq_zero.mp d,ns⟩
    · rintro ⟨eq,ns⟩
      have d:=affine_plane_directions_parallel_of_no_regular_intersection n m n y un sep (z-y) (by rw [inner_sub_left,sub_eq_zero];exact eq)
      rw [inner_sub_left] at d
      exact ⟨sub_eq_zero.mp d,ns⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularOffsetPlane.reorient_affine_leaf
