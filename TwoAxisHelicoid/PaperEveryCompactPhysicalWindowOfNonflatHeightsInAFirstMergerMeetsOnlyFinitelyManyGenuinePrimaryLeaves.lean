import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A compact spatial test entirely at nonflat regular heights of a real
first-merger support meets finitely many actual leaf images. -/
theorem finitely_many_actual_first_merger_leaf_images_meet_a_compact_window_containing_only_nonflat_regular_support
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {K:Set E3}(compact:IsCompact K)
    (regular:∀x∈K∩D.L,x∉D.P)
    (gap:∀x∈K∩D.L,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)):
    (D.atlas.leaf '' (K∩D.L)).Finite := by
  classical
  let J:=K∩D.L
  let _ : CompactSpace J:=isCompact_iff_compactSpace.mp (compact.inter_right D.lClosed)
  let f:=fun z:J=>D.atlas.leaf z.val
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have lc:IsLocallyConstant f:=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have xr:x.val∈D.L\D.P:=⟨x.property.2,regular _ x.property⟩
    have nd:¬HasDoubleNormalSheets s N a D.l D.P D.L x.val:=by
      intro dbl
      exact gap _ x.property (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nc unit orth flat dbl)
    have repel:x.val∉closure (D.L\D.atlas.leaf x.val):=fun acc=>nd
      (accumulating_leaves_force_actual_double_normal_sheets D.finer D.atlas xr (D.regular _ xr.2) D.hits N nc unit orth acc)
    have stay:=continuous_subtype_val.continuousAt (isClosed_closure.isOpen_compl.mem_nhds repel)
    filter_upwards [stay] with z hz
    have inside:z.val∈D.atlas.leaf x.val:=by
      by_contra absent
      exact hz (subset_closure ⟨z.property.2,absent⟩)
    exact (D.atlas.leaf_eq_or_disjoint z.val x.val).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) inside
  exact lc.range_finite.subset (by rintro _ ⟨z,hz,rfl⟩;exact ⟨⟨z,hz⟩,rfl⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finitely_many_actual_first_merger_leaf_images_meet_a_compact_window_containing_only_nonflat_regular_support
