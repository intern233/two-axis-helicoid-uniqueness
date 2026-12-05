import TwoAxisHelicoid.PaperTheOpenSlabForcedByAnyNonzeroSingularEndpointContainsConnectedSingleLeafSectionsReachingEveryExteriorSphere
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_actual_regular_first_merger_leaf_at_a_nonflat_nonzero_height_reaches_every_larger_physical_sphere_at_its_own_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)):
    ∀T:ℝ,‖x‖≤T → ∃y∈D.atlas.leaf x,inner ℝ y n=inner ℝ x n ∧ ‖y‖=T := by
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc unit orth flat xr gap
  have planes(v:E3)(dv:HasDoubleNormalSheets s N a D.l D.P D.L v):D.atlas.leaf v={z:E3|inner ℝ z n=inner ℝ v n}\D.P:=by
    have f:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nc unit orth flat dv
    have cnt:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside f
    exact raw_single_flat_leaf_fills_plane_of_preconnected D.finer D.atlas D.regular D.hits D.outside dv.1 f.1 (f.2.2.2 v dv.1 rfl) (isPathConnected_plane_sdiff_of_countable_slice f.1 cnt).isConnected.isPreconnected
  have miss(v:E3)(vs:v∈D.P):inner ℝ v n≠inner ℝ x n:=by
    intro e
    by_cases zero:v=0
    · subst v
      rw [inner_zero_left] at e
      exact gap (e ▸ flat)
    · exact gap (e ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat v vs zero)
  let _ := (D.atlas.removableLeafChartCore D.finer D.regular xr).toTopologicalSpace
  let p:RemovableLeafPoint (D.atlas.leaf x) D.P:=⟨x,Or.inl (D.atlas.mem_leaf_self x)⟩
  intro T big
  obtain ⟨q,qk,qr⟩:=D.atlas.single_filled_slice_missing_singularities_reaches_every_exterior_sphere D.finer D.regular D.hits D.outside xr N nc unit orth single D.marks.shrinks n planes p miss T big
  have height:inner ℝ q.position n=inner ℝ x n:=connectedComponentIn_subset {v:RemovableLeafPoint (D.atlas.leaf x) D.P|inner ℝ v.position n=inner ℝ p.position n} p qk
  exact ⟨q.position,q.lies.resolve_right (fun bad=>miss _ bad.1 height),height,qr⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_regular_first_merger_leaf_at_a_nonflat_nonzero_height_reaches_every_larger_physical_sphere_at_its_own_height
