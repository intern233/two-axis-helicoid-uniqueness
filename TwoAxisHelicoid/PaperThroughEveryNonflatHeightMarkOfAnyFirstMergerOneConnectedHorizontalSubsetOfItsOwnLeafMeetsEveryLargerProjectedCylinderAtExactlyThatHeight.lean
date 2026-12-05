import TwoAxisHelicoid.PaperTheOpenSlabForcedByAnyNonzeroSingularEndpointContainsConnectedSingleLeafSectionsReachingEveryExteriorSphere
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem through_each_nonflat_primary_mark_one_connected_actual_horizontal_slice_of_its_leaf_crosses_every_larger_projected_cylinder
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    (P:E3→L[ℝ]ℂ)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃C:Set E3,IsConnected C ∧ x∈C ∧ C⊆D.atlas.leaf x ∧ (∀z∈C,inner ℝ z n=inner ℝ x n) ∧
      ∀B≥‖P x‖,∃z∈C,‖P z‖=B := by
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
  let _ := (D.atlas.removableLeafChartCore D.finer D.regular xr).toChartedSpace
  let _ := D.atlas.removableLeaf_isManifold D.finer D.regular xr
  let p:RemovableLeafPoint (D.atlas.leaf x) D.P:=⟨x,Or.inl (D.atlas.mem_leaf_self x)⟩
  let L:=RemovableLeafPoint (D.atlas.leaf x) D.P
  let X:L→E3:=RemovableLeafPoint.position
  let S:Set L:={v|inner ℝ (X v) n=inner ℝ x n}
  let K:=connectedComponentIn S p
  have pk:p∈K:=mem_connectedComponentIn (show p∈S from rfl)
  have kc:IsConnected K:=⟨⟨p,pk⟩,isPreconnected_connectedComponentIn⟩
  have cx:Continuous X:=(D.atlas.removableLeaf_position_immersion D.finer D.regular xr).1.continuous
  have same(z:L)(inK:z∈K):inner ℝ z.position n=inner ℝ x n:=connectedComponentIn_subset S p inK
  refine ⟨X '' K,kc.image X cx.continuousOn,⟨p,pk,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact z.lies.resolve_right (fun bad=>miss _ bad.1 (same z hz))
  · rintro _ ⟨z,hz,rfl⟩
    exact same z hz
  · intro B big
    let b:=max ‖x‖ (B+|inner ℝ x n|)
    obtain ⟨q,qk,qr⟩:=D.atlas.single_filled_slice_missing_singularities_reaches_every_exterior_sphere D.finer D.regular D.hits D.outside xr N nc unit orth single D.marks.shrinks n planes p miss b (le_max_left _ _)
    have bound:B≤‖P q.position‖:=by
      have eq:=split q.position
      rw [qr,same q qk] at eq
      linarith only [eq,le_max_right ‖x‖ (B+|inner ℝ x n|)]
    have cf:Continuous (fun z:L=>‖P (X z)‖):=(P.continuous.comp cx).norm
    obtain ⟨z,zk,zr⟩:=kc.isPreconnected.intermediate_value pk qk cf.continuousOn (show B∈Icc ‖P (X p)‖ ‖P (X q)‖ from ⟨big,bound⟩)
    exact ⟨X z,⟨z,zk,rfl⟩,zr⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.through_each_nonflat_primary_mark_one_connected_actual_horizontal_slice_of_its_leaf_crosses_every_larger_projected_cylinder
