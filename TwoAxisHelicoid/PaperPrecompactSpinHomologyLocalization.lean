import TwoAxisHelicoid.PaperNullMulticurveCompactSupport

/-! Null-homology of finitely many closed curves in a possibly noncompact
surface is witnessed inside a connected open neighborhood with compact
closure. The statement uses the singular homology of the neighborhood. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace
open scoped Topology BigOperators
variable {Y J : Type} [TopologicalSpace Y] [T2Space Y]

theorem spin_compact_subset_precompact_connected_open [LocallyPathConnectedSpace Y] [PathConnectedSpace Y]
    [LocallyCompactSpace Y] (K : Set Y) (compact : IsCompact K) :
    ∃ U : Opens Y,K ⊆ U ∧ IsCompact (closure (U : Set Y)) ∧ IsPathConnected (U : Set Y) := by
  classical
  obtain ⟨b⟩ := (inferInstance : Nonempty Y)
  let p := fun x : Y=>PathConnectedSpace.somePath b x
  choose B comp inc using fun x=>exists_compact_superset (isCompact_range (p x).continuous)
  let V := fun x=>pathComponentIn (interior (B x)) b
  have openV (x : Y) : IsOpen (V x) := isOpen_interior.pathComponentIn _
  have inV (x : Y) : x∈V x := ⟨p x,fun t=>inc x (mem_range_self t)⟩
  let S := insert b K
  have cs : IsCompact S := compact.insert b
  have cover : S⊆⋃ x,V x := fun x _=>mem_iUnion.mpr ⟨x,inV x⟩
  obtain ⟨T,found⟩ := cs.elim_finite_subcover V openV cover
  let A := ⋃ x∈T,B x
  have ca : IsCompact A := T.isCompact_biUnion (fun x _=>comp x)
  let U := pathComponentIn (interior A) b
  have all : S ⊆ U := by
    intro y hy
    obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (found hy)
    exact pathComponentIn_mono (interior_mono (subset_iUnion₂ (s:=fun x _=>B x) x hx)) hv
  have bin : b∈interior A := pathComponentIn_subset (all (mem_insert ..))
  have closed : closure U⊆A := closure_minimal (pathComponentIn_subset.trans interior_subset) ca.isClosed
  exact ⟨⟨U,isOpen_interior.pathComponentIn b⟩,subset_insert b K |>.trans all,ca.of_isClosed_subset isClosed_closure closed,
    isPathConnected_pathComponentIn bin⟩

theorem surface_null_circle_family_localizes_in_connected_precompact_open [ChartedSpace ℂ Y] [ConnectedSpace Y] [Fintype J]
    (u : J→C(OrientationCircle,Y)) (null : (∑ i,geometricCircleHomologyClass (u i))=0) :
    ∃ (U : Opens Y) (v : J→C(OrientationCircle,U)),IsCompact (closure (U : Set Y)) ∧ IsPathConnected (U : Set Y) ∧
      (∀ j t,(v j t:Y)=u j t) ∧ (∑ j,geometricCircleHomologyClass (v j))=0 := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace ℂ Y
  obtain ⟨K,ck,_,support⟩ := finite_null_circle_family_has_compact_homological_support u null
  obtain ⟨U,inc,compact,path⟩ := spin_compact_subset_precompact_connected_open K ck
  obtain ⟨v,hv,vn⟩ := support U inc
  exact ⟨U,v,compact,path,hv,vn⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surface_null_circle_family_localizes_in_connected_precompact_open
