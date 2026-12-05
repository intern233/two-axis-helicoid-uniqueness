import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- Adding one open window can join two previously separated components
only if the window meets each of those specific components. -/
theorem a_single_open_window_that_connects_two_marked_components_touches_both
    {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X]{U W:Set X}
    (uo:IsOpen U)(wo:IsOpen W){p q:X}(pu:p∈U)(qu:q∈U)
    (separate:q∉connectedComponentIn U p)(merged:q∈connectedComponentIn (U∪W) p):
    (connectedComponentIn U p∩W).Nonempty ∧ (connectedComponentIn U q∩W).Nonempty:=by
  have one {u v:X}(ui:u∈U)(vi:v∈U)(diff:v∉connectedComponentIn U u)(join:v∈connectedComponentIn (U∪W) u):
      (connectedComponentIn U u∩W).Nonempty:=by
    let C:=connectedComponentIn U u
    let H:=connectedComponentIn (U∪W) u
    have cO:IsOpen C:=uo.connectedComponentIn
    have rest:IsOpen (U\C):=by
      apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨inU,miss⟩
      apply Filter.mem_of_superset (uo.connectedComponentIn.mem_nhds (mem_connectedComponentIn inU))
      intro y yi
      refine ⟨connectedComponentIn_subset U z yi,?_⟩
      intro contains
      have eq:C=connectedComponentIn U z:=(connectedComponentIn_eq contains).trans (connectedComponentIn_eq yi).symm
      exact miss (eq ▸ mem_connectedComponentIn inU)
    have cov:H⊆C∪((U\C)∪W):=by
      intro z hz
      rcases connectedComponentIn_subset (U∪W) u hz with zu|zw
      · by_cases c:z∈C
        · exact Or.inl c
        · exact Or.inr (Or.inl ⟨zu,c⟩)
      · exact Or.inr (Or.inr zw)
    have left:(H∩C).Nonempty:=⟨u,mem_connectedComponentIn (Or.inl ui),mem_connectedComponentIn ui⟩
    have right:(H∩((U\C)∪W)).Nonempty:=⟨v,join,Or.inl ⟨vi,diff⟩⟩
    obtain ⟨y,_,yc,outside⟩:=isPreconnected_connectedComponentIn C ((U\C)∪W) cO (rest.union wo) cov left right
    exact ⟨y,yc,outside.resolve_left (fun away=>away.2 yc)⟩
  refine ⟨one pu qu separate merged,one qu pu ?_ ?_⟩
  · intro reverse
    have eq:=connectedComponentIn_eq reverse
    exact separate (eq ▸ mem_connectedComponentIn qu)
  · have eq:=connectedComponentIn_eq merged
    rw [←eq]
    exact mem_connectedComponentIn (Or.inl pu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_open_window_that_connects_two_marked_components_touches_both
