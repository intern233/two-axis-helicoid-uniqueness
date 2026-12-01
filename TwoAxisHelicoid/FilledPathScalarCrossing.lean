import TwoAxisHelicoid.FilledPlaneNeighborhood

namespace TwoAxisHelicoid
open Set Topology

/-- The common zero is localized in a constructed compact plane
filling whose boundary lies in any prescribed open neighborhood of
the two paths. Neither path is assumed simple or transverse to a
level set. -/
theorem compact_filled_path_scalar_crossing {f g : ℂ → ℝ}
    (continuousF : Continuous f) (continuousG : Continuous g)
    {x y : ℂ} (xNegative : f x<0) (yNegative : f y<0)
    (separate : connectedComponentIn {z | f z<0} x≠
      connectedComponentIn {z | f z<0} y)
    (γ η : Path x y)
    (lower : ∀ t, f (γ t)=0 → g (γ t)<0)
    (upper : ∀ t, f (η t)=0 → 0<g (η t))
    {U : Set ℂ} (openU : IsOpen U)
    (firstInside : ∀ t, γ t∈U) (secondInside : ∀ t, η t∈U) :
    ∃ D : Set ℂ, IsCompact D ∧ frontier D⊆U ∧
      ∃ z∈D, f z=0 ∧ g z=0 := by
  let K := range γ∪range η
  have compactK : IsCompact K := (isCompact_range γ.continuous).union
    (isCompact_range η.continuous)
  have connectedK : IsConnected K := IsConnected.union
    ⟨x,⟨0,γ.source⟩,⟨0,η.source⟩⟩
    (isConnected_range γ.continuous) (isConnected_range η.continuous)
  have inside : K⊆U := by
    rintro z (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact firstInside t
    · exact secondInside t
  obtain ⟨F,openF,_,compactF,inF,boundaryF,simplyF⟩ :=
    compact_connected_filled_plane_neighborhood compactK connectedK openU inside
  have xF : x∈F := inF (Or.inl ⟨0,γ.source⟩)
  have yF : y∈F := inF (Or.inl ⟨1,γ.target⟩)
  let a : F := ⟨x,xF⟩
  let b : F := ⟨y,yF⟩
  let G : Path a b := ⟨⟨fun t => ⟨γ t,inF (Or.inl (mem_range_self t))⟩,
    γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩
  let H : Path a b := ⟨⟨fun t => ⟨η t,inF (Or.inr (mem_range_self t))⟩,
    η.continuous.subtype_mk _⟩,Subtype.ext η.source,Subtype.ext η.target⟩
  let u : F → ℝ := fun z => f z
  let v : F → ℝ := fun z => g z
  have different : connectedComponentIn {z | u z<0} a≠
      connectedComponentIn {z | u z<0} b := by
    intro same
    have member : b∈connectedComponentIn {z | u z<0} a :=
      same.symm ▸ mem_connectedComponentIn yNegative
    let C := connectedComponentIn {z | u z<0} a
    have conn : IsPreconnected ((Subtype.val : F → ℂ) '' C) :=
      isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
    have sub : (Subtype.val : F → ℂ) '' C⊆{z | f z<0} := by
      rintro z ⟨w,hw,rfl⟩
      exact connectedComponentIn_subset {z | u z<0} a hw
    have yComponent := conn.subset_connectedComponentIn
      (show x∈(Subtype.val : F → ℂ) '' C from ⟨a,mem_connectedComponentIn xNegative,rfl⟩)
      sub (show y∈(Subtype.val : F → ℂ) '' C from ⟨b,member,rfl⟩)
    exact separate (connectedComponentIn_eq yComponent)
  let _ : SimplyConnectedSpace F := simplyF
  let _ : LocallyPathConnectedSpace F := openF.locallyPathConnectedSpace
  obtain ⟨z,first,second⟩ := simply_connected_two_scalar_crossing
    (continuousF.comp continuous_subtype_val) (continuousG.comp continuous_subtype_val)
    (show u a<0 from xNegative) (show u b<0 from yNegative) different
    (show JoinedIn {z | u z=0 → v z<0} a b from ⟨G,lower⟩)
    (show JoinedIn {z | u z=0 → 0<v z} a b from ⟨H,upper⟩)
  exact ⟨closure F,compactF,frontier_closure_subset.trans boundaryF,
    z.1,subset_closure z.2,first,second⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_filled_path_scalar_crossing
