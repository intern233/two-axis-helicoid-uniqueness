import Mathlib.Topology.Connected.Basic

namespace TwoAxisHelicoid
open Set Topology

/-- A connected set that meets a closed patch and avoids its frontier
cannot leave that patch, and in fact lies in its interior. -/
theorem connected_patch_confinement {M : Type*} [TopologicalSpace M]
    {S K : Set M} (connected : IsPreconnected S) (closed : IsClosed K)
    (meets : (S∩K).Nonempty) (avoids : ∀ q∈S, q∉frontier K) : S⊆interior K := by
  have inside (q : M) (qs : q∈S) (qk : q∈K) : q∈interior K := by
    by_contra outside
    exact avoids q qs ⟨closed.closure_eq.symm ▸ qk,outside⟩
  have cover : S⊆interior K∪Kᶜ := by
    intro q qs
    by_cases qk : q∈K
    · exact Or.inl (inside q qs qk)
    · exact Or.inr qk
  obtain ⟨p,ps,pk⟩ := meets
  exact connected.subset_left_of_subset_union isOpen_interior closed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover ⟨p,ps,inside p ps pk⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.connected_patch_confinement
