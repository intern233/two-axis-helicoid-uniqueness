import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Topology

/-- A nonempty connected covering of a simply connected, locally path
connected base gives the very same position map as a homeomorphism. -/
theorem connected_cover_homeomorph_of_simply_connected
    {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] [PreconnectedSpace W]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (F : W → Y)
    (cov : IsCoveringMap F) (w : W) : ∃ h : W ≃ₜ Y, ∀ u, h u = F u := by
  obtain ⟨g,⟨left,sec⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (F w) w rfl
  have right (y:Y) : F (g y) = y := congrFun sec y
  have inv : g ∘ F = id := cov.eq_of_comp_eq (g.continuous.comp cov.continuous) continuous_id
    (funext (fun u => right (F u))) w left
  let h : W ≃ₜ Y := ⟨⟨F,g,fun u => congrFun inv u,right⟩,cov.continuous,g.continuous⟩
  exact ⟨h,fun _ => rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_cover_homeomorph_of_simply_connected
