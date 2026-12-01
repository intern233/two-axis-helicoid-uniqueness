import TwoAxisHelicoid.OrderedProperCover
import Mathlib.Topology.Connected.LocallyConnected

namespace TwoAxisHelicoid
open Set Topology

/-- A proper local projection with a separating real height is injective
on each connected component. Components are taken in the actual domain;
neither a chosen sheet nor a trivial covering is an input. -/
theorem component_ordered_proper_local_homeomorph_injOn {E X : Type*}
    [TopologicalSpace E] [LocallyConnectedSpace E] [TopologicalSpace X]
    {f : E → X} {h : E → ℝ} (proper : IsProperMap f)
    (height : Continuous h) (localHomeo : IsLocalHomeomorph f)
    (separates : ∀ d e, f d=f e → h d=h e → d=e) (p : E) :
    InjOn f (connectedComponent p) := by
  let C := connectedComponent p
  let _ : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponent
  have properC : IsProperMap (fun q : C => f q) :=
    proper.restrict isClosed_connectedComponent
  have localC : IsLocalHomeomorph (fun q : C => f q) :=
    localHomeo.comp (isOpen_connectedComponent.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  have injective : Function.Injective (fun q : C => f q) :=
    connected_ordered_proper_local_homeomorph_injective properC
      (height.comp continuous_subtype_val) localC (fun d e equal same =>
        Subtype.ext (separates d e equal same))
  intro a ha b hb equal
  exact congrArg Subtype.val (injective (show (fun q : C => f q) ⟨a,ha⟩=
    (fun q : C => f q) ⟨b,hb⟩ from equal))

end TwoAxisHelicoid
