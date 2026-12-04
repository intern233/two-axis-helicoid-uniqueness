import TwoAxisHelicoid.PaperOriginalEndHolomorphicHeightAtlas
import TwoAxisHelicoid.PaperOffCoreHeightCompanionGrowsOnEverySection
import TwoAxisHelicoid.PaperCountableBranchHeightsOnPhysicalEnd
import TwoAxisHelicoid.PaperAllRegularSignedHeightLines
import TwoAxisHelicoid.PaperHeightEndComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
open scoped Topology ContDiff Manifold

/-- An unconditional statement directly on the original properly embedded
minimal punctured torus, simultaneously in every frame. Even at a critical
height no compact level component lies in its annular end. At all but countably
many heights every component avoiding the fixed compact core is a proper spatial
line, with one actual harmonic conjugate as its global interval coordinate. -/
theorem PaperSurface.all_end_level_components_escape_and_generic_ones_are_proper_lines
    (s:PaperSurface) :
    ∃ K:Set s.carrier, IsCompact K ∧ ∀ F:HelicoidSpatialFrame,
      let H := fun q => F.homeo (s.position q) 2
      let X := coordinateToEuclidean ∘ s.position
      ∃ W:s.carrier→ℂ, (∀q,(W q).re=H q) ∧ ContinuousOn W Kᶜ ∧
      ∃ B:Set ℝ, B.Countable ∧ ∀ c:ℝ,∀p:H ⁻¹' {c},
        let D := connectedComponent p
        (∀q∈D,q.val∉K) →
          (∀R:ℝ,∃q:D,R<‖X q.val.val‖) ∧
          (c∉B →
            let v := fun q:D => (W q.val.val).im
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              ∃ e:ℝ≃ₜD,IsClosedEmbedding (fun t => X (e t).val.val) ∧ IsProperMap (fun t => X (e t).val.val)) := by
  obtain ⟨K,compact,all⟩ := s.original_end_actual_height_germs
  let _ : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  refine ⟨K,compact,?_⟩
  intro F H X
  obtain ⟨W,realPart,cw,charts⟩ := all F
  obtain ⟨B,count,coords⟩ := countable_critical_heights_on_physical_end realPart charts
  refine ⟨W,realPart,cw,B,count,?_⟩
  intro c p D off
  have levelClosed : IsClosed (H ⁻¹' {c}) := isClosed_singleton.preimage
    ((continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous))
  have cx : IsClosedEmbedding X := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cz : IsClosedEmbedding (fun q : H ⁻¹' {c} => X q.val) := cx.comp levelClosed.isClosedEmbedding_subtypeVal
  constructor
  · intro R
    by_contra! bounded
    have cd : IsCompact D :=
      (cz.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) R)).of_isClosed_subset isClosed_connectedComponent
        (fun q hq => mem_closedBall_zero_iff.mpr (bounded ⟨q,hq⟩))
    have phys : IsCompact (connectedComponentIn (H ⁻¹' {c}) p.val) := by
      rw [connectedComponentIn_eq_image p.property]
      exact cd.image continuous_subtype_val
    obtain ⟨z,inC,inK⟩ := original_compact_height_component_meets_core_of_complex_germs realPart cw charts p.property phys
    rw [connectedComponentIn_eq_image p.property] at inC
    obtain ⟨w,hc,rfl⟩ := inC
    exact off w hc inK
  · intro cb v
    obtain ⟨ve,conv⟩ := real_conjugate_embeds_regular_component H (fun q=>(W q).im) p
      (fun q hq => coords q.val (off q hq) (by change H q.val∉B; rw [show H q.val=c from q.property]; exact cb))
    let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    obtain ⟨e⟩ := open_real_coordinate_gives_real_line ve
    have closedLine : IsClosedEmbedding (fun t => X (e t).val.val) :=
      (cz.comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal).comp e.isClosedEmbedding
    exact ⟨ve,conv,e,closedLine,closedLine.isProperMap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.all_end_level_components_escape_and_generic_ones_are_proper_lines
