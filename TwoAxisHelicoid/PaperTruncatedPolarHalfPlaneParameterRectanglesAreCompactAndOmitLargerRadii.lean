import TwoAxisHelicoid.PaperTheProjectedSemicircleControlsHeightErrorsAtBothEdges
import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology unitInterval

def materialPolarRectangle (B T:ℝ):Set (unitInterval×Ici B):={z|(z.2:ℝ)≤T}

theorem material_polar_rectangles_are_compact (B T:ℝ)(bt:B≤T):IsCompact (materialPolarRectangle B T):=by
  have id:materialPolarRectangle B T=(univ:Set unitInterval) ×ˢ Icc (⟨B,show B≤B from le_rfl⟩:Ici B) (⟨T,bt⟩:Ici B):=by
    ext z
    exact ⟨fun h=>⟨mem_univ _,z.2.property,h⟩,fun h=>h.2.2⟩
  rw [id]
  apply isCompact_univ.prod
  exact isClosed_Ici.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_Icc (a:=B) (b:=T))

theorem material_polar_nodal_rectangle_image_is_proper {M:Type*}(B T:ℝ)(bt:B≤T)(G:unitInterval×Ici B→M)(inj:Injective G)
    (C:Set (unitInterval×Ici B)):G '' (materialPolarRectangle B T∩C)≠univ:=by
  let a:unitInterval×Ici B:=(0,⟨T+1,show B≤T+1 by linarith⟩)
  intro everything
  have z:G a∈G '' (materialPolarRectangle B T∩C):=everything ▸ mem_univ _
  obtain ⟨p,hp,eq⟩:=z
  have h:=hp.1
  rw [inj eq] at h
  change T+1≤T at h;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_polar_rectangles_are_compact
#print axioms TwoAxisHelicoid.Paper.material_polar_nodal_rectangle_image_is_proper
