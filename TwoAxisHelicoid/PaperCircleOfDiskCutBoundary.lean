import TwoAxisHelicoid.PaperCentralOriginalCoreComplementDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
theorem disk_parameter_boundary_circle {M:Type*} [TopologicalSpace M] [T2Space M] {T S:Set M}
    (D:closedBall (0:ℂ) 1≃ₜT) (incl:S⊆T)
    (edge:∀z:closedBall (0:ℂ) 1,z.1∈sphere (0:ℂ) 1↔(D z).1∈S):Nonempty (sphere (0:ℂ) 1≃ₜS):=by
  let i:sphere (0:ℂ) 1→closedBall (0:ℂ) 1:=Set.inclusion sphere_subset_closedBall
  let f:sphere (0:ℂ) 1→M:=Subtype.val ∘ D ∘ i
  have emb:IsEmbedding f:=IsEmbedding.subtypeVal.comp (D.isEmbedding.comp (Topology.IsEmbedding.inclusion _))
  have ran:range f=S:=by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (edge (i z)).mp z.2
    · intro hx
      let z:=D.symm ⟨x,incl hx⟩
      have dz:D z=⟨x,incl hx⟩:=D.apply_symm_apply _
      have ed:z.1∈sphere (0:ℂ) 1:=(edge z).mpr (dz ▸ hx)
      exact ⟨⟨z.1,ed⟩,congrArg Subtype.val dz⟩
  exact ⟨emb.toHomeomorph.trans (Homeomorph.setCongr ran)⟩
theorem planar_disk_parameter_gives_frontier_circle {M:Type*} [TopologicalSpace M] [T2Space M] {V:Set M} (op:IsOpen V)
    (D:closedBall (0:ℂ) 1≃ₜclosure V) (inter:∀z,z.1∈ball (0:ℂ) 1↔(D z).1∈V):Nonempty (sphere (0:ℂ) 1≃ₜfrontier V):=by
  apply disk_parameter_boundary_circle D frontier_subset_closure
  intro z
  have h:z.1∈closedBall (0:ℂ) 1:=z.property
  have polar:z.1∈sphere (0:ℂ) 1↔z.1∉ball 0 1:=by
    rw [mem_sphere,mem_ball,not_lt]
    exact ⟨fun k=>k.ge,fun k=>le_antisymm h k⟩
  rw [polar,(inter z).not,frontier,op.interior_eq]
  exact ⟨fun hz=>⟨(D z).property,hz⟩,fun hz=>hz.2⟩
theorem complementary_disk_parameter_gives_core_frontier_circle {M:Type*} [TopologicalSpace M] [T2Space M] {C:Set M} (op:IsOpen C)
    (D:closedBall (0:ℂ) 1≃ₜ(Cᶜ:Set M)) (inter:∀z,z.1∈ball (0:ℂ) 1↔(D z).1∉closure C):Nonempty (sphere (0:ℂ) 1≃ₜfrontier C):=by
  apply disk_parameter_boundary_circle D (fun x hx=>fun h=>hx.2 (op.interior_eq.symm ▸ h))
  intro z
  have h:z.1∈closedBall (0:ℂ) 1:=z.property
  have polar:z.1∈sphere (0:ℂ) 1↔z.1∉ball 0 1:=by
    rw [mem_sphere,mem_ball,not_lt]
    exact ⟨fun k=>k.ge,fun k=>le_antisymm h k⟩
  rw [polar,(inter z).not,not_not,frontier,op.interior_eq]
  exact ⟨fun h=>⟨h,(D z).property⟩,fun h=>h.1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_disk_parameter_gives_frontier_circle
#print axioms TwoAxisHelicoid.Paper.complementary_disk_parameter_gives_core_frontier_circle

