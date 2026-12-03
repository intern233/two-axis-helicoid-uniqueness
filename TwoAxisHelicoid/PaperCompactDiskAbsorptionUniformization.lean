import TwoAxisHelicoid.ProvedPlaneUniformization
import TwoAxisHelicoid.SimplyConnectedPlaneRiemannMap
import Mathlib.Topology.Sets.Compacts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex TopologicalSpace
open scoped Topology Manifold ContDiff

/-- Holomorphic coordinates on different compact cores need no prescribed
transition away from those cores. A single normalized ultralimit produces an
injective holomorphic function, without assuming that the surface is a plane. -/
theorem univalent_from_compact_coordinates {M:Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    (p:M) (coords:HasPlanarCoordinatesOnCompacts M):
    ∃ F:M→ℂ,Injective F ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F := by
  classical
  let K:=fun C:Compacts M=>insert p (C:Set M)
  have ck(C:Compacts M):IsCompact (K C):=C.isCompact.insert p
  choose U f op sub sh inj using fun C=>coords (K C) (ck C)
  choose F an inject jet using fun C=>normalize_univalent_surface_chart (op C) (sh C) (inj C) (sub C (mem_insert p _))
  let l:=Ultrafilter.of (atTop:Filter (Compacts M))
  have exhaust (B:Set M)(bc:IsCompact B):∀ᶠ C in (l:Filter (Compacts M)),B⊆U C:=by
    let b:Compacts M:=⟨B,bc⟩
    filter_upwards [(eventually_ge_atTop b).filter_mono (Ultrafilter.of_le (atTop:Filter (Compacts M)))] with C hC
    exact fun u hu=>sub C (mem_insert_of_mem _ (hC hu))
  have normed:∀ᶠ C in (l:Filter (Compacts M)),F C p=0 ∧ deriv (F C ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)=1:=
    .of_forall jet
  exact surface_coordinate_of_bounded_exhaustion l U F op an inject
    (normalized_univalent_exhaustion_bounded op an inject exhaust p normed) p (normed.mono fun _ h=>h.2)

/-- Compact cores which lie in actual topological disk neighborhoods
admit univalent holomorphic neighborhoods in the original complex atlas. -/
theorem compact_plane_coordinates_of_disk_absorption {M:Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (absorb:∀ K:Set M,IsCompact K→∃ U:Opens M,K⊆(U:Set M) ∧ Nonempty (U ≃ₜ ℂ)):
    HasPlanarCoordinatesOnCompacts M := by
  classical
  intro K kc
  obtain ⟨U,inside,⟨T⟩⟩:=absorb K kc
  let j:U→M:=Subtype.val
  have rc:IsCompact (j ⁻¹' K):=U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr (by
    change IsCompact (j '' (j ⁻¹' K))
    rw [image_preimage_eq_of_subset]
    · exact kc
    · exact fun y hy=>⟨⟨y,inside hy⟩,rfl⟩)
  obtain ⟨V,f,op,sub,hol,inj⟩:=topological_plane_has_compact_coordinates T (j ⁻¹' K) rc
  let F:=j.extend f (fun _=>0)
  have eq(y:U):F (j y)=f y:=Subtype.val_injective.extend_apply _ _ _
  refine ⟨j '' V,F,U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V op,?_,?_,?_⟩
  · intro p hp
    exact ⟨⟨p,inside hp⟩,sub hp,rfl⟩
  · rintro p ⟨y,hy,rfl⟩
    have h:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun a:U=>F a.1) y:=
      (hol.contMDiffAt (op.mem_nhds hy)).congr_of_eventuallyEq (.of_forall eq)
    exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg j (inj hx hy ((eq x).symm.trans (h.trans (eq y))))

end TwoAxisHelicoid.Paper
