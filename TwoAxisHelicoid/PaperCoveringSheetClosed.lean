import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Filter
open scoped Topology unitInterval

/-- A genuine covering sheet over the projected domain contains the entire
path component of each of its points, provided projection is locally
injective along the sheet. The ambient projection can have critical points
elsewhere. -/
theorem covering_sheet_contains_joined {E X B : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    {j : E → X} {π : X → B} (cj : Continuous j) (cp : Continuous π)
    (cov : IsCoveringMap (π ∘ j))
    (regular : ∀ e, ∃ V : Set X, IsOpen V ∧ j e∈V ∧ V.InjOn π)
    {e : E} {x : X} (joined : Joined (j e) x) : x∈range j := by
  obtain ⟨γ⟩ := joined
  let c : C(I,B) := ⟨π ∘ γ,cp.comp γ.continuous⟩
  obtain ⟨L,lifts,start⟩ := cov.exists_path_lifts c e (by simp [c])
  let S := {t:I | j (L t)=γ t}
  have closed : IsClosed S := isClosed_eq (cj.comp L.continuous) γ.continuous
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t eq
    obtain ⟨V,v,inside,inj⟩ := regular (L t)
    have same : j (L t)=γ t := eq
    have a := (cj.comp L.continuous).continuousAt.preimage_mem_nhds (v.mem_nhds inside)
    have bb := γ.continuous.continuousAt.preimage_mem_nhds (v.mem_nhds (same ▸ inside))
    filter_upwards [a,bb] with w hw hv
    exact inj hw hv (congrFun lifts w)
  have allS := (show IsClopen S from ⟨closed,op⟩).eq_univ
    (show S.Nonempty from ⟨0,by change j (L 0)=γ 0; rw [start,γ.source]⟩)
  have endp : (1:I)∈S := allS ▸ mem_univ _
  exact ⟨L 1, (show j (L 1)=γ 1 from endp).trans γ.target⟩

/-- A full sheet with injective parametrization and regular projection has
closed embedded image in the locally path-connected ambient surface over
that projected domain. No properness or derivative bound on the sheet is
assumed. -/
theorem covering_sheet_closed_embedding {E X B : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace B] [T2Space X] [LocallyPathConnectedSpace X]
    {j : E → X} {π : X → B} (cj : Continuous j) (ij : Injective j) (cp : Continuous π)
    (cov : IsCoveringMap (π ∘ j))
    (regular : ∀ e, ∃ V : Set X, IsOpen V ∧ j e∈V ∧ V.InjOn π) :
    IsClosedEmbedding j := by
  have op : IsOpenMap j := by
    intro U u
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨e,eu,rfl⟩
    obtain ⟨V,v,ev,iv⟩ := regular e
    let A := U ∩ j ⁻¹' V
    have ae : e∈A := ⟨eu,ev⟩
    have aopen : IsOpen A := u.inter (v.preimage cj)
    have near := ((cov.isOpenMap _ aopen).preimage cp).mem_nhds
      (show j e∈π ⁻¹' ((π ∘ j) '' A) from ⟨e,ae,rfl⟩)
    filter_upwards [v.mem_nhds ev,near] with y yv yp
    obtain ⟨d,hd,eq⟩ := yp
    exact ⟨d,hd.1,iv hd.2 yv eq⟩
  have closed : IsClosed (range j) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply mem_of_superset ((IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x))
    rintro y h ⟨e,rfl⟩
    exact hx (covering_sheet_contains_joined cj cp cov regular (mem_pathComponent_iff.mp h).symm)
  exact ⟨(isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨cj,ij,op⟩).isEmbedding,closed⟩

end TwoAxisHelicoid.Paper
