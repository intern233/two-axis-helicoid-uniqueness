import TwoAxisHelicoid.PaperRealIntervalInverseBranches
import Mathlib.Analysis.Normed.Module.Convex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology
open scoped Topology
private def realBranchReach {M : Type*} [TopologicalSpace M] (f : M → ℝ) (x y : M) : Prop :=
  ∃ b : PhysicalRealIntervalBranch f, f x∈b.domain ∧ f y∈b.domain ∧ b.lift (f x)=x ∧ b.lift (f y)=y

private theorem realBranchReach.symm {M : Type*} [TopologicalSpace M] {f : M → ℝ} {x y : M}
    (h : realBranchReach f x y) : realBranchReach f y x := by
  obtain ⟨b,bx,by',ex,ey⟩ := h
  exact ⟨b,by',bx,ey,ex⟩

private theorem realBranchReach.trans {M : Type*} [TopologicalSpace M] [T2Space M] {f : M → ℝ} {x y z : M}
    (coord : IsLocalHomeomorph f) (xy : realBranchReach f x y) (yz : realBranchReach f y z) : realBranchReach f x z := by
  obtain ⟨b,bx,by',ex,ey⟩ := xy
  obtain ⟨c,cy,cz,fy,fz⟩ := yz
  obtain ⟨d,dom,sb,sc⟩ := b.join coord c by' cy (ey.trans fy.symm)
  exact ⟨d,dom.symm ▸ Or.inl bx,dom.symm ▸ Or.inr cz,(sb bx).trans ex,(sc cz).trans fz⟩

private theorem realBranchReach.neighborhood {M : Type*} [TopologicalSpace M] {f : M → ℝ}
    (coord : IsLocalHomeomorph f) (x : M) : ∀ᶠ y in 𝓝 x, realBranchReach f x y := by
  let e := coord.localInverseAt x
  have src : f x∈e.source := coord.apply_self_mem_localInverseAt_source
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds src)
  let b : PhysicalRealIntervalBranch f := ⟨ball (f x) r,isOpen_ball,convex_ball _ _,e,e.continuousOn.mono sub,
    fun w hw => coord.apply_localInverseAt_of_mem (sub hw)⟩
  have near := e.image_mem_nhds src (ball_mem_nhds (f x) rp)
  rw [show e (f x)=x from coord.localInverseAt_apply_self] at near
  filter_upwards [near] with y hy
  obtain ⟨t,ht,rfl⟩ := hy
  have fe : f (e t)=t := coord.apply_localInverseAt_of_mem (sub ht)
  exact ⟨b,mem_ball_self rp,fe.symm ▸ ht,coord.localInverseAt_apply_self,congrArg (fun w => e w) fe⟩

/-- A connected Hausdorff one-dimensional space with a single globally
defined real local coordinate is an open interval in that very coordinate. -/
theorem true_real_local_coordinate_is_global {M : Type*} [TopologicalSpace M]
    [T2Space M] [PreconnectedSpace M] {f : M → ℝ} (coord : IsLocalHomeomorph f) :
    IsOpenEmbedding f ∧ Convex ℝ (range f) := by
  have whole (x : M) : ∀ y, realBranchReach f x y := by
    let A := {y | realBranchReach f x y}
    have op : IsOpen A := isOpen_iff_mem_nhds.mpr (fun y hy =>
      (realBranchReach.neighborhood coord y).mono (fun z hz => realBranchReach.trans coord hy hz))
    have cl : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun y hy =>
      (realBranchReach.neighborhood coord y).mono (fun z hz xz => hy (realBranchReach.trans coord xz hz.symm))))
    have eq := (show IsClopen A from ⟨cl,op⟩).eq_univ ⟨x,(realBranchReach.neighborhood coord x).self_of_nhds⟩
    exact fun y => (Set.eq_univ_iff_forall.mp eq y)
  refine ⟨coord.isOpenEmbedding_of_injective (fun x y eq => ?_),
    Real.convex_iff_isPreconnected.mpr (isPreconnected_range coord.continuous)⟩
  obtain ⟨b,_,_,ex,ey⟩ := whole x y
  exact ex.symm.trans ((congrArg b.lift eq).trans ey)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_real_local_coordinate_is_global
