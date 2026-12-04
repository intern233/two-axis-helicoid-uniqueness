import TwoAxisHelicoid.PaperSpinPhysicalSaddlePatchTypes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

def spinSubsetExtend {X W:Type} [Nonempty W] {S:Set X} (f:S→W) (x:X):W:=by
  classical
  exact if h:x∈S then f ⟨x,h⟩ else Classical.choice inferInstance

theorem spinSubsetExtend_apply {X W:Type} [Nonempty W] {S:Set X} (f:S→W) (x:S):spinSubsetExtend f x.1=f x:=by
  classical
  simp [spinSubsetExtend,x.2]

theorem spinOpenGermExtension {U:Set Y} [Nonempty Z] (u:U→Z) (y:U)
    (hs:∃F:Y→Z,ContMDiffAt Rp Rp ∞ F y.1 ∧ ∀ᶠ x in 𝓝 y,u x=F x.1):
    ContMDiffWithinAt Rp Rp ∞ (spinSubsetExtend u) U y.1:=by
  obtain ⟨F,sF,eq⟩:=hs
  apply sF.contMDiffWithinAt.congr_of_eventuallyEq
  · rw [←map_nhds_subtype_val y,eventuallyEq_iff_exists_mem]
    obtain ⟨V,vm,vf⟩:=eventually_iff_exists_mem.mp eq
    refine ⟨Subtype.val '' V,Filter.image_mem_map vm,?_⟩
    rintro _ ⟨x,h,rfl⟩
    rw [spinSubsetExtend_apply];exact vf x h
  · rw [spinSubsetExtend_apply];exact eq.self_of_nhds

def spinOpenGermChart {U:Set Y} {V:Set Z} [Nonempty Y] [Nonempty Z] (opU:IsOpen U) (opV:IsOpen V) (H:U ≃ₜ V)
    (fw:∀u:U,∃F:Y→Z,ContMDiffAt Rp Rp ∞ F u.1 ∧ ∀ᶠ x in 𝓝 u,(H x).1=F x.1)
    (bw:∀v:V,∃G:Z→Y,ContMDiffAt Rp Rp ∞ G v.1 ∧ ∀ᶠ x in 𝓝 v,(H.symm x).1=G x.1):
    PartialDiffeomorph Rp Rp Y Z ∞ where
  toFun:=spinSubsetExtend (fun x=>(H x).1)
  invFun:=spinSubsetExtend (fun x=>(H.symm x).1)
  source:=U
  target:=V
  map_source' x hx:=by rw [spinSubsetExtend_apply (fun a=>(H a).1) (⟨x,hx⟩:U)];exact (H ⟨x,hx⟩).2
  map_target' x hx:=by rw [spinSubsetExtend_apply (fun a=>(H.symm a).1) (⟨x,hx⟩:V)];exact (H.symm ⟨x,hx⟩).2
  left_inv' x hx:=by
    let a:U:=⟨x,hx⟩
    rw [spinSubsetExtend_apply (fun a=>(H a).1) a,spinSubsetExtend_apply (fun b=>(H.symm b).1) (H a),H.symm_apply_apply]
  right_inv' x hx:=by
    let a:V:=⟨x,hx⟩
    rw [spinSubsetExtend_apply (fun b=>(H.symm b).1) a,spinSubsetExtend_apply (fun b=>(H b).1) (H.symm a),H.apply_symm_apply]
  open_source:=opU
  open_target:=opV
  contMDiffOn_toFun x hx:=spinOpenGermExtension _ (⟨x,hx⟩:U) (fw _)
  contMDiffOn_invFun x hx:=spinOpenGermExtension _ (⟨x,hx⟩:V) (bw _)

theorem spinOpenSubset_image_in_interior {X:Type*} [TopologicalSpace X] {A:Set X} {V:Set A} (o:IsOpen V)
    (inside:∀x∈V,(x:A).1∈interior A):IsOpen ((Subtype.val:A→X) '' V):=by
  obtain ⟨B,bo,be⟩:=isOpen_induced_iff.mp o
  have eq:(Subtype.val:A→X) '' V= B ∩ interior A:=by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨show y∈(Subtype.val:A→X) ⁻¹' B from be.symm ▸ h,inside y h⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨x,interior_subset k⟩,by rw [←be];exact h,rfl⟩
  rw [eq];exact bo.inter isOpen_interior
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinOpenGermChart
