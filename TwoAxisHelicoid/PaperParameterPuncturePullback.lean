import TwoAxisHelicoid.PaperFilledLeafPunctures
import TwoAxisHelicoid.SmoothImmersionLeftInverse

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex InnerProductSpace
open scoped ContDiff Topology

/-- A compact set of parameters meets only finitely many preimages of a
closed discrete target set under a continuous, locally injective map. No
global finite-degree assumption on the parameter is needed. -/
theorem finite_parameter_puncture_pullback {X:Type*} [TopologicalSpace X]
    (G:ℂ→X) {T:Set X} (closed:IsClosed T) (disc:IsDiscrete T) {Ω:Set ℂ}
    (cg:ContinuousOn G Ω)
    (loc:∀ z∈Ω, ∃ V:Set ℂ,IsOpen V ∧ z∈V ∧ InjOn G (V∩Ω)) :
    ∀ K:Set ℂ,IsCompact K → K⊆Ω → (K ∩ G ⁻¹' T).Finite := by
  intro K kc sub
  let _ : CompactSpace K:=isCompact_iff_compactSpace.mp kc
  let f:K→X:=fun z=>G z
  have cf:Continuous f:=continuousOn_iff_continuous_domRestrict.mp (cg.mono sub)
  have fiber (p:X):IsDiscrete (f ⁻¹' {p}):=by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro z hp
    obtain ⟨V,ov,zin,inj⟩:=loc z (sub z.property)
    refine ⟨Subtype.val ⁻¹' V,ov.preimage continuous_subtype_val,?_⟩
    ext w
    constructor
    · rintro ⟨hV,hp'⟩
      apply Set.mem_singleton_iff.mpr
      exact Subtype.ext (inj ⟨hV,sub w.property⟩ ⟨zin,sub z.property⟩ ((Set.mem_singleton_iff.mp hp').trans (Set.mem_singleton_iff.mp hp).symm))
    · rintro rfl
      exact ⟨zin,hp⟩
  have compact:IsCompact (f ⁻¹' T):=(closed.preimage cf).isCompact
  have fin: (f ⁻¹' T).Finite:=compact.finite (disc.preimage' cf.continuousOn fiber)
  exact (fin.image Subtype.val).subset (fun z h=>⟨⟨z,h.1⟩,h.2,rfl⟩)

/-- The derivative of the spatial parameter gives the local injectivity
needed for the compact pullback of actual removable points. -/
theorem immersion_finite_parameter_punctures {X:Type*} [TopologicalSpace X]
    (G:ℂ→X) (pos:X→Fin 3→ℝ) {T:Set X} (closed:IsClosed T) (disc:IsDiscrete T) {Ω:Set ℂ}
    (cg:ContinuousOn G Ω)
    (geom:∀ z∈Ω,ContDiffAt ℝ ∞ (pos ∘ G) z ∧ Injective (fderiv ℝ (pos ∘ G) z)) :
    ∀ K:Set ℂ,IsCompact K → K⊆Ω → (K ∩ G ⁻¹' T).Finite := by
  apply finite_parameter_puncture_pullback G closed disc cg
  intro z hz
  obtain ⟨g,V,ov,inside,_,inv⟩:=smooth_local_left_inverse (geom z hz).1 (geom z hz).2
  refine ⟨V,ov,inside,?_⟩
  intro v hv w hw eq
  exact (inv v hv.1).symm.trans ((congrArg (fun x=>g (pos x)) eq).trans (inv w hw.1))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_parameter_puncture_pullback
#print axioms TwoAxisHelicoid.Paper.immersion_finite_parameter_punctures
