import TwoAxisHelicoid.PaperComplexLineRootExtension

/-! A linear map of actual complex line bundles is continuous whenever
it sends a continuous generating pair to a continuous pair. No chosen
trivialization or continuity of the fiber maps is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 2200000
variable {B : Type*} [TopologicalSpace B]
variable (E F : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]

theorem complexLineMapTotal_continuous_of_pair (A : ∀ b,E b →ₗ[ℂ] F b)
    (S : Fin 2 → ∀ b,E b) (T : Fin 2 → ∀ b,F b)
    (hS : ∀ i,Continuous (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,Continuous (fun b => (⟨b,T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hne : ∀ b,∃ i,S i b≠0) (hAS : ∀ i b,A b (S i b)=T i b) :
    Continuous (complexLineMapTotal E F A) := by
  rw [continuous_iff_continuousAt]
  intro v0
  obtain ⟨i,hi⟩ := hne v0.1
  let e := trivializationAt ℂ E v0.1
  have hb : v0.1∈e.baseSet := mem_baseSet_trivializationAt ℂ E v0.1
  have heS : (⟨v0.1,S i v0.1⟩ : Bundle.TotalSpace ℂ E)∈e.source := e.mem_source.mpr hb
  have hev : v0∈e.source := e.mem_source.mpr hb
  have hcS := (e.continuousAt heS).comp (f:=fun v : Bundle.TotalSpace ℂ E => (⟨v.1,S i v.1⟩ : Bundle.TotalSpace ℂ E))
    ((hS i).continuousAt.comp (FiberBundle.continuous_proj ℂ E).continuousAt)
  have denom : (e ⟨v0.1,S i v0.1⟩).2≠0 := by
    let k := e.continuousLinearEquivAt ℂ v0.1 hb
    intro hn
    exact hi (k.injective (hn.trans (map_zero k).symm))
  have hc := (e.continuousAt hev).snd.div hcS.snd denom
  have ht : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,T i v.1⟩ : Bundle.TotalSpace ℂ F)) v0 :=
    (hT i).continuousAt.comp (FiberBundle.continuous_proj ℂ E).continuousAt
  have hh := (complexLineScale_continuous F).continuousAt.comp (hc.prodMk ht)
  apply hh.congr_of_eventuallyEq
  have hu := (FiberBundle.continuous_proj ℂ E).continuousAt.eventually (e.open_baseSet.mem_nhds hb)
  have hn := hcS.snd.eventually_ne denom
  filter_upwards [hu,hn] with v hv hvn
  have heq : v.2=((e v).2/(e ⟨v.1,S i v.1⟩).2) • S i v.1 := by
    let k := e.continuousLinearEquivAt ℂ v.1 hv
    apply k.injective
    change (e v).2=k (((e v).2/(e ⟨v.1,S i v.1⟩).2) • S i v.1)
    rw [map_smul]
    exact (div_mul_cancel₀ (e v).2 hvn).symm
  change (⟨v.1,A v.1 v.2⟩ : Bundle.TotalSpace ℂ F)=
    ⟨v.1,((e v).2/(e ⟨v.1,S i v.1⟩).2) • T i v.1⟩
  rw [heq,map_smul,hAS]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexLineMapTotal_continuous_of_pair
