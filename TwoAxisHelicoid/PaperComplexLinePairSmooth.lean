import TwoAxisHelicoid.PaperComplexLinePairContinuity
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Smooth generating pairs detect smoothness of an actual complex-linear
bundle map. Both source and target retain their GIVEN vector-bundle atlases. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {B V H : Type*} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [ChartedSpace H B] (I : ModelWithCorners ℝ V H)
variable (E F : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E I]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F]
  [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F I]

omit [∀ b,IsScalarTower ℝ ℂ (E b)] [∀ b,IsScalarTower ℝ ℂ (F b)] in
theorem complexLineMapTotal_smooth_of_pair (A : ∀ b,E b →ₗ[ℂ] F b)
    (S : Fin 2 → ∀ b,E b) (T : Fin 2 → ∀ b,F b)
    (hS : ∀ i,ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞ (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,ContMDiff I (I.prod 𝓘(ℝ,ℂ)) ∞ (fun b => (⟨b,T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hne : ∀ b,∃ i,S i b≠0) (hAS : ∀ i b,A b (S i b)=T i b) :
    ContMDiff (I.prod 𝓘(ℝ,ℂ)) (I.prod 𝓘(ℝ,ℂ)) ∞ (complexLineMapTotal E F A) := by
  intro v0
  obtain ⟨i,hi⟩ := hne v0.1
  let e := trivializationAt ℂ E v0.1
  let f := trivializationAt ℂ F v0.1
  have hb : v0.1∈e.baseSet := mem_baseSet_trivializationAt ℂ E v0.1
  have hf : v0.1∈f.baseSet := mem_baseSet_trivializationAt ℂ F v0.1
  have heS : (⟨v0.1,S i v0.1⟩ : Bundle.TotalSpace ℂ E)∈e.source := e.mem_source.mpr hb
  have heT : (⟨v0.1,T i v0.1⟩ : Bundle.TotalSpace ℂ F)∈f.source := f.mem_source.mpr hf
  have hev : v0∈e.source := e.mem_source.mpr hb
  have proj := Bundle.contMDiff_proj (F:=ℂ) (E:=E) (IB:=I) (n:=∞) v0
  have hS' := (hS i v0.1).comp v0 proj
  have hT' := (hT i v0.1).comp v0 proj
  have hcS := ((e.contMDiffOn (IB:=I) (n:=∞)).contMDiffAt (e.open_source.mem_nhds heS)).comp v0 hS'
  have hcT := ((f.contMDiffOn (IB:=I) (n:=∞)).contMDiffAt (f.open_source.mem_nhds heT)).comp v0 hT'
  have hcv := ((e.contMDiffOn (IB:=I) (n:=∞)).contMDiffAt (e.open_source.mem_nhds hev)).snd
  have denom : (e ⟨v0.1,S i v0.1⟩).2≠0 := by
    let k := e.continuousLinearEquivAt ℂ v0.1 hb
    intro hn
    exact hi (k.injective (hn.trans (map_zero k).symm))
  have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1/z.2)
      ((e v0).2,(e ⟨v0.1,S i v0.1⟩).2) :=
    (contDiffAt_fst.div contDiffAt_snd denom : ContDiffAt ℂ ∞ _ _).restrict_scalars ℝ
  have hc := hdiv.contMDiffAt.comp v0 (hcv.prodMk_space hcS.snd)
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1*z.2) := contDiff_fst.mul contDiff_snd
  have hh := hmul.contMDiff.contMDiffAt.comp v0 (hc.prodMk_space hcT.snd)
  have hsource : complexLineMapTotal E F A v0∈f.source := f.mem_source.mpr hf
  rw [f.contMDiffAt_iff hsource]
  refine ⟨proj,?_⟩
  apply hh.congr_of_eventuallyEq
  have hu := proj.continuousAt.eventually (e.open_baseSet.mem_nhds hb)
  have hv := proj.continuousAt.eventually (f.open_baseSet.mem_nhds hf)
  have hn := hcS.snd.continuousAt.eventually_ne denom
  filter_upwards [hu,hv,hn] with v hve hvf hvn
  have heq : v.2=((e v).2/(e ⟨v.1,S i v.1⟩).2) • S i v.1 := by
    let k := e.continuousLinearEquivAt ℂ v.1 hve
    apply k.injective
    change (e v).2=k (((e v).2/(e ⟨v.1,S i v.1⟩).2) • S i v.1)
    rw [map_smul]
    exact (div_mul_cancel₀ (e v).2 hvn).symm
  change (f ⟨v.1,A v.1 v.2⟩).2=
    ((e v).2/(e ⟨v.1,S i v.1⟩).2)*(f ⟨v.1,T i v.1⟩).2
  rw [heq,map_smul,hAS]
  exact (f.linear ℂ hvf).map_smul _ _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexLineMapTotal_smooth_of_pair
