import TwoAxisHelicoid.PaperQuadraticLocalFrames

/-! A continuous fiberwise complex-linear map intertwining genuine
holomorphic quadratic line maps is holomorphic in the original atlases.
Named bundle instances allow this theorem to compare two atlases on
exactly the same fibers and total-space topology. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {B:Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (eW:W ≃L[ℂ] ℂ)
variable (E F K:B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE:FiberBundle ℂ E]
  [vbE:VectorBundle ℂ ℂ E] [haE:ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [fbF:FiberBundle ℂ F]
  [vbF:VectorBundle ℂ ℂ F] [haF:ContMDiffVectorBundle ω ℂ F 𝓘(ℂ)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]
variable (μ:∀ b,E b → K b) (ν:∀ b,F b → K b)
  (hμ:ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
    (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K)))
  (hν:ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
    (fun v:Bundle.TotalSpace ℂ F=>(⟨v.1,ν v.1 v.2⟩:Bundle.TotalSpace W K)))
  (homν:∀ b (a:ℂ) (v:F b),ν b (a • v)=a^2 • ν b v)
  (surjν:∀ b,Function.Surjective (ν b))

include eW hμ hν homν surjν in
theorem quadratic_bundle_linear_map_holomorphic
    (A:∀ b,E b →ₗ[ℂ] F b)
    (continuous:Continuous (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,A v.1 v.2⟩:Bundle.TotalSpace ℂ F)))
    (square:∀ b v,ν b (A b v)=μ b v) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,A v.1 v.2⟩:Bundle.TotalSpace ℂ F)) := by
  intro x
  let b:=x.1
  let e:=trivializationAt ℂ E b
  let f:=trivializationAt ℂ F b
  have he:b∈e.baseSet:=mem_baseSet_trivializationAt ℂ E b
  have hf:b∈f.baseSet:=mem_baseSet_trivializationAt ℂ F b
  let s:=bundleUnitFrame E b
  let t:=fun y=>A y (s y)
  have hs (y:B) (hy:y∈e.baseSet):
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun z=>(⟨z,s z⟩:Bundle.TotalSpace ℂ E)) y:=bundleUnitFrame_holomorphic E b y hy
  have ht:ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y=>(⟨y,t y⟩:Bundle.TotalSpace ℂ F)) b:=by
    apply (quadraticModel_section_holomorphic_iff eW F K ν hν homν surjν t b ?_).mpr
    · have eq:(fun y=>(⟨y,ν y (t y)⟩:Bundle.TotalSpace W K))=
          fun y=>(⟨y,μ y (s y)⟩:Bundle.TotalSpace W K):=by
        funext y
        rw [square]
      rw [eq]
      exact (hμ ⟨b,s b⟩).comp b (hs b he)
    · filter_upwards [e.open_baseSet.mem_nhds he] with y hy
      exact continuous.continuousAt.comp (hs y hy).continuousAt
  have hc:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun y=>(f ⟨y,t y⟩).2) b:=
    (((f.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      (f.open_source.mem_nhds (f.mem_source.mpr hf))).comp b ht).snd
  rw [f.contMDiffAt_iff (f.mem_source.mpr hf)]
  refine ⟨(Bundle.contMDiff_proj E).contMDiffAt,?_⟩
  have hp:= (Bundle.contMDiff_proj E (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt (x:=x)
  have hv:=((e.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (e.open_source.mem_nhds (e.mem_source.mpr he))).snd
  apply (hv.mul (hc.comp x hp)).congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj ℂ E).continuousAt.eventually
    (e.open_baseSet.mem_nhds he),(FiberBundle.continuous_proj ℂ E).continuousAt.eventually
    (f.open_baseSet.mem_nhds hf)] with v hve hvf
  have rep:(e v).2 • s v.1=v.2:=by
    let L:=e.continuousLinearEquivAt ℂ v.1 hve
    apply L.injective
    rw [map_smul]
    change (e v).2*L (L.symm 1)=L v.2
    rw [L.apply_symm_apply,mul_one]
    rfl
  have eq:A v.1 v.2=(e v).2 • t v.1:=by
    calc A v.1 v.2=A v.1 ((e v).2 • s v.1):=congrArg (A v.1) rep.symm
         _=_:=(A v.1).map_smul _ _
  rw [eq,(f.linear ℂ hvf).map_smul]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_bundle_linear_map_holomorphic
