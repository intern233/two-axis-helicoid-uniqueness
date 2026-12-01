import TwoAxisHelicoid.PaperQuadraticSmoothSectionModel

/-! A continuous fiberwise complex-linear map intertwining genuine
smooth quadratic line maps is smooth in the original atlases.
Named bundle instances allow this theorem to compare two atlases on
exactly the same fibers and total-space topology. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {B:Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (eW:W ≃L[ℂ] ℂ)
variable (E F K:B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE:FiberBundle ℂ E]
  [vbE:VectorBundle ℂ ℂ E] [vrE:VectorBundle ℝ ℂ E] [haE:ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)] [∀ b,Module ℝ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [fbF:FiberBundle ℂ F]
  [vbF:VectorBundle ℂ ℂ F] [vrF:VectorBundle ℝ ℂ F] [haF:ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)] [∀ b,Module ℝ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K] [VectorBundle ℝ W K]
  [ContMDiffVectorBundle ∞ W K 𝓘(ℝ,ℂ)]
variable (μ:∀ b,E b → K b) (ν:∀ b,F b → K b)
  (hμ:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,W)) ∞
    (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K)))
  (hν:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,W)) ∞
    (fun v:Bundle.TotalSpace ℂ F=>(⟨v.1,ν v.1 v.2⟩:Bundle.TotalSpace W K)))
  (homμ:∀ b (a:ℂ) (v:E b),μ b (a • v)=a^2 • μ b v)
  (surjμ:∀ b,Function.Surjective (μ b))
  (homν:∀ b (a:ℂ) (v:F b),ν b (a • v)=a^2 • ν b v)
  (surjν:∀ b,Function.Surjective (ν b))

include eW hμ hν homμ surjμ homν surjν in
theorem quadratic_bundle_linear_map_smooth
    (A:∀ b,E b →ₗ[ℂ] F b)
    (continuous:Continuous (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,A v.1 v.2⟩:Bundle.TotalSpace ℂ F)))
    (square:∀ b v,ν b (A b v)=μ b v) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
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
      ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (fun z=>(⟨z,s z⟩:Bundle.TotalSpace ℂ E)) y:=bundleUnitFrame_smooth E b y hy
  have ht:ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun y=>(⟨y,t y⟩:Bundle.TotalSpace ℂ F)) b:=by
    apply quadraticModel_nonzero_section_smooth eW F K ν hν homν surjν t b
    · exact continuous.continuousAt.comp (hs b he).continuousAt
    · have hn:μ b (s b)≠0:=quadraticModelFiber_ne_zero eW E K μ homμ surjμ b
        (bundleUnitFrame_nonzero E b b he)
      have hz:ν b (0:F b)=0:=by simpa using homν b 0 (0:F b)
      intro ht
      apply hn
      rw [← square b (s b)]
      change ν b (t b)=0
      rw [ht,hz]
    · have eq:(fun y=>(⟨y,ν y (t y)⟩:Bundle.TotalSpace W K))=
          fun y=>(⟨y,μ y (s y)⟩:Bundle.TotalSpace W K):=by
        funext y
        rw [square]
      rw [eq]
      exact (hμ ⟨b,s b⟩).comp b (hs b he)
  have hc:ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
      (fun y=>(f ⟨y,t y⟩).2) b:=
    (((f.contMDiffOn (IB:=𝓘(ℝ,ℂ)) (n:=∞)).contMDiffAt
      (f.open_source.mem_nhds (f.mem_source.mpr hf))).comp b ht).snd
  rw [f.contMDiffAt_iff (f.mem_source.mpr hf)]
  refine ⟨(Bundle.contMDiff_proj E).contMDiffAt,?_⟩
  have hp:= (Bundle.contMDiff_proj E (IB:=𝓘(ℝ,ℂ)) (n:=∞)).contMDiffAt (x:=x)
  have hv:=((e.contMDiffOn (IB:=𝓘(ℝ,ℂ)) (n:=∞)).contMDiffAt
    (e.open_source.mem_nhds (e.mem_source.mpr he))).snd
  have hm:ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2):=contDiff_fst.mul contDiff_snd
  apply (hm.contMDiff.contMDiffAt.comp x (hv.prodMk_space (hc.comp x hp))).congr_of_eventuallyEq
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
#print axioms TwoAxisHelicoid.Paper.quadratic_bundle_linear_map_smooth
