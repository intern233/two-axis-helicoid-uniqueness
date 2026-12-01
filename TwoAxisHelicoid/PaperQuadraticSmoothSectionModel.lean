import TwoAxisHelicoid.PaperQuadraticNormalizedFrames
import TwoAxisHelicoid.PaperContinuousSmoothSquare

/-! A continuous nonzero local section of an ordinary smooth quadratic
line bundle is smooth if its actual square is smooth. The target is an
arbitrary genuine smooth line bundle, including the cotangent bundle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {B:Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] (eW:W ≃L[ℂ] ℂ)
variable (E K:B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)]
  [∀ b,Module ℂ (K b)] [∀ b,Module ℝ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K]
  [VectorBundle ℂ W K] [VectorBundle ℝ W K] [ContMDiffVectorBundle ∞ W K 𝓘(ℝ,ℂ)]
variable (μ:∀ b,E b → K b)
  (hμ:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,W)) ∞
    (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K)))
  (hom:∀ b (a:ℂ) (v:E b),μ b (a • v)=a^2 • μ b v)
  (surj:∀ b,Function.Surjective (μ b))

omit [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem bundleUnitFrame_smooth (q b:B) (hb:b∈(trivializationAt ℂ E q).baseSet) :
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun y=>(⟨y,bundleUnitFrame E q y⟩:Bundle.TotalSpace ℂ E)) b := by
  let e:=trivializationAt ℂ E q
  have h:=(e.contMDiffOn_symm (IB:=𝓘(ℝ,ℂ)) (n:=∞)).contMDiffAt
    (e.open_target.mem_nhds (show (b,(1:ℂ))∈e.target from e.mem_target.mpr hb))
  apply (h.comp b (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hb] with y hy
  exact e.mk_symm hy 1

include eW hμ hom surj in
theorem quadraticModel_nonzero_section_smooth
    (S:∀ b,E b) (q:B)
    (hc:ContinuousAt (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) q) (hne:S q≠0)
    (hs:ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,W)) ∞
      (fun b=>(⟨b,μ b (S b)⟩:Bundle.TotalSpace W K)) q) :
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) q := by
  let C:W →L[ℝ] ℂ:=eW.toContinuousLinearMap.restrictScalars ℝ
  let e:=trivializationAt ℂ E q
  let k:=trivializationAt W K q
  have he:q∈e.baseSet:=mem_baseSet_trivializationAt ℂ E q
  have hk:q∈k.baseSet:=mem_baseSet_trivializationAt W K q
  let f:=fun b=>(e ⟨b,S b⟩).2
  let c:=quadraticLocalFrameCoefficient eW E K μ q
  let g:=fun b=>eW (k ⟨b,μ b (S b)⟩).2
  have cs:ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c q:=by
    have hm:=(hμ ⟨q,bundleUnitFrame E q q⟩).comp q (bundleUnitFrame_smooth E q q he)
    exact C.contDiff.contMDiff.contMDiffAt.comp q
      (((k.contMDiffOn (IB:=𝓘(ℝ,ℂ)) (n:=∞)).contMDiffAt
        (k.open_source.mem_nhds (k.mem_source.mpr hk))).comp q hm).snd
  have gs:ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ g q:=
    C.contDiff.contMDiff.contMDiffAt.comp q
      (((k.contMDiffOn (IB:=𝓘(ℝ,ℂ)) (n:=∞)).contMDiffAt
        (k.open_source.mem_nhds (k.mem_source.mpr hk))).comp q hs).snd
  have cn:c q≠0:=quadraticLocalFrameCoefficient_nonzero eW E K μ hom surj q q he hk
  have fc:ContinuousAt f q:=((e.continuousAt (e.mem_source.mpr he)).comp hc).snd
  have fn:f q≠0:=by
    let A:=e.continuousLinearEquivAt ℂ q he
    exact fun h=>hne (A.injective (h.trans (map_zero A).symm))
  have fs:ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f q:=by
    apply continuous_square_contMDiffAt 𝓘(ℝ,ℂ) fc fn
    have hd:ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 / z.2) (g q,c q):=
      by simpa only [div_eq_mul_inv] using
        (contDiffAt_fst.mul (contDiffAt_snd.inv cn) :
          ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2⁻¹) (g q,c q))
    apply (hd.contMDiffAt.comp q (gs.prodMk_space cs)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he,k.open_baseSet.mem_nhds hk,
      cs.continuousAt.eventually_ne cn] with b hbE hbK hbC
    apply (eq_div_iff hbC).mpr
    exact (quadraticLocalFrameCoefficient_factor eW E K μ hom q b hbE hbK (S b)).symm
  rw [e.contMDiffAt_iff (e.mem_source.mpr he)]
  exact ⟨contMDiffAt_id,fs⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticModel_nonzero_section_smooth
