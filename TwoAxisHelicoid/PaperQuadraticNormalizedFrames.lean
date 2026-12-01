import TwoAxisHelicoid.PaperQuadraticLocalFrames
import TwoAxisHelicoid.PaperLocalQuadraticRoot

/-! The local normalization used in Definition8.1(3), on an arbitrary
ordinary complex line bundle. No analytic structure on the source bundle
is assumed. The normalized frame is constructed from the continuous
nondegenerate quadratic map, in the original total-space topology. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {B : Type*} [TopologicalSpace B]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
variable (μ : ∀ b,E b → K b)
  (hμ : Continuous (fun v : Bundle.TotalSpace ℂ E =>
    (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

omit [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem bundleUnitFrame_continuousAt (q b : B)
    (hb : b∈(trivializationAt ℂ E q).baseSet) :
    ContinuousAt (fun y => (⟨y,bundleUnitFrame E q y⟩ : Bundle.TotalSpace ℂ E)) b := by
  let e:=trivializationAt ℂ E q
  have hs:=e.continuousOn_symm.continuousAt
    ((e.open_baseSet.prod isOpen_univ).mem_nhds (show (b,(1:ℂ))∈e.baseSet×ˢ (univ:Set ℂ) from ⟨hb,mem_univ _⟩))
  exact hs.comp (f:=fun y:B=>(y,(1:ℂ))) (continuousAt_id.prodMk continuousAt_const)

omit [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E]
  [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)] [VectorBundle ℂ W K] in
include hμ in
theorem quadraticLocalFrameCoefficient_continuousAt (q b : B)
    (he : b∈(trivializationAt ℂ E q).baseSet)
    (hk : b∈(trivializationAt W K q).baseSet) :
    ContinuousAt (quadraticLocalFrameCoefficient eW E K μ q) b := by
  let k:=trivializationAt W K q
  have hm:=hμ.continuousAt.comp (bundleUnitFrame_continuousAt E q b he)
  exact eW.continuousAt.comp ((k.continuousAt (k.mem_source.mpr hk)).comp hm).snd

include hμ hhom hsurj in
/-- Around every point the original line bundle has a continuous nonzero
frame whose actual square is the chosen unit frame of the target line. -/
theorem quadratic_local_normalized_frame (q : B) :
    ∃ U : Set B,q∈U ∧ IsOpen U ∧
      U⊆(trivializationAt ℂ E q).baseSet ∩ (trivializationAt W K q).baseSet ∧
      ∃ r : ∀ b,E b,∀ b∈U,
        ContinuousAt (fun y => (⟨y,r y⟩ : Bundle.TotalSpace ℂ E)) b ∧ r b≠0 ∧
        μ b (r b)=(trivializationAt W K q).symm b (eW.symm 1) := by
  let e:=trivializationAt ℂ E q
  let k:=trivializationAt W K q
  let c:=quadraticLocalFrameCoefficient eW E K μ q
  let V:=e.baseSet∩k.baseSet
  have hV:IsOpen V:=e.open_baseSet.inter k.open_baseSet
  have qV:q∈V:=⟨mem_baseSet_trivializationAt ℂ E q,mem_baseSet_trivializationAt W K q⟩
  have nc (b:B) (hb:b∈V):c b≠0:=
    quadraticLocalFrameCoefficient_nonzero eW E K μ hhom hsurj q b hb.1 hb.2
  have cc (b:B) (hb:b∈V):ContinuousAt c b:=
    quadraticLocalFrameCoefficient_continuousAt eW E K μ hμ q b hb.1 hb.2
  let ratio:=fun b:B=>c q/c b
  have cr:ContinuousOn ratio V:=fun b hb=>(continuousAt_const.div (cc b hb) (nc b hb)).continuousWithinAt
  let U:=V∩ratio ⁻¹' Complex.slitPlane
  have openU:IsOpen U:=cr.isOpen_inter_preimage hV Complex.isOpen_slitPlane
  have qU:q∈U:=by
    refine ⟨qV,?_⟩
    change c q/c q∈Complex.slitPlane
    rw [div_self (nc q qV)]
    exact Or.inl (by norm_num)
  let a:=fun b:B=>Complex.sqrt ((c q)⁻¹)*Complex.sqrt (ratio b)
  have ca (b:B) (hb:b∈U):ContinuousAt a b:=by
    apply continuousAt_const.mul
    exact (Complex.continuousOn_sqrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds hb.2)).comp
      (continuousAt_const.div (cc b hb.1) (nc b hb.1))
  have square (b:B) (hb:b∈U):(a b)^2*c b=1:=by
    change (Complex.sqrt ((c q)⁻¹)*Complex.sqrt (c q/c b))^2*c b=1
    rw [mul_pow,complex_sqrt_square,complex_sqrt_square]
    field_simp [nc q qV,nc b hb.1]
  let r:=fun b:B=>a b • bundleUnitFrame E q b
  refine ⟨U,qU,openU,fun _ hb=>hb.1,r,?_⟩
  intro b hb
  have ne:a b≠0:=by
    intro h
    have hsq:=square b hb
    rw [h,zero_pow (by norm_num),zero_mul] at hsq
    exact zero_ne_one hsq
  refine ⟨(complexLineScale_continuous E).continuousAt.comp
    ((ca b hb).prodMk (bundleUnitFrame_continuousAt E q b hb.1.1)),
    smul_ne_zero ne (bundleUnitFrame_nonzero E q b hb.1.1),?_⟩
  let A:=k.continuousLinearEquivAt ℂ b hb.1.2
  apply A.injective
  apply eW.injective
  change eW (A (μ b (a b • bundleUnitFrame E q b)))=eW (A (A.symm (eW.symm 1)))
  rw [A.apply_symm_apply,eW.apply_symm_apply]
  rw [hhom,map_smul,map_smul]
  exact square b hb

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_local_normalized_frame
