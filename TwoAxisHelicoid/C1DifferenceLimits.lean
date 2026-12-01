import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.UniformConvergence

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- Separate local C1 convergence on two patches yields actual C1
convergence of their ambient position difference on the product patch. -/
theorem locally_uniform_derivative_difference
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {f g : E → F} {u v : ι → E → F} {U V : Set E}
    (df : ∀ x∈U,DifferentiableAt ℝ f x) (dg : ∀ x∈V,DifferentiableAt ℝ g x)
    (du : ∀ i x,x∈U → DifferentiableAt ℝ (u i) x)
    (dv : ∀ i x,x∈V → DifferentiableAt ℝ (v i) x)
    (cu : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ f) l U)
    (cv : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (v i)) (fderiv ℝ g) l V) :
    TendstoLocallyUniformlyOn
      (fun i => fderiv ℝ (fun z:E×E => u i z.1-v i z.2))
      (fderiv ℝ (fun z:E×E => f z.1-g z.2)) l (U×ˢV) := by
  let A : (E→L[ℝ] F) →L[ℝ] ((E×E)→L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ (E×E) E F).flip (ContinuousLinearMap.fst ℝ E E)
  let B : (E→L[ℝ] F) →L[ℝ] ((E×E)→L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ (E×E) E F).flip (ContinuousLinearMap.snd ℝ E E)
  let L : ((E→L[ℝ] F)×(E→L[ℝ] F)) →L[ℝ] ((E×E)→L[ℝ] F) :=
    A.comp (ContinuousLinearMap.fst ℝ _ _)-B.comp (ContinuousLinearMap.snd ℝ _ _)
  have first := cu.comp (t:=U×ˢV) Prod.fst (fun _ hx => hx.1) continuous_fst.continuousOn
  have second := cv.comp (t:=U×ˢV) Prod.snd (fun _ hx => hx.2) continuous_snd.continuousOn
  have conv := L.uniformContinuous.comp_tendstoLocallyUniformlyOn (first.prodMk second)
  have derivative (p q : E → F) (x:E×E)
      (dp : DifferentiableAt ℝ p x.1) (dq : DifferentiableAt ℝ q x.2) :
      L (fderiv ℝ p x.1,fderiv ℝ q x.2)=
        fderiv ℝ (fun z:E×E => p z.1-q z.2) x := by
    exact ((dp.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).sub
      (dq.hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ E E).hasFDerivAt)).fderiv.symm
  exact (conv.congr (fun i x hx => derivative (u i) (v i) x (du i _ hx.1) (dv i _ hx.2))).congr_right
    (fun x hx => derivative f g x (df _ hx.1) (dg _ hx.2))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.locally_uniform_derivative_difference
