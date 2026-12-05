import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- Along either genuine material straight line, the axial component
of the physical conjugate has zero ordinary derivative outside its core. -/
theorem true_material_axis_end_conjugate_has_zero_axial_derivative
    (s:PaperSurface)(K:Set s.carrier)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ, fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    (γ:ℝ→s.carrier)(m:Fin 3→ℝ)(line:∀u:ℝ,s.position (γ u)=u • m){t:ℝ}(outside:γ t∉K):
    HasDerivAt (fun u=>inner ℝ (coordinateToEuclidean m) (coordinateToEuclidean (Y (γ u)))) 0 t:=by
  let p:=fun z:ℂ=>γ z.re
  let A:=Complex.reCLM.smulRight m
  have sp:s.position ∘ p=A:=funext fun z=>line z.re
  have dx:DifferentiableAt ℝ (s.position ∘ p) (t:ℂ):=sp ▸ A.differentiableAt
  obtain ⟨dy,cross⟩:=law p (t:ℂ) outside dx
  have tang:fderiv ℝ (s.position ∘ p) (t:ℂ) 1=m:=by rw [sp,A.fderiv];change (1:ℝ) • m=m;rw [one_smul]
  let B:=(innerSL ℝ (coordinateToEuclidean m)).comp coordinateToEuclidean
  have comp:=((B.hasFDerivAt.comp (t:ℂ) dy.hasFDerivAt).comp_hasDerivAt t (show HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 t from Complex.ofRealCLM.hasDerivAt))
  have eq:B (fderiv ℝ (Y ∘ p) (t:ℂ) 1)=0:=by
    change inner ℝ (coordinateToEuclidean m) (coordinateToEuclidean (fderiv ℝ (Y ∘ p) (t:ℂ) 1))=0
    rw [disk_cartesian_inner,cross,tang,dotProduct_neg,dot_cross_self,neg_zero]
  change HasDerivAt (fun u=>inner ℝ (coordinateToEuclidean m) (coordinateToEuclidean (Y (γ u))))
    (B (fderiv ℝ (Y ∘ p) (t:ℂ) 1)) t at comp
  rwa [eq] at comp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_material_axis_end_conjugate_has_zero_axial_derivative

