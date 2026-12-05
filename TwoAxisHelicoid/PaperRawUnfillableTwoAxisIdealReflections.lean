import TwoAxisHelicoid.PaperRoundEndReflectionIdealHomeomorph
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperInducedSchwarz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff
/-- Failure of one-point filling for an original two-axis surface
gives a single positive-radius ideal circle on which both actual
physical half-turns have continuous involutive extensions. -/
theorem raw_unfillable_two_axis_surface_ideal_reflections
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    letI:=S
    ∃(d:OpenPartialHomeomorph M ℂ)(r R:ℝ),0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) ∧
      ∃(f g:M≃ₜM)(F G:RoundEndIdealCircle r ≃ₜ RoundEndIdealCircle r),
       (∀x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
       (∀x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
       Involutive f ∧ Involutive g ∧ Involutive F ∧ Involutive G ∧
       (∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (F p:ℂ))) ∧
       (∀p:RoundEndIdealCircle r,Tendsto (d ∘ g ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (G p:ℂ))) ∧
       (∀x,f (g x)=g (f x)):=by
  let _:=S
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,escape⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  obtain ⟨f,g,antiF,antiG,fi,gi,xAct,zAct,comm⟩:=paper_induced_schwarz hm hS normal.continuous normal.unit ax az
  obtain ⟨F,Fi,Fl⟩:=round_end_reflection_ideal_homeomorph d f antiF fi rp rr atlas core target atR escape
  obtain ⟨G,Gi,Gl⟩:=round_end_reflection_ideal_homeomorph d g antiG gi rp rr atlas core target atR escape
  exact ⟨d,r,R,rp,rr,atlas,core,target,atR,f,g,F,G,xAct,zAct,fi,gi,Fi,Gi,Fl,Gl,comm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_unfillable_two_axis_surface_ideal_reflections

