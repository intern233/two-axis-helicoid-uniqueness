import TwoAxisHelicoid.PaperSpinMarkedTangentFrames
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
open scoped SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (f:Y→Z)

def spinMarkDerivative (y:Y) : ℂ→L[ℝ]ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f y

def spinMarkLocalDerivative (p y:Y) : ℂ→L[ℝ]ℂ :=
  inTangentCoordinates 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) id f (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f) p y

theorem spinMark_local_derivative (p y:Y) (dy:y∈(chartAt ℂ p).source) (dz:f y∈(chartAt ℂ (f p)).source) (w:ℂ) :
    spinMarkLocalDerivative f p y w=spinMarkCoframe (f p) (f y)*(spinMarkDerivative f y (spinMarkFrame p y*w)) := by
  have input:=spinMark_real_write dy w
  have output:=spinMark_real_read dz (spinMarkDerivative f y (spinMarkFrame p y*w))
  dsimp only [spinMarkLocalDerivative,inTangentCoordinates,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,id_eq]
  change (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Z→Type) (f p)).continuousLinearMapAt ℝ (f y)
    (spinMarkDerivative f y ((trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) p).symmL ℝ y w))=_
  rw [input];exact output

def spinMarkCotangentPull (y:Y) (η:SurfaceCanonicalFiber (f y)) : SurfaceCanonicalFiber y :=
  η.comp (spinMarkPart (spinMarkDerivative f y))

theorem spinMark_pull_coordinate (p y:Y) (dy:y∈(chartAt ℂ p).source) (dz:f y∈(chartAt ℂ (f p)).source)
    (η:SurfaceCanonicalFiber (f y)) :
    (trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) p ⟨y,spinMarkCotangentPull f y η⟩).2 1 =
      (trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Z)) (f p) ⟨f y,η⟩).2 1 * spinMarkDz (spinMarkLocalDerivative f p y) := by
  rw [spinMark_cotangent_coordinate,spinMark_cotangent_coordinate]
  have gauge:=(spinMark_chart_change (spinMark_local_derivative f p y dy dz)).1
  rw [gauge]
  change η (spinMarkDz (spinMarkDerivative f y)*spinMarkFrame p y)=_
  have scalar (v:ℂ) : η v=v*η (1:ℂ) := (spinMark_line_scalar η v).trans (mul_comm ..)
  rw [scalar,scalar (spinMarkFrame (f p) (f y))]
  linear_combination (norm:=ring) -(spinMarkFrame p y*spinMarkDz (spinMarkDerivative f y)*η (1:ℂ)) * spinMark_frame_inverse dz

theorem spinMark_local_derivative_smooth (hf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f) (p:Y) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun y=>spinMarkDz (spinMarkLocalDerivative f p y)) p :=
  spinMarkPart_smooth.contMDiff.contMDiffAt.comp p ((hf p).mfderiv_const (by simp : ∞+1≤∞))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_pull_coordinate
#print axioms TwoAxisHelicoid.Paper.spinMark_local_derivative_smooth
