import TwoAxisHelicoid.PaperSpinMarkedJacobian
import TwoAxisHelicoid.PaperSmoothPlanarRealTangent
import TwoAxisHelicoid.PaperCotangentBiholomorphicPullback

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
open scoped SmoothPlanarSpin
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinMarkFrame (p y:Y) : ℂ := (trivializationAt ℂ (TangentSpace 𝓘(ℂ) :Y→Type) p).symmL ℂ y 1
def spinMarkCoframe (p y:Y) : ℂ := (trivializationAt ℂ (TangentSpace 𝓘(ℂ) :Y→Type) p).continuousLinearMapAt ℂ y (1:ℂ)

theorem spinMark_line_scalar (L:ℂ→L[ℂ]ℂ) (z:ℂ) : L z=L 1*z := by
  have h:=L.map_smul z (1:ℂ)
  simpa [smul_eq_mul,mul_comm] using h

theorem spinMark_real_read {p y:Y} (hy:y∈(chartAt ℂ p).source) (z:ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) p).continuousLinearMapAt ℝ y z=spinMarkCoframe p y*z := by
  let e:=trivializationAt ℂ (TangentSpace 𝓘(ℂ) :Y→Type) p
  let r:=trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) p
  have he:y∈e.baseSet:=hy
  have hr:y∈r.baseSet:=hy
  exact (r.continuousLinearMapAt_apply_of_mem ℝ hr z).trans ((SmoothPlanarSpin.surface_tangent_real_complex_change hy z).trans
    ((e.continuousLinearMapAt_apply_of_mem ℂ he z).symm.trans (spinMark_line_scalar (e.continuousLinearMapAt ℂ y) z)))

theorem spinMark_frame_inverse {p y:Y} (hy:y∈(chartAt ℂ p).source) : spinMarkCoframe p y*spinMarkFrame p y=1 := by
  let e:=trivializationAt ℂ (TangentSpace 𝓘(ℂ) :Y→Type) p
  have he:y∈e.baseSet:=hy
  let z:=spinMarkFrame p y
  have f : z=e.symm y 1:=e.symmL_apply he _
  have h: (e.continuousLinearMapAt ℂ y) z=1 :=
    (e.continuousLinearMapAt_apply_of_mem ℂ he z).trans (by rw [f,e.apply_mk_symm he])
  exact (spinMark_line_scalar (e.continuousLinearMapAt ℂ y) z).symm.trans h

theorem spinMark_real_write {p y:Y} (hy:y∈(chartAt ℂ p).source) (z:ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) p).symmL ℝ y z=spinMarkFrame p y*z := by
  let r:=trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) p
  have hr:y∈r.baseSet:=hy
  have h : r.continuousLinearMapAt ℝ y (r.symmL ℝ y z)=z := by
    rw [r.continuousLinearMapAt_apply_of_mem ℝ hr,r.symmL_apply hr,r.apply_mk_symm hr]
  change (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) p).continuousLinearMapAt ℝ y (r.symmL ℝ y z)=z at h
  have hh := spinMark_real_read hy (show ℂ from r.symmL ℝ y z)
  have h' := hh.symm.trans h
  have inv:=spinMark_frame_inverse hy
  change (show ℂ from r.symmL ℝ y z)=_
  linear_combination (norm:=ring) spinMarkFrame p y*h'-(show ℂ from r.symmL ℝ y z)*inv

theorem spinMark_cotangent_coordinate (p y:Y) (η:SurfaceCanonicalFiber y) :
    (trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) p (⟨y,η⟩:SurfaceCotangentTotal (Y:=Y))).2 1 =
      η (spinMarkFrame p y) := by
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ y (η (spinMarkFrame p y))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization];rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_real_write
#print axioms TwoAxisHelicoid.Paper.spinMark_cotangent_coordinate
