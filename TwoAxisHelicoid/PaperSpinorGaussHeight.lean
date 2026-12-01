import TwoAxisHelicoid.PaperGeneralSpinorHolomorphic
import TwoAxisHelicoid.GaussMultiplierContinuation

/-! The factor 1/4 in Lemma8.3(3) for an actual cotangent-valued
spinor pair. It is derived from the literal partial-X convention. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E : Y → Type*) [∀ b,AddCommGroup (E b)]
variable (μ : ∀ b,E b → SurfaceCanonicalFiber b)

theorem cotangent_spin_second_gauss_height (b : Y) (S : Fin 2 → E b)
    (v : ℂ) (p : Fin 3 → ℂ) (hp : ComplexNull p) (hheight : p 2≠0)
    (hform : ∀ j,(cotangentPairForm E μ b S j) v=p j/2) :
    (μ b (S 1)) v=nullGauss p*p 2/4 := by
  have h := (cotangentPairForm_square_components E μ b S).2
  have h' := congrArg (fun f : ℂ →L[ℂ] ℂ=>f v) h
  change (μ b (S 1)) v=(-1/2:ℂ)*
    ((cotangentPairForm E μ b S 0) v+I*(cotangentPairForm E μ b S 1) v) at h'
  rw [hform 0,hform 1] at h'
  rw [h',(nullGauss_mul_height hp hheight).1]
  unfold nullHorizontalPlus
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cotangent_spin_second_gauss_height
