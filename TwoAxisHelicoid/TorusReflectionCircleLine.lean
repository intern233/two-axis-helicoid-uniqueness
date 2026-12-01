import TwoAxisHelicoid.TorusReflectionLift
import TwoAxisHelicoid.CoveringCircleLocalSheet
import TwoAxisHelicoid.CoveringReflectionChart
import TwoAxisHelicoid.PlaneReflectionFixedLine

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex
open scoped ComplexConjugate

/-- The lift of a genuine torus reflection has exactly one genuine
fixed line. The local reflection is required at only one ordinary point
of the actual circle, and every covering/local-sheet assertion is derived. -/
theorem torus_reflection_circle_has_unique_fixed_plane_line
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L) (embedded : IsEmbedding u)
    (ξ : ℝ → ℂ) (closed : IsClosedEmbedding ξ)
    (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (f : PeriodTorus L ≃ₜ PeriodTorus L) (involutive : Involutive f)
    (fixed : ∀ q, f q=q ↔ q∈range u)
    (q : PeriodTorus L) (onCircle : q∈range u)
    (e : OpenPartialHomeomorph (PeriodTorus L) ℂ) (source : q∈e.source) (center : e q=0)
    (reflection : ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q)) :
    ∃ G : ℂ ≃ₜ ℂ, Involutive G ∧
      (∀ z, periodTorusProjection L (G z)=f (periodTorusProjection L z)) ∧
      ∀ z, G z=z ↔ z∈range ξ := by
  have fixedCircle (t : ℝ) : f (periodTorusProjection L (ξ t))=periodTorusProjection L (ξ t) := by
    rw [projection]
    exact (fixed _).mpr (mem_range_self _)
  obtain ⟨G,square,basepoint,lift⟩ := torus_involution_fixed_point_has_involutive_plane_lift
    L f involutive (ξ 0) (fixedCircle 0)
  have pointwise : ∀ t, G (ξ t)=ξ t := involutive_plane_lift_fixes_lifted_circle
    L f G G.continuous lift ξ closed.continuous fixedCircle 0 basepoint
  obtain ⟨c,atC⟩ := onCircle
  obtain ⟨r,atR⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) c
  have projectionR : periodTorusProjection L (ξ r)=q :=
    (projection r).trans ((congrArg u atR).trans atC)
  obtain ⟨V,openV,present,exhaustive⟩ := covering_lifted_circle_locally_exhausts_preimage
    (periodTorusProjection L) (periodTorusProjection_isCoveringMap L) u embedded ξ closed.continuous projection r
  obtain ⟨d,inSource,atZero,localReflection⟩ := covering_reflection_chart
    (periodTorusProjection L) (periodTorusProjection_isCoveringMap L) f G lift (ξ r) e
    (projectionR.symm ▸ source) (by rw [projectionR]; exact center) reflection
  refine ⟨G,square,lift,plane_reflection_fixed_set_is_actual_line G square ξ closed pointwise
    r d inSource atZero localReflection V openV present ?_⟩
  intro z hz fixedZ
  apply exhaustive z hz
  apply (fixed _).mp
  rw [← lift,fixedZ]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_reflection_circle_has_unique_fixed_plane_line
