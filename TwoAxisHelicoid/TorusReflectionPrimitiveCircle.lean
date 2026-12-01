import TwoAxisHelicoid.TorusReflectionCircleLine
import TwoAxisHelicoid.TorusOrientationCircleLift
import TwoAxisHelicoid.ReflectionAxisPrimitivePeriod

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex
open scoped ComplexConjugate

theorem essential_reflection_circle_has_primitive_period
    (L : PeriodPair) (u : C(OrientationCircle,PeriodTorus L)) (embedded : IsEmbedding u)
    (noLift : ¬∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=u)
    (f : PeriodTorus L ≃ₜ PeriodTorus L) (involutive : Involutive f)
    (fixed : ∀ q, f q=q ↔ q∈range u)
    (q : PeriodTorus L) (onCircle : q∈range u)
    (e : OpenPartialHomeomorph (PeriodTorus L) ℂ) (source : q∈e.source) (center : e q=0)
    (reflection : ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q)) :
    ∃ ξ : ℝ → ℂ, IsClosedEmbedding ξ ∧
      (∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle)) ∧
      ∃ ω : ℂ, ω∈L.lattice ∧ ω≠0 ∧ (∀ t, ξ (t+1)=ξ t+ω) ∧
        ∀ k : ℤ, ∀ ν∈L.lattice, ω=(k : ℝ) • ν → k=1 ∨ k= -1 := by
  obtain ⟨ξ,closed,projection,ω,member,nonzero,period⟩ :=
    essential_orientation_circle_has_nonzero_period L u embedded noLift
  obtain ⟨G,_,lift,fixedLine⟩ := torus_reflection_circle_has_unique_fixed_plane_line
    L u embedded ξ closed projection f involutive fixed q onCircle e source center reflection
  obtain ⟨A,action⟩ := continuous_torus_lift_has_linear_period_action L L f G G.continuous lift
  have invariant : A ω=ω := by
    have eigen := torus_circle_equivariance_period_eigenvector L f G G.continuous lift A action
      u ξ closed.continuous projection ω member period id 1 orientationCircle_degree_id
      (fun c => (fixed _).mpr (mem_range_self c))
    simpa only [Int.cast_one,one_smul] using eigen
  exact ⟨ξ,closed,projection,ω,member,nonzero,period,
    reflection_axis_period_primitive L G A action u embedded.injective ξ projection
      ω nonzero period fixedLine invariant⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.essential_reflection_circle_has_primitive_period
