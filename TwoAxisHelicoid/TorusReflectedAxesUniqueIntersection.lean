import TwoAxisHelicoid.ReflectionLineUniqueIntersection

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex
open scoped ComplexConjugate

theorem reflected_torus_axes_plane_lifts_intersect_once
    (L : PeriodPair) (u v : OrientationCircle → PeriodTorus L)
    (embeddedU : IsEmbedding u) (injectiveV : Injective v)
    (ξ η : ℝ → ℂ) (closedξ : IsClosedEmbedding ξ) (closedη : IsClosedEmbedding η)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (stepξ : ∀ t, ξ (t+1)=ξ t+a) (stepη : ∀ t, η (t+1)=η t+b)
    (independent : LinearIndependent ℝ ![a,b])
    (f : PeriodTorus L ≃ₜ PeriodTorus L) (involutive : Involutive f)
    (fixed : ∀ q, f q=q ↔ q∈range u)
    (k : OrientationCircle → OrientationCircle) (injectiveK : Injective k)
    (reverse : HasOrientationCircleDegree k (-1)) (equivariance : ∀ c, f (v c)=v (k c))
    (q : PeriodTorus L) (onCircle : q∈range u)
    (e : OpenPartialHomeomorph (PeriodTorus L) ℂ) (source : q∈e.source) (center : e q=0)
    (reflection : ∀ r∈e.source, f r∈e.source → e (f r)=conj (e r)) :
    ∃! z : ℂ, z∈range ξ ∧ z∈range η := by
  obtain ⟨G,_,lift,fixedLine⟩ := torus_reflection_circle_has_unique_fixed_plane_line
    L u embeddedU ξ closedξ pξ f involutive fixed q onCircle e source center reflection
  obtain ⟨r,t,meeting⟩ := independent_periodic_plane_curves_intersect
    ξ η closedξ.continuous closedη.continuous a b stepξ stepη independent
  have inAxis : η t∈range ξ := ⟨r,meeting⟩
  have unique := reflected_circle_plane_line_unique_intersection L f G G.continuous lift
    (range ξ) fixedLine v injectiveV k injectiveK reverse equivariance
    η closedη.continuous closedη.injective pη t inAxis
  refine ⟨η t,⟨inAxis,mem_range_self t⟩,?_⟩
  rintro z ⟨hx,s,hs⟩
  have parameter : s=t := (unique s).mp (hs.symm ▸ hx)
  exact hs.symm.trans (congrArg η parameter)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.reflected_torus_axes_plane_lifts_intersect_once
