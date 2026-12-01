import TwoAxisHelicoid.QuantitativeNormalPlaneInverse
import TwoAxisHelicoid.HeightTangentProjection
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

namespace TwoAxisHelicoid
open Complex Set Metric Filter Function Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- A uniformly regular parameter disk whose tangent planes have small
height differentials contains an actual smooth graph over a specified
disk in the reference plane. The graph differential has physical norm
at most two. The parameter section is also smooth. No injectivity of the given parameter disk is assumed. -/
theorem quantitative_projected_immersion_section
    {X : ℂ → SurfaceEuclideanSpace} {a : ℂ} {R D r : ℝ}
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    (positiveR : 0<R) (nonnegativeD : 0≤D) (positiveR' : 0<r)
    (room : (2*D)*r<R/2)
    (smooth : ContDiffOn ℝ ∞ X (ball a R))
    (lower : ∀ z∈ball a R,∀ v,‖v‖≤D*‖fderiv ℝ X z v‖)
    (height : ∀ z∈ball a R,∀ v,|⟪fderiv ℝ X z v,V⟫|≤‖fderiv ℝ X z v‖/2) :
    ∃ s : normalReferencePlane V → ℂ,s 0=a ∧
      ∀ u∈ball (0:normalReferencePlane V) r,
        s u∈ball a (R/2) ∧
        (normalReferencePlane V).orthogonalProjectionOnto (X (s u)-X a)=u ∧
        ContDiffAt ℝ ∞ s u ∧ ContDiffAt ℝ ∞ (X ∘ s) u ∧
        ∀ v,‖fderiv ℝ (X ∘ s) u v‖≤2*‖v‖ := by
  let P := (normalReferencePlane V).orthogonalProjectionOnto
  let F := fun z => P (X z-X a)
  have smoothAt (z : ℂ) (hz : z∈ball a R) : ContDiffAt ℝ ∞ X z :=
    (smooth z hz).contDiffAt (isOpen_ball.mem_nhds hz)
  have derivativeF (z : ℂ) (hz : z∈ball a R) :
      HasFDerivAt F (P.comp (fderiv ℝ X z)) z :=
    P.hasFDerivAt.comp z (((smoothAt z hz).differentiableAt (by simp)).hasFDerivAt.sub_const (X a))
  have smoothF : ContDiffOn ℝ ∞ F (ball a R) :=
    P.contDiff.comp_contDiffOn (smooth.sub contDiffOn_const)
  have lowerF (z : ℂ) (hz : z∈ball a R) (v : ℂ) :
      ‖v‖≤(2*D)*‖fderiv ℝ F z v‖ := by
    have projection := height_controlled_projection_length_lower unit (height z hz v)
    rw [←normalReferencePlane_projection unit] at projection
    change ‖fderiv ℝ X z v‖≤2*‖P (fderiv ℝ X z v)‖ at projection
    rw [(derivativeF z hz).fderiv]
    have h := (lower z hz v).trans (mul_le_mul_of_nonneg_left projection nonnegativeD)
    simpa only [ContinuousLinearMap.comp_apply,mul_left_comm,mul_assoc] using h
  have center : F a=0 := by simp [F]
  obtain ⟨s,centerS,branch⟩ := quantitative_normal_plane_inverse_disk unit positiveR
    (by positivity : 0≤2*D) positiveR' room (smoothF.of_le (by norm_num)) lowerF
  rw [center] at centerS branch
  refine ⟨s,centerS,?_⟩
  intro u hu
  obtain ⟨inside,right,differentiableS⟩ := branch u hu
  have largeInside : s u∈ball a R := ball_subset_ball (by linarith) inside
  have injective : Injective (fderiv ℝ X (s u)) := by
    rw [injective_iff_map_eq_zero]
    intro v zero
    have bound := lower _ largeInside v
    rw [zero,norm_zero,mul_zero] at bound
    exact norm_le_zero_iff.mp bound
  obtain ⟨e,identifies,inverseBound⟩ := height_controlled_projected_differential_isomorphism
    injective unit (height _ largeInside)
  have inverseIdentity : F ∘ s=ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    exact (branch w hw).2.1
  have derivativeE : HasFDerivAt F (e : ℂ →L[ℝ] normalReferencePlane V) (s u) := by
    rw [identifies]
    exact derivativeF _ largeInside
  have injectiveF : Injective (fderiv ℝ F (s u)) := by
    rw [derivativeE.fderiv]
    exact e.injective
  have smoothS : ContDiffAt ℝ ∞ s u := contDiffAt_of_comp_immersion
    ((smoothF _ largeInside).contDiffAt (isOpen_ball.mem_nhds largeInside))
    injectiveF differentiableS.continuousAt (contDiffAt_id.congr_of_eventuallyEq inverseIdentity)
  have derivativeS := HasFDerivAt.of_local_left_inverse differentiableS.continuousAt
    derivativeE inverseIdentity
  have derivativeX := ((smoothAt _ largeInside).differentiableAt (by simp)).hasFDerivAt
  refine ⟨inside,right,smoothS,(smoothAt _ largeInside).comp u smoothS,?_⟩
  intro v
  rw [(derivativeX.comp u derivativeS).fderiv]
  exact inverseBound v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.quantitative_projected_immersion_section
