import TwoAxisHelicoid.HarmonicBoundaryChordObstruction
import TwoAxisHelicoid.MonotoneCircleChord
import TwoAxisHelicoid.CirclePhaseSurjectivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Real Metric Function InnerProductSpace

/-- The real harmonic height with a once-around monotone cosine boundary
trace has nonzero differential at every centered zero of interior height.
Both possible orientations and collapsed boundary phase intervals are
covered by the following two statements. -/
theorem harmonic_monotone_cosine_boundary_noncritical
    {h : ℂ → ℝ} (continuousH : ContinuousOn h (closedBall 0 1))
    (harmonic : HarmonicOnNhd h (ball 0 1)) (zero : h 0=0)
    {ψ : ℝ → ℝ} (continuousψ : Continuous ψ) (monotone : Monotone ψ)
    (period : ∀ θ,ψ (θ+2*Real.pi)=ψ θ+2*Real.pi)
    {φ c : ℝ} (low : -1<c) (high : c<1)
    (boundary : ∀ θ,h (circleMap 0 1 θ)=Real.cos (ψ θ-φ)-c) :
    fderiv ℝ h 0≠0 := by
  let d := Real.arccos c
  have positiveD : 0<d := Real.arccos_pos.mpr high
  have smallD : d<Real.pi := Real.arccos_lt_pi.mpr low
  have cosD : Real.cos d=c := Real.cos_arccos low.le high.le
  obtain ⟨L,k,sign,strict⟩ := monotone_circle_phase_has_separating_chord continuousψ monotone
    (monotone_period_lift_surjective Real.two_pi_pos continuousψ monotone period) period
    (A := φ-d) (B := φ+d) (by linarith) (by linarith) (h := h) (by
      intro θ
      rw [boundary]
      unfold circleChordHeight
      rw [show (φ-d+(φ+d))/2=φ by ring,show (φ+d-(φ-d))/2=d by ring,cosD])
  exact harmonic_boundary_chord_prevents_zero_critical_point zero_lt_one continuousH
    harmonic zero L k sign strict

theorem harmonic_antitone_cosine_boundary_noncritical
    {h : ℂ → ℝ} (continuousH : ContinuousOn h (closedBall 0 1))
    (harmonic : HarmonicOnNhd h (ball 0 1)) (zero : h 0=0)
    {ψ : ℝ → ℝ} (continuousψ : Continuous ψ) (antitone : Antitone ψ)
    (period : ∀ θ,ψ (θ+2*Real.pi)=ψ θ-2*Real.pi)
    {φ c : ℝ} (low : -1<c) (high : c<1)
    (boundary : ∀ θ,h (circleMap 0 1 θ)=Real.cos (ψ θ-φ)-c) :
    fderiv ℝ h 0≠0 := by
  apply harmonic_monotone_cosine_boundary_noncritical continuousH harmonic zero
    continuousψ.neg antitone.neg (ψ := fun θ => -ψ θ) (φ := -φ) (c := c)
  · intro θ
    rw [period]
    ring
  · exact low
  · exact high
  · intro θ
    rw [boundary,show -ψ θ- -φ= -(ψ θ-φ) by ring,Real.cos_neg]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_monotone_cosine_boundary_noncritical
#print axioms TwoAxisHelicoid.harmonic_antitone_cosine_boundary_noncritical
