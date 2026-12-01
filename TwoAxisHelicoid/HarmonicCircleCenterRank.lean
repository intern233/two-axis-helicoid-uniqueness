import TwoAxisHelicoid.HarmonicMonotoneBoundaryRegularity
import TwoAxisHelicoid.CircleDirectionRank
import TwoAxisHelicoid.HarmonicStrictDiskHull

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Real Metric Function InnerProductSpace

/-- A harmonic disk with a continuous, weakly monotone once-around
unit-circle trace has full real differential at its center. Branch
points and projection critical points are excluded by the proved
boundary-moment obstruction, not by an assumed rank condition. -/
theorem harmonic_monotone_circle_center_rank
    {F : ℂ → ℂ} (continuousF : ContinuousOn F (closedBall 0 1))
    (harmonic : HarmonicOnNhd F (ball 0 1))
    {ψ : ℝ → ℝ} (continuousψ : Continuous ψ)
    (orientation : (Monotone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ+2*Real.pi) ∨
      (Antitone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ-2*Real.pi))
    (boundary : ∀ θ,F (circleMap 0 1 θ)=circleMap 0 1 (ψ θ)) :
    Injective (fderiv ℝ F 0) := by
  have circleMem (θ : ℝ) : circleMap 0 1 θ∈sphere (0:ℂ) 1 := by
    have member : circleMap 0 1 θ∈range (circleMap 0 1) := mem_range_self _
    simpa only [range_circleMap,abs_one] using member
  have onto : Surjective ψ := by
    rcases orientation with ⟨monotone,period⟩ | ⟨antitone,period⟩
    · exact monotone_period_lift_surjective Real.two_pi_pos continuousψ monotone period
    · have negativeOnto := monotone_period_lift_surjective Real.two_pi_pos continuousψ.neg antitone.neg
        (ψ := fun θ => -ψ θ) (by intro θ;rw [period];ring)
      intro y
      obtain ⟨θ,equal⟩ := negativeOnto (-y)
      exact ⟨θ,neg_injective equal⟩
  have boundaryBound (z : ℂ) (hz : z∈sphere (0:ℂ) 1) : dist (F z) 0≤1 := by
    have member : z∈range (circleMap 0 1) := by simpa only [range_circleMap,abs_one] using hz
    obtain ⟨θ,rfl⟩ := member
    rw [boundary]
    exact (mem_sphere.mp (circleMem (ψ θ))).le
  have nonconstant : ∃ x∈sphere (0:ℂ) 1,∃ y∈sphere (0:ℂ) 1,F x≠F y := by
    obtain ⟨a,atZero⟩ := onto 0
    obtain ⟨b,atPi⟩ := onto Real.pi
    refine ⟨circleMap 0 1 a,circleMem a,circleMap 0 1 b,circleMem b,?_⟩
    rw [boundary,boundary,atZero,atPi]
    intro equal
    have realEqual := congrArg Complex.re equal
    norm_num [circleMap,Complex.exp_re] at realEqual
  have centerNorm : ‖F 0‖<1 := by
    simpa only [dist_zero_right] using
      harmonic_closed_disk_strict_ball_bound zero_lt_one zero_le_one continuousF harmonic
        (0:ℂ) boundaryBound nonconstant 0 (mem_ball_self zero_lt_one)
  apply complex_real_linear_injective_of_directional_nonzero
  intro φ vanish
  let L := circleChordLinear φ φ
  let h : ℂ → ℝ := fun z => L (F z)-L (F 0)
  have continuousH : ContinuousOn h (closedBall 0 1) :=
    (L.continuous.comp_continuousOn continuousF).sub continuousOn_const
  have harmonicH : HarmonicOnNhd h (ball 0 1) :=
    fun z hz => ((harmonic z hz).comp_CLM L).sub (harmonicAt_const _)
  have zero : h 0=0 := sub_self _
  have valueBound : |L (F 0)|<1 := (circle_direction_linear_bound φ (F 0)).trans_lt centerNorm
  have trace (θ : ℝ) : h (circleMap 0 1 θ)=Real.cos (ψ θ-φ)-L (F 0) := by
    dsimp only [h,L]
    rw [boundary,circle_direction_linear_apply]
    simp [circleMap,Complex.exp_re,Complex.exp_im,Real.cos_sub,mul_comm]
  have noncritical : fderiv ℝ h 0≠0 := by
    rcases orientation with ⟨monotone,period⟩ | ⟨antitone,period⟩
    · exact harmonic_monotone_cosine_boundary_noncritical continuousH harmonicH zero
        continuousψ monotone period (abs_lt.mp valueBound).1 (abs_lt.mp valueBound).2 trace
    · exact harmonic_antitone_cosine_boundary_noncritical continuousH harmonicH zero
        continuousψ antitone period (abs_lt.mp valueBound).1 (abs_lt.mp valueBound).2 trace
  apply noncritical
  have differentiableF := (harmonic 0 (mem_ball_self zero_lt_one)).1.differentiableAt (by norm_num)
  have derivative := (L.hasFDerivAt.comp 0 differentiableF.hasFDerivAt).sub_const (L (F 0))
  exact derivative.fderiv.trans vanish

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_monotone_circle_center_rank
