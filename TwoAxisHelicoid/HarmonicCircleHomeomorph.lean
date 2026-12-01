import TwoAxisHelicoid.HarmonicCircleFullRank
import TwoAxisHelicoid.RegularDiskCover

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Real Metric Function InnerProductSpace

theorem harmonic_circle_trace_preserves_interior
    {F : ℂ → ℂ} (continuousF : ContinuousOn F (closedBall 0 1))
    (harmonic : HarmonicOnNhd F (ball 0 1))
    {ψ : ℝ → ℝ} (onto : Surjective ψ)
    (boundary : ∀ θ,F (circleMap 0 1 θ)=circleMap 0 1 (ψ θ)) :
    MapsTo F (ball (0:ℂ) 1) (ball 0 1) ∧
      ∀ z∈sphere (0:ℂ) 1,‖F z‖=1 := by
  have circleMem (θ : ℝ) : circleMap 0 1 θ∈sphere (0:ℂ) 1 := by
    have member : circleMap 0 1 θ∈range (circleMap 0 1) := mem_range_self _
    simpa only [range_circleMap,abs_one] using member
  have boundaryNorm (z : ℂ) (hz : z∈sphere (0:ℂ) 1) : ‖F z‖=1 := by
    have member : z∈range (circleMap 0 1) := by simpa only [range_circleMap,abs_one] using hz
    obtain ⟨θ,rfl⟩ := member
    rw [boundary]
    exact mem_sphere_zero_iff_norm.mp (circleMem (ψ θ))
  have nonconstant : ∃ x∈sphere (0:ℂ) 1,∃ y∈sphere (0:ℂ) 1,F x≠F y := by
    obtain ⟨a,atZero⟩ := onto 0
    obtain ⟨b,atPi⟩ := onto Real.pi
    refine ⟨circleMap 0 1 a,circleMem a,circleMap 0 1 b,circleMem b,?_⟩
    rw [boundary,boundary,atZero,atPi]
    intro equal
    have realEqual := congrArg Complex.re equal
    norm_num [circleMap,Complex.exp_re] at realEqual
  refine ⟨?_,boundaryNorm⟩
  intro z hz
  exact mem_ball.mpr (harmonic_closed_disk_strict_ball_bound zero_lt_one zero_le_one
    continuousF harmonic (0:ℂ) (fun z hz => by
      simpa only [dist_zero_right,boundaryNorm z hz] using (le_refl (1:ℝ)))
      nonconstant z hz)

/-- Circle-boundary harmonic univalence, proved from boundary Fourier
moments, the explicit disk automorphism, inverse functions, properness
and covering-space uniqueness. No rank or injectivity assumption is
made on the harmonic disk. -/
theorem harmonic_monotone_circle_homeomorph
    {F : ℂ → ℂ} (continuousF : ContinuousOn F (closedBall 0 1))
    (harmonic : HarmonicOnNhd F (ball 0 1))
    {ψ : ℝ → ℝ} (continuousψ : Continuous ψ)
    (orientation : (Monotone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ+2*Real.pi) ∨
      (Antitone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ-2*Real.pi))
    (boundary : ∀ θ,F (circleMap 0 1 θ)=circleMap 0 1 (ψ θ)) :
    ∃ e : ball (0:ℂ) 1 ≃ₜ ball (0:ℂ) 1,∀ z,(e z).1=F z := by
  have onto : Surjective ψ := by
    rcases orientation with ⟨monotone,period⟩ | ⟨antitone,period⟩
    · exact monotone_period_lift_surjective Real.two_pi_pos continuousψ monotone period
    · have negativeOnto := monotone_period_lift_surjective Real.two_pi_pos continuousψ.neg antitone.neg
        (ψ := fun θ => -ψ θ) (by intro θ;rw [period];ring)
      intro y
      obtain ⟨θ,equal⟩ := negativeOnto (-y)
      exact ⟨θ,neg_injective equal⟩
  obtain ⟨maps,boundaryNorm⟩ := harmonic_circle_trace_preserves_interior continuousF harmonic onto boundary
  exact regular_closed_disk_interior_homeomorph continuousF maps boundaryNorm
    (fun z hz => (harmonic z hz).1)
    (fun _ hz => harmonic_monotone_circle_full_rank continuousF harmonic continuousψ orientation boundary hz)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_monotone_circle_homeomorph
