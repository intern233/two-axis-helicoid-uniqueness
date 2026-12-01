import TwoAxisHelicoid.HarmonicCircleCenterRank
import TwoAxisHelicoid.DiskMoebiusCircleLift
import TwoAxisHelicoid.HarmonicComplexReparametrization

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Real Metric Function InnerProductSpace

/-- Interior rank in the circle-boundary case of the harmonic convex
mapping theorem. Every interior point is moved to the center by the
actual disk Möbius map, including its proved monotone boundary lift. -/
theorem harmonic_monotone_circle_full_rank
    {F : ℂ → ℂ} (continuousF : ContinuousOn F (closedBall 0 1))
    (harmonic : HarmonicOnNhd F (ball 0 1))
    {ψ : ℝ → ℝ} (continuousψ : Continuous ψ)
    (orientation : (Monotone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ+2*Real.pi) ∨
      (Antitone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ-2*Real.pi))
    (boundary : ∀ θ,F (circleMap 0 1 θ)=circleMap 0 1 (ψ θ))
    {z : ℂ} (inside : z∈ball (0:ℂ) 1) :
    Injective (fderiv ℝ F z) := by
  have small : ‖-z‖<1 := by simpa only [norm_neg,mem_ball_zero_iff] using inside
  let m := diskMoebius (-z)
  have center : m 0=z := by simp [m,diskMoebius]
  have analytic (w : ℂ) (hw : w∈closedBall (0:ℂ) 1) : AnalyticAt ℂ m w := by
    exact (analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (diskMoebius_denominator_ne_zero small (mem_closedBall_zero_iff.mp hw))
  have mapsClosed : MapsTo m (closedBall (0:ℂ) 1) (closedBall 0 1) := by
    intro w hw
    exact mem_closedBall_zero_iff.mpr
      (norm_diskMoebius_le_one small (mem_closedBall_zero_iff.mp hw))
  have mapsOpen : MapsTo m (ball (0:ℂ) 1) (ball 0 1) := by
    intro w hw
    exact mem_ball_zero_iff.mpr
      (norm_diskMoebius_lt_one small (mem_ball_zero_iff.mp hw))
  have continuousM : ContinuousOn m (closedBall (0:ℂ) 1) :=
    fun w hw => (analytic w hw).continuousAt.continuousWithinAt
  have harmonicComposition : HarmonicOnNhd (F ∘ m) (ball 0 1) := by
    intro w hw
    exact harmonic_complex_comp_analytic (harmonic _ (mapsOpen hw))
      (analytic w (ball_subset_closedBall hw))
  obtain ⟨ρ,continuousR,monotoneR,periodR,traceR⟩ := disk_moebius_has_radian_boundary_lift small
  have orientationComposition :
      (Monotone (ψ ∘ ρ) ∧ ∀ θ,(ψ ∘ ρ) (θ+2*Real.pi)=(ψ ∘ ρ) θ+2*Real.pi) ∨
      (Antitone (ψ ∘ ρ) ∧ ∀ θ,(ψ ∘ ρ) (θ+2*Real.pi)=(ψ ∘ ρ) θ-2*Real.pi) := by
    rcases orientation with ⟨monotone,period⟩ | ⟨antitone,period⟩
    · exact Or.inl ⟨monotone.comp monotoneR.monotone,by
        intro θ;simp only [Function.comp_apply,periodR,period]⟩
    · exact Or.inr ⟨antitone.comp_monotone monotoneR.monotone,by
        intro θ;simp only [Function.comp_apply,periodR,period]⟩
  have rank := harmonic_monotone_circle_center_rank
    (continuousF.comp continuousM mapsClosed) harmonicComposition
    (continuousψ.comp continuousR) orientationComposition (by
      intro θ
      change F (diskMoebius (-z) (circleMap 0 1 θ))=circleMap 0 1 (ψ (ρ θ))
      rw [traceR,boundary])
  have dF := (harmonic z inside).1.differentiableAt (by norm_num)
  have dM := (analytic 0 (mem_closedBall_self zero_le_one)).differentiableAt.restrictScalars ℝ
  have dFcenter : DifferentiableAt ℝ F (m 0) := center.symm ▸ dF
  rw [fderiv_comp 0 dFcenter dM] at rank
  have onto : Surjective ((fderiv ℝ F (m 0)).comp (fderiv ℝ m 0)) :=
    LinearMap.injective_iff_surjective.mp rank
  have ontoF : Surjective (fderiv ℝ F z) := by
    intro w
    obtain ⟨v,equal⟩ := onto w
    exact ⟨fderiv ℝ m 0 v,by simpa only [ContinuousLinearMap.comp_apply,center] using equal⟩
  exact LinearMap.injective_iff_surjective.mpr ontoF

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_monotone_circle_full_rank
