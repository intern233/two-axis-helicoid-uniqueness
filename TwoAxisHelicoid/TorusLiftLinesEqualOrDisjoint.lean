import TwoAxisHelicoid.TorusCurvePlaneSheets
import TwoAxisHelicoid.TorusContinuousPeriodAction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- Lattice translates of one genuine lifted embedded circle either
coincide as whole lines or are disjoint. -/
theorem torus_lift_translate_lines_equal_of_meeting
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L) (injective : Injective u)
    (ξ : ℝ → ℂ) (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω : ℂ) (period : ∀ t, ξ (t+1)=ξ t+ω)
    (ν μ : L.lattice)
    (meeting : (range (fun t => ξ t+(ν : ℂ))∩range (fun t => ξ t+(μ : ℂ))).Nonempty) :
    range (fun t => ξ t+(ν : ℂ))=range (fun t => ξ t+(μ : ℂ)) := by
  obtain ⟨z,⟨a,ha⟩,b,hb⟩ := meeting
  have equal : ξ a+(ν : ℂ)=ξ b+(μ : ℂ) := ha.trans hb.symm
  have classes : (a : OrientationCircle)=(b : OrientationCircle) := by
    apply injective
    have image := congrArg (periodTorusProjection L) equal
    simpa only [periodTorusProjection_add_lattice L _ _ ν.2,
      periodTorusProjection_add_lattice L _ _ μ.2,projection] using image
  have zero : ((a-b : ℝ) : OrientationCircle)=0 := by rw [AddCircle.coe_sub,classes,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
  have parameter : a=b+n := by
    have h : (n : ℝ)=a-b := by simpa using hn
    linarith
  have shift := complex_curve_integer_period ξ ω period n b
  rw [← parameter] at shift
  have vector : (μ : ℂ)=(ν : ℂ)+(n : ℝ) • ω := by rw [shift] at equal; linear_combination -equal
  have translated (t : ℝ) : ξ (t+n)+(ν : ℂ)=ξ t+(μ : ℂ) := by
    rw [complex_curve_integer_period ξ ω period,vector]
    abel
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨t-n,?_⟩
    have h := translated (t-n)
    rw [sub_add_cancel] at h
    exact h.symm
  · rintro ⟨t,rfl⟩
    exact ⟨t+n,translated t⟩

theorem torus_lift_translate_lines_equal_or_disjoint
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L) (injective : Injective u)
    (ξ : ℝ → ℂ) (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω : ℂ) (period : ∀ t, ξ (t+1)=ξ t+ω) (ν μ : L.lattice) :
    range (fun t => ξ t+(ν : ℂ))=range (fun t => ξ t+(μ : ℂ)) ∨
      Disjoint (range (fun t => ξ t+(ν : ℂ))) (range (fun t => ξ t+(μ : ℂ))) := by
  by_cases meeting : (range (fun t => ξ t+(ν : ℂ))∩range (fun t => ξ t+(μ : ℂ))).Nonempty
  · exact Or.inl (torus_lift_translate_lines_equal_of_meeting L u injective ξ projection ω period ν μ meeting)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp meeting))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_lift_translate_lines_equal_or_disjoint
