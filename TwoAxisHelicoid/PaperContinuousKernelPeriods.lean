import TwoAxisHelicoid.PaperTorusFundamentalGroup
import TwoAxisHelicoid.PaperKernelPeriods
import TwoAxisHelicoid.PiecewiseComplexPeriods

/-!
# All continuous torus loops and the actual kernel primitive

The loop class here is the genuine fundamental-group class, identified with
the lattice by a proved covering-space isomorphism. No lift or primitive
existence is assumed, and the endpoint integral is proved independent of every
continuous lift. The final statements give the ordinary complex integral for
any finite piecewise C¹ lift. Identifying singular H₁ with this abelian group
is a separate topological statement and is not defined away here.
-/

namespace TwoAxisHelicoid
open Complex Set MeasureTheory
open unitInterval
attribute [local irreducible] thetaA

/-- An actual continuous loop always has a continuous plane lift. -/
theorem paper_torus_loop_exists_lift (L : PeriodPair) (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z)) :
    ∃ f : C(I,ℂ), f 0=z ∧ periodTorusProjection L ∘ f=γ := by
  let cov := periodTorusProjection_isCoveringMap L
  let f := cov.liftPath γ z γ.source
  exact ⟨f,cov.liftPath_zero γ z γ.source,cov.liftPath_lifts γ z γ.source⟩

noncomputable def paperContinuousKernelLoopPeriod {t : ℝ} (ht : 0 < t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z)) : ℂ :=
  paperKernelPeriod t a ht ((paperTorusFundamentalGroupIso (rhombicPeriodPair t ht) z
    (.of (.mk γ))).toAdd)

/-- The final-paper continuous integral is the same for every continuous lift
and equals the genuine lattice period of the actual loop. -/
theorem paper_continuous_kernel_loop_integral {t : ℝ} (ht : 0 < t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s, γ s ≠ 0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ) :
    paperKernelPrimitive t a ht (f 1)-paperKernelPrimitive t a ht (f 0) =
      paperContinuousKernelLoopPeriod ht a z γ := by
  let ω := (paperTorusFundamentalGroupIso (rhombicPeriodPair t ht) z (.of (.mk γ))).toAdd
  have he : (ω:ℂ)=f 1-f 0 := paperTorusFundamentalGroupIso_lift _ z γ f hf
  have off : f 0 ∉ (rhombicPeriodPair t ht).lattice := by
    intro h
    apply hγ 0
    rw [← congrFun hf 0]
    exact (periodTorusProjection_eq_zero _ _).mpr h
  have ends : f 1=f 0+(ω:ℂ) := by rw [he]; ring
  rw [ends]
  exact (paperKernelPeriod_eq_increment ht a ω off).symm

/-- Fundamental theorem of calculus with corners and one-sided endpoint
velocities, for complex-valued rather than only real-part integrals. -/
theorem ComplexPeriodArc.integral_eq_sub {Ω : Set ℂ} (c : ComplexPeriodArc Ω)
    {f F : ℂ → ℂ} (hf : ContinuousOn f Ω)
    (hF : ∀ z ∈ Ω, HasDerivAt F (f z) z) :
    c.integral f=F (c.curve c.right)-F (c.curve c.left) := by
  have hc := c.continuous_velocity.mul (hf.comp c.continuous_curve c.stays)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le c.ordered
    ((show ContinuousOn F Ω from fun z hz => (hF z hz).continuousAt.continuousWithinAt
      ).comp c.continuous_curve c.stays)
  · intro s hs
    exact (hF _ (c.stays (Ioo_subset_Icc_self hs))).scomp s (c.derivative s hs)
  · exact hc.intervalIntegrable_of_Icc c.ordered

theorem PiecewiseComplexPath.integral_eq_sub {Ω : Set ℂ} {x y : ℂ}
    (p : PiecewiseComplexPath Ω x y) {f F : ℂ → ℂ} (hf : ContinuousOn f Ω)
    (hF : ∀ z ∈ Ω, HasDerivAt F (f z) z) : p.integral f=F y-F x := by
  induction p with
  | refl => simp only [PiecewiseComplexPath.integral,sub_self]
  | arc c => exact c.integral_eq_sub hf hF
  | trans p q hp hq => simp only [PiecewiseComplexPath.integral,hp,hq]; ring

/-- Every finite piecewise C¹ lift has the ordinary line integral prescribed
by the continuous-loop definition. No polygonal or generator restriction. -/
theorem paper_continuous_kernel_loop_piecewise_integral {t : ℝ} (ht : 0 < t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s, γ s ≠ 0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ)
    (p : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ (f 0) (f 1)) :
    p.integral (thetaA t a)=paperContinuousKernelLoopPeriod ht a z γ := by
  rw [p.integral_eq_sub
    (fun _ hz => (thetaA_analyticAt_off_lattice ht a hz).continuousAt.continuousWithinAt)
    (fun _ hz => paperKernelPrimitive_hasDerivAt ht a hz)]
  exact paper_continuous_kernel_loop_integral ht a z γ hγ f hf

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_continuous_kernel_loop_integral
#print axioms TwoAxisHelicoid.paper_continuous_kernel_loop_piecewise_integral
