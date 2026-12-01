import TwoAxisHelicoid.HarmonicHeightUnique
import TwoAxisHelicoid.PaperIntegralPaperPeriods

/-! All actual singular-homology height periods, for the measured
coefficient and any piecewise C1 lift of any punctured-torus loop. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter MeasureTheory
open unitInterval
open scoped Topology
set_option maxHeartbeats 2000000

def normalizedHeightPeriod {t : ℝ} (ht : 0<t) (c : ℝ)
    (ω : (rhombicPeriodPair t ht).lattice) : ℂ :=
  Complex.I*(c:ℂ)*paperWeierstrassPeriod t ht (Real.pi/t-thetaEtaExpression t) ω

theorem normalized_height_period_values {t : ℝ} (ht : 0<t) (c : ℝ) :
    normalizedHeightPeriod ht c ⟨2,(rhombicPeriodPair t ht).ω₁_mem_lattice⟩=-2*Real.pi*Complex.I*c/t ∧
    normalizedHeightPeriod ht c ⟨1+Complex.I*t,(rhombicPeriodPair t ht).ω₂_mem_lattice⟩=-Real.pi*Complex.I*c/t ∧
    normalizedHeightPeriod ht c ⟨2*Complex.I*t,rhombic_vertical_period_mem ht⟩=0 := by
  obtain ⟨two,tau,vertical⟩ := paper_lemma_2_7_period_values ht
  unfold normalizedHeightPeriod
  rw [two,tau,vertical,mul_zero]
  constructor
  · ring
  constructor
  · ring
  · rfl

theorem normalized_height_loop_period {t : ℝ} (ht : 0<t) {c : ℝ} {h : ℂ → ℂ}
    (form : NormalizedHeightCoefficient ht h c) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (avoids : ∀ s,γ s≠0) (f : C(I,ℂ))
    (lift : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ)
    (p : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ (f 0) (f 1)) :
    p.integral h=normalizedHeightPeriod ht c (integralTorusHomologyEquiv (rhombicPeriodPair t ht)
      (integralLoopHomologyClass (rhombicPeriodPair t ht) γ)) := by
  let ν : ℂ:=Real.pi/t-thetaEtaExpression t
  have eta : thetaEtaExpression t=((thetaEtaExpression t).re:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using thetaEtaExpression_real t
  have nu : ((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ)=ν := by
    dsimp [ν]
    rw [eta]
    push_cast
    rfl
  have eq (w : ℂ) (hw : w∉(rhombicPeriodPair t ht).lattice) :
      h w=Complex.I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP w-ν) := by
    rw [form.2 w hw,nu]
  let F : ℂ → ℂ:=fun w=>Complex.I*(c:ℂ)*paperWeierstrassPrimitive t ν w
  have deriv (w : ℂ) (hw : w∉(rhombicPeriodPair t ht).lattice) : HasDerivAt F (h w) w := by
    rw [eq w hw]
    exact (paperWeierstrassPrimitive_hasDerivAt ht ν hw).const_mul _
  have cont : ContinuousOn h ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ := by
    have hc : ContinuousOn (fun w=>Complex.I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP w-ν))
        ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ := by
      intro w hw
      exact (continuousAt_const.mul (((rhombicPeriodPair t ht).analyticOnNhd_weierstrassP w hw).continuousAt.sub
        continuousAt_const)).continuousWithinAt
    exact hc.congr (fun w hw=>eq w hw)
  rw [p.integral_eq_sub cont deriv]
  change Complex.I*(c:ℂ)*paperWeierstrassPrimitive t ν (f 1)-Complex.I*(c:ℂ)*paperWeierstrassPrimitive t ν (f 0)=_
  rw [← mul_sub]
  exact congrArg (Complex.I*(c:ℂ)*·) (paper_weierstrass_integral_singular_homology ht ν z γ avoids f lift)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_height_period_values
#print axioms TwoAxisHelicoid.Paper.normalized_height_loop_period
