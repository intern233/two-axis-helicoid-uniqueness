import TwoAxisHelicoid.PaperIntegralHomologyEquiv
import TwoAxisHelicoid.PaperOriginalLoopHomology

/-! Literal integral singular-homology period formulas of final-paper
Lemma 2.7(2), Definition-Proposition 9.5(2), and Definition-Proposition 9.7.
The identification H₁(T;Z) ≃ Λ is proved from the actual singular chain
complex. Every continuous loop and every lift are allowed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open unitInterval

/-- The standard torus loop identification is the actual singular homology
isomorphism, not merely an endpoint convention. -/
theorem integralTorusHomologyEquiv_loop (L : PeriodPair) (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(I,ℂ)) (hf : periodTorusProjection L ∘ f=γ) :
    (integralTorusHomologyEquiv L (integralLoopHomologyClass L γ):ℂ)=f 1-f 0 :=
  integral_loop_displacement_any_lift L z γ f hf

/-- The ordinary piecewise-C1 integral equals the exact quasiperiod of
its actual integral singular homology class. -/
theorem paper_lemma_2_7_singular_homology {t : ℝ} (ht : 0<t) (c : ℂ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ)
    (p : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ (f 0) (f 1)) :
    let ω := integralTorusHomologyEquiv (rhombicPeriodPair t ht)
      (integralLoopHomologyClass (rhombicPeriodPair t ht) γ)
    p.integral (fun w => (rhombicPeriodPair t ht).weierstrassP w-c)=
      -paperZetaQuasiperiod t ht ω-c*(ω:ℂ) := by
  intro ω
  have hc : ContinuousOn (fun w => (rhombicPeriodPair t ht).weierstrassP w-c)
      ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ :=
    fun _ hw => (((rhombicPeriodPair t ht).analyticOnNhd_weierstrassP _ hw).continuousAt.sub
      continuousAt_const).continuousWithinAt
  rw [p.integral_eq_sub hc (fun _ hw => paperWeierstrassPrimitive_hasDerivAt ht c hw)]
  exact paper_weierstrass_integral_singular_homology ht c z γ hγ f hf

/-- The final-paper continuous integral factors through genuine H₁(T;Z). -/
theorem paper_defprop_9_5_singular_homology {t : ℝ} (ht : 0<t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ) :
    paperKernelPrimitive t a ht (f 1)-paperKernelPrimitive t a ht (f 0)=
      paperKernelPeriod t a ht (integralTorusHomologyEquiv (rhombicPeriodPair t ht)
        (integralLoopHomologyClass (rhombicPeriodPair t ht) γ)) :=
  paper_kernel_integral_singular_homology ht a z γ hγ f hf

theorem paper_defprop_9_5_piecewise_singular_homology {t : ℝ} (ht : 0<t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ)
    (p : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ (f 0) (f 1)) :
    p.integral (thetaA t a)=paperKernelPeriod t a ht
      (integralTorusHomologyEquiv (rhombicPeriodPair t ht)
        (integralLoopHomologyClass (rhombicPeriodPair t ht) γ)) :=
  paper_kernel_piecewise_integral_singular_homology ht a z γ hγ f hf p

theorem paper_defprop_9_7_singular_homology {t : ℝ} (ht : 0<t) (a : ℝ) :
    integralTorusHomologyEquiv (rhombicPeriodPair t ht)
      (integralLoopHomologyClass (rhombicPeriodPair t ht) (paperOriginalTorusLoop t ht))=
        paperOriginalLatticePeriod t ht ∧
    originalSlopingPeriod t a=paperKernelPeriod t a ht
      (integralTorusHomologyEquiv (rhombicPeriodPair t ht)
        (integralLoopHomologyClass (rhombicPeriodPair t ht) (paperOriginalTorusLoop t ht))) :=
  ⟨paper_original_loop_integral_homology ht,(paper_proposition_9_7_integral_homology ht a).2.2.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralTorusHomologyEquiv
#print axioms TwoAxisHelicoid.Paper.paper_lemma_2_7_singular_homology
#print axioms TwoAxisHelicoid.Paper.paper_defprop_9_5_singular_homology
#print axioms TwoAxisHelicoid.Paper.paper_defprop_9_7_singular_homology
