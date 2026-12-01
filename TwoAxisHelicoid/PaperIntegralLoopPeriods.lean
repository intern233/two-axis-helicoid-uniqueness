import TwoAxisHelicoid.PaperIntegralHomologyCharacter
import TwoAxisHelicoid.PaperContinuousWeierstrassPeriods

/-! The actual integral singular-homology class of a torus loop determines
its Weierstrass and kernel periods. The comparison with lift displacement
is proved, and the kernel functional is defined on mathlib's true H₁(T;ℤ). -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open unitInterval

theorem integral_loop_displacement_eq_fundamental (L : PeriodPair) (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z)) :
    integralHomologyDisplacement L (integralLoopHomologyClass L γ)=
      (paperTorusFundamentalGroupIso L z (.of (.mk γ))).toAdd := by
  obtain ⟨f,ν,hf,h0,h1⟩ := periodTorus_loop_plane_lift L z γ
  rw [integralLoopHomologyClass_displacement_lift L z γ f hf h0 ν h1]
  apply Subtype.ext
  have h := paperTorusFundamentalGroupIso_lift L z γ f hf
  rw [h0,h1] at h
  simpa only [add_sub_cancel_left] using h.symm

theorem integral_loop_displacement_any_lift (L : PeriodPair) (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(I,ℂ)) (hf : periodTorusProjection L ∘ f=γ) :
    (integralHomologyDisplacement L (integralLoopHomologyClass L γ):ℂ)=f 1-f 0 := by
  rw [integral_loop_displacement_eq_fundamental]
  exact paperTorusFundamentalGroupIso_lift L z γ f hf

def integralKernelPeriod (t a : ℝ) (ht : 0<t) : integralTorusH1 (rhombicPeriodPair t ht) →+ ℂ :=
  (paperKernelPeriod t a ht).comp (integralHomologyDisplacement (rhombicPeriodPair t ht)).hom.toAddMonoidHom

theorem paper_kernel_integral_singular_homology {t : ℝ} (ht : 0<t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ) :
    paperKernelPrimitive t a ht (f 1)-paperKernelPrimitive t a ht (f 0)=
      integralKernelPeriod t a ht (integralLoopHomologyClass (rhombicPeriodPair t ht) γ) := by
  rw [paper_continuous_kernel_loop_integral ht a z γ hγ f hf]
  change paperKernelPeriod t a ht
    ((paperTorusFundamentalGroupIso (rhombicPeriodPair t ht) z (.of (.mk γ))).toAdd)=
      paperKernelPeriod t a ht (integralHomologyDisplacement (rhombicPeriodPair t ht)
        (integralLoopHomologyClass (rhombicPeriodPair t ht) γ))
  rw [integral_loop_displacement_eq_fundamental]

theorem paper_kernel_piecewise_integral_singular_homology {t : ℝ} (ht : 0<t) (a : ℝ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ)
    (p : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ (f 0) (f 1)) :
    p.integral (thetaA t a)=
      integralKernelPeriod t a ht (integralLoopHomologyClass (rhombicPeriodPair t ht) γ) := by
  rw [p.integral_eq_sub
    (fun _ hz => (thetaA_analyticAt_off_lattice ht a hz).continuousAt.continuousWithinAt)
    (fun _ hz => paperKernelPrimitive_hasDerivAt ht a hz)]
  exact paper_kernel_integral_singular_homology ht a z γ hγ f hf

theorem paper_weierstrass_integral_singular_homology {t : ℝ} (ht : 0<t) (c : ℂ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ) :
    paperWeierstrassPrimitive t c (f 1)-paperWeierstrassPrimitive t c (f 0)=
      paperWeierstrassPeriod t ht c
        (integralHomologyDisplacement (rhombicPeriodPair t ht)
          (integralLoopHomologyClass (rhombicPeriodPair t ht) γ)) := by
  rw [integral_loop_displacement_eq_fundamental]
  exact paper_continuous_weierstrass_loop_integral ht c z γ hγ f hf

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integral_loop_displacement_eq_fundamental
#print axioms TwoAxisHelicoid.Paper.paper_kernel_integral_singular_homology
#print axioms TwoAxisHelicoid.Paper.paper_weierstrass_integral_singular_homology
