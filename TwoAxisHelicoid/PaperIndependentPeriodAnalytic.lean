import TwoAxisHelicoid.ComplexKernelCompactFamily
import TwoAxisHelicoid.CompactIntervalIntegralLinear
import TwoAxisHelicoid.OriginalPeriodBridge

/-!
# Independent parameter analyticity in Definition-Proposition 9.7

The two parameters t and a vary independently. The proof constructs the actual
kernel as an analytic map into the Banach algebra C([-1,1],ℂ), integrates by an
actual bounded linear functional, and identifies its real restriction with the
original paper period. No root equation or parameter analyticity assumption is
introduced.
-/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped Topology
attribute [local irreducible] thetaA complexA thetaHorizontalPeriod originalSigmaPeriod

private def periodIntervalCoordinate : C(Icc (-1:ℝ) 1,ℂ) :=
  ⟨fun x => (x.1:ℂ),by fun_prop⟩

private def complexHorizontalCompact (p : ℂ × ℂ) : C(Icc (-1:ℝ) 1,ℂ) :=
  complexKernelCompactFamily periodIntervalCoordinate (p.1,p.2,I*(p.1/2))

private theorem horizontal_compact_regular {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) :
    complexThetaJet t 0 (Real.pi*(a:ℂ)/2)≠0 ∧
    ∀ x : Icc (-1:ℝ) 1,complexThetaJet t 0
      (Real.pi*(I*((t:ℂ)/2)+periodIntervalCoordinate x)/2)≠0 := by
  constructor
  · rw [complexThetaJet_ofReal]
    exact theta_vertical_denominator ht ha.1 (by linarith [ha.2])
  · intro x
    rw [complexThetaJet_ofReal]
    have e : I*((t:ℂ)/2)+periodIntervalCoordinate x=(x.1:ℂ)+I*((t/2:ℝ):ℂ) := by
      change I*((t:ℂ)/2)+(x.1:ℂ)=(x.1:ℂ)+I*((t/2:ℝ):ℂ)
      push_cast
      ring
    rw [e]
    exact horizontal_midline_regular ht x.1

private theorem complexHorizontalCompact_analyticAt {t a : ℝ}
    (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) :
    AnalyticAt ℂ complexHorizontalCompact ((t:ℂ),(a:ℂ)) := by
  obtain ⟨hA,hZ⟩ := horizontal_compact_regular ht ha
  have hf := complexKernelCompactFamily_analyticAt periodIntervalCoordinate
    (show 0<(t:ℂ).re from ht) hA hZ
  exact hf.comp (f:=fun p : ℂ × ℂ => (p.1,p.2,I*(p.1/2))) (x:=((t:ℂ),(a:ℂ)))
    (analyticAt_fst.prod (analyticAt_snd.prod
      ((analyticAt_const (v:=I)).mul (analyticAt_fst.div_const (c:=(2:ℂ))))))

private theorem complexHorizontalCompact_apply {t a : ℝ}
    (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (x : Icc (-1:ℝ) 1) :
    complexHorizontalCompact ((t:ℂ),(a:ℂ)) x=
      thetaA t a ((x.1:ℂ)+I*((t/2:ℝ):ℂ)) := by
  obtain ⟨hA,hZ⟩ := horizontal_compact_regular ht ha
  unfold complexHorizontalCompact
  rw [complexKernelCompactFamily_apply _ (show 0<(t:ℂ).re from ht) hA hZ,complexA_ofReal]
  congr 1
  change I*((t:ℂ)/2)+(x.1:ℂ)=(x.1:ℂ)+I*((t/2:ℝ):ℂ)
  push_cast
  ring

/-- Genuine joint real analyticity on the full independent domain t>0,
0<a<1, with no vertical equation. -/
theorem thetaHorizontalPeriod_joint_analyticAt {t a : ℝ}
    (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => thetaHorizontalPeriod p.1 p.2) (t,a) := by
  let J := compactIntervalIntegralCLM (-1) 1 (by norm_num : (-1:ℝ)≤1)
  have hI := (J.analyticAt _).comp (complexHorizontalCompact_analyticAt ht ha)
  have hT : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.1:ℂ)) (t,a) := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply] using!
      (Complex.ofRealCLM.analyticAt t).comp (f:=fun p : ℝ × ℝ => p.1) (x:=(t,a)) analyticAt_fst
  have hA : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.2:ℂ)) (t,a) := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply] using!
      (Complex.ofRealCLM.analyticAt a).comp (f:=fun p : ℝ × ℝ => p.2) (x:=(t,a)) analyticAt_snd
  have hC : AnalyticAt ℝ (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,a) := hT.prod hA
  have hIR := (hI.restrictScalars (𝕜:=ℝ)).comp
    (f:=fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (x:=(t,a)) hC
  have hr := (Complex.reCLM.analyticAt _).comp hIR
  have hhalf := (analyticAt_const (v:=(1/2:ℝ))).mul hr
  apply hhalf.congr
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht,
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ha] with p hp hpa
  change (1/2:ℝ)*(J (complexHorizontalCompact ((p.1:ℂ),(p.2:ℂ)))).re=thetaHorizontalPeriod p.1 p.2
  rw [show J (complexHorizontalCompact ((p.1:ℂ),(p.2:ℂ)))=
    ∫ x : ℝ in (-1)..1,thetaA p.1 p.2 ((x:ℂ)+I*((p.1/2:ℝ):ℂ)) from
    compactIntervalIntegralCLM_eq (-1) 1 (by norm_num) _ _
      (fun x hx => complexHorizontalCompact_apply hp hpa ⟨x,hx⟩)]
  simp only [thetaHorizontalPeriod]

/-- The exact final-paper real part of the original sigma path period. -/
theorem originalSigmaPeriod_re_joint_analyticAt {t a : ℝ}
    (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => (originalSigmaPeriod p.1 p.2).re) (t,a) := by
  apply (thetaHorizontalPeriod_joint_analyticAt ht ha).congr
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht,
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ha] with p hp hpa
  exact (originalSigmaPeriod_re_eq_horizontal hp ⟨hpa.1,by linarith [hpa.2]⟩).symm

/-- Independent-domain analyticity and root-restricted analyticity are both
explicitly retained, rather than substituting the latter for the former. -/
theorem paper_proposition_9_7_analytic :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (originalSigmaPeriod p.1 p.2).re)
      (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1) ∧
    AnalyticOnNhd ℝ originalPeriodAlong (Ioo (0:ℝ) ellipticVerticalUpper) :=
  ⟨fun _ hp => originalSigmaPeriod_re_joint_analyticAt hp.1 hp.2,
    fun _ ht => originalPeriodAlong_analyticAt ht⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.thetaHorizontalPeriod_joint_analyticAt
#print axioms TwoAxisHelicoid.paper_proposition_9_7_analytic
