import TwoAxisHelicoid.ComplexThetaPowerSeries
import TwoAxisHelicoid.ThetaKernelRegular

/-!
# Joint real analyticity of the kernel on its moving lattice complement

This is Definition-Proposition 9.5(3), not merely separate analyticity in z
or differentiability along the certified root. The parameter domain is written
using the actual varying rhombic lattice.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
attribute [local irreducible] thetaJet complexThetaJet thetaA

/-- The complex exponential is analytic over real scalars as well. -/
theorem analyticAt_complex_exp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => Complex.exp (f y)) x :=
  (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hf

/-- The actual real-parameter theta function is jointly real analytic. -/
theorem thetaJet_joint_analyticAt {t : ℝ} (ht : 0 < t) (j : ℕ) (v : ℂ) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => thetaJet p.1 j p.2) (t,v) := by
  have h := (complexThetaJet_joint_analyticAt (t := (t : ℂ)) ht j v).restrictScalars (𝕜 := ℝ)
  have hfirst : AnalyticAt ℝ (fun p : ℝ × ℂ => (p.1 : ℂ)) (t,v) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using!
      (Complex.ofRealCLM.analyticAt t).comp (f := fun p : ℝ × ℂ => p.1)
        (x := (t,v)) (analyticAt_fst : AnalyticAt ℝ (fun p : ℝ × ℂ => p.1) (t,v))
  have ha : AnalyticAt ℝ (fun p : ℝ × ℂ => ((p.1 : ℂ),p.2)) (t,v) :=
    hfirst.prod analyticAt_snd
  simpa only [Function.comp_def, complexThetaJet_ofReal] using!
    h.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ),p.2)) (x := (t,v)) ha

/-- A composition helper keeps all three kernel parameters independent. -/
theorem thetaJet_analyticAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {v : E → ℂ} {x : E} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x)
    (ht : 0 < u x) (j : ℕ) :
    AnalyticAt ℝ (fun y => thetaJet (u y) j (v y)) x :=
  (thetaJet_joint_analyticAt ht j (v x)).comp (f := fun y : E => (u y,v y)) (hu.prod hv)

def paperKernelParameterDomain : Set (ℝ × ℝ × ℂ) :=
  {p | ∃ ht : 0 < p.1, p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∉ (rhombicPeriodPair p.1 ht).lattice}

/-- The kernel is jointly analytic with the three independent parameters
`t`, `a`, `z`, on exactly the domain of the final paper. -/
theorem thetaA_joint_analyticAt {t a : ℝ} (ht : 0 < t) (ha : a ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℂ => thetaA p.1 p.2.1 p.2.2) (t,a,z) := by
  let p : ℝ × ℝ × ℂ := (t,a,z)
  have hT : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => q.1) p := analyticAt_fst
  have hA : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => (q.2.1 : ℂ)) p := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using!
      (Complex.ofRealCLM.analyticAt a).comp (f := fun q : ℝ × ℝ × ℂ => q.2.1)
        (x := p) (analyticAt_fst.comp analyticAt_snd)
  have hZ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => q.2.2) p := analyticAt_snd.comp analyticAt_snd
  have argA : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*q.2.1/2) p :=
    (analyticAt_const.mul hA).div_const
  have argZ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*q.2.2/2) p :=
    (analyticAt_const.mul hZ).div_const
  have argZA : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*(q.2.2-q.2.1)/2) p :=
    (analyticAt_const.mul (hZ.sub hA)).div_const
  have hnum := thetaJet_analyticAt_comp hT (analyticAt_const (v := (0 : ℂ))) ht 1
  have hdenA := thetaJet_analyticAt_comp hT (show AnalyticAt ℝ
    (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*q.2.1/2) p from argA) ht 0
  have hdenZ := thetaJet_analyticAt_comp hT (show AnalyticAt ℝ
    (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*q.2.2/2) p from argZ) ht 0
  have hnumZ := thetaJet_analyticAt_comp hT (show AnalyticAt ℝ
    (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*q.2.2/2) p from argZ) ht 1
  have hnumZA := thetaJet_analyticAt_comp hT (show AnalyticAt ℝ
    (fun q : ℝ × ℝ × ℂ => (Real.pi : ℂ)*(q.2.2-q.2.1)/2) p from argZA) ht 0
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have na := mt (thetaJet_zero_iff_rhombic_lattice_of_pos ht (a : ℂ)).mp haL
  have nz := mt (thetaJet_zero_iff_rhombic_lattice_of_pos ht z).mp hz
  unfold thetaA thetaQuotient
  exact (((analyticAt_const.mul hnum).div (analyticAt_const.mul hdenA)
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) na)).pow 2).mul
    ((hnumZA.div hdenZ nz).pow 2) |>.mul
      (analyticAt_complex_exp_real (((hA.sub analyticAt_const).mul analyticAt_const).mul (hnumZ.div hdenZ nz)))

theorem paperKernelParameterDomain_isOpen : IsOpen paperKernelParameterDomain := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,a,z⟩ ⟨ht,ha,hz⟩
  have hT : ∀ᶠ p : ℝ × ℝ × ℂ in 𝓝 (t,a,z), 0 < p.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds ht
  have hA : ∀ᶠ p : ℝ × ℝ × ℂ in 𝓝 (t,a,z), p.2.1 ∈ Ioo (0 : ℝ) 1 :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds ha
  have hjet : AnalyticAt ℝ
      (fun p : ℝ × ℝ × ℂ => thetaJet p.1 0 ((Real.pi : ℂ)*p.2.2/2)) (t,a,z) :=
    thetaJet_analyticAt_comp analyticAt_fst
      ((analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).div_const) ht 0
  have nz := mt (thetaJet_zero_iff_rhombic_lattice_of_pos ht z).mp hz
  filter_upwards [hT,hA,hjet.continuousAt.eventually_ne nz] with p hp hpa hpn
  exact ⟨hp,hpa,mt (thetaJet_zero_iff_rhombic_lattice_of_pos hp p.2.2).mpr hpn⟩

/-- The literal open-domain real-analytic assertion of Proposition 9.5(3). -/
theorem paper_proposition_9_5_joint_analytic :
    IsOpen paperKernelParameterDomain ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ × ℂ => thetaA p.1 p.2.1 p.2.2) paperKernelParameterDomain :=
  ⟨paperKernelParameterDomain_isOpen, fun _ ⟨ht,ha,hz⟩ => thetaA_joint_analyticAt ht ha hz⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_proposition_9_5_joint_analytic
