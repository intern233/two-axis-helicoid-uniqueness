import TwoAxisHelicoid.PaperKernelJointAnalytic
import TwoAxisHelicoid.EllipticParameterAnalytic
import TwoAxisHelicoid.SigmaAllPositive

/-!
# Literal joint analyticity of the varying Weierstrass functions

The varying lattice complement is an actual open subset of ℝ × ℂ. The
Weierstrass family below uses mathlib's lattice Weierstrass function, with
an irrelevant zero extension to nonpositive heights. On the positive
height domain this is definitionally the lattice function of the paper.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
attribute [local irreducible] thetaJet thetaScaledJet thetaSigma thetaZeta thetaLogSecond

/-- The actual scaled theta jets are jointly real analytic. -/
theorem thetaScaledJet_joint_analyticAt {t : ℝ} (ht : 0 < t) (j : ℕ) (z : ℂ) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => thetaScaledJet p.1 j p.2) (t,z) := by
  unfold thetaScaledJet
  exact analyticAt_const.mul (thetaJet_analyticAt_comp analyticAt_fst
    (analyticAt_const.mul analyticAt_snd) ht j)

/-- The actual normalized sigma family, with no restriction on z. -/
theorem thetaSigma_joint_analyticAt {t : ℝ} (ht : 0 < t) (z : ℂ) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => thetaSigma p.1 p.2) (t,z) := by
  have he := (thetaEtaExpression_analyticAt ht).comp
    (f := fun p : ℝ × ℂ => p.1) (x := (t,z)) analyticAt_fst
  have h1 : AnalyticAt ℝ (fun p : ℝ × ℂ => thetaScaledJet p.1 1 0) (t,z) := by
    simpa only [Function.comp_def] using!
      (thetaScaledJet_joint_analyticAt ht 1 0).comp
        (f := fun p : ℝ × ℂ => (p.1,(0:ℂ))) (x := (t,z))
          (analyticAt_fst.prod analyticAt_const)
  unfold thetaSigma
  exact ((analyticAt_complex_exp_real ((he.mul (analyticAt_snd.pow 2)).div_const)).mul
    (thetaScaledJet_joint_analyticAt ht 0 z)).div h1 (thetaScaledJet_one_ne_zero_of_pos ht)

/-- The exact moving lattice complement, without an additional exclusion. -/
def paperEllipticParameterDomain : Set (ℝ × ℂ) :=
  {p | ∃ ht : 0 < p.1, p.2 ∉ (rhombicPeriodPair p.1 ht).lattice}

theorem paperEllipticParameterDomain_isOpen : IsOpen paperEllipticParameterDomain := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hT : ∀ᶠ p : ℝ × ℂ in 𝓝 (t,z), 0 < p.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds ht
  have nz : thetaScaledJet t 0 z ≠ 0 :=
    mt (thetaScaledJet_zero_iff_lattice_of_pos ht ht z).mp hz
  filter_upwards [hT,(thetaScaledJet_joint_analyticAt ht 0 z).continuousAt.eventually_ne nz]
    with p hp hpn
  exact ⟨hp,mt (thetaScaledJet_zero_iff_lattice_of_pos hp hp p.2).mpr hpn⟩

theorem thetaZeta_joint_analyticAt {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => thetaZeta p.1 p.2) (t,z) := by
  have he := (thetaEtaExpression_analyticAt ht).comp
    (f := fun p : ℝ × ℂ => p.1) (x := (t,z)) analyticAt_fst
  have nz := mt (thetaScaledJet_zero_iff_lattice_of_pos ht ht z).mp hz
  unfold thetaZeta
  exact ((thetaScaledJet_joint_analyticAt ht 1 z).div
    (thetaScaledJet_joint_analyticAt ht 0 z) nz).add (he.mul analyticAt_snd)

theorem thetaLogSecond_joint_analyticAt {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => thetaLogSecond p.1 p.2) (t,z) := by
  have nz := mt (thetaScaledJet_zero_iff_lattice_of_pos ht ht z).mp hz
  have h0 := thetaScaledJet_joint_analyticAt ht 0 z
  have h1 := thetaScaledJet_joint_analyticAt ht 1 z
  have h2 := thetaScaledJet_joint_analyticAt ht 2 z
  simpa only [thetaLogSecond_scaled] using! ((h1.div h0 nz).pow 2).sub (h2.div h0 nz)

noncomputable def paperWeierstrassFamily (t : ℝ) (z : ℂ) : ℂ :=
  if ht : 0 < t then (rhombicPeriodPair t ht).weierstrassP z else 0

@[simp] theorem paperWeierstrassFamily_of_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    paperWeierstrassFamily t z = (rhombicPeriodPair t ht).weierstrassP z := by
  simp only [paperWeierstrassFamily,dite_eq_left ht]

/-- Joint analyticity refers to the actual Weierstrass series family, not
merely an auxiliary theta expression. -/
theorem paperWeierstrassFamily_joint_analyticAt {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => paperWeierstrassFamily p.1 p.2) (t,z) := by
  have he := (thetaEtaExpression_analyticAt ht).comp
    (f := fun p : ℝ × ℂ => p.1) (x := (t,z)) analyticAt_fst
  apply ((thetaLogSecond_joint_analyticAt ht hz).sub he).congr
  filter_upwards [paperEllipticParameterDomain_isOpen.mem_nhds (show (t,z) ∈
    paperEllipticParameterDomain from ⟨ht,hz⟩)] with p hp
  rcases hp with ⟨hpt,hpz⟩
  change thetaLogSecond p.1 p.2-thetaEtaExpression p.1 = paperWeierstrassFamily p.1 p.2
  rw [paperWeierstrassFamily_of_pos hpt,
    thetaLogSecond_eq_weierstrassP_add_eta_of_pos hpt hpt hpz]
  exact add_sub_cancel_right _ _

/-- All joint analyticity assertions for σ, ζ and ℘ in Lemma 2.7(3). -/
theorem paper_lemma_2_7_joint_analytic :
    IsOpen paperEllipticParameterDomain ∧
    AnalyticOnNhd ℝ (fun p : ℝ × ℂ => paperWeierstrassFamily p.1 p.2)
      paperEllipticParameterDomain ∧
    AnalyticOnNhd ℝ (fun p : ℝ × ℂ => thetaZeta p.1 p.2)
      paperEllipticParameterDomain ∧
    AnalyticOnNhd ℝ (fun p : ℝ × ℂ => thetaSigma p.1 p.2) (Ioi 0 ×ˢ univ) :=
  ⟨paperEllipticParameterDomain_isOpen,
    fun _ ⟨ht,hz⟩ => paperWeierstrassFamily_joint_analyticAt ht hz,
    fun _ ⟨ht,hz⟩ => thetaZeta_joint_analyticAt ht hz,
    fun _ hp => thetaSigma_joint_analyticAt hp.1 _⟩

theorem paperWeierstrassFamily_holomorphic {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (paperWeierstrassFamily t) z := by
  have h := (rhombicPeriodPair t ht).analyticOnNhd_weierstrassP z hz
  have he : paperWeierstrassFamily t = (rhombicPeriodPair t ht).weierstrassP :=
    funext (paperWeierstrassFamily_of_pos ht)
  rw [he]
  exact h

theorem thetaZeta_holomorphic {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) : AnalyticAt ℂ (thetaZeta t) z := by
  have nz := mt (thetaScaledJet_zero_iff_lattice_of_pos ht ht z).mp hz
  unfold thetaZeta
  exact ((thetaScaledJet_analyticAt ht 1 z).div (thetaScaledJet_analyticAt ht 0 z) nz).add
    (analyticAt_const.mul analyticAt_id)

/-- The parameter corollaries, including the two independent variables of G. -/
theorem thetaG_joint_analyticAt {t a : ℝ} (ht : 0 < t) (ha : a ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => thetaG p.1 p.2) (t,a) := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have hA : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.2 : ℂ)) (t,a) := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply] using!
      (Complex.ofRealCLM.analyticAt a).comp (f := fun p : ℝ × ℝ => p.2)
        (x := (t,a)) analyticAt_snd
  have hL := (thetaLogSecond_joint_analyticAt ht haL).comp
    (f := fun p : ℝ × ℝ => (p.1,(p.2 : ℂ))) (x := (t,a))
      (analyticAt_fst.prod hA)
  have hquot : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.pi / p.1) (t,a) :=
    analyticAt_const.div analyticAt_fst ht.ne'
  have hquotC := (Complex.ofRealCLM.analyticAt (Real.pi/t)).comp
    (f := fun p : ℝ × ℝ => Real.pi/p.1) (x := (t,a)) hquot
  simpa only [thetaG,thetaLogSecond,Function.comp_def,Complex.ofRealCLM_apply] using!
    hL.sub hquotC

theorem paper_e_analyticAt {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun s : ℝ => paperWeierstrassFamily s 1) t := by
  have h1 : (1:ℂ) ∉ (rhombicPeriodPair t ht).lattice := by
    simpa only [Complex.ofReal_one] using real_not_mem_rhombic_lattice_of_pos ht
      (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
  exact (paperWeierstrassFamily_joint_analyticAt ht h1).comp
    (f := fun s : ℝ => (s,(1:ℂ))) (x := t) (analyticAt_id.prod analyticAt_const)

theorem paper_nu_analyticAt {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun s : ℝ => (Real.pi/s : ℂ)-thetaEtaExpression s) t := by
  have hs : AnalyticAt ℝ (fun s : ℝ => (s:ℂ)) t := Complex.ofRealCLM.analyticAt t
  exact (analyticAt_const.div hs (Complex.ofReal_ne_zero.mpr ht.ne')).sub
    (thetaEtaExpression_analyticAt ht)

theorem paper_F_analyticAt {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun s : ℝ => thetaEtaExpression s+paperWeierstrassFamily s 1) t :=
  (thetaEtaExpression_analyticAt ht).add (paper_e_analyticAt ht)

/-- The holomorphic clauses are stated for each actual family, including σ
at lattice zeros. -/
theorem paper_lemma_2_7_holomorphic {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℂ (paperWeierstrassFamily t) (rhombicPeriodPair t ht).latticeᶜ ∧
    AnalyticOnNhd ℂ (thetaZeta t) (rhombicPeriodPair t ht).latticeᶜ ∧
    AnalyticOnNhd ℂ (thetaSigma t) univ :=
  ⟨fun _ hz => paperWeierstrassFamily_holomorphic ht hz,
    fun _ hz => thetaZeta_holomorphic ht hz,
    fun z _ => thetaSigma_analyticAt ht z⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_lemma_2_7_joint_analytic
#print axioms TwoAxisHelicoid.thetaG_joint_analyticAt
