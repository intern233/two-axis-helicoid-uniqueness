import TwoAxisHelicoid.PaperSpinStarCurveVelocity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function
open scoped Topology ContDiff Manifold BigOperators

def spinBranchRay (e : ℂ) : ℂ := orientationRay (planeOrientationDirection (e-I))

theorem real_branch_distance_lower (e : ℂ) (real_e : e.im=0) : 1≤‖e-I‖ := by
  have h := Complex.abs_im_le_norm (e-I)
  simpa [real_e] using h

theorem distinct_real_branch_rays {e f : ℂ} (re : e.im=0) (rf : f.im=0)
    (eq : spinBranchRay e=spinBranchRay f) : e=f := by
  have ze : e-I≠0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (real_branch_distance_lower e re))
  have zf : f-I≠0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (real_branch_distance_lower f rf))
  have a := planeOrientationDirection_reconstruct ze
  have b := planeOrientationDirection_reconstruct zf
  change ‖e-I‖ • spinBranchRay e=e-I at a
  change ‖f-I‖ • spinBranchRay f=f-I at b
  rw [eq] at a
  have ai := congrArg Complex.im a
  have bi := congrArg Complex.im b
  simp only [Complex.smul_im,smul_eq_mul,Complex.sub_im,Complex.I_im,re,rf,zero_sub] at ai bi
  have inz : (spinBranchRay f).im ≠ 0 := by intro h; rw [h,mul_zero] at ai; norm_num at ai
  have len := mul_right_cancel₀ inz (ai.trans bi.symm)
  rw [len,b] at a
  exact sub_left_inj.mp a.symm

def spinStarBasis (S : Finset ℂ) (e z : ℂ) : ℂ :=
  ∏ f∈S.erase e, (z-spinBranchRay f)/(spinBranchRay e-spinBranchRay f)

theorem spinStarBasis_self (S : Finset ℂ) (rs : ∀ e∈S,e.im=0) (e : ℂ) (he : e∈S) :
    spinStarBasis S e (spinBranchRay e)=1 := by
  classical
  apply Finset.prod_eq_one
  intro f hf
  apply div_self
  exact sub_ne_zero.mpr fun h=>(Finset.mem_erase.mp hf).1 (distinct_real_branch_rays (rs e he)
    (rs f (Finset.mem_of_mem_erase hf)) h).symm

theorem spinStarBasis_other (S : Finset ℂ) (e f : ℂ) (hf : f∈S) (ne : f≠e) :
    spinStarBasis S e (spinBranchRay f)=0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,hf⟩)
  simp

def spinStarProfile (S A : Finset ℂ) (z : ℂ) : ℝ :=
  1/2+∑ e∈A,(‖e-I‖+1)*Complex.normSq (spinStarBasis S e z)

theorem spinStarProfile_pos (S A : Finset ℂ) (z : ℂ) : 0<spinStarProfile S A z := by
  apply add_pos_of_pos_of_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem spinStarProfile_smooth (S A : Finset ℂ) : ContDiff ℝ ∞ (spinStarProfile S A) := by
  have basis (e : ℂ) : ContDiff ℝ ∞ (spinStarBasis S e) := by
    unfold spinStarBasis
    simp only [div_eq_mul_inv]
    fun_prop
  have ns : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun z : ℂ => z.re*z.re+z.im*z.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have term (e : ℂ) : ContDiff ℝ ∞ (fun z=>(‖e-I‖+1)*Complex.normSq (spinStarBasis S e z)) :=
    contDiff_const.mul (ns.comp (basis e))
  unfold spinStarProfile
  fun_prop (disch := assumption)

theorem spinStarProfile_table (S A : Finset ℂ) (rs : ∀ e∈S,e.im=0) {e : ℂ} (he:e∈S) :
    spinStarProfile S A (spinBranchRay e)=1/2 + if e∈A then ‖e-I‖+1 else 0 := by
  classical
  unfold spinStarProfile
  congr 1
  by_cases mem : e∈A
  · simp only [mem,ite_true]
    rw [Finset.sum_eq_single e]
    · rw [spinStarBasis_self S rs e he]; simp
    · intro b _ neq
      rw [spinStarBasis_other S b e he neq.symm,Complex.normSq_zero,mul_zero]
    · exact fun no=>False.elim (no mem)
  · simp only [mem,ite_false]
    apply Finset.sum_eq_zero
    intro b hb
    have ne : e≠b := fun eq=>mem (eq ▸ hb)
    rw [spinStarBasis_other S b e he ne,Complex.normSq_zero,mul_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinStarProfile_smooth
#print axioms TwoAxisHelicoid.Paper.spinStarProfile_table
