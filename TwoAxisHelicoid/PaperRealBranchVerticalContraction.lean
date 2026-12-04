import TwoAxisHelicoid.PaperSpinBranchDiskCharacter
import TwoAxisHelicoid.PaperLocalQuadraticRoot

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology BigOperators

/-- Vertical contraction of the plane; it fixes every real branch value. -/
def spinContractBase (t : unitInterval) (z : ℂ) : ℂ := ⟨z.re,t.1*z.im⟩

theorem spinContractBase_cont : Continuous (fun (p : unitInterval × ℂ) =>spinContractBase p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_re.comp continuous_snd |>.prodMk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_im.comp continuous_snd)))

theorem spinContractBase_norm (t : unitInterval) (z : ℂ) : ‖spinContractBase t z‖≤‖z‖ := by
  have sq (a:ℂ) := Complex.sq_norm a
  have cmp : (t.1*z.im)^2≤z.im^2 := by
    rw [mul_pow]
    have a : t.1^2 ≤ 1 := by nlinarith [t.2.1,t.2.2,mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)]
    exact mul_le_of_le_one_left (sq_nonneg _) a
  have n : ‖spinContractBase t z‖^2≤‖z‖^2 := by
    rw [sq,sq,Complex.normSq_apply,Complex.normSq_apply]
    change z.re*z.re+(t.1*z.im)*(t.1*z.im)≤z.re*z.re+z.im*z.im
    nlinarith
  nlinarith [norm_nonneg z,norm_nonneg (spinContractBase t z)]

theorem spinContractBase_div_nonneg (t : unitInterval) (z : ℂ) : 0≤(spinContractBase t z/z).re := by
  rw [Complex.div_re]
  change 0 ≤ z.re*z.re / Complex.normSq z + (t.1*z.im)*z.im / Complex.normSq z
  rw [mul_assoc]
  exact add_nonneg (div_nonneg (mul_self_nonneg _) (Complex.normSq_nonneg _))
    (div_nonneg (mul_nonneg t.2.1 (mul_self_nonneg _)) (Complex.normSq_nonneg _))

def spinContractRoot (t : unitInterval) (z : ℂ) : ℂ := Complex.sqrt (spinContractBase t z/z)

theorem spinContractRoot_sq (t : unitInterval) (z : ℂ) : (spinContractRoot t z)^2=spinContractBase t z/z :=
  complex_sqrt_square _

theorem spinContractRoot_norm (t : unitInterval) (z : ℂ) : ‖spinContractRoot t z‖≤1 := by
  by_cases nz : z=0
  · subst z; simp [spinContractRoot,Complex.sqrt]
  have sq := congrArg norm (spinContractRoot_sq t z)
  rw [norm_pow,norm_div] at sq
  have one := (div_le_one (norm_pos_iff.mpr nz)).mpr (spinContractBase_norm t z)
  nlinarith [norm_nonneg (spinContractRoot t z)]

theorem spinContractRoot_cont_at (t : unitInterval) {z : ℂ} (nz : z≠0) :
    ContinuousAt (fun (p : unitInterval × ℂ) =>spinContractRoot p.1 p.2) (t,z) :=
  by
    let u := fun (p:unitInterval × ℂ)=>spinContractBase p.1 p.2/p.2
    have c : ContinuousAt u (t,z) := spinContractBase_cont.continuousAt.div continuous_snd.continuousAt nz
    exact (Complex.continuousAt_sqrt (Or.inl (spinContractBase_div_nonneg t z))).comp (f:=u) c

theorem spinContractRoot_times_original (t : unitInterval) (z : ℂ) :
    z*(spinContractRoot t z)^2=spinContractBase t z := by
  rw [spinContractRoot_sq]
  by_cases nz : z=0
  · subst z; apply Complex.ext <;> simp [spinContractBase]
  · exact mul_div_cancel₀ _ nz

theorem spinContractBase_sub_real (t : unitInterval) (z e : ℂ) (real_e : e.im=0) :
    spinContractBase t (z-e)=spinContractBase t z-e := by
  apply Complex.ext <;> simp [spinContractBase,real_e]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinContractRoot_cont_at
#print axioms TwoAxisHelicoid.Paper.spinContractRoot_times_original
