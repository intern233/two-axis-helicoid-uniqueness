import TwoAxisHelicoid.PaperAbelianDeckTensor
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology
open scoped Topology ContDiff

/-- A simultaneous choice of actual logarithms over the punctured plane. -/
def punctureLogFiber {ι:Type*} (p:ι→ℂ) (z:ℂ) :=
  {w:ι→ℂ // ∀ i,Complex.exp (w i)=z-p i}

def punctureLogShift {ι:Type*} (p:ι→ℂ) (z:ℂ) (w:punctureLogFiber p z) (k:ι→ℤ) : punctureLogFiber p z :=
  ⟨fun i=>w.1 i+(k i:ℂ)*(2*Real.pi*Complex.I),fun i=>
    (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k i,rfl⟩).trans (w.2 i)⟩

theorem punctureLogShift_bijective {ι:Type*} (p:ι→ℂ) (z:ℂ) (w:punctureLogFiber p z) :
    Bijective (punctureLogShift p z w) := by
  constructor
  · intro k l h
    funext i
    have h':w.1 i+(k i:ℂ)*(2*Real.pi*Complex.I)=w.1 i+(l i:ℂ)*(2*Real.pi*Complex.I):=
      congrArg (fun (u:punctureLogFiber p z)=>u.1 i) h
    have nz:(2*(Real.pi:ℂ)*Complex.I)≠0:=by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    exact_mod_cast (mul_right_cancel₀ nz (add_left_cancel h'))
  · intro v
    choose k hk using fun i=>Complex.exp_eq_exp_iff_exists_int.mp ((v.2 i).trans (w.2 i).symm)
    exact ⟨k,Subtype.ext (funext fun i=>(hk i).symm)⟩

theorem punctureLogShift_arg {ι:Type*} (p:ι→ℂ) (z:ℂ) (w:punctureLogFiber p z) (k:ι→ℤ) (i:ι) :
    ((punctureLogShift p z w k).1 i).im/(2*Real.pi)=(w.1 i).im/(2*Real.pi)+k i := by
  simp [punctureLogShift,Complex.mul_im,Complex.mul_re]
  field_simp

def actualLogFiberWeight {ι:Type*} [Fintype ι] (p:ι→ℂ) (z:ℂ) (n:ℕ) (w:punctureLogFiber p z):ℝ :=
  ∏ i,deckWindowWeight n ((w.1 i).im/(2*Real.pi))

/-- The square partition sums over every actual lift, without a preferred
principal branch; arbitrary (including repeated) puncture labels are allowed. -/
theorem actualLogFiberWeight_partition {ι:Type*} [Fintype ι] (p:ι→ℂ) (z:ℂ)
    (away:∀ i,z≠p i) (n:ℕ) [NeZero n] :
    ∑' w:punctureLogFiber p z,(actualLogFiberWeight p z n w)^2=1 := by
  let w:punctureLogFiber p z:=⟨fun i=>Complex.log (z-p i),fun i=>Complex.exp_log (sub_ne_zero.mpr (away i))⟩
  let E: (ι→ℤ)≃punctureLogFiber p z:=Equiv.ofBijective _ (punctureLogShift_bijective p z w)
  rw [←E.tsum_eq (fun u=>(actualLogFiberWeight p z n u)^2)]
  have weight (k:ι→ℤ):actualLogFiberWeight p z n (E k)=deckTensorWeight n (fun i=>(w.1 i).im/(2*Real.pi)) k := by
    change ∏ i,deckWindowWeight n (((punctureLogShift p z w k).1 i).im/(2*Real.pi))=_
    simp only [punctureLogShift_arg,deckTensorWeight]
  simp_rw [weight]
  exact deckTensorWeight_integer_partition n _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctureLogShift_bijective
#print axioms TwoAxisHelicoid.Paper.actualLogFiberWeight_partition
