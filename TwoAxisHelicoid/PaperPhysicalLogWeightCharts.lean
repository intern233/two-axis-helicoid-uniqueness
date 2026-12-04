import TwoAxisHelicoid.PaperActualAbelianLogCover
import TwoAxisHelicoid.PaperDeckLocalizationIdentity
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology
open scoped Topology ContDiff

def localLogAngle {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) (i:ι) (z:ℂ) : ℝ :=
  (punctureLogSection p o w i z).im/(2*Real.pi)

def localLogWeight {ι:Type*} [Fintype ι] (p:ι→ℂ) (o:ℂ) (n:ℕ) (w:punctureLogFiber p o) (z:ℂ) : ℝ :=
  ∏ i,deckWindowWeight n (localLogAngle p o w i z)

theorem localLogWeight_at_center {ι:Type*} [Fintype ι] (p:ι→ℂ) (o:ℂ) (n:ℕ) (w:punctureLogFiber p o) :
    localLogWeight p o n w o=actualLogFiberWeight p o n w := by
  simp only [localLogWeight,actualLogFiberWeight,localLogAngle,punctureLogSection_center]

theorem localLogWeight_shift {ι:Type*} [Fintype ι] (p:ι→ℂ) (o:ℂ) (n:ℕ)
    (w:punctureLogFiber p o) (k:ι→ℤ) (z:ℂ) :
    localLogWeight p o n (punctureLogShift p o w k) z=
      deckTensorWeight n (fun i=>localLogAngle p o w i z) k := by
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change ((w.1 i+(k i:ℂ)*(2*Real.pi*Complex.I)+Complex.log ((z-p i)/(o-p i))).im)/(2*Real.pi)=
    (w.1 i+Complex.log ((z-p i)/(o-p i))).im/(2*Real.pi)+k i
  simp [Complex.mul_im,Complex.mul_re]
  field_simp
  ring

theorem localLogAngle_physical_deriv {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) (i:ι)
    {γ:ℝ→ℂ} {t:ℝ} {V:ℂ} (dγ:HasDerivAt γ V t) (atCenter:γ t=o) :
    HasDerivAt (fun s=>localLogAngle p o w i (γ s)) ((V/(o-p i)).im/(2*Real.pi)) t := by
  have away (j:ι):o≠p j:=sub_ne_zero.mp ((w.2 j) ▸ Complex.exp_ne_zero _)
  have h:=punctureLogSection_derivative p o w (punctureLogPatch_center p away) i
  have h':HasDerivAt (punctureLogSection p o w i) (o-p i)⁻¹ (γ t):=atCenter.symm ▸ h
  have c:=h'.complexToReal_fderiv.comp_hasDerivAt t dγ
  have v:HasDerivAt (fun s=>punctureLogSection p o w i (γ s)) (V/(o-p i)) t:=by
    simpa [div_eq_mul_inv,mul_comm,Function.comp_def] using c
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t v).div_const _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localLogWeight_shift
#print axioms TwoAxisHelicoid.Paper.localLogAngle_physical_deriv
