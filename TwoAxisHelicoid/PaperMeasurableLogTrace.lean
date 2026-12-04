import TwoAxisHelicoid.PaperCompactLogCoverTests
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

def principalLogAngles {ι:Type*} (p:ι→ℂ) (z:ℂ) (i:ι):ℝ:=(Complex.log (z-p i)).im/(2*Real.pi)

def logAngularSpeed {ι:Type*} (p:ι→ℂ) (z V:ℂ) (i:ι):ℝ:=(V/(z-p i)).im/(2*Real.pi)

def deckLogTraceError {ι:Type} [Fintype ι] [DecidableEq ι] (p:ι→ℂ) (n:ℕ) (z V:ℂ):ℝ:=
  ∑' k:ι→ℤ,(∑ i,deckTensorPartial n (principalLogAngles p z) k i*logAngularSpeed p z V i)^2

theorem deckWindowWeight_smooth (n:ℕ):ContDiff ℝ ∞ (deckWindowWeight n) := by
  exact (deckSquareBump_smooth.comp (contDiff_id.div_const _)).div_const _

theorem deckLogTraceError_measurable {ι:Type} [Fintype ι] [DecidableEq ι] (p:ι→ℂ) (n:ℕ) (V:ℂ):
    Measurable (fun z=>deckLogTraceError p n z V) := by
  have a (i:ι):Measurable (fun z=>principalLogAngles p z i):=by
    unfold principalLogAngles
    fun_prop
  have b (i:ι):Measurable (fun z=>logAngularSpeed p z V i):=by
    unfold logAngularSpeed
    fun_prop
  have w:= (deckWindowWeight_smooth n).continuous.measurable
  have d:= ((deckWindowWeight_smooth n).continuous_deriv (by simp)).measurable
  apply Measurable.tsum
  intro k
  apply Measurable.pow_const
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.mul _ (b i)
  apply Measurable.mul
  · apply Finset.measurable_fun_prod
    intro j _
    exact w.comp ((a j).add_const _)
  · exact d.comp ((a i).add_const _)

theorem actualLogFiber_dirichlet_eq_trace {ι:Type} [Fintype ι] [DecidableEq ι]
    (p:ι→ℂ) (o:ℂ) (away:∀ i,o≠p i) (n:ℕ) {γ:ℝ→ℂ} {t:ℝ} {V:ℂ} (dγ:HasDerivAt γ V t) (center:γ t=o) :
    ∑' u:punctureLogFiber p o,(deriv (fun s=>localLogWeight p o n u (γ s)) t)^2=deckLogTraceError p n o V := by
  let w:punctureLogFiber p o:=⟨fun i=>Complex.log (o-p i),fun i=>Complex.exp_log (sub_ne_zero.mpr (away i))⟩
  let E:(ι→ℤ)≃punctureLogFiber p o:=Equiv.ofBijective _ (punctureLogShift_bijective p o w)
  let q:=fun s i=>localLogAngle p o w i (γ s)
  have base:q t=principalLogAngles p o:=by
    funext i
    change (punctureLogSection p o w i (γ t)).im/(2*Real.pi)=_
    rw [center,punctureLogSection_center]
    rfl
  rw [←E.tsum_eq (fun u=>(deriv (fun s=>localLogWeight p o n u (γ s)) t)^2)]
  apply tsum_congr
  intro k
  have eq:(fun s=>localLogWeight p o n (E k) (γ s))=(fun s=>deckTensorWeight n (q s) k):=
    funext fun s=>localLogWeight_shift p o n w k (γ s)
  rw [eq,(deckTensorWeight_hasDerivAt n q (logAngularSpeed p o V) t
    (fun i=>localLogAngle_physical_deriv p o w i dγ center) k).deriv,base]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckLogTraceError_measurable
#print axioms TwoAxisHelicoid.Paper.actualLogFiber_dirichlet_eq_trace
