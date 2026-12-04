import TwoAxisHelicoid.PaperParabolicActualLeafJets
import TwoAxisHelicoid.PaperParabolicMaximumHessian
import TwoAxisHelicoid.PaperParabolicDirectionalRules
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem parabolicD_translate (i:Fin 2) (f:ℂ→ℝ) (z t:ℂ):
    parabolicD i (fun w=>f (z+w)) t=parabolicD i f (z+t):=by
  unfold parabolicD;rw [fderiv_comp_add_left]

theorem parabolicD_eventual {f g:ℂ→ℝ} {x:ℂ} (h:f=ᶠ[𝓝 x] g) (j:Fin 2):
    parabolicD j f=ᶠ[𝓝 x] parabolicD j g:=by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with t ht
  exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D (parabolicBasis j)) ht

theorem parabolic_actual_hessian_of_germs {ι:Type*} (z:ι→ℂ) (r:ι→ℝ) (rp:∀i,0≤r i)
    (h:ℂ→ℝ) (H:ι→ℂ→ℝ) (J:UniformSmoothJetsAt H (fun _=>0))
    (eq:∀q,(fun t=>h (z q+t))=ᶠ[𝓝 0] (fun t=>r q*H q t)):
    ∃K:ℝ,0<K ∧ ∀q i j, |parabolicD i (parabolicD j h) (z q)|≤K*r q:=by
  obtain ⟨B,bd⟩:=J.fderiv.fderiv.bounded_values
  let K:=|B|+1
  have kp:0<K:=by dsimp [K];positivity
  refine ⟨K,kp,?_⟩
  intro q i j
  have sm:ContDiffAt ℝ 2 (H q) 0:=(J.smooth q).of_le (by simp)
  have scale:(fun t=>parabolicD j (fun w=>r q*H q w) t)=ᶠ[𝓝 0] (fun t=>r q*parabolicD j (H q) t):=by
    filter_upwards [sm.eventually (by norm_num)] with t ht
    exact parabolicD_scale j _ (ht.differentiableAt (by norm_num))
  have de:=((parabolicD_eventual (parabolicD_eventual (eq q) j) i).trans (parabolicD_eventual scale i)).self_of_nhds
  have ds:DifferentiableAt ℝ (parabolicD j (H q)) 0:=(ContinuousLinearMap.apply ℝ ℝ (parabolicBasis j)).differentiableAt.comp 0
    ((sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  rw [parabolicD_scale i _ ds] at de
  change parabolicD i (parabolicD j (fun t=>h (z q+t))) 0 = _ at de
  have trans:parabolicD j (fun t=>h (z q+t))=(fun w=>parabolicD j h (z q+w)):=funext fun _=>parabolicD_translate j h _ _
  rw [trans,parabolicD_translate,add_zero] at de
  rw [de,abs_mul,abs_of_nonneg (rp q),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (rp q)
  change |fderiv ℝ (fun w=>fderiv ℝ (H q) w (parabolicBasis j)) 0 (parabolicBasis i)|≤K
  rw [parabolic_hessian_apply sm,←Real.norm_eq_abs]
  have one(a:Fin 2):‖parabolicBasis a‖=1:=by fin_cases a <;> simp [parabolicBasis]
  let d:=fderiv ℝ (fderiv ℝ (H q)) 0
  calc
    _ ≤ ‖d (parabolicBasis i)‖*‖parabolicBasis j‖:=ContinuousLinearMap.le_opNorm _ _
    _ = ‖d (parabolicBasis i)‖:=by rw [one,mul_one]
    _ ≤ ‖d‖*‖parabolicBasis i‖:=d.le_opNorm _
    _ ≤ K:=by rw [one,mul_one];exact (bd q).trans ((le_abs_self B).trans (by dsimp [K];linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_actual_hessian_of_germs
