import TwoAxisHelicoid.PaperMaterialWeightVectors

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- Absolute change of a squared norm under a controlled error. -/
theorem material_square_norm_error {E : Type*} [NormedAddCommGroup E] {x y : E} {r : ℝ}
    (err : ‖x-y‖≤r) : |‖x‖^2-‖y‖^2|≤r*(2*‖y‖+r) := by
  have d := (abs_norm_sub_norm_le x y).trans err
  have hi:= (le_abs_self (‖x‖-‖y‖)).trans d
  rw [show ‖x‖^2-‖y‖^2=(‖x‖-‖y‖)*(‖x‖+‖y‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul d (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((norm_nonneg _).trans err)

/-- A true differentiated vector test approaches the one-component trial
in each direction. The squared norm error has no sheet-count factor. -/
theorem material_trial_value_and_direction {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (χ : ι→ℂ→ℝ) (v : ι→E) (a:E) (δ:ℝ)
    (φ : ℂ→ℝ) {z:ℂ} (sf:DifferentiableAt ℝ φ z) (sc:∀ i,DifferentiableAt ℝ (χ i) z)
    (unit:‖a‖=1) (near:∀ i,‖v i-a‖≤δ) (pos:∀ i,0≤χ i z)
    (one:∑ i,χ i z=1) (zero:∀ e:ℂ,∑ i,fderiv ℝ (χ i) z e=0) :
    let U:=fun x=>∑ i,χ i x • v i
    let Ψ:=fun x=>φ x • U x
    |‖Ψ z‖^2-(φ z)^2| ≤ (|φ z| * δ)*(2*|φ z|+|φ z| * δ) ∧
    ∀ e:ℂ, let d:=fderiv ℝ φ z e
      let R:=(|d|+|φ z| * ∑ i,|fderiv ℝ (χ i) z e|)*δ
      |‖fderiv ℝ Ψ z e‖^2-d^2|≤R*(2*|d|+R) := by
  intro U Ψ
  have sumDer:=HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(sc i).hasFDerivAt.smul_const (v i))
  have du (e:ℂ) : fderiv ℝ U z e=∑ i,fderiv ℝ (χ i) z e • v i := by
    simpa [U] using congrArg (fun L:ℂ→L[ℝ]E=>L e) sumDer.fderiv
  have prod (e:ℂ) : fderiv ℝ Ψ z e=fderiv ℝ φ z e • U z + φ z • fderiv ℝ U z e := by
    have hU:DifferentiableAt ℝ U z:=sumDer.differentiableAt
    have derivative:=congrArg (fun L:ℂ→L[ℝ]E=>L e) (sf.hasFDerivAt.smul hU.hasFDerivAt).fderiv
    rw [show Ψ=φ • U from by ext x; rfl]
    simpa only [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,add_comm] using derivative
  have wc:=sheet_amplitude_sum_error (fun i=>χ i z) v a δ (fun i _=>near i)
  simp_rw [abs_of_nonneg (pos _)] at wc
  rw [one,one_smul,one_mul] at wc
  constructor
  · have dif:‖Ψ z-φ z • a‖≤|φ z| * δ:=by
      change ‖φ z • U z-φ z • a‖≤_
      rw [←smul_sub,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left wc (abs_nonneg _)
    simpa only [norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs] using material_square_norm_error dif
  · intro e
    dsimp only
    have err:=sheet_amplitude_product_error (fun i=>χ i z) (fun i=>fderiv ℝ (χ i) z e)
      v a δ (φ z) (fderiv ℝ φ z e) pos one (zero e) (fun i _=>near i)
    have bound:=material_square_norm_error err
    rw [prod,du]
    simpa only [U,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs] using bound

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_square_norm_error
#print axioms TwoAxisHelicoid.Paper.material_trial_value_and_direction
