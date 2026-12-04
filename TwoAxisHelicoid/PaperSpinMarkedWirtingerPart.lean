import TwoAxisHelicoid.PaperLocalQuadraticRoot
import Mathlib.Analysis.Complex.Conformal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter
open scoped Topology ComplexConjugate

def spinMarkDz (L:ℂ→L[ℝ]ℂ) : ℂ := (L 1-I*L I)/2
def spinMarkDbar (L:ℂ→L[ℝ]ℂ) : ℂ := (L 1+I*L I)/2
def spinMarkPart (L:ℂ→L[ℝ]ℂ) : ℂ→L[ℂ]ℂ := spinMarkDz L • ContinuousLinearMap.id ℂ ℂ

theorem spinMark_split (L:ℂ→L[ℝ]ℂ) (z:ℂ) : L z=spinMarkDz L*z+spinMarkDbar L*conj z := by
  have repr : z.re • (1:ℂ)+z.im • I=z := by simp [Complex.real_smul,Complex.re_add_im]
  calc L z = (z.re:ℂ)*L 1+(z.im:ℂ)*L I := by
         conv_lhs=>rw [←repr,map_add,map_smul,map_smul]
         rfl
       _=spinMarkDz L*z+spinMarkDbar L*conj z := by
         apply Complex.ext <;> simp [spinMarkDz,spinMarkDbar,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

theorem spinMark_coefficients {L:ℂ→L[ℝ]ℂ} {a b:ℂ} (h:∀ z,L z=a*z+b*conj z) :
    spinMarkDz L=a ∧ spinMarkDbar L=b := by
  have one:=h 1
  have ii:=h I
  simp only [map_one,mul_one,Complex.conj_I] at one ii
  constructor <;> dsimp [spinMarkDz,spinMarkDbar] <;> rw [one,ii] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

theorem spinMark_chart_change {L T:ℂ→L[ℝ]ℂ} {u v:ℂ} (der:∀ z,T z=u*L (v*z)) :
    spinMarkDz T=u*spinMarkDz L*v ∧ spinMarkDbar T=u*spinMarkDbar L*conj v := by
  apply spinMark_coefficients
  intro z
  rw [der,spinMark_split L,map_mul];ring

theorem spinMark_positive_unit {L:ℂ→L[ℝ]ℂ} (pos:‖spinMarkDbar L‖<‖spinMarkDz L‖) {v:ℂ} (nv:v≠0) :
    spinMarkDz L≠0 ∧ L v≠0 ∧ 0<(L v/(spinMarkDz L*v)).re := by
  have nz : spinMarkDz L≠0:=by intro h;rw [h,norm_zero] at pos;exact (norm_nonneg _).not_gt pos
  let δ:=spinMarkDbar L*conj v/(spinMarkDz L*v)
  have less : ‖δ‖<1 := by
    dsimp [δ]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_conj,div_lt_one (mul_pos (norm_pos_iff.mpr nz) (norm_pos_iff.mpr nv))]
    exact mul_lt_mul_of_pos_right pos (norm_pos_iff.mpr nv)
  have dec : L v/(spinMarkDz L*v)=1+δ := by rw [spinMark_split L v,add_div,div_self (mul_ne_zero nz nv)]
  have positive : 0<(L v/(spinMarkDz L*v)).re := by rw [dec,Complex.add_re,Complex.one_re];linarith [(abs_le.mp (Complex.abs_re_le_norm δ)).1]
  exact ⟨nz,fun h=>by simp [h] at positive,positive⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_chart_change
#print axioms TwoAxisHelicoid.Paper.spinMark_positive_unit
