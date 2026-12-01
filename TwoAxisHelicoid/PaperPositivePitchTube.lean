import TwoAxisHelicoid.PaperHelicoidUnitTube
import TwoAxisHelicoid.PaperHelicoidSymmetries
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Actual normal tubes for every positive pitch, obtained by smooth
coordinate transport and the exact Euclidean distance scaling law. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric
open scoped ContDiff Pointwise

def paperTubeParameterScale (c : ℝ) (hc : c≠0) : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  ({ toFun q := ((c*q.1.1,q.1.2),c*q.2)
     invFun q := ((c⁻¹*q.1.1,q.1.2),c⁻¹*q.2)
     left_inv q := by simp [hc]
     right_inv q := by simp [hc]
     map_add' q v := by ext <;> simp [mul_add]
     map_smul' a q := by ext <;> simp [smul_eq_mul] <;> ring } :
     ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ)).toContinuousLinearEquiv

def paperPositivePitchTube (c : ℝ) (hc : 0<c) : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) E3 :=
  ((paperUnitTube.symm.transHomeomorph (paperTubeParameterScale c hc.ne').toHomeomorph).symm).transHomeomorph (Homeomorph.smulOfNeZero c hc.ne')

theorem paperPositivePitchTube_source (c : ℝ) (hc : 0<c) :
    (paperPositivePitchTube c hc).source={q | |q.2|<c} := by
  ext q
  change |c⁻¹*q.2|<1 ↔ |q.2|<c
  rw [abs_mul,abs_inv,abs_of_pos hc]
  rw [← div_eq_inv_mul,div_lt_one hc]

theorem paperPositivePitchTube_target (c : ℝ) (hc : 0<c) :
    (paperPositivePitchTube c hc).target={x | infDist x (helicoidSurface c)<c} := by
  ext x
  change infDist (c⁻¹ • x) (helicoidSurface 1)<1 ↔ infDist x (helicoidSurface c)<c
  have hs : c • helicoidSurface 1=helicoidSurface c := by
    change (fun x : E3 => c • x) '' helicoidSurface 1=helicoidSurface c
    simpa only [mul_one] using helicoidSurface_smul c 1 hc
  have hd := infDist_smul₀ hc.ne' (helicoidSurface 1) (c⁻¹ • x)
  rw [smul_inv_smul₀ hc.ne',hs,Real.norm_eq_abs,abs_of_pos hc] at hd
  rw [hd]
  constructor <;> intro h
  · nlinarith
  · nlinarith

theorem paperPositivePitchTube_apply (c : ℝ) (hc : 0<c) (q : (ℝ × ℝ) × ℝ) :
    paperPositivePitchTube c hc q=helicoidMap c q.1+q.2 • helicoidNormal c q.1 := by
  change c • paperUnitTubeMap ((c⁻¹*q.1.1,q.1.2),c⁻¹*q.2)=_
  rw [paperUnitTubeMap_eq_normal,smul_add,helicoidMap_smul,smul_smul,mul_one,
    ← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul,← helicoidNormal_smul c 1 hc]
  simp only [mul_one,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

theorem paperPositivePitchTube_contDiff (c : ℝ) (hc : 0<c) :
    ContDiff ℝ ∞ (paperPositivePitchTube c hc) :=
  (paperUnitTubeMap_contDiff.comp (paperTubeParameterScale c hc.ne').symm.contDiff).const_smul c

theorem paperPositivePitchTube_inverse_contDiffAt (c : ℝ) (hc : 0<c) {x : E3}
    (hx : x∈(paperPositivePitchTube c hc).target) :
    ContDiffAt ℝ ∞ (paperPositivePitchTube c hc).symm x := by
  change ContDiffAt ℝ ∞ (fun y => paperTubeParameterScale c hc.ne'
    (paperUnitTubeInverse (c⁻¹ • y))) x
  apply (paperTubeParameterScale c hc.ne').contDiff.contDiffAt.comp x
  exact (paperUnitTubeInverse_contDiffAt hx).comp x (contDiff_id.const_smul c⁻¹).contDiffAt

theorem paperPositivePitchTube_infDist (c : ℝ) (hc : 0<c) {q : (ℝ × ℝ) × ℝ}
    (hq : |q.2|<c) :
    infDist (helicoidMap c q.1+q.2 • helicoidNormal c q.1) (helicoidSurface c)=|q.2| := by
  have hs : c • helicoidSurface 1=helicoidSurface c := by
    change (fun x : E3 => c • x) '' helicoidSurface 1=helicoidSurface c
    simpa only [mul_one] using helicoidSurface_smul c 1 hc
  rw [← paperPositivePitchTube_apply c hc]
  change infDist (c • paperUnitTubeMap ((c⁻¹*q.1.1,q.1.2),c⁻¹*q.2)) (helicoidSurface c)=_
  rw [← hs,infDist_smul₀ hc.ne',Real.norm_eq_abs,abs_of_pos hc]
  have hq' : |c⁻¹*q.2|<1 := by
    rw [abs_mul,abs_inv,abs_of_pos hc,← div_eq_inv_mul,div_lt_one hc]
    exact hq
  rw [paperUnitTubeMap_eq_normal,paperUnitTube_infDist hq',abs_mul,abs_inv,abs_of_pos hc,
    ← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperPositivePitchTube_apply
#print axioms TwoAxisHelicoid.Paper.paperPositivePitchTube_infDist
