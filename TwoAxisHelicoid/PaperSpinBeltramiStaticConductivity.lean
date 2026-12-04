import TwoAxisHelicoid.PaperSpinBeltramiChartTransitions
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Elliptic.Planar.Conductivity.LocalCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open DifferentialGeometry.Analysis Set Complex
open scoped ContDiff

def spinMetricColumnA (m : ℂ) : ℝ := (1+m.re)^2 + m.im^2
def spinMetricColumnB (m : ℂ) : ℝ := (1-m.re)^2 + m.im^2
def spinMetricColumnC (m : ℂ) : ℝ := 2*m.im
def spinMetricArea (m : ℂ) : ℝ := 1-(m.re^2+m.im^2)

theorem spinMetricArea_pos {m : ℂ} (hm : ‖m‖<1) : 0<spinMetricArea m := by
  have h := Complex.normSq_eq_norm_sq m
  simp only [Complex.normSq_apply] at h
  unfold spinMetricArea
  nlinarith [norm_nonneg m]

theorem spinMetricColumns_det (m : ℂ) :
    spinMetricColumnA m * spinMetricColumnB m - spinMetricColumnC m ^2 = spinMetricArea m ^2 := by
  simp only [spinMetricColumnA,spinMetricColumnB,spinMetricColumnC,spinMetricArea]
  ring

theorem spinMetricColumnA_pos {m : ℂ} (hm : ‖m‖<1) : 0<spinMetricColumnA m := by
  have h := (abs_le.mp (Complex.abs_re_le_norm m)).1
  have h' : 0<1+m.re := by linarith
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h') (sq_nonneg _)

def spinStaticConductivity (m : ℂ) := planarConductivity (spinMetricColumnA m) (spinMetricColumnB m) (spinMetricColumnC m)

theorem spinStaticConductivity_positive {m : ℂ} (hm : ‖m‖<1) : (spinStaticConductivity m).PosDef :=
  planarConductivity_posDef (spinMetricColumnA_pos hm) ((spinMetricColumns_det m).symm ▸ sq_pos_of_pos (spinMetricArea_pos hm))

theorem spinStaticConductivity_det {m : ℂ} (hm : ‖m‖<1) : (spinStaticConductivity m).det=1 :=
  det_planarConductivity ((spinMetricColumns_det m).symm ▸ sq_pos_of_pos (spinMetricArea_pos hm))

theorem spinStaticConductivity_beltrami {m : ℂ} (hm : ‖m‖<1) :
    beltramiCoefficient (spinStaticConductivity m 1 1) (spinStaticConductivity m 0 0) (-spinStaticConductivity m 0 1) = m := by
  let a := spinMetricColumnA m
  let b := spinMetricColumnB m
  let c := spinMetricColumnC m
  let d := spinMetricArea m
  have hd : 0<d := spinMetricArea_pos hm
  have hdet : a*b-c^2=d^2 := spinMetricColumns_det m
  have hs : Real.sqrt (a*b-c^2)=d := by rw [hdet,Real.sqrt_sq hd.le]
  have ha : spinStaticConductivity m 1 1 = d⁻¹*a := by change (Real.sqrt (a*b-c^2))⁻¹*a=d⁻¹*a; rw [hs]
  have hb : spinStaticConductivity m 0 0 = d⁻¹*b := by change (Real.sqrt (a*b-c^2))⁻¹*b=d⁻¹*b; rw [hs]
  have hc : -spinStaticConductivity m 0 1 = d⁻¹*c := by change -((Real.sqrt (a*b-c^2))⁻¹ * (-c))=d⁻¹*c; rw [hs]; ring
  have h1 : d⁻¹*a*(d⁻¹*b)-(d⁻¹*c)^2=1 := by field_simp [hd.ne']; nlinarith [hdet]
  have hsum : a+b+2*d=4 := by dsimp [a,b,d,spinMetricColumnA,spinMetricColumnB,spinMetricArea]; ring
  have hden : d⁻¹*a + d⁻¹*b + 2*Real.sqrt (d⁻¹*a*(d⁻¹*b)-(d⁻¹*c)^2) = 4/d := by
    rw [h1,Real.sqrt_one]; field_simp [hd.ne']; linarith
  rw [ha,hb,hc,beltramiCoefficient,hden]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) hd.ne'))).mpr
  have hdiff : d⁻¹*a - d⁻¹*b = 4*m.re/d := by
    dsimp [a,b,spinMetricColumnA,spinMetricColumnB]
    field_simp [hd.ne']
    ring
  have him : 2 * (d⁻¹*c) = 4*m.im/d := by
    dsimp [c,spinMetricColumnC]
    field_simp [hd.ne']
    ring
  rw [hdiff,him]
  calc
    _ = ((4/d:ℝ):ℂ) * ((m.re:ℂ) + m.im*Complex.I) := by push_cast; ring
    _ = _ := by rw [Complex.re_add_im,mul_comm]


theorem spinStaticConductivity_smooth {m : ℂ→ℂ} {V : Set ℂ} (hs : ContDiffOn ℝ ∞ m V)
    (hn : ∀ z∈V, ‖m z‖<1) (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z=>spinStaticConductivity (m z) i j) V := by
  have hr := Complex.reCLM.contDiff.comp_contDiffOn hs
  have hi := Complex.imCLM.contDiff.comp_contDiffOn hs
  apply contDiffOn_planarConductivity
  · exact ((contDiffOn_const.add hr).pow 2).add (hi.pow 2)
  · exact ((contDiffOn_const.sub hr).pow 2).add (hi.pow 2)
  · exact contDiffOn_const.mul hi
  · intro z hz
    rw [spinMetricColumns_det]
    exact sq_pos_of_pos (spinMetricArea_pos (hn z hz))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinStaticConductivity_beltrami
