import TwoAxisHelicoid.PaperStandardStatements

/-! The literal stereographic conventions of Definition 2.4 and Lemma
2.5(1), with the excluded north pole identified geometrically. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Real

theorem unit_normal_coordinate_sq {n : E3} (hn : ‖n‖=1) :
    n 0^2+n 1^2+n 2^2=1 := by
  have h := EuclideanSpace.real_norm_sq_eq n
  simpa only [hn,one_pow,Fin.sum_univ_three] using h.symm

theorem unit_normal_north_iff {n : E3} (hn : ‖n‖=1) : n 2=1 ↔ n=e3 := by
  constructor
  · intro h
    have normsq := unit_normal_coordinate_sq hn
    have h0 : n 0=0 := by nlinarith [sq_nonneg (n 1)]
    have h1 : n 1=0 := by nlinarith [sq_nonneg (n 0)]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e3,h0,h1,h]
  · rintro rfl
    rfl

theorem stereoGauss_real (n : E3) : (stereoGauss n).re=n 0/(1-n 2) := by
  unfold stereoGauss
  rw [show (1 : ℂ)-(n 2 : ℂ)=((1-n 2 : ℝ) : ℂ) by simp]
  rw [Complex.div_ofReal_re]
  simp

theorem stereoGauss_imaginary (n : E3) : (stereoGauss n).im=n 1/(1-n 2) := by
  unfold stereoGauss
  rw [show (1 : ℂ)-(n 2 : ℂ)=((1-n 2 : ℝ) : ℂ) by simp]
  rw [Complex.div_ofReal_im]
  simp

theorem stereoGauss_norm_sq {n : E3} (hn : ‖n‖=1) (hp : n≠e3) :
    ‖stereoGauss n‖^2=(1+n 2)/(1-n 2) := by
  have den : 1-n 2≠0 := sub_ne_zero.mpr (fun h => hp ((unit_normal_north_iff hn).mp h.symm))
  rw [Complex.sq_norm,Complex.normSq_apply,stereoGauss_real,stereoGauss_imaginary]
  have h := unit_normal_coordinate_sq hn
  field_simp
  nlinarith

/-- Inverse stereographic projection with the paper's sign convention. -/
def inverseStereoGauss (g : ℂ) : E3 :=
  (‖g‖^2+1)⁻¹ • coordinateToEuclidean ![2*g.re,2*g.im,‖g‖^2-1]

theorem inverseStereoGauss_stereoGauss {n : E3} (hn : ‖n‖=1) (hp : n≠e3) :
    inverseStereoGauss (stereoGauss n)=n := by
  have den : 1-n 2≠0 := sub_ne_zero.mpr (fun h => hp ((unit_normal_north_iff hn).mp h.symm))
  have coeff : (‖stereoGauss n‖^2+1)⁻¹=(1-n 2)/2 := by
    rw [stereoGauss_norm_sq hn hp]
    field_simp
    ring
  unfold inverseStereoGauss
  rw [coeff]
  apply PiLp.ext
  intro i
  fin_cases i
  · change ((1-n 2)/2)*(2*(stereoGauss n).re)=n 0
    rw [stereoGauss_real]
    field_simp
  · change ((1-n 2)/2)*(2*(stereoGauss n).im)=n 1
    rw [stereoGauss_imaginary]
    field_simp
  · change ((1-n 2)/2)*(‖stereoGauss n‖^2-1)=n 2
    rw [stereoGauss_norm_sq hn hp]
    field_simp
    ring

theorem stereoGauss_unit_iff_equator {n : E3} (hn : ‖n‖=1) :
    ‖stereoGauss n‖=1 ↔ n 2=0 := by
  by_cases hp : n=e3
  · subst n
    simp [stereoGauss,e3]
  have den : 1-n 2≠0 := sub_ne_zero.mpr (fun h => hp ((unit_normal_north_iff hn).mp h.symm))
  constructor
  · intro h
    have hsq := stereoGauss_norm_sq hn hp
    rw [h,one_pow] at hsq
    have e := (div_eq_iff den).mp hsq.symm
    linarith
  · intro h
    have hsq := stereoGauss_norm_sq hn hp
    simp only [h,add_zero,sub_zero,div_one] at hsq
    nlinarith [norm_nonneg (stereoGauss n)]

theorem inverseStereoGauss_norm (g : ℂ) : ‖inverseStereoGauss g‖=1 := by
  have pos : 0<‖g‖^2+1 := by positivity
  have sq : ‖inverseStereoGauss g‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    change ((‖g‖^2+1)⁻¹*(2*g.re))^2+((‖g‖^2+1)⁻¹*(2*g.im))^2+
      ((‖g‖^2+1)⁻¹*(‖g‖^2-1))^2=1
    field_simp
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (inverseStereoGauss g)]

theorem inverseStereoGauss_ne_north (g : ℂ) : inverseStereoGauss g≠e3 := by
  have pos : 0<‖g‖^2+1 := by positivity
  intro h
  have h2 := congrArg (fun x : E3 => x 2) h
  change (‖g‖^2+1)⁻¹*(‖g‖^2-1)=1 at h2
  field_simp at h2
  linarith

theorem stereoGauss_inverseStereoGauss (g : ℂ) : stereoGauss (inverseStereoGauss g)=g := by
  have pos : 0<‖g‖^2+1 := by positivity
  have den : 1-(‖g‖^2+1)⁻¹*(‖g‖^2-1)=2/(‖g‖^2+1) := by
    field_simp
    ring
  apply Complex.ext
  · rw [stereoGauss_real]
    change ((‖g‖^2+1)⁻¹*(2*g.re))/(1-(‖g‖^2+1)⁻¹*(‖g‖^2-1))=g.re
    rw [den]
    field_simp
  · rw [stereoGauss_imaginary]
    change ((‖g‖^2+1)⁻¹*(2*g.im))/(1-(‖g‖^2+1)⁻¹*(‖g‖^2-1))=g.im
    rw [den]
    field_simp

theorem inverseStereoGauss_continuous : Continuous inverseStereoGauss := by
  unfold inverseStereoGauss
  fun_prop (disch := intro g; positivity)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_normal_north_iff
#print axioms TwoAxisHelicoid.Paper.inverseStereoGauss_stereoGauss
#print axioms TwoAxisHelicoid.Paper.stereoGauss_unit_iff_equator
#print axioms TwoAxisHelicoid.Paper.inverseStereoGauss_norm
#print axioms TwoAxisHelicoid.Paper.stereoGauss_inverseStereoGauss
