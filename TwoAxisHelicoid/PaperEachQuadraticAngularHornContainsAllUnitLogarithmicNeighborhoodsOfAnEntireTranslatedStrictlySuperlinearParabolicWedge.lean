import TwoAxisHelicoid.PaperOpenQuadraticAngularWindowsAboveLinearLogarithmicThresholdsCoverAWholeParabolicHornAndTheirCompatibleContinuousSectionsGlueThere
import TwoAxisHelicoid.PaperParabolicSeparationLowerBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem primaryQuadraticAngularHorn_open (L:ℝ):IsOpen (primaryQuadraticAngularHorn L):=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im.abs ((Complex.continuous_re.pow 2).div_const _))
theorem an_entire_strictly_superlinear_parabolic_wedge_together_with_all_its_translated_unit_logarithmic_disks_fits_inside_every_quadratic_angular_horn {L:ℝ}(lp:0<L)(θ:ℝ):
    ∃X≥(2:ℝ),∀z∈parabolicWedge X (1/2),closedBall (z+(θ:ℂ)*I) 1⊆primaryQuadraticAngularHorn L:=by
  let A:=1000*L^2+2
  let X:=max (max (A^2) (|θ|+1)) (max (4*L+2) 2)
  have aa:2≤A:=by dsimp only [A];nlinarith only [sq_nonneg L]
  refine ⟨X,(le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro z hz w hw
  have x2:2<z.re:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz.1
  have xp:0<z.re:=by linarith
  have sx:=Real.sq_sqrt xp.le
  have ls:A≤Real.sqrt z.re:=(Real.le_sqrt (by linarith) xp.le).mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hz.1).le
  have re:|w.re-z.re|≤1:=by
    have hj:=(Complex.abs_re_le_norm (w-(z+(θ:ℂ)*I))).trans (mem_closedBall_iff_norm.mp hw)
    simpa using hj
  have im:|w.im-(z.im+θ)|≤1:=by
    have hj:=(Complex.abs_im_le_norm (w-(z+(θ:ℂ)*I))).trans (mem_closedBall_iff_norm.mp hw)
    simpa using hj
  have wx:4*L<w.re:=by
    have :=((le_max_left (4*L+2) 2).trans (le_max_right _ _)).trans_lt hz.1
    linarith only [this,(abs_le.mp re).1]
  have ay:|θ|+1≤z.re:=(((le_max_right _ _).trans (le_max_left _ _)).trans_lt hz.1).le
  have pow:z.re^(1+(1/2:ℝ))=z.re*Real.sqrt z.re:=by rw [Real.rpow_add xp,Real.rpow_one,←Real.sqrt_eq_rpow]
  have zy:=hz.2
  rw [pow] at zy
  have small:|w.im|<2*(z.re*Real.sqrt z.re):=by
    have triangle:=abs_add_le (w.im-(z.im+θ)) (z.im+θ)
    rw [sub_add_cancel] at triangle
    have ly:=(abs_add_le z.im θ)
    nlinarith only [triangle,ly,im,zy,ay,mul_nonneg xp.le (sub_nonneg.mpr (show 1≤Real.sqrt z.re by linarith))]
  have range:z.re/2≤w.re:=by linarith only [(abs_le.mp re).1,x2]
  have sqr:=(sq_le_sq₀ (half_pos xp).le ((half_pos xp).le.trans range)).mpr range
  have Lb:640*L^2≤Real.sqrt z.re:=by dsimp only [A] at ls;nlinarith only [ls,sq_nonneg L]
  have b:640*L^2*Real.sqrt z.re≤z.re:=by nlinarith only [mul_le_mul_of_nonneg_right Lb (Real.sqrt_nonneg z.re),sx]
  refine ⟨wx,small.trans_le ?_⟩
  apply (le_div_iff₀ (by positivity : 0<80*L^2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right b xp.le,sqr]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.primaryQuadraticAngularHorn_open
#print axioms TwoAxisHelicoid.Paper.an_entire_strictly_superlinear_parabolic_wedge_together_with_all_its_translated_unit_logarithmic_disks_fits_inside_every_quadratic_angular_horn
