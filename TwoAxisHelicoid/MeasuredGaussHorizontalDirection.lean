import TwoAxisHelicoid.AlignedEndDoublePoles
import TwoAxisHelicoid.FiniteGaussChartMetric
import TwoAxisHelicoid.HarmonicComplexCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace TwoAxisHelicoid
open Complex Set Topology

/-- The horizontal tangent obtained by rotating the spatial unit normal by
ninety degrees in the horizontal plane. The normal is computed from the
two measured coordinate derivatives. -/
noncomputable def horizontalLevelDirection (Y : ℂ → Fin 3 → ℝ) (z : ℂ) : ℂ :=
  let N := unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I)
  I*((N 0:ℂ)+I*(N 1:ℂ))

theorem measured_gauss_horizontal_level_direction {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ Y z) (null : ComplexNull (immersionComplexCoefficient Y z))
    (height : immersionComplexCoefficient Y z 2≠0) :
    let g := immersionGaussMap Y z
    horizontalLevelDirection Y z=I*((2/(1+normSq g):ℝ):ℂ)*g := by
  intro g
  let p := immersionComplexCoefficient Y z
  have finite : nullHorizontalMinus p≠0 := (null_horizontal_nonzero_of_height null height).1
  have normal : unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=finiteGaussNormal g := by
    rw [(immersionComplexCoefficient_hasFDerivAt diff).fderiv]
    change unitCrossNormal (nullRealDerivative p 1) (nullRealDerivative p I)=_
    have presentation := null_in_finite_gauss_chart null finite
    have measured : nullRealDerivative p=nullRealDerivative (finiteGaussTriple g (nullHorizontalMinus p)) := congrArg nullRealDerivative presentation
    rw [measured]
    exact finiteGaussTriple_oriented_unit_normal g finite
  unfold horizontalLevelDirection
  rw [normal]
  change I*((((2*g.re/(1+normSq g):ℝ):ℂ))+I*((2*g.im/(1+normSq g):ℝ):ℂ))=_
  calc
    _=I*((2/(1+normSq g):ℝ):ℂ)*((g.re:ℂ)+(g.im:ℂ)*I) := by push_cast; ring
    _=I*((2/(1+normSq g):ℝ):ℂ)*g := by rw [Complex.re_add_im]

/-- Along any closed loop of regular horizontal levels, a closed logarithm
of the actual horizontal tangent supplies a closed logarithm of the Gauss
function in the same conformal chart. -/
theorem gauss_log_of_horizontal_direction_log {Y : ℂ → Fin 3 → ℝ} (p : C(unitInterval,ℂ)) (closed : p 1=p 0)
    (diff : ∀ s, DifferentiableAt ℝ Y (p s)) (null : ∀ s, ComplexNull (immersionComplexCoefficient Y (p s)))
    (height : ∀ s, immersionComplexCoefficient Y (p s) 2≠0)
    (cg : Continuous (fun s => immersionGaussMap Y (p s)))
    (L : C(unitInterval,ℂ)) (lifted : ∀ s, exp (L s)=horizontalLevelDirection Y (p s)) (single : L 1=L 0) :
    ∃ v : C(unitInterval,ℂ), (∀ s, exp (v s)=immersionGaussMap Y (p s)) ∧ v 1=v 0 := by
  let a (z : ℂ) := (1+normSq (immersionGaussMap Y z))/2
  have pos (z : ℂ) : 0<a z := by exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg _)) (by norm_num)
  let f (s : unitInterval) := -I*(a (p s):ℂ)
  have ca : Continuous (fun s => a (p s)) := (continuous_const.add (continuous_normSq.comp cg)).div_const _
  have cf : Continuous f := continuous_const.mul (continuous_ofReal.comp ca)
  have slit (s : unitInterval) : f s∈slitPlane := Or.inr (by
    change (-I*(a (p s):ℂ)).im≠0
    simpa only [neg_mul,neg_im,I_mul_im,ofReal_re,ne_eq,neg_eq_zero] using (pos (p s)).ne')
  let v : C(unitInterval,ℂ) := ⟨fun s => L s+log (f s),L.continuous.add (continuous_iff_continuousAt.mpr
    fun s => (continuousAt_clog (slit s)).comp cf.continuousAt)⟩
  refine ⟨v,fun s => ?_,?_⟩
  · change exp (L s+log (f s))=_
    rw [exp_add,lifted,measured_gauss_horizontal_level_direction (diff s) (null s) (height s),exp_log (slitPlane_ne_zero (slit s))]
    let g := immersionGaussMap Y (p s)
    let c := (2/(1+normSq g):ℝ)
    let d := (1+normSq g)/2
    have prod : c*d=1 := by
      dsimp [c,d]
      have hn : 1+normSq g≠0 := (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg g)).ne'
      field_simp [hn]
    have cast : (c:ℂ)*(d:ℂ)=1 := by exact_mod_cast prod
    change I*(c:ℂ)*g*(-I*(d:ℂ))=g
    calc
      _= -(I^2)*((c:ℂ)*(d:ℂ))*g := by ring
      _=g := by rw [Complex.I_sq,neg_neg,cast,one_mul,one_mul]
  · change L 1+log (-I*(a (p 1):ℂ))=L 0+log (-I*(a (p 0):ℂ))
    rw [single,closed]

end TwoAxisHelicoid
