import TwoAxisHelicoid.PaperSpinPlanarPantsOuterDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinSaddleVerticalWrite (x : ℝ) := x*Real.sqrt (1-x^2)
def spinSaddleVerticalDenom (u : ℝ) := (1+Real.sqrt (1-4*u^2))/2
def spinSaddleVerticalRead (u : ℝ) := u/Real.sqrt (spinSaddleVerticalDenom u)

theorem spinSaddleVertical_square {x : ℝ} (hx : x^2<1/2) : spinSaddleVerticalWrite x ^2 = x^2*(1-x^2) := by
  rw [spinSaddleVerticalWrite,mul_pow,Real.sq_sqrt (by linarith)]
theorem spinSaddleVertical_write_inside {x : ℝ} (hx : x^2<1/2) : spinSaddleVerticalWrite x ^2<1/4 := by
  rw [spinSaddleVertical_square hx]
  nlinarith [sq_pos_of_pos (show 0<1-2*x^2 by linarith)]
theorem spinSaddleVertical_read_write {x : ℝ} (hx : x^2<1/2) : spinSaddleVerticalRead (spinSaddleVerticalWrite x)=x := by
  have eq : 1-4*(spinSaddleVerticalWrite x)^2=(1-2*x^2)^2 := by rw [spinSaddleVertical_square hx];ring
  have hroot : Real.sqrt (1-4*(spinSaddleVerticalWrite x)^2)=1-2*x^2 := by rw [eq,Real.sqrt_sq (by linarith)]
  unfold spinSaddleVerticalRead spinSaddleVerticalDenom
  rw [hroot,show (1+(1-2*x^2))/2=1-x^2 by ring,spinSaddleVerticalWrite]
  exact mul_div_cancel_right₀ x (Real.sqrt_pos.mpr (by linarith)).ne'

theorem spinSaddleVerticalDenom_pos (u : ℝ) : 0<spinSaddleVerticalDenom u := by
  unfold spinSaddleVerticalDenom
  linarith [Real.sqrt_nonneg (1-4*u^2)]
theorem spinSaddleVerticalRead_square {u : ℝ} (hu : u^2<1/4) : spinSaddleVerticalRead u ^2=1-spinSaddleVerticalDenom u := by
  have h := Real.sq_sqrt (show 0≤1-4*u^2 by linarith)
  have eq : (1-spinSaddleVerticalDenom u)*spinSaddleVerticalDenom u=u^2 := by
    unfold spinSaddleVerticalDenom
    nlinarith
  rw [spinSaddleVerticalRead,div_pow,Real.sq_sqrt (spinSaddleVerticalDenom_pos u).le,div_eq_iff (spinSaddleVerticalDenom_pos u).ne']
  exact eq.symm
theorem spinSaddleVertical_read_inside {u : ℝ} (hu : u^2<1/4) : spinSaddleVerticalRead u ^2<1/2 := by
  rw [spinSaddleVerticalRead_square hu,spinSaddleVerticalDenom]
  linarith [Real.sqrt_pos.mpr (show 0<1-4*u^2 by linarith)]
theorem spinSaddleVertical_write_read {u : ℝ} (hu : u^2<1/4) : spinSaddleVerticalWrite (spinSaddleVerticalRead u)=u := by
  rw [spinSaddleVerticalWrite,spinSaddleVerticalRead_square hu,sub_sub_cancel,spinSaddleVerticalRead]
  exact div_mul_cancel₀ u (Real.sqrt_pos.mpr (spinSaddleVerticalDenom_pos u)).ne'

theorem spinSaddleVerticalWrite_smooth {x : ℝ} (hx : x^2<1/2) : ContDiffAt ℝ ∞ spinSaddleVerticalWrite x := by
  apply contDiffAt_id.mul
  exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by change 1-x^2≠0;linarith)
theorem spinSaddleVerticalRead_smooth {u : ℝ} (hu : u^2<1/4) : ContDiffAt ℝ ∞ spinSaddleVerticalRead u := by
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ=> Real.sqrt (1-4*z^2)) u :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt (by change 1-4*u^2≠0;linarith)
  have hd : ContDiffAt ℝ ∞ spinSaddleVerticalDenom u := (contDiffAt_const.add hs).div_const 2
  exact contDiffAt_id.div (hd.sqrt (spinSaddleVerticalDenom_pos u).ne') (Real.sqrt_pos.mpr (spinSaddleVerticalDenom_pos u)).ne'

def spinPlanarSaddleChart : PartialDiffeomorph Rp Rp ℂ ℂ ∞ where
  toFun z := ⟨z.re,spinSaddleVerticalWrite z.im⟩
  invFun z := ⟨z.re,spinSaddleVerticalRead z.im⟩
  source := {z | z.im^2<1/2}
  target := {z | z.im^2<1/4}
  map_source' _ hz := spinSaddleVertical_write_inside hz
  map_target' _ hz := spinSaddleVertical_read_inside hz
  left_inv' _ hz := Complex.ext rfl (spinSaddleVertical_read_write hz)
  right_inv' _ hz := Complex.ext rfl (spinSaddleVertical_write_read hz)
  open_source := isOpen_lt (Complex.continuous_im.pow 2) continuous_const
  open_target := isOpen_lt (Complex.continuous_im.pow 2) continuous_const
  contMDiffOn_toFun := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply ContDiffAt.contMDiffAt
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
      (Complex.reCLM.contDiff.contDiffAt.prodMk ((spinSaddleVerticalWrite_smooth hz).comp z Complex.imCLM.contDiff.contDiffAt))
  contMDiffOn_invFun := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply ContDiffAt.contMDiffAt
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
      (Complex.reCLM.contDiff.contDiffAt.prodMk ((spinSaddleVerticalRead_smooth hz).comp z Complex.imCLM.contDiff.contDiffAt))

theorem spinPlanarSaddleChart_height (z : ℂ) (hz : z∈spinPlanarSaddleChart.source) :
    spinPlanarMorseHeight z = (spinPlanarSaddleChart z).re^2-(spinPlanarSaddleChart z).im^2 := by
  change z.re^2+z.im^4-z.im^2=z.re^2-(spinSaddleVerticalWrite z.im)^2
  rw [spinSaddleVertical_square hz]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlanarSaddleChart
#print axioms TwoAxisHelicoid.Paper.spinPlanarSaddleChart_height
