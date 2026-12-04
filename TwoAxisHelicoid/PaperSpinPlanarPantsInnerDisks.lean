import TwoAxisHelicoid.PaperSpinPlanarPantsOuterDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinPlanarInnerWrite (b : Bool) (z : ℂ) : ℂ := ⟨spinMorseArmSign b*z.re,spinMorseArmSign b*Real.sqrt (1/2+z.im)⟩
def spinPlanarInnerRead (b : Bool) (z : ℂ) : ℂ := ⟨spinMorseArmSign b*z.re,z.im^2-1/2⟩

def spinPlanarInnerChart (b : Bool) : PartialDiffeomorph Rp Rp ℂ ℂ ∞ where
  toFun := spinPlanarInnerWrite b
  invFun := spinPlanarInnerRead b
  source := {z | 0 < 1/2+z.im}
  target := {z | 0 < spinMorseArmSign b*z.im}
  map_source' := by
    intro z hz
    change 0<spinMorseArmSign b*(spinMorseArmSign b*Real.sqrt (1/2+z.im))
    rw [←mul_assoc,←sq,spinMorseArm_sign_sq,one_mul]
    exact Real.sqrt_pos.mpr hz
  map_target' := by
    intro z hz
    change 0 < 1/2+(z.im^2-1/2)
    have nz : z.im≠0 := by intro eq;change 0<spinMorseArmSign b*z.im at hz;rw [eq,mul_zero] at hz;exact lt_irrefl _ hz
    linarith [sq_pos_of_ne_zero nz]
  left_inv' := by
    intro z hz
    apply Complex.ext
    · change spinMorseArmSign b*(spinMorseArmSign b*z.re)=z.re
      rw [←mul_assoc,←sq,spinMorseArm_sign_sq,one_mul]
    · change (spinMorseArmSign b*Real.sqrt (1/2+z.im))^2-1/2=z.im
      rw [mul_pow,spinMorseArm_sign_sq,one_mul,Real.sq_sqrt (show 0≤1/2+z.im from hz.le)];ring
  right_inv' := by
    intro z hz
    apply Complex.ext
    · change spinMorseArmSign b*(spinMorseArmSign b*z.re)=z.re
      rw [←mul_assoc,←sq,spinMorseArm_sign_sq,one_mul]
    · change spinMorseArmSign b*Real.sqrt (1/2+(z.im^2-1/2))=z.im
      rw [show (1:ℝ)/2+(z.im^2-1/2)=z.im^2 by ring,Real.sqrt_sq_eq_abs]
      cases b
      · change 0<(-1:ℝ)*z.im at hz
        simp [spinMorseArmSign,abs_of_neg (show z.im<0 by linarith)]
      · change 0<(1:ℝ)*z.im at hz
        simp [spinMorseArmSign,abs_of_pos (show 0<z.im by linarith)]
  open_source := isOpen_lt continuous_const (continuous_const.add Complex.continuous_im)
  open_target := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  contMDiffOn_toFun := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply ContDiffAt.contMDiffAt
    change ContDiffAt ℝ ∞ (Complex.equivRealProdCLM.symm ∘ fun v : ℂ=>(spinMorseArmSign b*v.re,spinMorseArmSign b*Real.sqrt (1/2+v.im))) z
    apply Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    exact (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt).prodMk (contDiffAt_const.mul ((contDiffAt_const.add Complex.imCLM.contDiff.contDiffAt).sqrt (ne_of_gt hz)))
  contMDiffOn_invFun := by
    apply ContMDiff.contMDiffOn
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (Complex.equivRealProdCLM.symm ∘ fun v : ℂ=>(spinMorseArmSign b*v.re,v.im^2-1/2))
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).prodMk ((Complex.imCLM.contDiff.pow 2).sub contDiff_const))

theorem spinPlanarInner_norm_height (b : Bool) (z : ℂ) :
    ‖spinPlanarInnerRead b z‖^2=spinPlanarMorseHeight z+1/4 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (spinMorseArmSign b*z.re)*(spinMorseArmSign b*z.re)+(z.im^2-1/2)*(z.im^2-1/2)=_
  unfold spinPlanarMorseHeight
  nlinarith [spinMorseArm_sign_sq b,congrArg (fun x : ℝ=>x*z.re^2) (spinMorseArm_sign_sq b)]

theorem spinPlanarInner_disk_inside (b : Bool) {r : ℝ} (hr : r<1/2) :
    closedBall (0:ℂ) r ⊆ (spinPlanarInnerChart b).source := by
  intro z hz
  have le : ‖z‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hz
  have low := (abs_le.mp (Complex.abs_im_le_norm z)).1
  change 0 < 1/2+z.im
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlanarInnerChart
#print axioms TwoAxisHelicoid.Paper.spinPlanarInner_norm_height
