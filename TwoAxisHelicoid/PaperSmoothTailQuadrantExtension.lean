import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.OperatorNorm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology ContDiff

/-- A smooth function on a signed open quadrant admits a globally
smooth extension agreeing, with its germ, on a translated interior
quadrant. -/
theorem smooth_extension_on_signed_quadrant_tail (u:ℂ→ℝ){k:ℝ}(kn:k≠0)
    (sm:∀z:ℂ,0<z.re→0<z.im/k→ContDiffAt ℝ ∞ u z):
    ∃f:ℂ→ℝ,ContDiff ℝ ∞ f ∧ ∀z:ℂ,2<z.re→2<z.im/k→f=ᶠ[𝓝 z] u:=by
  let a(t:ℝ):=1+Real.smoothTransition (t-1)*(t-1)
  have ca:ContDiff ℝ ∞ a:=contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))
  have ap(t:ℝ):0<a t:=by
    by_cases low:t≤1
    · simp only [a,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr low),zero_mul,add_zero,zero_lt_one]
    · have b:=mul_nonneg (Real.smoothTransition.nonneg (t-1)) (sub_nonneg.mpr (le_of_not_ge low))
      dsimp [a];linarith
  have eq(t:ℝ)(high:2≤t):a t=t:=by
    dsimp [a];rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul];ring
  let G(z:ℂ):ℂ:=⟨a z.re,k*a (z.im/k)⟩
  have cg:ContDiff ℝ ∞ G:=by
    have hr:=ca.comp Complex.reCLM.contDiff
    have hi:ContDiff ℝ ∞ (fun z:ℂ=>k*a (z.im/k)):=contDiff_const.mul (ca.comp (Complex.imCLM.contDiff.div_const k))
    have repr:G=(fun z=>((a z.re:ℝ):ℂ)+(k*a (z.im/k)) • I):=by
      funext z;apply Complex.ext <;> simp [G]
    rw [repr]
    exact (Complex.ofRealCLM.contDiff.comp hr).add (hi.smul contDiff_const)
  refine ⟨u ∘ G,contDiff_iff_contDiffAt.mpr (fun z=>(sm (G z) (ap _) (by
    change 0<k*a (z.im/k)/k;rw [mul_div_cancel_left₀ _ kn];exact ap _)).comp _ cg.contDiffAt),?_⟩
  intro z hx hy
  have ux:IsOpen {w:ℂ|2<w.re}:=isOpen_lt continuous_const Complex.continuous_re
  have uy:IsOpen {w:ℂ|2<w.im/k}:=isOpen_lt continuous_const (Complex.continuous_im.div_const k)
  filter_upwards [ux.mem_nhds hx,uy.mem_nhds hy] with w wx wy
  have same:G w=w:=by apply Complex.ext <;> simp only [G,eq _ (show 2≤w.re from wx.le),eq _ (show 2≤w.im/k from wy.le),mul_div_cancel₀ _ kn]
  exact congrArg u same
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_extension_on_signed_quadrant_tail
