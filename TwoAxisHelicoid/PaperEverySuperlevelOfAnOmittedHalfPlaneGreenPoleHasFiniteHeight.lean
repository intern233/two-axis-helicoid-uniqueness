import TwoAxisHelicoid.PaperUpperHalfPlaneGreenKernelOffAnOmittedDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ComplexConjugate

/-- When a disk around the pole is omitted, the Green potential on the
upper half-plane is bounded; each strictly positive superlevel stays in
a bounded imaginary-height strip away from its real boundary. -/
theorem omitted_pole_green_superlevels_are_trapped_in_finite_positive_height_windows
    (c:ℂ)(hc:0<c.im){δ:ℝ}(dp:0<δ):
    let G:=fun w:ℂ=>Real.log ‖w-conj c‖-Real.log ‖w-c‖
    (∃B:ℝ,∀w:ℂ,0<w.im→δ≤‖w-c‖→0<G w ∧ G w≤B) ∧
    ∀ε>0,∃b>0,∃e>b,∀w:ℂ,0<w.im→δ≤‖w-c‖→ε<G w→w.im∈Ioo b e:=by
  intro G
  constructor
  · let B:=2*c.im*((δ+‖c‖)/δ^2)
    have Bp:0≤B:=by dsimp [B];positivity
    refine ⟨B,?_⟩
    intro w hw far
    obtain ⟨pos,bound⟩:=upper_halfplane_log_green_le_sine_off_ball w c hw hc dp far
    have nw:0<‖w‖:=hw.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have ht:w.im/‖w‖≤1:=(div_le_one nw).mpr ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    exact ⟨pos,bound.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht Bp)⟩
  intro ε ep
  let b:=ε*δ^2/(2*c.im)
  let E:=max (2*c.im) (8*c.im/ε)
  have bp:0<b:=by dsimp [b];positivity
  refine ⟨b,bp,max b E+1,by linarith [le_max_left b E],?_⟩
  intro w hw far hit
  have posd:0<‖w-c‖:=dp.trans_le far
  have diff:‖w-conj c‖^2-‖w-c‖^2=4*w.im*c.im:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,conj_re,conj_im]
    ring
  have rise:‖w-c‖<‖w-conj c‖:=by nlinarith [norm_nonneg (w-conj c),mul_pos hw hc]
  have posn:=posd.trans rise
  have qpos:0<‖w-conj c‖^2/‖w-c‖^2:=by positivity
  have logs:Real.log (‖w-conj c‖^2/‖w-c‖^2)=2*(Real.log ‖w-conj c‖-Real.log ‖w-c‖):=by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    ring
  have bound:=Real.log_le_sub_one_of_pos qpos
  rw [logs] at bound
  have k:Real.log ‖w-conj c‖-Real.log ‖w-c‖≤2*w.im*c.im/‖w-c‖^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos posd)).mpr
    have k':=(le_div_iff₀ (sq_pos_of_pos posd)).mp (show 2*(Real.log ‖w-conj c‖-Real.log ‖w-c‖)+1≤‖w-conj c‖^2/‖w-c‖^2 by linarith)
    nlinarith only [k',diff]
  have inequality:ε*‖w-c‖^2<2*w.im*c.im:=(lt_div_iff₀ (sq_pos_of_pos posd)).mp (hit.trans_le k)
  have small:b<w.im:=by
    apply (div_lt_iff₀ (show 0<2*c.im by positivity)).mpr
    have bd:δ^2≤‖w-c‖^2:=(sq_le_sq₀ dp.le posd.le).mpr far
    linarith only [inequality,mul_le_mul_of_nonneg_left bd ep.le]
  refine ⟨small,?_⟩
  by_contra! impossible
  have eW:E<w.im:=by linarith [le_max_right b E]
  have hcW:2*c.im<w.im:=(le_max_left _ _).trans_lt eW
  have grow:8*c.im<ε*w.im:=by
    have H:8*c.im/ε<w.im:=(le_max_right _ _).trans_lt eW
    linarith only [(div_lt_iff₀ ep).mp H]
  have proj:w.im-c.im≤‖w-c‖:=(le_abs_self (w-c).im).trans (Complex.abs_im_le_norm (w-c))
  have sq:w.im^2/4≤‖w-c‖^2:=by
    have d:w.im/2≤‖w-c‖:=by linarith
    nlinarith only [sq_le_sq₀ (by positivity : 0≤w.im/2) posd.le |>.mpr d]
  nlinarith only [mul_le_mul_of_nonneg_left sq ep.le,inequality,mul_lt_mul_of_pos_right grow hw]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.omitted_pole_green_superlevels_are_trapped_in_finite_positive_height_windows
