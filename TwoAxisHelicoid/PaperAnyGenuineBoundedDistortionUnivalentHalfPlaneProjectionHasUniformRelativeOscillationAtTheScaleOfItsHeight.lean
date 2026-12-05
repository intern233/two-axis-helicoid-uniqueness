import TwoAxisHelicoid.PaperLargeBoundedDistortionDisksInTheTruePuncturedPlaneHaveUniformlySmallRelativeCentralOscillation
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- Moving a small fraction of the distance to the boundary of a genuine
half-plane chart moves its zero-avoiding univalent physical projection
by a small fraction of the central physical radius, uniformly at infinity. -/
theorem a_regular_univalent_halfplane_chart_avoiding_zero_has_uniform_relative_central_oscillation
    (F:ℂ→ℂ)(B:ℝ)(inj:InjOn F {w:ℂ|B<w.re})(nz:∀w:ℂ,B<w.re→F w≠0)
    (smooth:∀w:ℂ,B<w.re → ContDiffAt ℝ ∞ F w)
    (bound:∀w:ℂ,B<w.re→∃c:ℝ,0<c ∧ ∀v:ℂ,c/2*‖v‖≤‖fderiv ℝ F w v‖ ∧ ‖fderiv ℝ F w v‖≤c*‖v‖):
    ∀ε>0,∃δ>0,∀z w:ℂ,B<z.re→‖w-z‖≤δ*(z.re-B)→‖F w-F z‖<ε*‖F z‖:=by
  intro ε ep
  obtain ⟨R,large,osc⟩:=every_large_bounded_distortion_puncture_avoiding_disk_has_small_relative_central_oscillation (K:=4) (by norm_num) ep
  have rp:0<R:=zero_lt_one.trans large
  let δ:ℝ:=1/(2*R)
  have dp:0<δ:=by dsimp [δ];positivity
  refine ⟨δ,dp,?_⟩
  intro z w high near
  let k:=δ*(z.re-B)
  have kp:0<k:=mul_pos dp (sub_pos.mpr high)
  let f:=fun v:ℂ=>z+k • v
  let G:=F ∘ f
  let U:=f ⁻¹' {v:ℂ|B<v.re}
  have cf:ContDiff ℝ ∞ f:=by dsimp [f];fun_prop
  have fo:IsOpen U:=(isOpen_lt continuous_const Complex.continuous_re).preimage cf.continuous
  have sm(v:ℂ)(hv:v∈U):ContDiffAt ℝ ∞ G v:=(smooth _ hv).comp v cf.contDiffAt
  let T:=k • (ContinuousLinearMap.id ℝ ℂ)
  have df(v:ℂ):HasFDerivAt f T v:=((hasFDerivAt_id (𝕜:=ℝ) v).const_smul k).const_add z
  have dg(v:ℂ)(hv:v∈U):fderiv ℝ G v=(fderiv ℝ F (f v)).comp T:=((smooth _ hv).differentiableAt (by simp)).hasFDerivAt.comp v (df v) |>.fderiv
  have metric(v:ℂ)(hv:v∈U):∃c:ℝ,0<c ∧ ∀p:ℂ,c/2*‖p‖≤‖fderiv ℝ G v p‖ ∧ ‖fderiv ℝ G v p‖≤c*‖p‖:=by
    obtain ⟨c,cp,est⟩:=bound (f v) hv
    refine ⟨c*k,mul_pos cp kp,?_⟩
    intro p
    have s:=est (k • p)
    rw [norm_smul,Real.norm_of_nonneg kp.le] at s
    rw [dg v hv]
    change c*k/2*‖p‖≤‖fderiv ℝ F (f v) (k • p)‖ ∧ ‖fderiv ℝ F (f v) (k • p)‖≤c*k*‖p‖
    constructor <;> linarith only [s.1,s.2,show c*k/2*‖p‖=c/2*(k*‖p‖) by ring,mul_assoc c k ‖p‖]
  have gi:InjOn G U:=by
    intro p hp q hq eq
    have pq:=inj hp hq eq
    have ss:k • p=k • q:=add_left_cancel pq
    exact (smul_right_injective _ kp.ne') ss
  have di(v:ℂ)(hv:v∈U):Injective (fderiv ℝ G v):=by
    obtain ⟨c,cp,est⟩:=metric v hv
    apply (injective_iff_map_eq_zero _).mpr
    intro p h
    have bd:=(est p).1
    rw [h,norm_zero] at bd
    by_contra hn
    exact (not_lt_of_ge bd) (mul_pos (half_pos cp) (norm_pos_iff.mpr hn))
  obtain ⟨e,src,equal⟩:=regular_injective_planar_chart fo sm di gi
  have inside(v:ℂ)(cap:‖v‖≤R):v∈U:=by
    have kr:k*R=(z.re-B)/2:=by dsimp [k,δ];field_simp
    change B<(z+k • v).re
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    have low: -R≤v.re:=(neg_le_neg cap).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    linarith only [mul_le_mul_of_nonneg_left low kp.le,kr,high,mul_neg k R]
  have ctl:=osc e (fun v hv=>src ▸ inside v (mem_closedBall_zero_iff.mp hv))
    (fun v hv=>by rw [show e v=G v from congrFun equal v];exact nz _ (inside v (mem_ball_zero_iff.mp hv).le))
    (fun v _ hv=>by rw [equal];exact (sm v (inside v hv)).of_le (by simp))
    (by
      intro v _ hv p
      rw [equal]
      obtain ⟨c,cp,est⟩:=metric v (inside v hv)
      apply directional_distortion_of_conformal_bounds _ (m:=1) (c:=c^2) (by norm_num) _ p
      intro y
      have lo:=(est y).1
      have hi:=(est y).2
      constructor
      · nlinarith [sq_le_sq₀ (norm_nonneg _) (mul_nonneg cp.le (norm_nonneg _)) |>.2 hi]
      · nlinarith [sq_le_sq₀ (mul_nonneg (half_pos cp).le (norm_nonneg _)) (norm_nonneg _) |>.2 lo])
  let v:=k⁻¹ • (w-z)
  have vn:‖v‖≤1:=by
    change ‖k⁻¹ • (w-z)‖≤1
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr kp).le,←div_eq_inv_mul,div_le_one kp]
    exact near
  have value:f v=w:=by dsimp only [f,v];rw [smul_smul,mul_inv_cancel₀ kp.ne',one_smul,add_sub_cancel]
  have val0:f 0=z:=by simp [f]
  have real:=ctl v (mem_closedBall_zero_iff.mpr vn)
  simpa only [equal,G,Function.comp_apply,value,val0] using real
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_regular_univalent_halfplane_chart_avoiding_zero_has_uniform_relative_central_oscillation
