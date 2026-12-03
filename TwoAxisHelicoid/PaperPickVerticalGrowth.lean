import Mathlib.Analysis.Complex.Schwarz
import TwoAxisHelicoid.MeromorphicRayOrder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- Radius times the norm of a Pick germ is bounded on the positive imaginary
axis. This is a Schwarz estimate on a disk tangent to the puncture. -/
theorem punctured_pick_vertical_growth {F : ℂ → ℂ} {R : ℝ} (rp : 0<R)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ F z)
    (positive : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → 0<(F z).im) :
    ∃ C : ℝ, ∀ᶠ (y : ℝ) in 𝓝[>] (0:ℝ), y*‖F ((y:ℂ)*I)‖≤C := by
  let a := R/3
  have ap : 0<a := by dsimp [a]; positivity
  let p := (a:ℂ)*I
  have ip : p.im=a := by simp [p]
  have np : ‖p‖=a := by simp [p,Real.norm_eq_abs,abs_of_pos ap]
  have inside {w : ℂ} (hw : w∈ball p a) : 0<‖w‖ ∧ ‖w‖<R ∧ 0<w.im := by
    have d : ‖w-p‖ < a := by simpa only [mem_ball,dist_eq_norm] using hw
    have v := Complex.abs_im_le_norm (w-p)
    rw [sub_im,ip] at v
    have im : 0<w.im := by linarith [(abs_le.mp (v.trans d.le)).1,neg_le_abs (w.im-a),v.trans_lt d]
    refine ⟨lt_of_lt_of_le im ((le_abs_self _).trans (Complex.abs_im_le_norm _)),?_,im⟩
    have h := norm_add_le (w-p) p
    rw [sub_add_cancel,np] at h
    dsimp [a] at d h ⊢
    linarith
  have pp := inside (mem_ball_self ap)
  let b := F p
  have bp : 0<b.im := positive p pp.1 pp.2.1 pp.2.2
  let f := fun z => (F z-b)/(F z-conj b)
  have den {z : ℂ} (pos : 0<(F z).im) : F z-conj b≠0 := by
    intro h
    have e := congrArg im (sub_eq_zero.mp h)
    rw [conj_im] at e
    linarith
  have fh : DifferentiableOn ℂ f (ball p a) := by
    intro z h
    have hz := inside h
    have dz := hol z hz.1 hz.2.1
    exact ((dz.sub_const _).div (dz.sub_const _) (den (positive z hz.1 hz.2.1 hz.2.2))).differentiableWithinAt
  have zero : f p=0 := by simp [f,b]
  have fm : MapsTo f (ball p a) (closedBall (f p) 1) := by
    intro z h
    obtain ⟨n,s,i⟩ := inside h
    have up := positive z n s i
    rw [zero,mem_closedBall_zero_iff]
    change ‖(F z-b)/(F z-conj b)‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (den up))]
    have sq : ‖F z-conj b‖^2-‖F z-b‖^2=4*(F z).im*b.im := by
      simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,conj_re,conj_im]
      ring
    nlinarith [norm_nonneg (F z-b),norm_nonneg (F z-conj b),mul_pos up bp]
  refine ⟨2*a*‖b‖,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ap)] with y yp ys
  have hp : 0<y := yp
  let z := (y:ℂ)*I
  have ds : dist z p=a-y := by
    rw [dist_eq_norm,show z-p=((y-a:ℝ):ℂ)*I by dsimp [z,p];push_cast;ring]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ys)]
    ring
  have inz : z∈ball p a := by rw [mem_ball,ds];linarith
  have bound := Complex.dist_le_div_mul_dist_of_mapsTo_ball fh fm inz
  rw [zero,dist_zero_right,ds] at bound
  change ‖(F z-b)/(F z-conj b)‖≤_ at bound
  rw [norm_div] at bound
  obtain ⟨n,s,i⟩ := inside inz
  have dn := norm_pos_iff.mpr (den (positive z n s i))
  have v := (div_le_iff₀ dn).mp bound
  have up : ‖F z-conj b‖≤‖F z‖+‖b‖ := by simpa only [norm_conj] using norm_sub_le (F z) (conj b)
  have low : ‖F z‖-‖b‖≤‖F z-b‖ := norm_sub_norm_le _ _
  have h := low.trans (v.trans (mul_le_mul_of_nonneg_left up (by positivity)))
  field_simp [ap.ne'] at h
  change y*‖F z‖ ≤ _
  nlinarith only [h,mul_nonneg hp.le (norm_nonneg b)]

end TwoAxisHelicoid.Paper
