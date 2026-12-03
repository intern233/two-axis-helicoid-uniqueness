import TwoAxisHelicoid.PaperBoundarySchwarz

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

private theorem cayley_square_difference (x y : ℂ) :
    ‖x+conj y‖^2 - ‖x-y‖^2 = 4*x.re*y.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,conj_re,conj_im]
  ring

/-- Positive real part on a tangent disk and vanishing real part at the
contact point bound the value at the center by the actual boundary derivative. -/
theorem positive_disk_boundary_gradient {F : ℂ → ℂ} {p q : ℂ} {R : ℝ}
    (rp : 0<R) (rad : dist q p=R) (hol : DifferentiableOn ℂ F (ball p R))
    (pos : ∀ w∈ball p R, 0 < (F w).re) (zero : (F q).re=0)
    (dq : DifferentiableAt ℂ F q) :
    (F p).re ≤ 2*R*‖deriv F q‖ := by
  let a := (F p).re
  have ap : 0<a := pos _ (mem_ball_self rp)
  let f := fun z : ℂ => (F z-F p)/(F z+conj (F p))
  have den {w : ℂ} (h : 0≤(F w).re) : F w+conj (F p) ≠ 0 := by
    intro eq
    have e := congrArg re eq
    simp only [add_re,conj_re,zero_re] at e
    change 0 < (F p).re at ap
    linarith
  have df : DifferentiableOn ℂ f (ball p R) := fun z hz =>
    ((hol _ hz).sub_const _).div ((hol _ hz).add_const _) (den (pos z hz).le)
  have f0 : f p = 0 := by simp [f]
  have bounds : MapsTo f (ball p R) (closedBall (f p) 1) := by
    intro z hz
    rw [f0,mem_closedBall_zero_iff]
    change ‖(F z-F p)/(F z+conj (F p))‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (den (pos z hz).le))]
    have e := cayley_square_difference (F z) (F p)
    nlinarith [norm_nonneg (F z-F p),norm_nonneg (F z+conj (F p)),mul_pos (pos z hz) ap]
  have bound (z : ℂ) (hz : z ∈ ball p R) : ‖f z‖ ≤ dist z p/R := by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball df bounds hz
    simpa only [f0,dist_zero_right,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using h
  have dn := den (w := q) (by rw [zero])
  have touch : ‖f q‖=1 := by
    rw [show f q=_ from rfl,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr dn)]
    have e := cayley_square_difference (F q) (F p)
    rw [zero] at e
    nlinarith [norm_nonneg (F q-F p),norm_nonneg (F q+conj (F p))]
  have twice : F p + conj (F p) = (2:ℂ)*(a:ℂ) := by
    apply Complex.ext <;> simp [a,Complex.mul_re,Complex.mul_im]
    ring
  have dd : HasDerivAt f ((deriv F q)*((2:ℂ)*(a:ℂ))/(F q+conj (F p))^2) q := by
    convert (dq.hasDerivAt.sub_const (F p)).div (dq.hasDerivAt.add_const (conj (F p))) dn using 1
    rw [← twice]
    ring
  have lo := disk_boundary_schwarz_lower rp rad touch dd.differentiableAt bound
  have size : a ≤ ‖F q+conj (F p)‖ := by
    have e := Complex.re_le_norm (F q+conj (F p))
    simpa only [add_re,conj_re,zero,zero_add] using e
  have nden : 0<‖F q+conj (F p)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr dn)
  rw [dd.deriv,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,← mul_div_assoc] at lo
  have h := (le_div_iff₀ nden).mp lo
  have sq := pow_le_pow_left₀ ap.le size 2
  change a ≤ _
  by_contra! fail
  nlinarith [mul_lt_mul_of_pos_right fail ap]

end TwoAxisHelicoid.Paper
