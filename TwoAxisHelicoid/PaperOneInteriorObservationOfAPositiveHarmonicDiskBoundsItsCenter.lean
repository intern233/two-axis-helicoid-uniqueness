import TwoAxisHelicoid.PaperHarmonicRegionGrowth

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

/-- The lower disk Harnack estimate in a form that also applies to a sampling
point at a fixed distance from the boundary of a growing disk. -/
theorem positive_holomorphic_real_part_disk_interior_observation {F : ℂ → ℂ}
    {p y : ℂ} {R : ℝ} (rp : 0<R) (hol : DifferentiableOn ℂ F (ball p R))
    (pos : ∀ w∈ball p R, 0 < (F w).re) (hy : y∈ball p R) :
    (R-dist y p)*(F p).re ≤ (R+dist y p)*(F y).re := by
  let f := fun z : ℂ => (F z-F p)/(F z+conj (F p))
  have ap := pos p (mem_ball_self rp)
  have den {w : ℂ} (hw : w∈ball p R) : F w+conj (F p) ≠ 0 := by
    intro eq
    have e := congrArg re eq
    simp only [add_re,conj_re,zero_re] at e
    linarith [pos w hw]
  have df : DifferentiableOn ℂ f (ball p R) := fun z hz =>
    ((hol _ hz).sub_const _).div ((hol _ hz).add_const _) (den hz)
  have f0 : f p=0 := by simp [f]
  have maps : MapsTo f (ball p R) (closedBall (f p) 1) := by
    intro z hz
    rw [f0,mem_closedBall_zero_iff]
    change ‖(F z-F p)/(F z+conj (F p))‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (den hz))]
    have e : ‖F z+conj (F p)‖^2 - ‖F z-F p‖^2 = 4*(F z).re*(F p).re := by
      simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,conj_re,conj_im]
      ring
    nlinarith [norm_nonneg (F z-F p),norm_nonneg (F z+conj (F p)),mul_pos (pos z hz) ap]
  have sch := Complex.dist_le_div_mul_dist_of_mapsTo_ball df maps hy
  have v : ‖f y‖ ≤ dist y p/R := by
    simpa only [f0,dist_zero_right,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using sch
  change ‖(F y-F p)/(F y+conj (F p))‖ ≤ _ at v
  rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (den hy)) rp] at v
  have alg : conj (F y+conj (F p)) = -(F y-F p) + (2:ℂ)*((F y).re:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have upper : ‖F y+conj (F p)‖ ≤ ‖F y-F p‖+2*(F y).re := by
    rw [←norm_conj,alg]
    simpa only [norm_neg,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (pos y hy)] using norm_add_le (-(F y-F p)) ((2:ℂ)*((F y).re:ℂ))
  have lower : (F p).re-(F y).re ≤ ‖F y-F p‖ := by
    simpa only [sub_re,norm_sub_rev (F p) (F y)] using Complex.re_le_norm (F p-F y)
  have a := mul_le_mul_of_nonneg_left upper (dist_nonneg (x:=y) (y:=p))
  have b := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr (mem_ball.mp hy).le)
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_holomorphic_real_part_disk_interior_observation
