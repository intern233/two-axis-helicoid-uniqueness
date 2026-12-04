import TwoAxisHelicoid.PaperAnnularBoundaryGrowth

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Metric Topology

/-- Polynomial bounds on arbitrarily small full circles suffice for a
meromorphic extension. No bound on the gaps between test radii is needed. -/
theorem meromorphic_of_sparse_circle_norm_bounds {f : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ f z)
    (N : ℕ) (C : ℝ)
    (test : ∀ ε : ℝ, 0<ε → ∃ r : ℝ, 0<r ∧ r<ε ∧
      ∀ z : ℂ, ‖z‖=r → r^N*‖f z‖ ≤ C) : MeromorphicAt f 0 := by
  let b := R/2
  have bp : 0<b := half_pos hR
  have bR : b<R := half_lt_self hR
  let F := fun z : ℂ => z^N*f z
  have df (z : ℂ) (p : 0<‖z‖) (s : ‖z‖≤b) : DifferentiableAt ℂ F z :=
    (differentiableAt_id.pow N).mul (hol z p (s.trans_lt bR))
  obtain ⟨B,outer⟩ := (isCompact_sphere (0:ℂ) b).exists_bound_of_continuousOn
    (f:=F) (fun z hz => by
      have n : ‖z‖=b := by simpa [mem_sphere] using hz
      exact (df z (n ▸ bp) n.le).continuousAt.continuousWithinAt)
  let D := max (max B C) 1
  have dpos : 0<D := zero_lt_one.trans_le (le_max_right _ _)
  apply meromorphic_of_polynomial_real_height bp dpos N (fun z p s => hol z p (s.trans bR))
  intro z p s
  obtain ⟨a,ap,az,inner⟩ := test ‖z‖ p
  have interior := annular_norm_le_from_two_circles (f:=F)
    (fun w low high => df w (ap.trans_le low) high) (C:=D) (fun w edge => by
      rcases edge with innerR | outerR
      · change ‖w^N*f w‖≤D
        rw [norm_mul,norm_pow,innerR]
        exact (inner w innerR).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (outer w (by simpa [mem_sphere] using outerR)).trans ((le_max_left _ _).trans (le_max_left _ _))) az.le s.le
  change ‖z^N*f z‖ ≤ D at interior
  rw [norm_mul,norm_pow,mul_comm] at interior
  exact (abs_re_le_norm (f z)).trans ((le_div_iff₀ (pow_pos p N)).mpr interior)

/-- Finite-order control of just the real part on sparse circles forces
the derivative of the genuine single-valued potential to be meromorphic. -/
theorem meromorphic_derivative_of_sparse_circle_real_bounds {f : ℂ → ℂ} {R : ℝ}
    (hR : 0<R) (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ f z)
    (N : ℕ) {C : ℝ} (hC : 0<C)
    (test : ∀ ε : ℝ, 0<ε → ∃ r : ℝ, 0<r ∧ r<ε ∧
      ∀ z : ℂ, ‖z‖=r → |(f z).re| ≤ C/r^N) : MeromorphicAt (deriv f) 0 := by
  let b := R/2
  have bp : 0<b := half_pos hR
  have bR : b<R := half_lt_self hR
  obtain ⟨B,outer⟩ := (isCompact_sphere (0:ℂ) b).exists_bound_of_continuousOn
    (f:=fun z => (f z).re) (fun z hz => by
      have n : ‖z‖=b := by simpa [mem_sphere] using hz
      exact (continuous_re.continuousAt.comp (hol z (n ▸ bp) (n ▸ bR)).continuousAt).continuousWithinAt)
  let D := max C B
  have pos : 0<D := hC.trans_le (le_max_left _ _)
  apply meromorphic_of_sparse_circle_norm_bounds hR (fun z p s => (hol z p s).deriv.differentiableAt)
    (N+1) ((2:ℝ)^(N+1)*8*D)
  intro ε ep
  obtain ⟨r,rp,small,inner⟩ := test (min 1 (min (ε/2) (b/4))) (lt_min zero_lt_one (lt_min (half_pos ep) (by positivity)))
  have r1 : r<1 := small.trans_le (min_le_left _ _)
  have rε : r<ε/2 := small.trans_le ((min_le_left _ _).trans' (min_le_right _ _))
  have rb : r<b/4 := small.trans_le ((min_le_right _ _).trans' (min_le_right _ _))
  refine ⟨2*r,by positivity,by linarith,?_⟩
  intro z nz
  have whole (w : ℂ) (hw : w∈ball z r) : r≤‖w‖ ∧ ‖w‖≤b := by
    have clos : ‖w-z‖<r := by simpa [mem_ball,dist_eq_norm] using hw
    have up := norm_add_le (w-z) z
    have low := norm_add_le (z-w) w
    rw [sub_add_cancel] at up low
    rw [norm_sub_rev z w] at low
    constructor <;> linarith
  have bound (w : ℂ) (hw : w∈ball z r) : |(f w).re|≤D/r^N := by
    apply annular_abs_real_le_from_two_circles (fun u l v => (hol u (rp.trans_le l) (v.trans_lt bR)).differentiableAt)
      _ (whole w hw).1 (whole w hw).2
    intro u hu
    rcases hu with e|e
    · exact (inner _ e).trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg rp.le _))
    · have bnd := outer u (by simpa [mem_sphere] using e)
      rw [Real.norm_eq_abs] at bnd
      exact bnd.trans ((le_max_right C B).trans ((le_div_iff₀ (pow_pos rp N)).mpr
        (mul_le_of_le_one_right pos.le (pow_le_one₀ rp.le r1.le))))
  have estimate := derivative_bound_of_bounded_real_part rp (div_pos pos (pow_pos rp N))
    (fun w hw => (hol w (rp.trans_le (whole w hw).1) ((whole w hw).2.trans_lt bR)).differentiableAt.differentiableWithinAt) bound
  apply (mul_le_mul_of_nonneg_left estimate (pow_nonneg (by positivity) _)).trans_eq
  rw [mul_pow,pow_succ r]
  field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_of_sparse_circle_norm_bounds
#print axioms TwoAxisHelicoid.Paper.meromorphic_derivative_of_sparse_circle_real_bounds
