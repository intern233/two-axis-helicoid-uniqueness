import TwoAxisHelicoid.PaperRadialBarrierPhysicalHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped ContDiff

/-- The actual principal part and drift of the minimal graph difference
equation at one point, expressed on an arbitrary real-valued test function. -/
def diskGraphEllipticOperator (p q a b : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  let D := fderiv ℝ (fderiv ℝ h) z
  (1+q^2)*D 1 1-2*p*q*D 1 I+(1+p^2)*D I I+
    a*fderiv ℝ h z 1+b*fderiv ℝ h z I

theorem diskGraphEllipticOperator_radial_barrier (c z : ℂ) (k r p q a b : ℝ) :
    diskGraphEllipticOperator p q a b (planarRadialBarrier c k r) z =
    (2*k*Real.exp (-k*dist z c^2)) *
      (2*k*(dist z c^2+(q*(z-c).re-p*(z-c).im)^2)-
        (2+p^2+q^2+a*(z-c).re+b*(z-c).im)) := by
  have sq : dist z c^2=(z-c).re^2+(z-c).im^2 := by
    rw [dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  unfold diskGraphEllipticOperator
  simp only [radial_barrier_cartesian_hessian,radial_barrier_cartesian_derivative,
    diskCartesianDot,one_re,one_im,I_re,I_im]
  rw [sq]
  ring

/-- One fixed radial barrier is a strict subsolution for all bounded
coefficients of the minimal-graph difference operator on the outer annulus. -/
theorem positive_diskGraphEllipticOperator_barrier (c : ℂ) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : ℂ, r/2 ≤ dist z c → dist z c ≤ r →
      ∀ p q a b : ℝ, 2+p^2+q^2+ |a| *r+ |b| *r ≤ K →
      0 < diskGraphEllipticOperator p q a b (planarRadialBarrier c k r) z := by
  let k := (K+1)/(r/2)^2
  have kp : 0 < k := by dsimp [k];positivity
  have mul : k*(r/2)^2=K+1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨k,kp,?_⟩
  intro z inner outer p q a b bd
  have len : ‖z-c‖ ≤ r := by rwa [← dist_eq_norm]
  have pa : a*(z-c).re ≤ |a| *r := (le_abs_self _).trans (by
    rw [abs_mul];gcongr;exact (abs_re_le_norm _).trans len)
  have pb : b*(z-c).im ≤ |b| *r := (le_abs_self _).trans (by
    rw [abs_mul];gcongr;exact (abs_im_le_norm _).trans len)
  have rad : (r/2)^2 ≤ dist z c^2 := by gcongr
  have lower := mul_le_mul_of_nonneg_left rad kp.le
  have extra := mul_nonneg kp.le (sq_nonneg (q*(z-c).re-p*(z-c).im))
  rw [diskGraphEllipticOperator_radial_barrier]
  apply mul_pos (by positivity)
  nlinarith only [hK,mul,pa,pb,bd,lower,extra]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_diskGraphEllipticOperator_barrier
