import TwoAxisHelicoid.PaperSparseCirclePoleTest
import TwoAxisHelicoid.PaperARealAndImaginaryQuadraticMomentDifferenceIsConstantAcrossAnyHolomorphicAnnularCollar

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function MeasureTheory
open scoped Topology

/-- The real circle mean does not depend on its radius in a punctured disk.
Consequently an arbitrarily translated inner slab yields a bound with
fixed center and uniform constants controlled on one outer circle. -/
private theorem real_height_inner_affine_slab {F : ℂ → ℂ} {r b R B C c : ℝ}
    (rp : 0<r) (rb : r<b) (bR : b<R)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ F z)
    (outer : ∀ z : ℂ, ‖z‖=b → |(F z).re|≤B)
    (inner : ∀ z : ℂ, ‖z‖=r → |(F z).re-c|≤C) :
    ∀ z : ℂ, ‖z‖=r → |(F z).re|≤B+2*C := by
  let h := fun z => (F z).re
  have contS (t : ℝ) (tp : 0<t) (tR : t<R) : ContinuousOn F (sphere 0 t) := fun z hz =>
    (hol z (by rwa [mem_sphere_zero_iff_norm.mp hz]) (by rwa [mem_sphere_zero_iff_norm.mp hz])).continuousAt.continuousWithinAt
  have intg (t : ℝ) (tp : 0<t) (tR : t<R) : CircleIntegrable F 0 t := (contS t tp tR).circleIntegrable tp.le
  have mean (t : ℝ) (tp : 0<t) (tR : t<R) : Real.circleAverage h 0 t=(Real.circleAverage F 0 t).re :=
    Complex.reCLM.circleAverage_comp_comm (intg t tp tR)
  have eq : Real.circleAverage h 0 r=Real.circleAverage h 0 b := by
    rw [mean r rp (rb.trans bR),mean b (rp.trans rb) bR]
    apply congrArg Complex.re
    apply all_annular_complex_circle_averages_of_a_holomorphic_function_agree (r:=r/2) (half_pos rp)
      ⟨half_lt_self rp,rb.trans bR⟩ ⟨(half_lt_self rp).trans rb,bR⟩
    exact fun z hz=>hol z ((half_pos rp).trans hz.1) hz.2
  have avg_bound (t : ℝ) (tp : 0<t) (tR : t<R) (u v : ℝ)
      (slab : ∀ z : ℂ, ‖z‖=t → |h z-u|≤v) :
      |Real.circleAverage h 0 t-u|≤v := by
    have cont : ContinuousOn h (sphere 0 t) := Complex.continuous_re.comp_continuousOn (contS t tp tR)
    have ih := cont.circleIntegrable tp.le
    have ii : CircleIntegrable (fun z=>|h z-u|) 0 t := ((cont.sub continuousOn_const).abs).circleIntegrable tp.le
    have up := Real.circleAverage_mono_on_of_le_circle ii (fun z hz=>slab z (by simpa [abs_of_pos tp] using hz))
    have lo := Real.abs_circleAverage_le_circleAverage_abs (f:=fun z=>h z-u) (c:=0) (R:=t)
    rw [Real.circleAverage_fun_sub ih (circleIntegrable_const u 0 t),Real.circleAverage_const] at lo
    exact lo.trans up
  have left := avg_bound r rp (rb.trans bR) c C inner
  have right := avg_bound b (rp.trans rb) bR 0 B (fun z hz=>by simpa only [sub_zero] using outer z hz)
  rw [sub_zero,←eq] at right
  intro z hz
  have q := abs_le.mp (inner z hz)
  have x := abs_le.mp left
  have y := abs_le.mp right
  apply abs_le.mpr
  constructor <;> linarith

/-- A holomorphic annular primitive whose physical real height on a single
inner circle lies in an affine slab of half-width C/r obeys a uniform
inverse-square derivative bound on the whole outer annulus. -/
theorem one_inner_affine_height_slab_gives_an_inverse_square_derivative_bound_on_the_outer_annulus
    {F : ℂ → ℂ} {r b R B C c : ℝ} (rp : 0<r) (r1 : r≤1) (rb : 4*r<b) (bR : b<R)
    (bp : 0≤B) (cp : 0<C)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ F z)
    (outer : ∀ z : ℂ, ‖z‖=b → |(F z).re|≤B ∧ ‖z‖^2*‖deriv F z‖≤B)
    (inner : ∀ z : ℂ, ‖z‖=r → |(F z).re-c|≤C/r) :
    ∀ z : ℂ, 2*r≤‖z‖ → ‖z‖≤b → ‖z‖^2*‖deriv F z‖≤32*(B+2*C) := by
  let V := B+2*C
  have vp : 0<V := by dsimp [V];positivity
  have edge := real_height_inner_affine_slab rp (by linarith : r<b) bR hol (fun z h=>(outer z h).1) inner
  have values (w : ℂ) (lo : r≤‖w‖) (hi : ‖w‖≤b) : |(F w).re|≤V/r := by
    apply annular_abs_real_le_from_two_circles (fun u h k=>(hol u (rp.trans_le h) (k.trans_lt bR)).differentiableAt) _ lo hi
    intro z hz
    rcases hz with e|e
    · apply (edge z e).trans
      apply (le_div_iff₀ rp).mpr
      dsimp only [V]
      calc
        (B+2*(C/r))*r=B*r+2*C := by field_simp
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left r1 bp]
    · apply (outer z e).1.trans
      apply (le_div_iff₀ rp).mpr
      dsimp [V]
      linarith [mul_le_mul_of_nonneg_left r1 bp]
  let G := fun w : ℂ => w^2*deriv F w
  intro z lo hi
  have global := annular_norm_le_from_two_circles (f:=G) (a:=2*r) (b:=b)
    (fun w l h => (differentiableAt_id.pow 2).mul (hol w ((by linarith : 0<2*r).trans_le l) (h.trans_lt bR)).deriv.differentiableAt)
    (C:=32*V) (fun w hw => ?_) lo hi
  · simpa only [G,norm_mul,norm_pow] using global
  rcases hw with innerR|outerR
  · have onBall (y : ℂ) (hy : y∈ball w r) : r≤‖y‖ ∧ ‖y‖≤b := by
      have clos : ‖y-w‖<r := by simpa [mem_ball,dist_eq_norm] using hy
      have up := norm_add_le (y-w) w
      have low := norm_add_le (w-y) y
      rw [sub_add_cancel] at up low
      rw [norm_sub_rev w y] at low
      constructor <;> linarith
    have bound := derivative_bound_of_bounded_real_part rp (div_pos vp rp)
      (fun y hy=>(hol y (rp.trans_le (onBall y hy).1) ((onBall y hy).2.trans_lt bR)).differentiableAt.differentiableWithinAt)
      (fun y hy=>values y (onBall y hy).1 (onBall y hy).2)
    change ‖w^2*deriv F w‖≤32*V
    rw [norm_mul,norm_pow,innerR]
    apply (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq
    field_simp
    ring
  · have v := (outer w outerR).2
    simp only [G,norm_mul,norm_pow]
    dsimp only [V]
    linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_inner_affine_height_slab_gives_an_inverse_square_derivative_bound_on_the_outer_annulus
