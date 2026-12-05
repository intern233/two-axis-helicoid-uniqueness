import TwoAxisHelicoid.PStarSurfaceLogGraph
noncomputable section
namespace TwoAxisHelicoid
open Set MeasureTheory
open scoped ENNReal
/-- Subdivision into unit logarithmic steps recovers a physical radial length bound uniform in log(b/a). -/
theorem local_unit_logarithmic_steps_with_their_true_polar_length_cost_give_a_global_intrinsic_radial_distance_linear_in_physical_radius
    {M : Type*} {D : M → M → ℝ≥0∞} (zero : ∀p,D p p=0) (tri : ∀p q r,D p r ≤ D p q+D q r)
    {f : ℝ→M} {a b H : ℝ} (ab : a ≤ b) (h0 : 0 ≤ H)
    (step : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → y-x ≤ 1 →
      D (f x) (f y) ≤ ENNReal.ofReal (H*Real.exp y*(y-x))) :
    D (f a) (f b) ≤ ENNReal.ofReal (H*Real.exp 1*(Real.exp b-Real.exp a)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (b-a))
  have n0 : 0 < (n:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  let d := (b-a)/(n:ℝ)
  have d0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr ab) n0.le
  have d1 : d ≤ 1 := (div_le_iff₀ n0).mpr (by rw [one_mul];exact (le_max_right _ _).trans hn.le)
  let x := fun j:ℕ => a+(j:ℝ)*d
  have xn : x n=b := by dsimp [x,d];field_simp [n0.ne']; ring
  have x0 : x 0=a := by simp [x]
  have mono : Monotone x := fun i j ij => add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) d0) a
  have hc : 0 ≤ H*Real.exp 1 := mul_nonneg h0 (Real.exp_pos _).le
  have bound : ∀j:ℕ, j≤n → D (f a) (f (x j)) ≤ ENNReal.ofReal (H*Real.exp 1*(Real.exp (x j)-Real.exp a)) := by
    intro j
    induction j with
    | zero => intro _;simp [x0,zero]
    | succ j ih =>
      intro jn
      have a0 : a ≤ x j := x0 ▸ mono (Nat.zero_le j)
      have a1 : x j ≤ x (j+1) := mono (Nat.le_succ j)
      have a2 : x (j+1) ≤ b := xn ▸ mono jn
      have dx : x (j+1) - x j=d := by simp [x];ring
      have edge := step _ _ a0 a1 a2 (dx ▸ d1)
      have ej : Real.exp (x (j+1)) = Real.exp (x j)*Real.exp d := by rw [←Real.exp_add];congr 1;linarith only [dx]
      have small : Real.exp (x (j+1)) * d ≤ Real.exp 1 * (Real.exp (x (j+1))-Real.exp (x j)) := by
        have t1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr d1) (Real.exp_pos (x j)).le
        rw [←ej] at t1
        have t2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (x j)).le
        rw [←ej] at t2
        nlinarith only [mul_le_mul_of_nonneg_right t1 d0,mul_le_mul_of_nonneg_left t2 (Real.exp_pos 1).le]
      have pos : 0 ≤ H*Real.exp 1*(Real.exp (x j)-Real.exp a) := mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_exp.mpr a0))
      refine (tri _ (f (x j)) _).trans ((add_le_add (ih (Nat.le_of_succ_le jn)) edge).trans ?_)
      rw [←ENNReal.ofReal_add pos (mul_nonneg (mul_nonneg h0 (Real.exp_pos _).le) (sub_nonneg.mpr a1)),ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_exp.mpr (a0.trans a1)))),dx]
      nlinarith only [mul_le_mul_of_nonneg_left small h0]
  simpa only [xn] using bound n le_rfl
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.local_unit_logarithmic_steps_with_their_true_polar_length_cost_give_a_global_intrinsic_radial_distance_linear_in_physical_radius
