import TwoAxisHelicoid.PaperFiniteDistortionEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Metric Complex Bornology
open scoped Topology Interval

/-- Physical displacement on a straight segment is controlled by any full
one-dimensional energy slice dominating the squared real differential. -/
theorem chord_le_full_real_energy {f : ℂ → ℂ} {l : ℝ → ℂ} {w : ℂ} (hw : ‖w‖ = 1)
    (dl : ∀ x, HasDerivAt l w x) {j : ℝ → ℝ} (ji : Integrable j) (nn : ∀ x, 0 ≤ j x)
    {a b : ℝ} (sm : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 f (l x))
    (bound : ∀ x ∈ uIcc a b, ‖fderiv ℝ f (l x)‖ ^ 2 ≤ j x) :
    dist (f (l a)) (f (l b)) ^ 2 ≤ |a - b| * ∫ x, j x := by
  let v := fun x => fderiv ℝ f (l x) w
  have cv : ContinuousOn v (uIcc a b) := by
    intro x hx
    exact (((sm x hx).continuousAt_fderiv (by decide)).comp (dl x).continuousAt).clm_apply
      continuousAt_const |>.continuousWithinAt
  have slope (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (f ∘ l) (v x) x :=
    ((sm x hx).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x (dl x)
  have vsmall (x : ℝ) (hx : x ∈ uIcc a b) : ‖v x‖ ^ 2 ≤ j x := by
    have h := (fderiv ℝ f (l x)).le_opNorm w
    rw [hw, mul_one] at h
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h).trans (bound x hx)
  have est {s t : ℝ} (st : s ≤ t) (sub : Icc s t ⊆ uIcc a b) :
      dist (f (l t)) (f (l s)) ^ 2 ≤ (t - s) * ∫ x, j x := by
    have c := cv.mono sub
    have o := interval_path_squared_displacement st c (fun x hx => slope x (sub hx))
    have integr := (c.norm.pow 2).intervalIntegrable_of_Icc (μ:=volume) st
    have le := intervalIntegral.integral_mono_on st integr ji.intervalIntegrable (fun x hx => vsmall x (sub hx))
    rw [intervalIntegral.integral_of_le st] at o
    rw [intervalIntegral.integral_of_le st,intervalIntegral.integral_of_le st] at le
    exact o.trans (mul_le_mul_of_nonneg_left (le.trans (setIntegral_le_integral ji (.of_forall nn))) (sub_nonneg.mpr st))
  rcases le_total a b with ab|ba
  · rw [abs_of_nonpos (sub_nonpos.mpr ab), neg_sub, dist_comm]
    exact est ab (by rw [uIcc_of_le ab])
  · rw [abs_of_nonneg (sub_nonneg.mpr ba)]
    exact est ba (by rw [uIcc_comm, uIcc_of_le ba])

end TwoAxisHelicoid.Paper
