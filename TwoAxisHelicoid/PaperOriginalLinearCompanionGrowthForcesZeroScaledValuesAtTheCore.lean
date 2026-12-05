import TwoAxisHelicoid.PaperFlatUnorientedNormalsAnnihilateTheOriginalConjugateHeightDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A linear bound on the actual axial conjugate controls every scaled
sample approaching the origin, even when the unscaled samples escape. -/
theorem linear_original_companion_growth_forces_vanishing_on_every_scaled_sample_at_the_origin
    {ι T:Type*} {l:Filter ι}{a:ι→ℝ}(positive:∀i,0<a i)(shrinks:Tendsto a l (𝓝 0))
    (X Y:T→E3)(m:E3){B:ℝ}(bound:∀p:T,|inner ℝ m (Y p)|≤B*(1+‖X p‖))
    (p:ι→T)(cv:Tendsto (fun i=>a i • X (p i)) l (𝓝 0)):
    Tendsto (fun i=>inner ℝ m (a i • Y (p i))) l (𝓝 0):=by
  have upper:Tendsto (fun i=>B*(a i+‖a i • X (p i)‖)) l (𝓝 0):=by
    simpa only [norm_zero,add_zero,mul_zero] using (shrinks.add cv.norm).const_mul B
  apply squeeze_zero_norm (fun i=>?_) upper
  rw [Real.norm_eq_abs,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (positive i)]
  calc a i * |inner ℝ m (Y (p i))| ≤ a i * (B*(1+‖X (p i)‖)):=mul_le_mul_of_nonneg_left (bound _) (positive i).le
       _=B*(a i+a i*‖X (p i)‖):=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.linear_original_companion_growth_forces_vanishing_on_every_scaled_sample_at_the_origin
