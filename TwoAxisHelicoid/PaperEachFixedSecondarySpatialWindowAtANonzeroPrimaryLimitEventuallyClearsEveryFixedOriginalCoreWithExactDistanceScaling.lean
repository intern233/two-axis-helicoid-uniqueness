import TwoAxisHelicoid.PaperEveryBallOfEveryShrinkingSecondaryZoomAtANonzeroPrimaryPositionHasOnlyTrueOriginalOpenDiskComponentsRegardlessOfItsSecondaryCurvatureSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem every_fixed_secondary_window_at_a_nonzero_primary_limit_has_exact_relative_scaling_and_eventually_clears_the_genus_core
    {ι M:Type*}(F:M→E3){l:Filter ι}{a t:ι→ℝ}{o:ι→E3}{w:E3}
    (tp:∀i,0<t i)(az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (nz:w≠0)(ow:Tendsto o l (𝓝 w))(x:E3):
    let X:=fun i (q:M)=>a i • F q
    let Z:=fun i (q:M)=>(t i)⁻¹ • (X i q-o i)
    let c:=fun i=>o i+t i • x
    (∀i q,X i q-c i=t i • (Z i q-x)) ∧ (∀i q,dist (X i q) (c i)=t i*dist (Z i q) x) ∧
       ∀B R:ℝ,∀ᶠ i in l,a i*B+t i*R≤‖c i‖ := by
  intro X Z c
  have eq(i:ι)(q:M):X i q-c i=t i • (Z i q-x):=by
    simp only [Z,c,smul_sub,smul_smul,mul_inv_cancel₀ (tp i).ne',one_smul]
    abel
  refine ⟨eq,?_,?_⟩
  · intro i q
    rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg (tp i).le,dist_eq_norm]
  · intro B R
    have cl:Tendsto c l (𝓝 w):=by simpa [c] using ow.add (tz.smul_const x)
    have rl:Tendsto (fun i=>a i*B+t i*R) l (𝓝 0):=by simpa using (az.mul_const B).add (tz.mul_const R)
    exact (rl.eventually_lt cl.norm (norm_pos_iff.mpr nz)).mono fun _ h=>h.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_secondary_window_at_a_nonzero_primary_limit_has_exact_relative_scaling_and_eventually_clears_the_genus_core
