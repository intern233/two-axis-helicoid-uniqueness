import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology

theorem joint_convergence_of_the_derivatives_along_a_fixed_unit_interval_controls_the_exact_differences_of_the_material_endpoints
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]{ι:Type*}{l:Filter ι}
    {f D:ι→ℝ→V}{h B:ℝ→V}
    (hd:∀t∈Icc (0:ℝ) 1,HasDerivAt h (B t) t)
    (fd:∀t∈Icc (0:ℝ) 1,∀ᶠ y:ι×ℝ in l×ˢ𝓝 t,HasDerivAt (f y.1) (D y.1 y.2) y.2)
    (lim:∀t∈Icc (0:ℝ) 1,Tendsto (fun y:ι×ℝ=>D y.1 y.2-B y.2) (l×ˢ𝓝 t) (𝓝 0)):
    Tendsto (fun i=>f i 1-f i 0) l (𝓝 (h 1-h 0)):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ep2:=half_pos ep
  let H:={y:ι×ℝ | HasDerivAt (f y.1) (D y.1 y.2) y.2 ∧ ‖D y.1 y.2-B y.2‖<ε/2}
  have near:H∈l ×ˢ (𝓝ˢ (Icc (0:ℝ) 1)):=isCompact_Icc.mem_prod_nhdsSet_of_forall (by
    intro t ht
    apply (fd t ht).and
    exact (lim t ht).norm.eventually_lt_const (by simpa only [norm_zero] using ep2))
  have all:=Filter.Eventually.curry (show ∀ᶠ y:ι×ℝ in l ×ˢ (𝓝ˢ (Icc (0:ℝ) 1)),y∈H from near)
  filter_upwards [all] with i hi
  have sec:=hi.self_of_nhdsSet
  let v:=fun t=>f i t-h t
  have drv(t)(ht:t∈Icc (0:ℝ) 1):HasDerivWithinAt v (D i t-B t) (Icc (0:ℝ) 1) t:=((sec t ht).1.sub (hd t ht)).hasDerivWithinAt
  have est:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le drv (fun t ht=>(sec t ht).2.le)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero,Real.norm_eq_abs,abs_one,mul_one] at est
  rw [dist_eq_norm,show f i 1-f i 0-(h 1-h 0)=v 1-v 0 by dsimp [v];abel]
  exact est.trans_lt (half_lt_self ep)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.joint_convergence_of_the_derivatives_along_a_fixed_unit_interval_controls_the_exact_differences_of_the_material_endpoints
