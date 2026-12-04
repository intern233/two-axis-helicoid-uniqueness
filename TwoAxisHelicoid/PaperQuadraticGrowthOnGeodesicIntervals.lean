import TwoAxisHelicoid.PaperSquaredRadiusCurveConvexity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff

/-- A lower bound for the acceleration yields simultaneous sharp estimates
for the value and the outgoing velocity everywhere on a closed interval. -/
theorem acceleration_lower_bound_gives_quadratic_growth {f:ℝ→ℝ} {T k:ℝ}
    (T0:0≤T) (smooth:∀ s∈Icc 0 T,ContDiffAt ℝ 2 f s)
    (acc:∀ s∈Icc 0 T,k≤deriv (deriv f) s) :
    ∀ s∈Icc 0 T,deriv f 0+k*s≤deriv f s ∧
      f 0+deriv f 0*s+k*s^2/2≤f s := by
  let I:=Icc 0 T
  have ini:0∈I:=⟨le_rfl,T0⟩
  have ds (s) (hs:s∈I):DifferentiableAt ℝ (deriv f) s:=
    ((smooth s hs).derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have v (s) (hs:s∈I):deriv f 0+k*s≤deriv f s:=by
    have e:=(convex_Icc (0:ℝ) T).mul_sub_le_image_sub_of_le_deriv
      (fun y hy=>(ds y hy).continuousAt.continuousWithinAt)
      (fun y hy=>(ds y (interior_subset hy)).differentiableWithinAt)
      (fun y hy=>acc y (interior_subset hy)) 0 ini s hs hs.1
    linarith
  let F:=fun y=>f y-deriv f 0*y-k*y^2/2
  have dF (y) (hy:y∈I):HasDerivAt F (deriv f y-deriv f 0-k*y) y:=by
    have h:=(((smooth y hy).differentiableAt (by norm_num)).hasDerivAt.sub
      ((hasDerivAt_id y).const_mul (deriv f 0))).sub
      ((((hasDerivAt_id y).pow 2).const_mul k).div_const 2)
    convert h using 1 <;> first | rfl | (simp;ring)
  have mono:MonotoneOn F I:=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y hy=>(dF y hy).continuousAt.continuousWithinAt)
    (fun y hy=>(dF y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (by intro y hy;rw [(dF y (interior_subset hy)).deriv];linarith [v y (interior_subset hy)])
  intro s hs
  refine ⟨v s hs,?_⟩
  have bound:=mono ini hs hs.1
  dsimp [F] at bound
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.acceleration_lower_bound_gives_quadratic_growth
