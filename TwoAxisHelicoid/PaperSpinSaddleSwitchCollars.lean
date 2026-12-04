import TwoAxisHelicoid.PaperSpinActualSaddleExteriors
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_opposite_resolutions_have_identical_terminal_germs (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {a e:ℝ} (ap:0<a) (i n:Bool) :
    spinSaddlePhysicalArm c a e i n=ᶠ[𝓝 (3*a)] spinSaddlePhysicalArm c a e (!i) n :=
  (spin_resolved_arm_diagonal_germ ap (by linarith) c i n).trans (spin_resolved_arm_diagonal_germ ap (by linarith) c (!i) n).symm

theorem spin_opposite_resolutions_have_identical_initial_germs (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {a e:ℝ} (ap:0<a) (i n:Bool) :
    spinSaddlePhysicalArm c a e i n=ᶠ[𝓝 (-(3*a))] spinSaddlePhysicalArm c a e (!i) (!n) := by
  filter_upwards [gt_mem_nhds (show -(3*a)< -(2*a) by linarith)] with t ht
  have tn:t<0:=by linarith
  have graph:spinSaddleGraph a e t= -t:=by rw [spinSaddleGraph_tails ap (by rw [abs_of_neg tn];linarith),abs_of_neg tn]
  apply congrArg c.symm
  cases i <;> cases n <;> apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,spinSaddleNegativeJet,graph]

def spinExteriorArcForOtherResolution (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {a e:ℝ} (ap:0<a) {i n m:Bool} (P:SpinExteriorArc (spinSaddlePhysicalArm c a e i n) (spinSaddlePhysicalArm c a e i m) a) :
    SpinExteriorArc (spinSaddlePhysicalArm c a e (!i) n) (spinSaddlePhysicalArm c a e (!i) (!m)) a := by
  refine ⟨P.path,P.leftGerm.trans ?_,P.rightGerm.trans ?_,P.regular,P.injective⟩
  · have h: Tendsto (fun t:ℝ=>3*a+t) (𝓝 0) (𝓝 (3*a)):=by
      simpa only [ContinuousAt,add_zero] using (continuous_const.add continuous_id).continuousAt (x:=(0:ℝ)) (f:=fun t:ℝ=>3*a+t)
    exact (spin_opposite_resolutions_have_identical_terminal_germs c ap i n).comp_tendsto h
  · have h: Tendsto (fun t:ℝ=> -(3*a)+(t-1)) (𝓝 1) (𝓝 (-(3*a))):=by
      simpa only [ContinuousAt,sub_self,add_zero] using (continuous_const.add (continuous_id.sub continuous_const)).continuousAt (x:=(1:ℝ)) (f:=fun t:ℝ=> -(3*a)+(t-1))
    exact (spin_opposite_resolutions_have_identical_initial_germs c ap i m).comp_tendsto h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinExteriorArcForOtherResolution
