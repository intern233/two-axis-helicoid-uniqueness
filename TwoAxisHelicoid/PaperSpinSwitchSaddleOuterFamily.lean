import TwoAxisHelicoid.PaperSpinSaddleParityAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_switch_outer_family_with_fixed_edges (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e:ℝ} (ap:0<a) (i cross:Bool)
    (P:∀n,SpinExteriorArc (spinSaddlePhysicalArm c a e i n) (spinSaddlePhysicalArm c a e i (if cross then !n else n)) a) :
    ∃Q:∀n,SpinExteriorArc (spinSaddlePhysicalArm c a e (!i) n) (spinSaddlePhysicalArm c a e (!i) (if !cross then !n else n)) a,
      ∀n,(Q n).segment=(P n).segment :=by
  cases cross
  · refine ⟨fun n=>spinExteriorArcForOtherResolution c ap (P n),fun _=>rfl⟩
  · let Q (n:Bool):SpinExteriorArc (spinSaddlePhysicalArm c a e (!i) n) (spinSaddlePhysicalArm c a e (!i) n) a:=by
      cases n
      · exact spinExteriorArcForOtherResolution c ap (P false)
      · exact spinExteriorArcForOtherResolution c ap (P true)
    refine ⟨Q,?_⟩
    intro n;cases n <;> rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_switch_outer_family_with_fixed_edges
