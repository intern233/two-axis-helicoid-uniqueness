import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology

/-- Two genuine ideal neighborhoods separated inside a fixed terminal
collar by the specified material line. -/
def RoundEndLineSeparatesAngularWindows {M:Type*}[TopologicalSpace M]
    (d:OpenPartialHomeomorph M ℂ)(r:ℝ)(line:Set M):Prop:=
  ∃u v:RoundEndIdealCircle r,∃U∈𝓝 (u:ℂ),∃V∈𝓝 (v:ℂ),∃t>r,
    ∀W:Set M,IsPreconnected W → W⊆d.source → (∀p∈W,‖d p‖<t) → Disjoint W line →
    (∃p∈W,d p∈U) → ¬∃p∈W,d p∈V

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RoundEndLineSeparatesAngularWindows
