import TwoAxisHelicoid.LocalChartRadialArms
import Mathlib.Topology.Connected.PathConnected

namespace TwoAxisHelicoid
open Complex Set Topology

theorem simple_arc_joinedIn {A : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (arc : Schoenflies.IsArcBetween A p q) : JoinedIn A p q := by
  obtain ⟨f,continuous,_,image,start,finish⟩ := arc
  exact JoinedIn.ofLine continuous start finish image.subset

/-- The actual radial segment gives a path in the closed sublevel,
including its central endpoint. -/
theorem chart_radial_sublevel_path {f : Schoenflies.Plane → ℝ}
    (e : OpenPartialHomeomorph ℂ Schoenflies.Plane) {x : ℂ} {R θ : ℝ}
    (positive : 0<R) (source : Metric.closedBall x R⊆e.source)
    (values : ∀ t∈Icc 0 R, f (e (complexRadialPoint x t θ))≤0) :
    JoinedIn {q | f q≤0} (e x) (e (complexRadialPoint x R θ)) := by
  apply (simple_arc_joinedIn (chart_radial_arm_isArcBetween e θ positive source)).mono
  rintro q ⟨w,⟨t,ht,rfl⟩,rfl⟩
  exact values t ht

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.chart_radial_sublevel_path
