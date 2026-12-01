import TwoAxisHelicoid.LocalChartRadialArms
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Connected.Basic

namespace TwoAxisHelicoid
open Complex Set Metric Topology

/-- A strict negative radial segment in an actual local chart lies
in a single global negative component, and its center is in the
closure of that component. -/
theorem negative_radial_component_accumulates
    {f : Schoenflies.Plane → ℝ}
    (e : OpenPartialHomeomorph ℂ Schoenflies.Plane) {x : ℂ}
    {R θ t : ℝ} (positive : 0<R) (source : closedBall x R⊆e.source)
    (radius : t∈Ioo 0 R)
    (negative : ∀ s∈Ioo 0 R, f (e (complexRadialPoint x s θ))<0) :
    e x∈closure (connectedComponentIn {q | f q<0}
      (e (complexRadialPoint x t θ))) := by
  let line := fun s : ℝ => complexRadialPoint x s θ
  have cl : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have lineSource : MapsTo line (Ioo 0 R) e.source := by
    intro s hs
    apply source
    rw [Metric.mem_closedBall,complexRadialPoint_distance,abs_of_pos hs.1]
    exact hs.2.le
  have continuous : ContinuousOn (e ∘ line) (Ioo 0 R) :=
    e.continuousOn.comp cl.continuousOn lineSource
  have connected : IsPreconnected ((e ∘ line) '' Ioo 0 R) :=
    isPreconnected_Ioo.image _ continuous
  have subset : (e ∘ line) '' Ioo 0 R⊆
      connectedComponentIn {q | f q<0} (e (line t)) := by
    apply connected.subset_connectedComponentIn (mem_image_of_mem _ radius)
    rintro q ⟨s,hs,rfl⟩
    exact negative s hs
  have centerSource : x∈e.source := source (mem_closedBall_self positive.le)
  have atZero : ContinuousAt (e ∘ line) 0 := by
    apply (e.continuousAt _).comp cl.continuousAt
    simpa only [line,complexRadialPoint_zero] using centerSource
  have zeroClosure : (0:ℝ)∈closure (Ioo 0 R) := by
    rw [closure_Ioo positive.ne]
    exact ⟨le_rfl,positive.le⟩
  have close := atZero.continuousWithinAt.mem_closure_image zeroClosure
  have result := closure_mono subset close
  simpa only [Function.comp_apply,line,complexRadialPoint_zero] using result

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.negative_radial_component_accumulates
