import TwoAxisHelicoid.PaperDistinctFirstMergerTracesForceTwoPhysicalSheets
import TwoAxisHelicoid.PaperCoreLevelArmsReachEverySphereInTheirOriginalComponent
import TwoAxisHelicoid.PaperConfinedPhysicalLevelArmsRetainTheirOwnTrace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- Both the distinguished core and the detached material produce their
own continuum joining zero to the bounding circle in every central
plane. Both limits use the same original surface and the same ultrafilter. -/
theorem FirstMergerRawBlowdown.both_traces_have_connected_slices_from_origin_to_every_circle
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(F:HelicoidSpatialFrame)
    {b:ℝ}(bp:0<b)(b1:b≤1):
    ∀T∈({D.coreTrace b,D.detachedTrace b}:Set (Set E3)),∃K:Set E3,IsCompact K ∧ IsConnected K ∧ 0∈K ∧
      K⊆closedBall 0 b ∩ (blowdownFrameLinearHeight F) ⁻¹' {0} ∩ T ∧ ∃w∈K,‖w‖=b:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun (i:ℕ)(v:s.carrier)=>a i • X v
  let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have ct(i):Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  intro T hT
  rcases hT with h|h
  · subst T
    obtain ⟨p,arms⟩:=actual_core_level_arms_at_every_radius s core D.marks.positive D.marks.shrinks F bp
    have lim:Tendsto (fun i=>Y i p) (D.l:Filter ℕ) (𝓝 0):=by
      simpa only [zero_smul] using (D.marks.shrinks.mono_left D.finer).smul_const (X p)
    exact compact_connected_slice_in_the_trace_of_one_material_class D.l Y ct (fun i=>closure (C i)) (fun _=>p) lim
      (blowdownFrameLinearHeight F) b (D.finer arms)
  · change T=D.detachedTrace b at h
    subst T
    exact compact_connected_slice_in_the_trace_of_one_material_class D.l Y ct (fun i=>(C i)ᶜ) D.marks.point
      (D.marks.collapsed.mono_left D.finer) (blowdownFrameLinearHeight F) b
      (D.finer ((D.marks.exact_detached_level_arms bp b1).mono fun _ h=>h F))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.both_traces_have_connected_slices_from_origin_to_every_circle

