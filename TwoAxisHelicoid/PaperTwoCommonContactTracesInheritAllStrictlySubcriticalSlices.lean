import TwoAxisHelicoid.PaperTwoConnectedMacroscopicComponentTracesReachTheSameSpherePoint
import TwoAxisHelicoid.PaperSameDetachedFirstMergerComponentInAllCentralSlices
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology

/-- Each of the two arms contains the complete genuine traces of its original
marked component at every strictly smaller scale, including closure samples. -/
theorem TwoArmFirstMergerContact.contains_its_original_strictly_subcritical_traces
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}(C:TwoArmFirstMergerContact D)
    {b:ℝ}(small:b<1):
    D.coreTrace b⊆C.trace (fun _=>core) ∧ D.seedTrace b⊆C.trace D.marks.point:=by
  let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  have sub(p:ℕ→s.carrier):materialSetTrace D.l (fun i=>Y i '' closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) (p i)))⊆C.trace p:=by
    intro y h U nb
    filter_upwards [h (interior U) (interior_mem_nhds.mpr nb),C.windows,
      (C.vanishes.mono_left D.finer).eventually_lt_const (sub_pos.mpr small)] with i ⟨_,⟨w,wc,rfl⟩,wu⟩ ⟨W,dom,_,_,_⟩ gap
    have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    obtain ⟨v,vu,vp⟩:=mem_closure_iff_nhds.mp wc _ (ct.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds wu))
    have ins:(Y i) ⁻¹' ball 0 b⊆C.domain i:=by rw [dom];exact (preimage_mono (ball_subset_ball (by linarith: b≤1-(C.gap i:ℝ)))).trans W.includes
    exact ⟨Y i v,⟨v,connectedComponentIn_mono (p i) ins vp,rfl⟩,interior_subset vu⟩
  exact ⟨sub (fun _=>core),sub D.marks.point⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TwoArmFirstMergerContact.contains_its_original_strictly_subcritical_traces
