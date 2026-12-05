import TwoAxisHelicoid.PaperMacroscopicGraphRingOnOneSideOfAPlaneBoundsItsFrameTilt
import TwoAxisHelicoid.PaperTheActualOuterRingLiesInAFixedPhysicalAnnulus
import TwoAxisHelicoid.PaperBasePlaneSlopeControlsAllHorizontalTestVectors
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- On a macroscopic logarithmic ring, either one of the true original samples
lies on the known level, or the whole ring lies on one side and the multigraph
halfspace estimate applies. Both alternatives constrain the very same frame. -/
theorem original_macroscopic_graph_ring_has_small_tilt_from_normal_control_on_its_level
    {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {r R:ℝ}(rp:0<r)(width:r<R)(turns:1≤n)(slope:0≤σ)
    (sub:almostFlatLogRegion r R G.α n ⊆ almostFlatLogRegion (ℓ/4) L G.α n)
    {m:E3}(unit:‖m‖=1){c ε:ℝ}
    (flat:∀w∈almostFlatLogRegion r R G.α n,inner ℝ (a • coordinateToEuclidean (s.position (G.Ψ w))) m=c →
      let nx:=N (coordinateToEuclidean (s.position (G.Ψ w)))
      ‖nx-m‖≤ε ∨ ‖nx+m‖≤ε)
    {w₀:ℂ}(seed:w₀∈almostFlatLogRegion r R G.α n):
    ‖graphFrameHorizontal G.T m‖ ≤ max (σ+ε)
      ((|G.u w₀|+|inner ℝ (a • coordinateToEuclidean (s.position q)) m-c|)/R+σ*(1+2*Real.pi*n)):=by
  let J:=almostFlatLogRegion r R G.α n
  let H:=fun w=>inner ℝ (a • coordinateToEuclidean (s.position (G.Ψ w))) m
  by_cases hit:∃w∈J,H w=c
  · obtain ⟨w,hw,eq⟩:=hit
    have cap:=original_anchored_log_graph_normal_has_small_horizontal_part rfl normal ap G (sub hw)
    have cap':‖graphFrameHorizontal G.T (N (coordinateToEuclidean (s.position (G.Ψ w))))‖≤σ:=by
      apply le_of_sq_le_sq _ slope
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp only [graphFrameHorizontal]
      simpa only [sq] using cap
    exact (graphFrameHorizontal_unoriented_near G.T G.graph.orthogonal cap' (flat w hw eq)).trans (le_max_left _ _)
  · have ct:ContinuousOn H J:=by
      have cx:ContinuousOn (s.position ∘ G.Ψ) J:=s.closedEmbedding.continuous.comp_continuousOn (G.graph.continuous.mono sub)
      exact (((coordinateToEuclidean.continuous.comp_continuousOn cx).const_smul a).inner continuousOn_const)
    have single:(∀w∈J,c ≤ H w) ∨ (∀w∈J,H w≤c):=by
      by_contra! both
      obtain ⟨⟨u,hu,lo⟩,v,hv,hi⟩:=both
      exact hit ((cm1_almostFlatLogRegion_convex r R G.α n).isPreconnected.intermediate_value hu hv ct
        (show c∈Icc (H u) (H v) from ⟨lo.le,hi.le⟩))
    exact (one_sided_macroscopic_graph_ring_bounds_its_frame_tilt G rp width turns slope sub unit single seed).trans (le_max_right _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_macroscopic_graph_ring_has_small_tilt_from_normal_control_on_its_level
