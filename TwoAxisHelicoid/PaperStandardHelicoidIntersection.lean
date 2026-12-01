import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.OriginalAnnalsTheorem
import TwoAxisHelicoid.OriginalGraphTwoDiskTheorem

/-! Literal Lemma 7.3 on the original spatial subset and the SAME
standard-position pitch p. The conformal filling, uniformization and
comparison theorem are proved dependencies, not extra theorem arguments. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

theorem paper_lemma_7_3 {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) :
    M ∩ helicoidSurface p=x3Axis ∪ x1Axis := by
  obtain ⟨hC,hp,hgraph,hvertical,hhorizontal⟩:=standard
  obtain ⟨s,rfl⟩:=hC.1
  have horizontal (r : ℝ) : (![r,0,0] : Fin 3 → ℝ)∈range s.position := by
    obtain ⟨q,hq⟩:=hhorizontal ⟨r,rfl⟩
    exact ⟨q,congrArg WithLp.ofLp hq⟩
  have vertical (r : ℝ) : (![0,0,r] : Fin 3 → ℝ)∈range s.position := by
    obtain ⟨q,hq⟩:=hvertical ⟨r,rfl⟩
    exact ⟨q,congrArg WithLp.ofLp hq⟩
  let axes : OriginalHelicoidAxes (range s.position):=
    { horizontalDirection:=1
      unit:=norm_one
      horizontalPoint:=0
      horizontal:=fun r=>by simpa using horizontal r
      vertical:=vertical
      pitch:=p⁻¹
      pitch_ne:=inv_ne_zero hp }
  have pos : ApproachesSetAtInfinity (range s.position)
      (range (axisRuledHelicoid I p⁻¹ 0)) := by
    rw [← helicoid_preimage p hp]
    exact approaches_of_dist s (range_nonempty (helicoidMap p)) (graph_end_dist s hp hgraph)
  let σ:=s.toPositional axes pos
  have graph:=positional_c1_graph_of_bounded_shape σ
    (original_positional_bounded_physical_end_curvature σ)
  have intersection := (original_graph_two_axes_and_open_disks σ.toOriginalSmoothHelicoid
    (inv_ne_zero hp) 0 horizontal vertical graph).1
  change range s.position ∩ range (axisRuledHelicoid I p⁻¹ 0)=
    {v | (v 1=0 ∧ v 2=0) ∨ (v 0=0 ∧ v 1=0)} at intersection
  ext x
  have inSurface : x∈s.image ↔ WithLp.ofLp x∈range s.position := by
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q,congrArg WithLp.ofLp hq⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,(congrArg coordinateToEuclidean hq).trans (coord_ofLp x)⟩
  have inHelicoid : x∈helicoidSurface p ↔
      WithLp.ofLp x∈range (axisRuledHelicoid I p⁻¹ 0) := by
    rw [← helicoid_preimage p hp]
    change x∈helicoidSurface p ↔ coordinateToEuclidean (WithLp.ofLp x)∈helicoidSurface p
    rw [coord_ofLp]
  rw [mem_inter_iff,inSurface,inHelicoid,← mem_inter_iff,intersection]
  change ((WithLp.ofLp x 1=0 ∧ WithLp.ofLp x 2=0) ∨
    (WithLp.ofLp x 0=0 ∧ WithLp.ofLp x 1=0)) ↔ x∈x3Axis ∪ x1Axis
  rw [mem_union,mem_x3Axis_iff,mem_x1Axis_iff,or_comm]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_7_3
