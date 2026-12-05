import TwoAxisHelicoid.PaperAPlaneHomeomorphismPreservingAnySingleJordanCurveHasAFixedPointInItsBoundedClosedDisk
import TwoAxisHelicoid.FilledPlaneNeighborhood
import TwoAxisHelicoid.ConnectedPlanarFrontier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Bornology Complex
open scoped Topology

/-- Fill the holes of an invariant bounded component in the parameter plane. Its
nonempty connected frontier determines one invariant Jordan component of the regular
level. The planar fixed point theorem then applies to the disk enclosed by that curve. -/
theorem a_plane_homeomorphism_preserving_a_bounded_connected_domain_with_frontier_in_an_invariant_union_of_jordan_components_has_a_fixed_point
    (e:ℂ≃ₜℂ){U P:Set ℂ}(op:IsOpen U)(conn:IsConnected U)(bd:IsBounded U)
    (stable:e '' U=U)(levels:e '' P=P)(edge:frontier U⊆P)
    (circles:∀x∈P,∃g:sphere (0:ℂ) 1→ℂ,Topology.IsEmbedding g ∧ range g=connectedComponentIn P x):
    ∃z:ℂ,e z=z:=by
  let W:=boundedPlaneFill U
  obtain ⟨sub,bound,out,wo,wc⟩:=boundedPlaneFill_properties bd
  have wi:IsConnected W:=wc op conn
  have proper:W≠univ:=by
    intro all
    obtain ⟨B,cap⟩:=bound.exists_norm_le
    let z:ℂ:=(|B|+1:ℝ)
    have big:‖z‖=|B|+1:=by rw [show z=_ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hx:z∈W:=all.symm ▸ mem_univ _
    have h:=cap z hx
    linarith [le_abs_self B]
  obtain ⟨x,hx⟩:=nonempty_frontier_iff.mpr ⟨wi.nonempty,proper⟩
  have exc:frontier W⊆P:=by
    obtain ⟨B,limit⟩:=bd.exists_norm_le
    let R:=max B 0
    let z:ℂ:=(R+1:ℝ)
    have Rp:0≤R:=le_max_right _ _
    have far:R<‖z‖:=by
      rw [show z=_ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith
    have fill:W=fillAwayFrom z U:=(boundedPlaneFill_eq_exterior Rp (fun p hp=>(limit p hp).trans (le_max_left _ _)) far).1
    rw [fill];exact (frontier_fillAwayFrom_subset op z).trans edge
  have fw:e '' frontier W=frontier W:=by
    rw [e.image_frontier]
    change frontier (e '' boundedPlaneFill U)=frontier (boundedPlaneFill U)
    rw [boundedPlaneFill_homeomorph,stable]
  have allEdge:IsPreconnected (frontier W):=connected_open_plane_frontier (wo op) wi.isPreconnected out
  have ex:e x∈frontier W:=fw ▸ mem_image_of_mem e hx
  have same:e x∈connectedComponentIn P x:=allEdge.subset_connectedComponentIn hx exc ex
  obtain ⟨g,emb,gR⟩:=circles x (exc hx)
  have curve:e '' range g=range g:=by
    rw [gR,e.image_connectedComponentIn (exc hx),levels,connectedComponentIn_eq same]
  obtain ⟨z,_,fixed⟩:=a_homeomorphism_of_the_parameter_plane_preserving_one_jordan_curve_has_a_fixed_point_in_its_bounded_disk e emb curve
  exact ⟨z,fixed⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_plane_homeomorphism_preserving_a_bounded_connected_domain_with_frontier_in_an_invariant_union_of_jordan_components_has_a_fixed_point
