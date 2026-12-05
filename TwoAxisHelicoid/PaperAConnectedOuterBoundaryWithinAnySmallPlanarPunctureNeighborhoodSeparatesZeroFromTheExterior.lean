import TwoAxisHelicoid.BallComponentComplement
import TwoAxisHelicoid.ConnectedPlanarFrontier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
private theorem frontier_of_an_open_component_is_in_the_original_frontier
    {O:Set ℂ}(op:IsOpen O)(p:ℂ):frontier (connectedComponentIn O p)⊆frontier O:=by
  let C:=connectedComponentIn O p
  intro z hz
  have zc:z∈closure C:=frontier_subset_closure hz
  refine ⟨closure_mono (connectedComponentIn_subset O p) zc,?_⟩
  intro inside
  have zo:=interior_subset inside
  let D:=connectedComponentIn O z
  have near:D∈𝓝 z:=op.connectedComponentIn.mem_nhds (mem_connectedComponentIn zo)
  obtain ⟨y,dy,cy⟩:=mem_closure_iff_nhds.mp zc D near
  have eq:C=D:=(connectedComponentIn_eq cy).trans (connectedComponentIn_eq dy).symm
  have zC:z∈C:=by rw [eq];exact mem_connectedComponentIn zo
  exact hz.2 (op.connectedComponentIn.interior_eq.symm ▸ zC)
/-- From any small open set surrounding the puncture, its outer boundary
gives a compact connected subset of the original frontier which separates
zero from the entire exterior. -/
theorem a_bounded_planar_neighborhood_of_zero_has_a_connected_enclosing_continuum_in_its_actual_frontier
    {O:Set ℂ}(op:IsOpen O)(origin:(0:ℂ)∈O){r:ℝ}(rp:0<r)(small:closure O⊆closedBall 0 r):
    ∃D B:Set ℂ,IsOpen D ∧ 0∈D ∧ closure D⊆closedBall 0 r ∧ IsCompact B ∧ IsConnected B ∧
      frontier D⊆B ∧ B⊆frontier O:=by
  let C:=connectedComponentIn O 0
  have oc:IsOpen C:=op.connectedComponentIn
  have zc:(0:ℂ)∈C:=mem_connectedComponentIn origin
  have cb:closure C⊆closedBall 0 r:=(closure_mono (connectedComponentIn_subset O 0)).trans small
  let V:=(closure C)ᶜ
  have ov:IsOpen V:=isClosed_closure.isOpen_compl
  let E:={z:ℂ|r<‖z‖}
  let p:ℂ:=(r+1:ℝ)
  have pe:p∈E:=by change r<‖((r+1:ℝ):ℂ)‖;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith
  have ev:E⊆V:=fun _ h hc=>(not_lt_of_ge (mem_closedBall_zero_iff.mp (cb hc))) h
  let W:=connectedComponentIn V p
  have ow:IsOpen W:=ov.connectedComponentIn
  have vw:IsPreconnected Wᶜ:=complement_open_component_preconnected ov (by
    change IsPreconnected (closure C)ᶜᶜ;rw [compl_compl];exact isPreconnected_connectedComponentIn.closure) p
  have ew:E⊆W:=(complex_norm_exterior_isPreconnected rp.le).subset_connectedComponentIn pe ev
  let D:=interior Wᶜ
  have cd:C⊆D:=interior_maximal (fun x cx wx=>(connectedComponentIn_subset V p wx) (subset_closure cx)) oc
  have bound:closure D⊆closedBall 0 r:=closure_minimal (fun x h=>mem_closedBall_zero_iff.mpr
    (le_of_not_gt (fun hx=>(interior_subset h) (ew hx)))) isClosed_closedBall
  have wh:(frontier W)⊆frontier O:=by
    have wv:=frontier_of_an_open_component_is_in_the_original_frontier ov p
    rw [show V=(closure C)ᶜ from rfl,frontier_compl] at wv
    exact wv.trans (frontier_closure_subset.trans (frontier_of_an_open_component_is_in_the_original_frontier op 0))
  have edge:frontier D⊆frontier W:=by
    change frontier (interior Wᶜ)⊆frontier W
    exact frontier_interior_subset.trans (frontier_compl W ▸ Subset.rfl)
  have bne:(frontier W).Nonempty:=nonempty_frontier_iff.mpr ⟨⟨p,ew pe⟩,fun all=>(interior_subset (cd zc)) (all ▸ mem_univ 0)⟩
  exact ⟨D,frontier W,isOpen_interior,cd zc,bound,
    (isCompact_closedBall (0:ℂ) r).of_isClosed_subset isClosed_frontier (wh.trans (frontier_subset_closure.trans small)),
    ⟨bne,connected_open_plane_frontier ow isPreconnected_connectedComponentIn vw⟩,edge,wh⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_planar_neighborhood_of_zero_has_a_connected_enclosing_continuum_in_its_actual_frontier
