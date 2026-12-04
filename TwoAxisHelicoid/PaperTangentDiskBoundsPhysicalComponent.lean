import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.PaperSingleSheetActualTangentCoverage
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

/-- A large genuine tangent disk traps the whole connected component of its center
in a smaller ambient ball, without any sheet-separation premise. -/
theorem raw_tangent_disk_traps_connected_component {s:PaperSurface} {a:ℝ} (ap:0<a)
    {N:s.carrier→E3} {p:s.carrier} {B D:ℝ}
    (G:UniformTangentGraph (fun q=>a • s.position q) N p B D) (unit:‖N p‖=1)
    {x:E3} {ρ:ℝ} (rp:0<ρ) (room:4*ρ<D) (near:dist (a • coordinateToEuclidean (s.position p)) x<ρ):
    connectedComponentIn ((fun q=>a • coordinateToEuclidean (s.position q)) ⁻¹' ball x (2*ρ)) p ⊆
      G.complexParameter unit '' closedBall (0:ℂ) (4*ρ):=by
  let Y:=fun q=>a • s.position q
  let Z:=fun q=>a • coordinateToEuclidean (s.position q)
  let φ:=G.complexParameter unit
  let V:=φ '' ball (0:ℂ) (4*ρ)
  let K:=φ '' closedBall (0:ℂ) (4*ρ)
  let C:=connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p
  obtain ⟨e,real,src⟩:=actual_single_tangent_graph_is_partial_diffeomorphism ap G unit
  have co:IsCompact K:=by
    change IsCompact (G.complexParameter unit '' _)
    rw [←real]
    apply (isCompact_closedBall _ _).image_of_continuousOn
    exact e.contMDiffOn_toFun.continuousOn.mono (src ▸ closedBall_subset_ball room)
  have openV:IsOpen V:=by
    change IsOpen (G.complexParameter unit '' _)
    rw [←real]
    exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball (src ▸ ball_subset_ball room.le)
  have vk:V⊆K:=image_mono ball_subset_closedBall
  have inside:p∈C:=mem_connectedComponentIn (mem_ball.mpr (near.trans (by linarith)))
  have pv:p∈V:=⟨0,mem_ball_self (by positivity),G.complexParameter_zero unit⟩
  have nev: C∩(K∩Vᶜ)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,⟨z,hz,rfl⟩,out⟩
    have far:4*ρ≤‖z‖:=by
      apply le_of_not_gt
      exact fun h=>out ⟨z,mem_ball_zero_iff.mpr h,rfl⟩
    have bd:dist (Z (φ z)) x<2*ρ:=connectedComponentIn_subset (Z ⁻¹' ball x (2*ρ)) p hy
    change dist (Z (φ z)) x<2*ρ at bd
    let K0:=normalReferencePlane (N p)
    let d:=normalReferencePlaneCoordinates unit z
    have pr:K0.orthogonalProjectionOnto (G.complexPosition unit z-coordinateToEuclidean (Y p))=d:=
      G.projection d ((normalReferencePlaneCoordinates_ball unit).mpr (closedBall_subset_ball room hz))
    have core:=K0.norm_orthogonalProjectionOnto_apply_le (G.complexPosition unit z-coordinateToEuclidean (Y p))
    rw [pr,show ‖d‖=‖z‖ from (normalReferencePlaneCoordinates unit).norm_map z,←dist_eq_norm] at core
    have qeq:G.complexPosition unit z=Z (φ z):=map_smul _ a _
    have peq:coordinateToEuclidean (Y p)=Z p:=map_smul _ a _
    rw [qeq,peq] at core
    have tri:=dist_triangle (Z (φ z)) x (Z p)
    rw [dist_comm x (Z p)] at tri
    change dist (Z p) x<ρ at near
    linarith
  have cv:C⊆K∪Vᶜ:=fun y _=>by by_cases h:y∈V;exact Or.inl (vk h);exact Or.inr h
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn K Vᶜ co.isClosed openV.isClosed_compl cv nev).resolve_right
    (fun h=>h inside pv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_tangent_disk_traps_connected_component
