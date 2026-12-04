import TwoAxisHelicoid.PaperRawCommonSecondaryPlaneEvents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem actual_secondary_plane_from_selected_rows (s:PaperSurface) {N:s.carrier→E3}
    (nc:Continuous N) (normal:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n:E3} (un:‖n‖=1) {g:ℕ→E3} (dense:∀x:E3,inner ℝ x n=0→∀r:ℝ,0<r→∃k:ℕ,dist (g k) x<r)
    {a:ℕ→ℝ} {k:ℕ→ℕ} {Z:ℕ→E3} (radius:∀i,0<‖Z i‖) (high:Tendsto (fun i=>‖Z i‖) atTop atTop)
    (bp:∀i,0<a (k i)/‖Z i‖) (small:Tendsto (fun i=>a (k i)/‖Z i‖) atTop (𝓝 0))
    (row:∀i,equatorialSecondaryDiskEvent s a un i (Z i) (k i) ∧ equatorialSecondaryNormalEvent s N a n g i (Z i) (k i)):
    let β:=fun i=>a (k i)/‖Z i‖
    originalScalesRegularConcentrationPlane s β n ∧
    ∀φ:ℕ→ℕ,StrictMono φ→∃ψ:ℕ→ℕ,StrictMono ψ ∧ Nonempty (ActualSecondaryConcentrationPlane s (β ∘ φ ∘ ψ) n):=by
  intro β
  have geom:=selected_secondary_events_force_entire_regular_concentration_plane s un radius high bp small (fun i=>(row i).1)
  have marks:=selected_secondary_events_recover_normals dense radius (fun i=>(row i).2)
  refine ⟨geom,?_⟩
  intro φ inc
  exact extract_actual_secondary_concentration_plane s (fun i=>bp (φ i)) (small.comp inc.tendsto_atTop) un (geom.subsequence inc)
    nc normal orth (fun x hx ρ ε rp ep=>inc.tendsto_atTop.eventually (marks x hx ρ ε rp ep))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_secondary_plane_from_selected_rows
