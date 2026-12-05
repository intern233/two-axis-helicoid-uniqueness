import TwoAxisHelicoid.PaperTiltOfTheActualUnitNormalInAnAnchoredLogGraphFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric InnerProductSpace
open scoped ContDiff RealInnerProductSpace
/-- The logarithmic base radius is the genuine transverse displacement from
the graph's original marked point in its own ambient frame. -/
theorem original_graph_distance_squared_from_its_center
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α n):
    dist (a • coordinateToEuclidean (s.position (G.Ψ w))) (a • coordinateToEuclidean (s.position q))^2 =
      (Real.exp w.re)^2+(G.u w)^2:=by
  have vals:=congrArg G.T.symm (G.graph.graph w hw)
  rw [G.T.symm_apply_apply] at vals
  rw [dist_eq_norm,←map_smul,←map_smul,←map_sub,vals]
  rw [←Complex.norm_exp]
  exact orthogonal_frame_graph_norm_squared G.graph.orthogonal (Complex.exp w) (G.u w)

theorem original_graph_ring_in_fixed_physical_annulus
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α n) {r R:ℝ}{z:E3}(rp:0<r)(wide:r≤R)
    (low:r≤Real.exp w.re)(high:Real.exp w.re≤R)(height:|G.u w|≤R)
    (center:dist (a • coordinateToEuclidean (s.position q)) z≤r/2):
    let x:=a • coordinateToEuclidean (s.position (G.Ψ w))
    r/2≤dist x z ∧ dist x z≤3*R:=by
  intro x
  let y:=a • coordinateToEuclidean (s.position q)
  have id:dist x y^2=(Real.exp w.re)^2+(G.u w)^2:=original_graph_distance_squared_from_its_center G hw
  have lo:Real.exp w.re≤dist x y:=le_of_sq_le_sq (by nlinarith only [id,sq_nonneg (G.u w)]) dist_nonneg
  have hi:dist x y≤2*R:=by
    apply le_of_sq_le_sq _ (by linarith)
    have hb:=sq_le_sq₀ (abs_nonneg (G.u w)) (rp.le.trans wide)
    have hs:|G.u w|^2≤R^2:=hb.mpr height
    rw [sq_abs] at hs
    nlinarith only [id,hs,(sq_le_sq₀ (Real.exp_pos _).le (rp.le.trans wide)).mpr high,sq_nonneg R]
  have cc:dist y z≤r/2:=center
  constructor
  · linarith only [dist_triangle x z y,dist_comm z y,cc,lo,low]
  · linarith only [dist_triangle x y z,hi,cc,wide,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_graph_distance_squared_from_its_center
#print axioms TwoAxisHelicoid.Paper.original_graph_ring_in_fixed_physical_annulus
