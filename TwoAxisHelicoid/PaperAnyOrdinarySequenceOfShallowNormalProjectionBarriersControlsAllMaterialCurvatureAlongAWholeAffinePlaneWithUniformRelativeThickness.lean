import TwoAxisHelicoid.PaperEveryFirstMergerSuppliesOneOrdinaryIntermediateOriginalSequenceWithCoherentShallowAnalyticBarriersOnAllGrowingProjectionDisks
import TwoAxisHelicoid.PaperOneActualShallowMaterialGraphInTheNormalProjectionCoordinatesControlsAllOriginalCurvatureAroundItsEntireInteriorAwayFromTheCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Uniform one-sided curvature control around all nonzero points of an entire
physical barrier plane, with neighborhood radius proportional to the distance
from the unmarked core. The estimated points may lie on any original sheet. -/
theorem one_sequence_of_actual_analytic_barriers_gives_uniform_relative_curvature_windows_everywhere_on_its_offset_plane
    (s:PaperSurface){m:E3}(unit:‖m‖=1){a:ℕ→ℝ}(pos:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {σ:ℝ}{ψ:ℕ→ℂ→s.carrier}
    (bars:∀K>0,∀η>0,∀ᶠ i in atTop,
        let X:=fun p=>a i • coordinateToEuclidean (s.position p)
        let g:=fun z=>inner ℝ m (X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        ∀z∈ball (0:ℂ) K,|g z-σ|<η ∧ X (ψ i z)=concentrationPlaneInclusion unit z+g z • m):
    ∃ε:ℝ,0<ε ∧ ε≤1 ∧ ∀y:E3,inner ℝ y m=σ→∀r:ℝ,0<r→12*r<‖y‖→
      ∀ᶠ i in atTop,∀p:s.carrier,dist (a i • coordinateToEuclidean (s.position p)) y<ε*r/4 →
        surfaceCurvatureScale (fun q=>a i • s.position q) p≤1/r:=by
  obtain ⟨ε,B,ep,el,bp,bound⟩:=one_shallow_material_graph_in_normal_projection_coordinates_bounds_curvature_on_every_nearby_sheet s
  refine ⟨ε,ep,el,?_⟩
  intro y level r rp room
  let K:=‖y‖+12*r+1
  have kp:0<K:=by dsimp [K];positivity
  have far:∀ᶠ i in atTop,a i*B+12*r≤‖y‖:=by
    filter_upwards [sh.eventually_lt_const (div_pos (sub_pos.mpr room) bp)] with i near
    have :=(lt_div_iff₀ bp).mp near
    linarith
  filter_upwards [bars K kp (ε*r/8) (by positivity),far] with i row fi
  exact bound unit (pos i) rp y fi (by dsimp [K];linarith) (ψ i) _ row.1
    (fun z hz=>(row.2.1 z hz).contDiffAt) (fun z hz=>level ▸ (row.2.2 z hz).1.le) (fun z hz=>(row.2.2 z hz).2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sequence_of_actual_analytic_barriers_gives_uniform_relative_curvature_windows_everywhere_on_its_offset_plane
