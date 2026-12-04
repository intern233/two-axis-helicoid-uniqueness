import TwoAxisHelicoid.PaperNormalizedAreaConcentration
import TwoAxisHelicoid.PaperActualInfiniteNormalFiber
import TwoAxisHelicoid.PaperInfiniteSheetsOnWholeLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory Function Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal RealInnerProductSpace
theorem BlowdownRegularAtlas.concentration_regular_implies_double_sheets
    {s:PaperSurface} {N:s.carrier→E3} (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    {x:E3} (hx:x∈L \ P)
    (mass:x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)):HasDoubleNormalSheets s N a l P L x:=by
  by_contra single
  obtain ⟨r,B,D,rp,_,room,graph⟩:=raw_no_double_sheets_eventually_one_actual_tangent_graph finer A hx
      (regular x hx.2) (hits x hx.1) N nc unit orth single
  let U:=ball (0:ℂ) (5*r)
  let k:=ENNReal.ofReal (4/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))
  have f:(modelHaar (E:=ℂ)) U<⊤:=(measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:ℂ) (5*r)).measure_lt_top
  have finite:k*(modelHaar (E:=ℂ)) U<⊤:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top f
  obtain ⟨j,⟨p,_,G,cover⟩,large⟩:=(graph.and ((mass (ball x r) (ball_mem_nhds x rp)).eventually (Ioi_mem_nhds finite))).exists
  let X:=fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)
  have inc:X ⁻¹' ball x r⊆G.complexParameter (unit p) '' U:=fun q h=>cover q (mem_ball.mp h)
  have le: s.rescaledPhysicalArea a j (ball x r)≤k*(modelHaar (E:=ℂ)) U:=
    (mul_le_mul_of_nonneg_left (measure_mono inc) bot_le).trans
      (rescaled_single_tangent_graph_riemannian_area_bound (A.positive j) G (unit p) isOpen_ball.measurableSet (ball_subset_ball room.le))
  exact (not_lt_of_ge le) large
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.concentration_regular_implies_double_sheets
