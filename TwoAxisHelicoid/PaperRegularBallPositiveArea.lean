import TwoAxisHelicoid.PaperActualGraphAreaLower
import TwoAxisHelicoid.PaperRawSingleSheetActualTangentCoverage
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal
/-- Genuine rescaled original surfaces have a uniform positive amount
of induced area in every physical ball about any regular limit point. -/
theorem regular_original_rescalings_have_positive_ball_area
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} 
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    {r:ℝ} (rp:0<r) :
    ∃ m:ℝ≥0∞, 0 < m ∧ ∀ᶠ j in (l:Filter ℕ), m ≤ (ENNReal.ofReal (a j))^2 *
      s.physicalRiemannianArea ((fun q=>a j • coordinateToEuclidean (s.position q)) ⁻¹' ball x r) := by
  obtain ⟨V,vx,B₀,bound⟩:=regular
  obtain ⟨R,Rp,rv⟩:=Metric.mem_nhds_iff.mp vx
  let B:=max B₀ 1
  have Bp:0<B:=zero_lt_one.trans_le (le_max_right _ _)
  let D:=min (R/16) (1/(32*B))
  have Dp:0<D:=lt_min (div_pos Rp (by norm_num)) (one_div_pos.mpr (mul_pos (by norm_num) Bp))
  have DR:D≤R/16:=min_le_left _ _
  have DB:D*(32*B)≤1:=(le_div_iff₀ (mul_pos (by norm_num) Bp)).mp (min_le_right _ _)
  let ρ:=min (D/8) (r/8)
  have ep:0<ρ:=lt_min (div_pos Dp (by norm_num)) (div_pos rp (by norm_num))
  have small:5*ρ<D:=by linarith only [show ρ≤D/8 from min_le_left _ _,Dp]
  have sepRoom:4*ρ≤r:=by linarith only [show ρ≤r/8 from min_le_right _ _,rp]
  let h:ℝ:=Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume
  have hp:0<h:=by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E:=ℂ)) volume
  refine ⟨ENNReal.ofReal (1/h)*(modelHaar (E:=ℂ)) (ball (0:ℂ) ρ),
    pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (Metric.measure_ball_pos _ _ ep).ne'),?_⟩
  filter_upwards [finer bound,finer (hits (ball x ρ) (ball_mem_nhds x ep))] with j bj somePoint
  obtain ⟨p,pc⟩:=somePoint
  have center:dist (a j • coordinateToEuclidean (s.position p)) x<ρ:=mem_ball.mp pc
  let Y:s.carrier→Fin 3→ℝ:=fun q=>a j • s.position q
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀ q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive j) 0
  have minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (A.positive j).ne' 0 (s.minimal q)
  have tangent:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0:=by
    intro q v
    have deq:fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=a j • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=
      (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)).hasFDerivAt.const_smul (a j)).fderiv
    rw [deq,_root_.smul_apply,map_smul,real_inner_smul_left,orth q v,mul_zero]
  have curvature:∀ q,dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p))≤R/2 →
      surfaceCurvatureScale Y q≤B:=by
    intro q hq
    have tri:=dist_triangle (a j • coordinateToEuclidean (s.position q)) (a j • coordinateToEuclidean (s.position p)) x
    simp only [Y,map_smul] at hq
    apply (bj q (rv (mem_ball.mpr (by linarith)))).trans (le_max_left _ _)
  obtain ⟨G⟩:=minimal_curvature_ball_uniform_tangent_graph emb reg minimal continuous unit tangent p Bp.le Dp (show 4*D≤R/2 by linarith) (by nlinarith only [DB]) curvature
  have sub : ball (0:ℂ) ρ ⊆ ball 0 D := ball_subset_ball (by linarith)
  have inside : G.complexParameter (unit p) '' ball 0 ρ ⊆
      (fun q=>a j • coordinateToEuclidean (s.position q)) ⁻¹' ball x r := by
    rintro _ ⟨z,hz,rfl⟩
    have delta := G.complexPosition_variation (unit p) (mem_ball_self Dp) (sub hz)
    rw [G.complexPosition_zero,sub_zero] at delta
    have step : dist (a j • coordinateToEuclidean (s.position (G.complexParameter (unit p) z)))
        (a j • coordinateToEuclidean (s.position p)) ≤ 2*‖z‖ := by
      simpa only [UniformTangentGraph.complexPosition,Function.comp_apply,Y,map_smul,dist_eq_norm] using delta
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ _ _) (by linarith [mem_ball_zero_iff.mp hz]))
  exact (rescaled_actual_tangent_graph_riemannian_area_lower (A.positive j) G (unit p) isOpen_ball.measurableSet sub).trans
    (mul_le_mul_of_nonneg_left (measure_mono inside) bot_le)
end
end TwoAxisHelicoid.Paper
