import TwoAxisHelicoid.PaperActualGraphAreaLower
import TwoAxisHelicoid.PaperUniformConcentrationTangentDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
open DifferentialGeometry.Integral.Measure

def tangentDiskAreaLower (ρ:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (1/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))*
    (modelHaar (E:=ℂ)) (ball (0:ℂ) (ρ/4))

theorem tangentDiskAreaLower_pos {ρ:ℝ} (ep:0<ρ):0<tangentDiskAreaLower ρ:=by
  let h:ℝ:=Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume
  have hp:0<h:=by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E:=ℂ)) volume
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hp)).ne' (Metric.measure_ball_pos _ _ (by positivity:0<ρ/4)).ne'

theorem physical_component_contains_uniform_positive_area
    {s:PaperSurface} {a:ℝ} (ap:0<a) {N:s.carrier→E3} {p:s.carrier} {B D ρ:ℝ}
    (G:UniformTangentGraph (fun v=>a • s.position v) N p B D) (unit:‖N p‖=1)
    {x:E3} (dp:0<D) (ep:0<ρ) (room:ρ/4<D) (pc:dist (a • coordinateToEuclidean (s.position p)) x<ρ):
    let Z:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    tangentDiskAreaLower ρ≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea (connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p):=by
  intro Z
  let U:=ball (0:ℂ) (ρ/4)
  let c:=G.complexParameter unit
  have zero:0∈U:=mem_ball_self (by positivity)
  have sub:U⊆ball (0:ℂ) D:=ball_subset_ball room.le
  obtain ⟨e,eq,es⟩:=actual_single_tangent_graph_is_partial_diffeomorphism ap G unit
  have ct:ContinuousOn c U:=by
    change ContinuousOn (G.complexParameter unit) U
    rw [←eq];exact e.contMDiffOn_toFun.continuousOn.mono (es ▸ sub)
  have area:=rescaled_actual_tangent_graph_riemannian_area_lower ap G unit isOpen_ball.measurableSet sub
  refine area.trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
  change c '' U⊆connectedComponentIn _ _
  apply ((convex_ball (0:ℂ) (ρ/4)).isPreconnected.image c ct).subset_connectedComponentIn ⟨0,zero,G.complexParameter_zero unit⟩
  rintro _ ⟨z,hz,rfl⟩
  have delta:=G.complexPosition_variation unit (mem_ball_self (x:=(0:ℂ)) dp) (sub hz)
  rw [G.complexPosition_zero,sub_zero] at delta
  have step:dist (Z (c z)) (Z p)≤2*‖z‖:=by
    simpa only [UniformTangentGraph.complexPosition,Function.comp_apply,map_smul,dist_eq_norm,Z,c] using delta
  change dist (Z (c z)) x<2*ρ
  change dist (Z p) x<ρ at pc
  linarith [dist_triangle (Z (c z)) (Z p) x,mem_ball_zero_iff.mp hz]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_component_contains_uniform_positive_area
