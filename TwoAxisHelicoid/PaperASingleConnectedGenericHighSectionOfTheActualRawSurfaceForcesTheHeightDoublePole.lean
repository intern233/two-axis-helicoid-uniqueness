import TwoAxisHelicoid.PaperOneConnectedGenericHighPhysicalLevelForcesBothMeromorphicOrdersInTheActualFilledChart
import TwoAxisHelicoid.PaperRawAnnularHorizontalData
import TwoAxisHelicoid.PaperRawAllHeightLevels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff

/-- On any genuine properly embedded minimal punctured torus with a
filled conformal puncture, a single connected generic high plane slice
forces the original vertical Weierstrass differential to have its
exact double pole in that same chart. No meromorphic input is made. -/
theorem one_connected_high_generic_plane_section_of_the_original_punctured_torus_forces_its_height_double_pole
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
      IsPreconnected {p:M|(p:E3) 2=c}→
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  let _:=hS.1
  intro E he Y
  obtain ⟨_,_,_,_,P,data⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  let F:=P 2
  let h:=fun p:M=>(p:E3) 2
  have ch:Continuous h:=(_root_.PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
  have ub(c:ℝ):∃q:M,c<h q:=by
    obtain ⟨s,hs⟩:=raw
    obtain ⟨q,high⟩:=s.height_unbounded_above c
    exact ⟨⟨coordinateToEuclidean (s.position q),hs ▸ mem_range_self q⟩,high⟩
  obtain ⟨a,ap,localData⟩:=Metric.mem_nhdsWithin_iff.mp (data 2)
  let t:=min a E.radius
  have tp:0<t:=lt_min ap E.radius_pos
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
  have germ(z:ℂ)(hz:z∈Ω):(F z).re=h (E.coord.symm z) ∧ HasDerivAt F (immersionComplexCoefficient Y z 2) z:=
    localData (show z∈ball (0:ℂ) a ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_left _ _)),norm_pos_iff.mp hz.1⟩)
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have an:AnalyticOnNhd ℂ F Ω:=by
    intro z hz
    exact DifferentiableOn.analyticAt (fun w hw=>(germ w hw).2.differentiableAt.differentiableWithinAt) (op.mem_nhds hz)
  obtain ⟨B,count,D,close⟩:=one_connected_generic_level_of_an_unbounded_analytic_end_height_forces_both_pole_orders
    E h ch ub F tp (min_le_right _ _) an (fun z zp zt=>(germ z ⟨zp,zt⟩).1)
  refine ⟨B,count,D,?_⟩
  intro c high cb cc
  obtain ⟨_,_,mer,ord⟩:=close c high cb cc
  have hd:deriv F=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>immersionComplexCoefficient Y z 2):=(data 2).mono fun _ h=>h.2.deriv
  exact ⟨mer.congr hd,(meromorphicOrderAt_congr hd).symm.trans ord⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_connected_high_generic_plane_section_of_the_original_punctured_torus_forces_its_height_double_pole
