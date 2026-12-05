import TwoAxisHelicoid.PaperAnEssentialFilledHeightHasInfinitelyManyWholePhysicalSectionComponentsAtEveryGenericHighLevel
import TwoAxisHelicoid.PaperRawAnnularHorizontalData
import TwoAxisHelicoid.PaperRawAllHeightLevels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff

/-- If the genuine vertical height differential at the conformal
puncture of an embedded minimal punctured torus is essential, every
generic high *whole physical plane section* has infinitely many
connected components. -/
theorem an_essential_actual_height_differential_forces_infinitely_many_global_components_in_every_generic_high_physical_plane
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0)→
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
      let L:={p:M|(p:E3) 2=c}
      (range (connectedComponent : L→Set L)).Infinite:=by
  let _:=S
  let _:=hS.1
  intro E he Y essential
  obtain ⟨_,_,_,_,P,data⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  let F:=P 2
  let h:=fun p:M=>(p:E3) 2
  have ch:Continuous h:=(_root_.PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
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
  have hd:deriv F=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>immersionComplexCoefficient Y z 2):=(data 2).mono fun _ h=>h.2.deriv
  exact an_essential_filled_end_height_has_infinitely_many_actual_global_components_on_every_generic_high_plane
    E h ch F tp (min_le_right _ _) an (fun z zp zt=>(germ z ⟨zp,zt⟩).1) (fun mf=>essential (mf.deriv.congr hd))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_actual_height_differential_forces_infinitely_many_global_components_in_every_generic_high_physical_plane
