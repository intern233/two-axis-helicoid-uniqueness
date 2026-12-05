import TwoAxisHelicoid.OneEndedBallExterior
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
import TwoAxisHelicoid.PaperNoOriginalTransverseSectionOfAnyFixedRadiusStrictlyGreaterThanTheMergerThresholdCanContainTheSameDesignatedFirstMergerSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- The actual distance function on the one-ended unmarked surface has no
bounded superlevel component, including at a critical cutting radius. -/
theorem every_open_physical_ball_exterior_of_an_unmarked_original_surface_is_preconnected (s:PaperSurface)(c:E3)(r:ℝ):
    IsPreconnected {x:s.carrier|r<dist (coordinateToEuclidean (s.position x)) c} := by
  obtain ⟨S,_,charts⟩ := punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ := S
  apply one_ended_harmonic_immersion_ball_exterior (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus s.modelTorus) s.topologicalType) (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  intro x
  let e := chartAt ℂ x
  obtain ⟨hh,_,hi⟩ := charts e (chart_mem_atlas ℂ x) (e x) (e.map_source (mem_chart_source ℂ x))
  have har := spatial_harmonic_of_coordinates hh
  refine ⟨har.comp_CLM coordinateToEuclidean,?_⟩
  change Function.Injective (fderiv ℝ (coordinateToEuclidean ∘ (s.position ∘ e.symm)) (e x))
  have d := coordinateToEuclidean.hasFDerivAt.comp (e x) (har.1.differentiableAt two_ne_zero).hasFDerivAt
  change Function.Injective (fderiv ℝ (coordinateToEuclidean ∘ fun w => s.position (e.symm w)) (e x))
  rw [d.fderiv]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective.comp hi

/-- A chosen compact set lies in the true distinguished open component at every
fixed positive scale threshold, after dilation sufficiently far along the sequence. -/
theorem every_fixed_compact_core_of_an_unmarked_surface_eventually_belongs_to_its_distinguished_component_in_every_fixed_positive_scaled_ball (s:PaperSurface)(core:s.carrier)
    {a:ℕ→ℝ}(pos:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){K:Set s.carrier}(kc:IsCompact K){b:ℝ}(bp:0<b):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∀ᶠ i in atTop,K⊆connectedComponentIn ((Y i) ⁻¹' ball 0 b) core := by
  intro Y
  let X:=coordinateToEuclidean ∘ s.position
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  have xc : Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨B,positive,catchall⟩:=compact_set_eventually_in_distinguished_ball_component X xc core kc
  filter_upwards [shr.eventually_lt_const (show 0<b/B by positivity)] with i small
  have ap:=pos i
  have scale (q:s.carrier) : ‖Y i q‖=a i*‖X q‖:=by simp only [Y,norm_smul,Real.norm_of_nonneg ap.le];rfl
  have balls : X ⁻¹' ball 0 (b/(a i))=(Y i) ⁻¹' ball 0 b := by
    ext q
    change dist (X q) 0<b/(a i) ↔ dist (Y i q) 0<b
    rw [dist_zero_right,dist_zero_right,scale,lt_div_iff₀ ap,mul_comm]
  have big : B≤b/(a i) := (le_div_iff₀ ap).mpr (by have h:=(lt_div_iff₀ positive).mp small;linarith only [mul_comm (a i) B,h])
  rw [←balls]
  exact catchall _ big
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_open_physical_ball_exterior_of_an_unmarked_original_surface_is_preconnected
#print axioms TwoAxisHelicoid.Paper.every_fixed_compact_core_of_an_unmarked_surface_eventually_belongs_to_its_distinguished_component_in_every_fixed_positive_scaled_ball
