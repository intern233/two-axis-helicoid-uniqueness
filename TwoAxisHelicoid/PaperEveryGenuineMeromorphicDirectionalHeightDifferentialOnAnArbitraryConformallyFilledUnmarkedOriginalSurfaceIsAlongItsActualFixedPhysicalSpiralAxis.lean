import TwoAxisHelicoid.PaperForEveryOriginalEmbeddedMinimalPuncturedTorusAnyPhysicalDirectionWhoseComplexHeightHasAPoleInAnyActualPunctureIsNecessarilyTheUniqueFixedPlaneNormalOfItsGenuineInfiniteSpirals
import TwoAxisHelicoid.PaperEveryPossibleMeromorphicHeightAxisHasAPoleOfOrderAtLeastTwoInEveryUnmarkedEndChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix Function
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Extract the genuine complex physical primitive and its pole from a
meromorphic height differential on any conformally filled original end. -/
theorem every_meromorphic_nonzero_directional_differential_of_an_unmarked_original_surface_gives_an_actual_height_primitive_with_a_pole
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}
    (normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a:E3,a≠0 → MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
    ∃H:ℂ→ℂ,MeromorphicAt H 0 ∧ meromorphicOrderAt H 0<0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=inner ℝ (E.coord.symm z:E3) a ∧ HasDerivAt H (paperChartDirectionalHeight N E.coord a z) z:=by
  let _:=S
  let _:=hS.1
  intro E he a an ma
  obtain ⟨target,_,_,_,P,measure⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  let h := paperChartDirectionalHeight N E.coord a
  let H := fun z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => P j z)
  let Y := (fun q:M => WithLp.ofLp (q:E3)) ∘ E.coord.symm
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=WithLp.ofLp a ⬝ᵥ Y z ∧ HasDerivAt H (h z) z := by
    filter_upwards [target,measure 0,measure 1,measure 2] with z hz h0 h1 h2
    constructor
    · simp only [H,vec3_dotProduct,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,h0.1,h1.1,h2.1]
      rfl
    · have eq := paper_chart_directional_height_actual raw hS normal.continuous normal.unit E.coord he z hz a
      rw [show h z=paperChartDirectionalHeight N E.coord a z from rfl,eq,Fin.sum_univ_three]
      simpa only [H,vec3_dotProduct] using!
        (((h0.2.const_mul (a 0:ℂ)).add (h1.2.const_mul (a 1:ℂ))).add (h2.2.const_mul (a 2:ℂ)))
  have md : deriv H=ᶠ[𝓝[≠] (0:ℂ)] h := data.mono fun _ h=>h.2.deriv
  have mh := meromorphic_primitive_of_meromorphic_derivative (data.mono fun _ e=>e.2.differentiableAt) (ma.congr md.symm)
  have neg : meromorphicOrderAt H 0<0 := by
    by_contra! nn
    obtain ⟨b,lim⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg mh nn
    apply no_finite_limit_of_any_nonzero_physical_height_in_a_raw_puncture raw E (WithLp.ofLp a)
      (fun e=>an (congrArg (WithLp.toLp 2) e)) b.re
    exact (Complex.continuous_re.continuousAt.tendsto.comp lim).congr' (data.mono fun _ pair=>pair.1)
  refine ⟨H,mh,neg,?_⟩
  filter_upwards [data] with z val
  refine ⟨val.1.trans ?_,val.2⟩
  rw [←disk_cartesian_inner,real_inner_comm]
  rfl

/-- The physically sampled plane of an arbitrary original unmarked
torus determines, in every oriented compactifying chart, the only possible
direction in which its physical height differential can extend meromorphically. -/
theorem every_actual_meromorphic_directional_height_differential_on_an_unmarked_original_punctured_torus_is_along_its_fixed_geometrically_sampled_spiral_axis
    (s:PaperSurface):
    ∃(N:E3→E3)(m:E3),IsGeometricUnitNormalField s.image N ∧ ∃_un:‖m‖=1,
      originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m ∧
      ∀{V:E3→E3}(_nv:IsGeometricUnitNormalField s.image V){S:ChartedSpace ℂ s.image}(_hS:IsComplexStructureOf s.image V S),
      letI:=S
      ∀(E:PuncturedComplexEnd s.image),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image →
      ∀a:E3,MeromorphicAt (paperChartDirectionalHeight V E.coord a) 0 → a=inner ℝ a m • m:=by
  obtain ⟨N,m,normal,mu,lim,rigid⟩:=on_every_original_unmarked_surface_the_real_physical_height_of_any_genuine_pole_must_point_in_its_fixed_actual_spiral_axis s
  refine ⟨N,m,normal,mu,lim,?_⟩
  intro V nv S hS
  let _:=S
  intro E he a ma
  by_cases zero:a=0
  · simp [zero]
  obtain ⟨H,mer,neg,values⟩:=every_meromorphic_nonzero_directional_differential_of_an_unmarked_original_surface_gives_an_actual_height_primitive_with_a_pole ⟨s,rfl⟩ nv hS E he a zero ma
  exact rigid E a H mer neg (values.mono fun _ hp=>hp.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_meromorphic_nonzero_directional_differential_of_an_unmarked_original_surface_gives_an_actual_height_primitive_with_a_pole
#print axioms TwoAxisHelicoid.Paper.every_actual_meromorphic_directional_height_differential_on_an_unmarked_original_punctured_torus_is_along_its_fixed_geometrically_sampled_spiral_axis
