import TwoAxisHelicoid.PaperAnyTwoMeromorphicPhysicalHeightDirectionsOfAnyUnmarkedMinimalPuncturedTorusAreParallel
import TwoAxisHelicoid.PaperEveryMeasuredDirectionalHeightDifferentialHasTheSameMeromorphicOrderInAnyTwoGenuinePunctureCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix Function
open scoped Topology Matrix Manifold ContDiff

/-- A meromorphic physical height in a nonzero direction on any filled
original end has a genuine pole of order at least two. Its order and
its unique line of possible meromorphic directions hold across all genuine
charts for the prescribed orientation. -/
theorem every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ a : E3, a≠0 → MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
    ∃ d : ℤ, d≤ -2 ∧ ∀ (D : PuncturedComplexEnd M), D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      MeromorphicAt (paperChartDirectionalHeight N D.coord a) 0 ∧
      meromorphicOrderAt (paperChartDirectionalHeight N D.coord a) 0=(d:WithTop ℤ) ∧
      ∀ b : E3, MeromorphicAt (paperChartDirectionalHeight N D.coord b) 0 → cross3 a b=0 := by
  let _ := S
  let _ := hS.1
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
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp neg.ne_top
  have dn : d<0 := WithTop.coe_lt_coe.mp (by rw [hd,WithTop.coe_zero];exact neg)
  have ord := meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=d) (by exact_mod_cast dn.ne : (d:ℂ)≠0) hd.symm
  have join : meromorphicOrderAt h 0=((d-1:ℤ):WithTop ℤ) := (meromorphicOrderAt_congr md).symm.trans ord
  refine ⟨d-1,by omega,?_⟩
  intro D hd
  obtain ⟨mer,same⟩ := the_meromorphic_order_of_any_genuine_directional_height_is_invariant_under_change_of_puncture raw normal hS D E hd he a ma
  exact ⟨mer,same.trans join,fun b mb=>any_two_meromorphic_physical_height_directions_of_any_unmarked_minimal_punctured_torus_are_parallel raw normal hS D hd a b mer mb⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts
