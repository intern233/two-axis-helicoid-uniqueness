import TwoAxisHelicoid.PaperEveryProjectedCircleAroundANonzeroSingularityInAnArbitrarilyOrientedTrueNormalPlaneHasNoClosedThinOriginalMaterialLift
import TwoAxisHelicoid.PaperOneTurnOriginalLiftsAroundAnOffOriginSingularityHaveDistinctMaterialEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology Matrix
theorem all_one_turn_material_lifts_throughout_one_arbitrarily_oriented_annulus_enclosing_a_genuine_singularity_have_distinct_endpoints_in_one_uniform_slab
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {n:E3}(unit:‖n‖=1){c:E3}{lo hi:ℝ}(same:inner ℝ n c=inner ℝ n o)(inside:‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<lo)(small:hi<‖c‖):
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃h>0,∀ᶠ i in atTop,∀r:ℝ,lo≤r → r≤hi → ∀(e:OrientationCircle ≃ₜ sphere (0:ℂ) 1)(p:unitInterval→s.carrier),
      Continuous p → (∀t:unitInterval,Q (X i (p t))=Q c+r • (e ((t.1:ℝ):OrientationCircle):ℂ)) →
      (∀t,|inner ℝ n (X i (p t))-inner ℝ n o|≤h) → p 0≠p 1:=by
  intro Q X
  obtain ⟨h,hp,ev⟩:=all_circular_material_tracks_in_a_fixed_range_of_radii_around_one_true_singularity_have_a_common_positive_slab_exclusion_in_any_unit_frame s ap sh nz blow unit same inside small
  refine ⟨h,hp,?_⟩
  filter_upwards [ev] with i excludes r lr ru e p cp edge slab ends
  obtain ⟨γ,cγ,val,rng⟩:=a_closed_interval_lift_of_any_once_parametrized_circle_descends_with_its_exact_material_range
    p cp ends e (Q ∘ X i) (fun t=>Q c+r • (t:ℂ)) edge
  apply excludes r lr ru
  refine ⟨γ,cγ,val,?_⟩
  intro t
  obtain ⟨u,hu⟩:=rng ▸ mem_range_self t
  rw [←hu]
  exact slab u
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_one_turn_material_lifts_throughout_one_arbitrarily_oriented_annulus_enclosing_a_genuine_singularity_have_distinct_endpoints_in_one_uniform_slab
