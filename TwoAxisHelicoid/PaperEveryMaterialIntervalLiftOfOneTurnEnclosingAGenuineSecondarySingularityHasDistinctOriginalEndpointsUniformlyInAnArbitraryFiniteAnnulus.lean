import TwoAxisHelicoid.PaperEveryProjectedCircleAroundANonzeroSingularityInAnArbitrarilyOrientedTrueNormalPlaneHasNoClosedThinOriginalMaterialLift
import TwoAxisHelicoid.PaperOneTurnOriginalLiftsAroundAnOffOriginSingularityHaveDistinctMaterialEndpoints
import TwoAxisHelicoid.PaperAtEveryActualSecondaryCurvatureSingularityEveryThinClosedRoundOriginalMaterialTurnInAnyPlaneAroundItsProjectedPunctureIsImpossible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology Matrix
theorem all_original_material_lifts_of_a_full_revolution_around_a_secondary_singularity_have_distinct_endpoints_uniformly_in_a_bounded_annulus
    (s:PaperSurface){l:Filter ℕ}{a t:ℕ→ℝ}{orig:ℕ→E3}{w:E3}
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (nz:w≠0)(ow:Tendsto orig l (𝓝 w)){o:E3}(blow:o∈ActualSecondaryCurvatureConcentrations s a t orig l)
    {n:E3}(unit:‖n‖=1){c:E3}{lo hi:ℝ}(same:inner ℝ n c=inner ℝ n o)
    (inside:‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<lo):
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-orig i)
    ∃h>0,∀ᶠ i in l,∀r:ℝ,lo≤r → r≤hi → ∀(e:OrientationCircle ≃ₜ sphere (0:ℂ) 1)(p:unitInterval→s.carrier),
      Continuous p → (∀t:unitInterval,Q (X i (p t))=Q c+r • (e ((t.1:ℝ):OrientationCircle):ℂ)) →
      (∀t,|inner ℝ n (X i (p t))-inner ℝ n o|≤h) → p 0≠p 1:=by
  intro Q X
  obtain ⟨h,hp,ev⟩:=at_every_genuine_secondary_singularity_closed_original_turns_around_its_projected_puncture_are_excluded_from_a_uniform_thin_slab_for_every_bounded_range_of_radii (hi:=hi) s ap tp az tz nz ow blow unit same inside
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
#print axioms TwoAxisHelicoid.Paper.all_original_material_lifts_of_a_full_revolution_around_a_secondary_singularity_have_distinct_endpoints_uniformly_in_a_bounded_annulus
