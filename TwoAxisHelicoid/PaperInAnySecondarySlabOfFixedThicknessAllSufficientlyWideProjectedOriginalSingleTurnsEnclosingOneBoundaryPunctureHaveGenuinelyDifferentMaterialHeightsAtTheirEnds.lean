import TwoAxisHelicoid.PaperAUniversalFractionOfTheProjectedEnclosureClearanceIsTheMinimumHeightExcursionOfAnyClosedTrueOriginalTurnAroundAnySecondarySingularity
import TwoAxisHelicoid.PaperEveryMaterialIntervalLiftOfOneTurnEnclosingAGenuineSecondarySingularityHasDistinctOriginalEndpointsUniformlyInAnArbitraryFiniteAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- A single universal constant converts the slab half-width into the
clearance needed to force nonzero material monodromy throughout the slab,
including turns whose heights are not especially near either face. -/
theorem one_universal_constant_excludes_material_returns_of_all_sufficiently_wide_once_projected_turns_throughout_any_secondary_slab_of_bounded_thickness
    : ∃k>0,∀(s:PaperSurface){l:Filter ℕ}{a t:ℕ→ℝ}{orig:ℕ→E3}{w:E3},
    (∀i,0<a i) → (∀i,0<t i) → Tendsto a l (𝓝 0) → Tendsto t l (𝓝 0) →
    w≠0 → Tendsto orig l (𝓝 w) → ∀{o:E3},o∈ActualSecondaryCurvatureConcentrations s a t orig l →
    ∀{n:E3}(unit:‖n‖=1){c:E3}{lo hi:ℝ},inner ℝ n c=inner ℝ n o →
    ‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<lo →
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-orig i)
    ∀W:ℝ,W≤k*(lo-‖Q o-Q c‖) → ∀ᶠ i in l,∀r:ℝ,lo≤r → r≤hi →
      ∀(e:OrientationCircle ≃ₜ sphere (0:ℂ) 1)(p:unitInterval→s.carrier),Continuous p →
      (∀u,Q (X i (p u))=Q c+r • (e ((u.val:ℝ):OrientationCircle):ℂ)) →
      (∀u,|inner ℝ n (X i (p u))-inner ℝ n o|≤W) → p 0≠p 1 ∧ inner ℝ n (X i (p 0))≠inner ℝ n (X i (p 1)) := by
  obtain ⟨k,kp,all⟩:=every_closed_original_round_turn_around_a_remote_secondary_singularity_must_leave_the_slab_of_one_universal_fraction_of_its_projected_enclosure_clearance
  refine ⟨k,kp,?_⟩
  intro s l a t orig w ap tp az tz nz ow o blow n unit c lo hi same inside Q X W wh
  filter_upwards [all (hi:=hi) s ap tp az tz nz ow blow unit same inside] with i excludes r lr ru e p cp track thin
  have ends:p 0≠p 1:=by
    intro closed
    obtain ⟨γ,cγ,val,rng⟩:=a_closed_interval_lift_of_any_once_parametrized_circle_descends_with_its_exact_material_range
      p cp closed e (Q ∘ X i) (fun u=>Q c+r • (u:ℂ)) track
    apply excludes r lr ru
    refine ⟨γ,cγ,val,?_⟩
    intro u
    obtain ⟨z,hz⟩:=rng ▸ mem_range_self u
    rw [←hz]
    exact (thin z).trans wh
  refine ⟨ends,?_⟩
  intro hh
  have loop:(e (((0:unitInterval).val:ℝ):OrientationCircle):ℂ)=(e (((1:unitInterval).val:ℝ):OrientationCircle):ℂ):=by
    change (e ((0:ℝ):OrientationCircle):ℂ)=(e ((1:ℝ):OrientationCircle):ℂ)
    simp only [AddCircle.coe_zero,AddCircle.coe_period]
  have pr:Q (X i (p 0))=Q (X i (p 1)):=by rw [track,track,loop]
  have eq:=plane_projection_and_height_separate_points unit pr (by rw [real_inner_comm n (X i (p 0)),real_inner_comm n (X i (p 1))];exact hh)
  change (t i)⁻¹ • (a i • coordinateToEuclidean (s.position (p 0))-orig i)=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position (p 1))-orig i) at eq
  exact ends (s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective (smul_right_injective E3 (ap i).ne' (sub_left_inj.mp (smul_right_injective E3 (inv_ne_zero (tp i).ne') eq)))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_universal_constant_excludes_material_returns_of_all_sufficiently_wide_once_projected_turns_throughout_any_secondary_slab_of_bounded_thickness
