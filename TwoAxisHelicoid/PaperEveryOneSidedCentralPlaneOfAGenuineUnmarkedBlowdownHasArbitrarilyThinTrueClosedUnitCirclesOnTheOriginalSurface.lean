import TwoAxisHelicoid.PaperAOneSidedBlowdownForcesActualContinuousLowestMaterialSectionsOverEveryCompactRegularWindowOfItsBoundaryPlane
import TwoAxisHelicoid.PaperForEveryTrueEndBlowdownOfAnyUnmarkedOriginalSurfaceItsEntireCurvatureSingularSetIsAGlobalProperBilipschitzGraphOverExactlyAllFlatHeightsIncludingItsCollapsedCentralFiber
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace
theorem if_a_central_plane_of_a_genuine_unmarked_blowdown_has_empty_negative_side_the_original_surface_has_arbitrarily_thin_closed_lifts_of_its_unit_projected_circle {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(side:∀x∈D.L,0 ≤ inner ℝ x n):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧ (∀t,P (Z i (γ t))=t) ∧ ∀t,|inner ℝ (Z i (γ t)) n|≤ε:=by
  intro Z P ε ep
  let J:=concentrationPlaneInclusion flat.1
  let K:Set E3:=J '' sphere (0:ℂ) 1
  have compact:IsCompact K:=(isCompact_sphere (0:ℂ) 1).image J.continuous
  have ht(z:ℂ):inner ℝ (J z) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property
  have pr(z:ℂ):P (J z)=z:=(concentrationPlaneProjection_properties flat.1).1 z
  have reg:∀w∈K,inner ℝ w n=0 ∧ w∉D.P:=by
    rintro _ ⟨z,sz,rfl⟩
    refine ⟨ht z,?_⟩
    intro js
    have j0: J z=0:=(D.the_actual_curvature_singular_set_meets_its_true_central_plane_exactly_at_the_collapsed_topological_core flat _ js).1 (ht z)
    have z0:z=0:=(pr z).symm.trans (by rw [j0,map_zero])
    simp [z0] at sz
  let β:sphere (0:ℂ) 1→K:=fun t=>⟨J t,⟨t,t.property,rfl⟩⟩
  have cb:Continuous β:=(J.continuous.comp continuous_subtype_val).subtype_mk _
  filter_upwards [D.a_one_sided_raw_end_limit_has_arbitrarily_shallow_genuine_continuous_lowest_material_sections_over_every_compact_regular_piece_of_its_central_plane flat side compact reg ε ep] with i lift
  obtain ⟨G,field⟩:=lift
  refine ⟨G ∘ β,G.continuous.comp cb,?_,?_⟩
  · intro t
    obtain ⟨b,_,eq⟩:=field (β t)
    change Z i (G (β t))=(β t:E3)+b • n at eq
    change P (Z i (G (β t)))=_
    rw [eq,map_add,map_smul,show P n=0 from (concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero]
    exact pr t
  · intro t
    obtain ⟨b,small,eq⟩:=field (β t)
    change Z i (G (β t))=(β t:E3)+b • n at eq
    change |inner ℝ (Z i (G (β t))) n|≤ε
    rw [eq,inner_add_left,show inner ℝ ((β t):E3) n=0 from ht t,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    exact small.le
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.if_a_central_plane_of_a_genuine_unmarked_blowdown_has_empty_negative_side_the_original_surface_has_arbitrarily_thin_closed_lifts_of_its_unit_projected_circle
