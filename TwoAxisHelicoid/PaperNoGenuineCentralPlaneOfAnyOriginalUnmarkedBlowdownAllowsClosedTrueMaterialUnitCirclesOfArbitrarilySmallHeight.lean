import TwoAxisHelicoid.PaperAnySufficientlyCentralNonzeroHeightMaterialMarkOnAnOriginalBlowdownPreventsAllArbitrarilyThinSimpleOriginalLiftsOfItsUnitProjectedCentralCircle
import TwoAxisHelicoid.PaperInEveryRawBlowdownOfEveryOriginalUnmarkedPuncturedTorusOneSideOfEachCentralPlaneHasNoncentralFlatHeightsWithUniqueSingularitiesArbitrarilyNearTheCentralHeight
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The whole central unit circle cannot carry a closed original sheet of arbitrarily
small height. No disk topology or curvature at the collapsed genus is imposed. -/
theorem every_true_central_plane_of_an_unmarked_blowdown_excludes_all_sufficiently_thin_closed_original_lifts_of_its_unit_projected_circle
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    ∃δ>0,∀ᶠ i in atTop,¬∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧
      (∀t,P (X i (γ t))=t) ∧ ∀t,|inner ℝ (X i (γ t)) n|≤δ:=by
  obtain ⟨ε,ep,bad⟩:=D.any_sufficiently_central_supported_mark_at_nonzero_height_forces_a_positive_lower_bound_on_the_thickness_of_every_original_unit_projected_circle flat.1
  obtain ⟨m,dir,face,levels⟩:=D.in_every_genuine_raw_blowdown_of_every_unmarked_surface_one_orientation_of_each_central_plane_has_distinct_positive_flat_levels_with_unique_actual_singularities_arbitrarily_near_zero flat
  obtain ⟨c,ci,cf,_⟩:=levels ε ep
  have val:inner ℝ (c • m) m=c:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,face.1];ring
  have xl:c • m∈D.L:=cf.2.1 val
  have bound:‖c • m‖<ε:=by rw [norm_smul,Real.norm_of_nonneg ci.1.le,face.1,mul_one];exact ci.2
  exact bad _ xl bound (by
    rcases dir with rfl|eq
    · rw [val];exact ci.1.ne'
    · have flip:n= -m:=by rw [eq,neg_neg]
      rw [flip,inner_neg_right,val]
      exact neg_ne_zero.mpr ci.1.ne')
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_true_central_plane_of_an_unmarked_blowdown_excludes_all_sufficiently_thin_closed_original_lifts_of_its_unit_projected_circle
