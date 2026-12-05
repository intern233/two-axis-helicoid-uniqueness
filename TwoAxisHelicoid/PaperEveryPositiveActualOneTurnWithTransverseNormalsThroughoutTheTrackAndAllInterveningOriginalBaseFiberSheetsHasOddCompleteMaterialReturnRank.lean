import TwoAxisHelicoid.PaperOnEveryFiniteCompletelyTransverseTrueNormalFiberOfTheActualOriginalSurfaceTwoCrossingsHaveTheSameNormalOrientationExactlyWhenAnOddNumberOfPhysicalSheetsSeparateThem
import TwoAxisHelicoid.PaperSlidingTheTwoOrderedEndsOfAnActualMaterialOneTurnOverAMovingBasepointTransportsItsEntireFinitePositiveTrueNormalFiberReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem every_positive_actual_material_return_that_is_transverse_along_its_track_and_its_entire_finite_base_fiber_advances_by_an_even_number_of_consecutive_sheets
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(b:C(unitInterval,s.carrier)):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let ν:=fun v:s.carrier=>inner ℝ m (N (coordinateToEuclidean (s.position v)))
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    let P:=concentrationPlaneProjection unit
    let π:=fun x:E3=>x-inner ℝ x m • m
    let y:=π (X (b 0))
    let E:={h:ℝ|h∈Ioo (H (b 0)) (H (b 1)) ∧ y+h • m∈range X}
    H (b 0)<H (b 1) → P (X (b 1))=P (X (b 0)) → (∀t:unitInterval,ν (b t)≠0) →
    (∀h∈Icc (H (b 0)) (H (b 1)),∀w:s.carrier,X w=y+h • m → ν w≠0) →
    E.Finite → Odd (Nat.card E):=by
  intro X ν H P π y E ordered loop angle all finite
  have ident(x:E3):concentrationPlaneInclusion unit (P x)=π x:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto x)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have zero:X (b 0)=y+H (b 0) • m:=by change X (b 0)=X (b 0)-H (b 0) • m+H (b 0) • m;abel
  have one:X (b 1)=y+H (b 1) • m:=by
    change X (b 1)=π (X (b 0))+H (b 1) • m
    rw [←ident,←loop,ident]
    change X (b 1)=X (b 1)-H (b 1) • m+H (b 1) • m;abel
  obtain ⟨cn,_,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have cont:Continuous (fun t=>ν (b t)):=continuous_const.inner (cn.comp b.continuous)
  have crossed(t u:unitInterval)(below:ν (b t)<0)(above:0<ν (b u)):False:=by
    obtain ⟨v,eq⟩:=intermediate_value_univ (f:=fun ξ=>ν (b ξ)) t u cont ⟨below.le,above.le⟩
    exact angle v eq
  have sign:0<ν (b 0)*ν (b 1):=by
    rcases lt_or_gt_of_ne (angle 0) with l|l <;> rcases lt_or_gt_of_ne (angle 1) with h|h
    · exact mul_pos_of_neg_of_neg l h
    · exact (crossed 0 1 l h).elim
    · exact (crossed 1 0 h l).elim
    · exact mul_pos l h
  exact (two_actual_hits_of_a_finite_transverse_physical_normal_fiber_have_equal_orientations_exactly_when_the_entire_open_material_fiber_between_them_has_odd_cardinality s normal ap y m ordered zero one all finite).mp sign
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_actual_material_return_that_is_transverse_along_its_track_and_its_entire_finite_base_fiber_advances_by_an_even_number_of_consecutive_sheets
