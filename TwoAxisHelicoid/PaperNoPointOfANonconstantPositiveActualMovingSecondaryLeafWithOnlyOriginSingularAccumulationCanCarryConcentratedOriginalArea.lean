import TwoAxisHelicoid.PaperAnyActualSecondaryLeafAboveItsOnlySingularAccumulationHeightWhoseHeightIsNonconstantHasAGenuineConformalDiskCoverCarryingANegativeCompactJacobiTest
import TwoAxisHelicoid.PaperTrueOriginalAreaConcentrationAtAnyMarkOfOneGenuineHarmonicSecondaryPlaneOrDiskCoverForcesFullJacobiStabilityOnEveryCompactlySupportedComplexAndProductPlaneTest
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric RealInnerProductSpace MeasureTheory
open scoped Topology ENNReal
/-- At every point of this genuine secondary leaf the original material has
a neighborhood whose area does not go to infinity on the original filter. -/
theorem SecondaryBlowdownAtlas.no_original_area_concentration_anywhere_on_a_nonconstant_positive_leaf_with_single_singular_accumulation
    {s:PaperSurface}{centers:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S:Set E3}(A:SecondaryBlowdownAtlas s centers a l S (secondaryMaterialTrace s centers a l))
    {x:E3}(regular:x∈secondaryMaterialTrace s centers a l\S)
    (atOrigin:(0:E3)∈S)(isolated:closure (A.leaf x)∩S⊆{0})
    (bounded:∀z∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i) p)) z<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (centers i) (a i)) p≤B)
    (T:E3→L[ℝ]ℝ)(unit:‖T‖≤1)(positive:∀p∈A.leaf x,0<T p)
    (nonconstant:¬∃d:ℝ,∀p∈A.leaf x,T p=d):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i) v)
    let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (a i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (l:Filter ℕ)
    Disjoint (A.leaf x) M:=by
  intro Y M
  obtain ⟨Z,track,onto,_,_,cart,u,su,cu,supp,neg⟩:=A.nonconstant_positive_leaf_with_single_singular_accumulation_has_a_negative_compact_test_on_one_actual_conformal_cover finer regular atOrigin isolated bounded T unit positive nonconstant
  let F:=surfaceCartesianEquiv ∘ Z
  have inv:coordinateToEuclidean ∘ F=Z:=funext (fun v=>surfaceEuclidean_toCartesian _)
  have tr:RegularCenteredMaterialTrack centers a l (coordinateToEuclidean ∘ F) unitDiskOpen:=inv ▸ track
  apply Set.disjoint_left.mpr
  intro y iy ym
  obtain ⟨z,hz,zy⟩:=onto ▸ iy
  have mem:coordinateToEuclidean (F z)∈M:=by rw [show coordinateToEuclidean (F z)=Z z from congrFun inv z,zy];exact ym
  have stable:=tr.true_area_concentration_at_any_mark_of_a_canonical_harmonic_cover_gives_full_jacobi_stability_in_complex_and_product_coordinates finer A.positive (Or.inr rfl) cart z hz mem
  exact neg.not_ge (stable.1 u su cu supp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.no_original_area_concentration_anywhere_on_a_nonconstant_positive_leaf_with_single_singular_accumulation
