import TwoAxisHelicoid.PaperEveryActualIntrinsicSecondaryLeafIsTranslatedAsAWholeWhenItsMovingOriginalMaterialCenterChangesByAConvergentSpatialDisplacement
import TwoAxisHelicoid.PaperNoPointOfANonconstantPositiveActualMovingSecondaryLeafWithOnlyOriginSingularAccumulationCanCarryConcentratedOriginalArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
/-- With the pole at any actual singularity, concentration on a nonconstant
one-sided genuine leaf forces another singularity in the closure of that
same leaf. The change of center uses original material along this filter. -/
theorem an_area_concentrating_one_sided_nonconstant_true_leaf_needs_a_singular_accumulation_distinct_from_any_prescribed_singular_point_of_its_supporting_plane
    {s:PaperSurface}(core:s.carrier){a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(c:ℕ→s.carrier):
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
    let S:=secondaryMaterialSingularSet s c a t l
    let L:=secondaryMaterialTrace s c b l
    let A:=trueSecondaryLeafAtlas s c a t l finer ap tp
    let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    ∀o∈S,∀x∈L\S,∀T:E3→L[ℝ]ℝ,‖T‖≤1 →
      (∀y∈A.leaf x,0<T (y-o)) → (¬∃d:ℝ,∀y∈A.leaf x,T y=d) →
      (∃y∈A.leaf x,y∈M) → ∃z∈closure (A.leaf x),z∈S ∧ z≠o:=by
  intro b Z S L A M o os x xr T unit positive vary ⟨y,yl,mass⟩
  obtain ⟨p,pl,_,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core finer ap (Eventually.of_forall tp) os
  have lim:Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 o):=pl.congr (fun i=>(original_secondary_physical_coordinates_are_exactly_the_rescaled_difference_from_the_mark _ _ _ _ _).symm)
  let Z':=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) v)
  let S':=secondaryMaterialSingularSet s p a t l
  let L':=secondaryMaterialTrace s p b l
  let B:=trueSecondaryLeafAtlas s p a t l finer ap tp
  let M':=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z' i ⁻¹' U)) (l:Filter ℕ)
  have rev:Tendsto (fun i=>Z' i (c i)) (l:Filter ℕ) (𝓝 (-o)):=lim.neg.congr (fun i=>by
    dsimp only [Z',Z,centeredCurvatureDilation]
    rw [←map_neg,←smul_neg,neg_sub])
  have forward(u:E3)(mem:u∈A.leaf x):u-o∈B.leaf (x-o):=changing_the_original_material_origin_by_a_converging_vector_translates_every_genuine_secondary_leaf_relation finer ap tp lim x u mem
  have backward(u:E3)(mem:u∈B.leaf (x-o)):u+o∈A.leaf x:=by
    have g:=changing_the_original_material_origin_by_a_converging_vector_translates_every_genuine_secondary_leaf_relation finer ap tp rev (x-o) u mem
    simpa only [sub_neg_eq_add,sub_add_cancel] using g
  have cl:Set.MapsTo (fun u:E3=>u+o) (closure (B.leaf (x-o))) (closure (A.leaf x)):= (show Set.MapsTo (fun u:E3=>u+o) (B.leaf (x-o)) (A.leaf x) from backward).closure (continuous_id.add continuous_const)
  have sEq:=changing_the_original_secondary_material_origin_by_a_converging_vector_translates_its_whole_true_curvature_singular_set lim
  have base:(0:E3)∈S':=by simpa only [sub_self] using (sEq o).mp os
  have reg:x-o∈L'\S':=⟨(subtracting_a_converging_moving_original_center_transports_true_material_and_area_concentration_marks lim).1 _ xr.1,fun h=>xr.2 ((sEq x).mpr h)⟩
  by_contra! no
  have only:closure (B.leaf (x-o))∩S'⊆{(0:E3)}:=by
    intro z iz
    have zs:z+o∈S:= (sEq (z+o)).mpr (by simpa only [add_sub_cancel_right] using iz.2)
    have eq:z+o=o:=no (z+o) (cl iz.1) zs
    exact add_right_cancel (show z+o=0+o by simpa only [zero_add] using eq)
  have bounded(z:E3)(nz:z∉S'):= (a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s p ap tp l z).mpr nz
  have pp(u:E3)(um:u∈B.leaf (x-o)):0<T u:=by simpa only [add_sub_cancel_right] using positive (u+o) (backward u um)
  have nc:¬∃d:ℝ,∀u∈B.leaf (x-o),T u=d:=by
    rintro ⟨d,constant⟩
    apply vary
    refine ⟨d+T o,?_⟩
    intro z zm
    have e:=constant (z-o) (forward z zm)
    rw [map_sub] at e
    linarith
  have none:=B.no_original_area_concentration_anywhere_on_a_nonconstant_positive_leaf_with_single_singular_accumulation finer reg base only bounded T unit pp nc
  have measured:y-o∈M':=(subtracting_a_converging_moving_original_center_transports_true_material_and_area_concentration_marks lim).2 y mass
  exact Set.disjoint_left.mp none (forward y yl) measured
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_area_concentrating_one_sided_nonconstant_true_leaf_needs_a_singular_accumulation_distinct_from_any_prescribed_singular_point_of_its_supporting_plane
