import TwoAxisHelicoid.PaperWithoutAPositiveUnitSecondarySingularityEveryActualConcentratingFirstMergerZoomHasNoAreaOrCurvatureConcentrationAnywhereInTheWholePositiveHalfspaceAndIsLocallyASingleTrueAnalyticDiskThere
import TwoAxisHelicoid.PaperChangingTheActualMaterialCenterOfAGenuineSecondaryLimitDiskByAConvergingSpatialDisplacementTranslatesEveryParameterValueAndPreservesAllFirstDerivatives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace MeasureTheory
open scoped Topology ENNReal
/-- Neighborhood and rescaled area concentrations are carried to the actual
translated points when one changes moving origins. Both assertions follow
by sandwiching physical balls with the error of the translated origin. -/
theorem subtracting_a_converging_moving_original_center_transports_true_material_and_area_concentration_marks
    {s:PaperSurface}{q p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{o:E3}
    (lim:Tendsto (fun i=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) (p i))) (l:Filter ℕ) (𝓝 o)):
    let X:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let Y:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) v)
    let M:=fun (Z:ℕ→s.carrier→E3)=>areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    (∀x∈secondaryMaterialTrace s q b l,x-o∈secondaryMaterialTrace s p b l) ∧
      (∀x∈M X,x-o∈M Y):=by
  intro X Y M
  let d:=fun i=>X i (p i)
  have eq(i)(v:s.carrier):Y i v=X i v-d i:=by
    change coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) v)=_
    rw [centered_original_dilations_differ_exactly_by_the_position_of_the_new_material_center (q i) (p i),map_sub]
  have sandwich(x:E3)(U:Set E3)(un:U∈𝓝 (x-o)):
      ∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ), X i ⁻¹' V⊆Y i ⁻¹' U:=by
    obtain ⟨r,rp,within⟩:=Metric.mem_nhds_iff.mp un
    refine ⟨ball x (r/2),ball_mem_nhds x (half_pos rp),?_⟩
    filter_upwards [Metric.tendsto_nhds.mp lim (r/2) (half_pos rp)] with i near
    intro v vx
    apply within
    rw [mem_ball,eq]
    have dif:dist (X i v-d i) (x-o)≤dist (X i v) x+dist (d i) o:=by
      simpa only [sub_eq_add_neg,dist_neg_neg] using dist_add_add_le (X i v) (-d i) x (-o)
    linarith only [dif,mem_ball.mp vx,near]
  constructor
  · intro x hit U un
    obtain ⟨V,vn,late⟩:=sandwich x U un
    filter_upwards [late,hit V vn] with i sub ⟨_,⟨p0,rfl⟩,has⟩
    exact ⟨Y i p0,mem_range_self p0,sub has⟩
  · intro x mass U un
    obtain ⟨V,vn,late⟩:=sandwich x U un
    rw [ENNReal.tendsto_nhds_top_iff_nat]
    intro k
    filter_upwards [late,ENNReal.tendsto_nhds_top_iff_nat.mp (mass V vn) k] with i sub bound
    exact bound.trans_le (mul_le_mul_of_nonneg_left (measure_mono sub) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.subtracting_a_converging_moving_original_center_transports_true_material_and_area_concentration_marks
