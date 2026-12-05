import TwoAxisHelicoid.PaperOnEveryGenuineIntermediateZoomAtAFirstMergerWithNoPositiveSecondaryUnitSingularityEveryPositiveLeafHasNonconstantHeightAndOnlyOriginSingularAccumulation
import TwoAxisHelicoid.PaperNoPointOfANonconstantPositiveActualMovingSecondaryLeafWithOnlyOriginSingularAccumulationCanCarryConcentratedOriginalArea
import TwoAxisHelicoid.PaperOutsideTrueAreaConcentrationTheEntireMaterialTraceOfAnyCurvatureRegularCenteredOriginalZoomGenuinelyEqualsTheSingleSpatialAnalyticDiskGermAtItsMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
/-- All true area-concentration points lie in the same original material trace. -/
theorem original_zoom_area_concentration_is_contained_in_its_material_trace
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)⊆secondaryMaterialTrace s q b l:=by
  intro Z x conc U near
  have high:∀ᶠ i in (l:Filter ℕ),0<(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U):=(conc U near) (Ioi_mem_nhds (show (0:ℝ≥0∞)<⊤ by simp))
  filter_upwards [high] with i pos
  by_contra missing
  have empty:Z i ⁻¹' U=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun v hv=>missing ⟨Z i v,mem_range_self v,hv⟩)
  rw [empty,measure_empty,mul_zero] at pos
  exact pos.false
/-- As soon as a first-merger contact has no positive unit secondary singularity,
every genuine concentrating zoom there has a curvature and area regular open
upper halfspace. At each positive material point the whole trace agrees with
the germ of one actual regular analytic minimal disk. -/
theorem in_every_concentrating_intermediate_zoom_at_a_contact_without_a_positive_unit_secondary_singularity_the_whole_positive_halfspace_has_no_original_area_or_curvature_concentration_and_its_trace_is_locally_a_single_actual_analytic_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    (none:¬HasPositiveUnitSecondarySingularity D w n):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀x:E3,0 < inner ℝ n x → x∉S ∧ x∉M ∧ (x∈L →
      ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=x ∧
        𝓝[L] x=Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 (0:ℂ))) :=by
  intro o b Z S L M here hot
  let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
  obtain ⟨origin,qual⟩:=every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height D nz wh flat normal c tp tz none here hot
  have win(z:E3)(zs:z∉S):∃R>0,∃B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (Z i p) z<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (c i) (b i)) p≤B:=(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s c D.marks.positive tp D.l z).mpr zs
  intro x high
  have regular:x∉S:=fun xs=>none (any_positive_singularity_of_any_secondary_zoom_about_a_growing_core_at_the_same_primary_contact_normalizes_to_an_actual_positive_secondary_unit_sphere_singularity D t tp tz c here hot x xs ((real_inner_comm x n).symm ▸ high))
  have no:x∉M:=by
    intro conc
    have xm:=original_zoom_area_concentration_is_contained_in_its_material_trace s c b D.l conc
    obtain ⟨_,isolated,positive,nonconst⟩:=qual x xm high
    have dis:=A.no_original_area_concentration_anywhere_on_a_nonconstant_positive_leaf_with_single_singular_accumulation D.finer ⟨xm,regular⟩ origin isolated win (innerSL ℝ n) (by simpa using flat.1.le) positive nonconst
    exact Set.disjoint_left.mp dis (A.mem_leaf_self x) conc
  refine ⟨regular,no,?_⟩
  intro xm
  let P:=A.patches x ⟨xm,regular⟩
  refine ⟨P.disk,P.atCenter,?_⟩
  have atc:=P.disk.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ D.finer A.positive normal (mem_ball_self P.disk.positive)
  change 𝓝[L] x=Filter.map (coordinateToEuclidean ∘ P.disk.position) (𝓝 (0:ℂ))
  refine (congrArg (fun y:E3=>𝓝[L] y) P.atCenter).symm.trans (atc ?_ ?_)
  · change ∃R>0,∃B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (Z i p) (coordinateToEuclidean (P.disk.position 0))<R → _
    rw [P.atCenter]
    exact win x regular
  · change coordinateToEuclidean (P.disk.position 0)∉M
    rw [P.atCenter]
    exact no
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_concentrating_intermediate_zoom_at_a_contact_without_a_positive_unit_secondary_singularity_the_whole_positive_halfspace_has_no_original_area_or_curvature_concentration_and_its_trace_is_locally_a_single_actual_analytic_disk
