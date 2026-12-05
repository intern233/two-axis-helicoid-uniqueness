import TwoAxisHelicoid.PaperEveryDistantProportionalShellOfAnArbitraryOriginalSurfaceHasDivergentNormalizedAreaAndEveryBlowdownSphereCarriesPhysicalMass
import TwoAxisHelicoid.PaperPhysicalConcentrationPlanesHaveCountableSlices
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The entire central plane belongs to the true area concentration set on
every actual blowdown. Every concentration height is a genuine plane, its
singular slice is countable, and at each regular point unbounded material
multiplicity is equivalent to belonging to this closed set of heights. -/
theorem every_actual_blowdown_of_an_arbitrary_original_surface_has_a_central_plane_of_unbounded_material_multiplicity_and_closed_parallel_concentration_levels
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(n:E3)(J:Set ℝ),‖n‖=1 ∧ IsClosed J ∧ 0∈J ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ y n∈J} ∧
      (∀t∈J,IsFlatBlowdownPlane A n t ∧ (S∩{y:E3|inner ℝ y n=t}).Countable) ∧
      (∀y:E3,y∉S → (inner ℝ y n∈J ↔ A.HasUnboundedNormalFiber y)) ∧
      ∀y:E3,inner ℝ y n∈J → y∉S → A.leaf y={z:E3|inner ℝ z n=inner ℝ y n}\S:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have mass:=every_positive_sphere_has_whole_physical_area_concentration_on_every_rescaling_of_any_original_surface s A.positive l (sh.mono_left finer)
  obtain ⟨n,J,unit,jc,zj,eq,cnt,_,planes⟩:=raw_concentration_planes_with_countable_slices_and_common_double_normal s a sh finer A blow regular hits outside nc nu orth (fun r rp=>by obtain ⟨x,hx,hm⟩:=mass r rp;exact ⟨x,hm,hx⟩)
  have dim:=(raw_blowdown_singular_projection_cover s a sh finer A blow regular hits outside).1
  have conv: ∀{y:E3},inner ℝ y n∈J ↔ y∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
    intro y;rw [eq];change inner ℝ y n∈J ↔ inner ℝ n y∈J;rw [real_inner_comm]
  have sheet(y:E3)(h:inner ℝ y n∈J)(out:y∉S):A.leaf y={z:E3|inner ℝ z n=inner ℝ y n}\S:=by
    have hj:inner ℝ n y∈J:=(real_inner_comm y n) ▸ h
    simpa only [real_inner_comm n] using planes y hj out
  refine ⟨n,J,unit,jc,zj,by ext y;exact conv.symm,?_,?_,sheet⟩
  · intro t ht
    have count:(S∩{y:E3|inner ℝ y n=t}).Countable:=by simpa only [real_inner_comm n] using cnt t ht
    obtain ⟨y,hy,out⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim unit t
    have level:inner ℝ y n=t:=(real_inner_comm _ _).trans hy
    have hc:inner ℝ y n∈J:=level ▸ ht
    have yr:y∈L\S:=⟨actual_concentration_point_mem_limit finer outside (conv.mp hc),out⟩
    refine ⟨an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s finer A blow regular hits outside yr unit (fun z hz=>?_) count,count⟩
    exact ((Set.ext_iff.mp (sheet y hc out) z).mp hz).1.trans level
  · intro y out
    constructor
    · intro ht
      have c:=conv.mp ht
      exact (A.concentration_iff_unbounded_normal_fiber nc nu orth finer regular hits outside ⟨actual_concentration_point_mem_limit finer outside c,out⟩).mp c
    · intro many
      exact conv.mpr ((A.concentration_iff_unbounded_normal_fiber nc nu orth finer regular hits outside many.1).mpr many)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_blowdown_of_an_arbitrary_original_surface_has_a_central_plane_of_unbounded_material_multiplicity_and_closed_parallel_concentration_levels
