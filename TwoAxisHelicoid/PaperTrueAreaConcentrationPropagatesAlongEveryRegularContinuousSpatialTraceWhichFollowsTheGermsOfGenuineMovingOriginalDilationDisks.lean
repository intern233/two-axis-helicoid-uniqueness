import TwoAxisHelicoid.PaperEveryPreconnectedCurvatureRegularPartOfAnyCenteredTrueOriginalLimitDiskHasDivergingActualAreaEverywhereAsSoonAsItDoesAtOnePoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal
/-- A connected spatial family may change genuine disks at every point.
Germwise tracking suffices to propagate its true original area blowup. -/
theorem genuine_original_area_concentration_propagates_along_any_continuous_preconnected_spatial_track_following_genuine_curvature_regular_centered_disk_germs
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}
    {q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(F:T→E3)(cont:Continuous F):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    (∀t:T,∃Q:CenteredOriginalLimitDisk s q b l,∃u∈ball (0:ℂ) Q.radius,
      coordinateToEuclidean (Q.position u)=F t ∧ Filter.map F (𝓝 t) ≤ Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u)) →
    (∀t:T,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F t)<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀t:T,F t∈C → range F⊆C := by
  intro Y Z C germs reg t conc
  let A:=F ⁻¹' C
  have closed:IsClosed A:=(areaConcentrationSet_closed _ _).preimage cont
  have op:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v vc
    obtain ⟨Q,u,iu,atU,germ⟩:=germs v
    obtain ⟨h,he,_,go⟩:=Q.true_riemannian_area_concentration_at_one_regular_point_propagates_over_one_whole_open_subdisk_around_it finer bp normal iu (by simpa only [Function.comp_apply,atU] using reg v) (by simpa only [Function.comp_apply,atU] using (show F v∈C from vc))
    change F ⁻¹' C∈𝓝 v
    refine germ (show C∈Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u) from ?_)
    change (coordinateToEuclidean ∘ Q.position) ⁻¹' C∈𝓝 u
    exact Filter.mem_of_superset (ball_mem_nhds _ he) go
  have full:A=univ:=(show IsClopen A from ⟨closed,op⟩).eq_univ ⟨t,conc⟩
  rintro _ ⟨v,rfl⟩
  exact show v∈A from full ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_original_area_concentration_propagates_along_any_continuous_preconnected_spatial_track_following_genuine_curvature_regular_centered_disk_germs
