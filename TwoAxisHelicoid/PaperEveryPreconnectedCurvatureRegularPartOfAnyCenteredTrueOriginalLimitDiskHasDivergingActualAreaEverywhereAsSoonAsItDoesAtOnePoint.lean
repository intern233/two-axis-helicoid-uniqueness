import TwoAxisHelicoid.PaperTrueRiemannianAreaConcentrationIsLocallyPropagatedAlongEveryGenuinePossiblyNonflatCurvatureRegularDiskOfAnyMovingOriginalZoom
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal
/-- Divergent true area propagates over a whole connected regular piece of
one genuine primary or secondary disk, even when the disk is not planar. -/
theorem CenteredOriginalLimitDisk.genuine_original_riemannian_area_concentrates_on_an_entire_preconnected_regular_piece_if_it_concentrates_at_one_of_its_points
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {V:Set ℂ}(conn:IsPreconnected V)(sub:V⊆ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let F:=coordinateToEuclidean ∘ Q.position
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    (∀u∈V,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F u)<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀u∈V,F u∈C → F '' V⊆C := by
  intro Y Z F C reg u uv atU
  let A:Set V:=(fun v:V=>F v) ⁻¹' C
  have cont:Continuous (fun v:V=>F v):=continuousOn_iff_continuous_domRestrict.mp
    (fun v hv=>(coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic v (sub hv)).continuousAt).continuousWithinAt)
  have closed:IsClosed A:=(areaConcentrationSet_closed _ _).preimage cont
  have op:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v vc
    obtain ⟨h,hp,_,go⟩:=Q.true_riemannian_area_concentration_at_one_regular_point_propagates_over_one_whole_open_subdisk_around_it finer bp normal (sub v.property) (reg v v.property) vc
    exact (continuous_subtype_val.continuousAt.tendsto.eventually (ball_mem_nhds (v:ℂ) hp)).mono (fun y hy=>go y hy)
  let _:PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp conn
  have all:A=univ:=(show IsClopen A from ⟨closed,op⟩).eq_univ ⟨⟨u,uv⟩,atU⟩
  rintro _ ⟨v,hv,rfl⟩
  exact show (⟨v,hv⟩:V)∈A from all ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.genuine_original_riemannian_area_concentrates_on_an_entire_preconnected_regular_piece_if_it_concentrates_at_one_of_its_points
