import TwoAxisHelicoid.PaperTheExteriorOfOneFixedCompactCoreOfAnUnmarkedOriginalSurfaceHasComplexDiskCoordinatesInsideItsActualTopologicalTorusCompactification
import TwoAxisHelicoid.ProperLineCompactification
import TwoAxisHelicoid.OnePointRealCircle
import TwoAxisHelicoid.PaperEveryClosedOriginalTrackInAnOffOriginScaledBallHasAGenuineMaterialDiskWithTheExactSameBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric TopologicalSpace
open scoped Topology OnePoint

theorem the_actual_topological_one_point_compactification_of_the_original_surface_has_an_open_disk_about_infinity_avoiding_any_prescribed_compact_material_core
    (s:PaperSurface){K:Set s.carrier}(ck:IsCompact K):
    ∃V:Set (OnePoint s.carrier),IsOpen V ∧ ∞∈V ∧ (∀p∈K,(p:OnePoint s.carrier)∉V) ∧ Nonempty (V≃ₜcomplexUnitDisk):=by
  let T:=PeriodTorus s.modelTorus
  let j:s.carrier→T:=Subtype.val ∘ s.topologicalType
  have je:IsOpenEmbedding j:=(isOpen_compl_singleton (X:=T) (x:=0)).isOpenEmbedding_subtypeVal.comp s.topologicalType.isOpenEmbedding
  have jr:range j=({0}:Set T)ᶜ:=by
    rw [show range j=range (Subtype.val:PuncturedPeriodTorus s.modelTorus→T) from s.topologicalType.surjective.range_comp _]
    exact Subtype.range_coe
  let F:=OnePoint.equivOfIsEmbeddingOfRangeEq (0:T) j je.isEmbedding jr
  let _ : T2Space (OnePoint s.carrier):=F.isEmbedding.t2Space
  let e:=F.toOpenPartialHomeomorph.trans (chartAt ℂ (0:T))
  have inf:(∞:OnePoint s.carrier)∈e.source:=by
    refine ⟨mem_univ _,?_⟩
    change (0:T)∈(chartAt ℂ (0:T)).source
    exact mem_chart_source .. 
  let A:=(OnePoint.some '' K)ᶜ
  have op:IsOpen A:=(ck.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have ia:(∞:OnePoint s.carrier)∈A:=by rintro ⟨p,_,hp⟩; exact OnePoint.coe_ne_infty p hp
  obtain ⟨V,H,vo,vi,sub,_⟩:=centered_euclidean_chart_neighborhood (e.restr A) (show (∞:OnePoint s.carrier)∈(e.restr A).source by rw [e.restr_source' A op];exact ⟨inf,ia⟩)
  refine ⟨V,vo,vi,?_,⟨H.symm.trans (Homeomorph.unitBall (E:=ℂ))⟩⟩
  intro p hp member
  have h:=sub member
  rw [e.restr_source' A op] at h
  exact h.2 ⟨p,hp,rfl⟩

theorem only_countably_many_real_levels_of_any_function_on_a_separable_material_space_can_contain_a_nonempty_open_set
    {M:Type*}[TopologicalSpace M][SeparableSpace M](h:M→ℝ):
    {c:ℝ|(interior {p:M|h p=c}).Nonempty}.Countable:=by
  apply Set.PairwiseDisjoint.countable_of_nonempty_interior (s:=fun c:ℝ=>{p:M|h p=c}) _ (fun _ hc=>hc)
  intro c _ d _ ne
  exact Set.disjoint_left.mpr fun p hp hq=>ne (hp.symm.trans hq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_topological_one_point_compactification_of_the_original_surface_has_an_open_disk_about_infinity_avoiding_any_prescribed_compact_material_core
#print axioms TwoAxisHelicoid.Paper.only_countably_many_real_levels_of_any_function_on_a_separable_material_space_can_contain_a_nonempty_open_set
