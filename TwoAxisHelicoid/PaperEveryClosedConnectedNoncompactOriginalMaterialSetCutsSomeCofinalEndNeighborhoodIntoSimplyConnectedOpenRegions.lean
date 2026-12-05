import TwoAxisHelicoid.PaperARealEndChartCanBeChosenToAvoidAnyPrescribedFinitePhysicalPoint
import TwoAxisHelicoid.PaperTheCutEndSimpleConnectivityTransfersBetweenItsPhysicalAndPlanarParametrizations
import TwoAxisHelicoid.ProperLineCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology OnePoint
/-- A closed connected material obstacle escaping every compactum already
cuts the punctured torus end into simply connected cofinal regions. -/
theorem every_closed_connected_noncompact_original_material_set_cuts_a_cofinal_end_neighborhood_into_simply_connected_open_regions
    (s:PaperSurface){A:Set s.carrier}(acl:IsClosed A)(acon:IsConnected A)(anc:¬IsCompact A):
    ∃K:Set s.carrier,IsCompact K ∧ ∀p∈Kᶜ\A,IsSimplyConnected (connectedComponentIn (Kᶜ\A) p):=by
  obtain ⟨p₀,pA⟩:=acon.nonempty
  let :LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let :T1Space (PeriodTorus s.modelTorus):=QuotientAddGroup.t1Space_iff.mpr s.modelTorus.isClosed_lattice
  let T:=s.topologicalCompactification
  let pole:OnePoint s.carrier:=∞
  let o:OnePoint s.carrier:=OnePoint.some p₀
  have po:T pole∈({T o}:Set (PeriodTorus s.modelTorus))ᶜ:=fun eq=>OnePoint.infty_ne_coe p₀ (T.injective eq)
  obtain ⟨d,de,dp,away⟩:=any_open_surface_neighborhood_contains_a_whole_plane_chart_centered_at_the_point (T pole) isClosed_singleton.isOpen_compl po
  let E:ℂ→OnePoint s.carrier:=T.symm ∘ d
  have eo:IsOpenEmbedding E:=T.symm.isOpenEmbedding.comp de
  have at0:E 0=pole:=by simp only [E,Function.comp_apply,dp,T.symm_apply_apply]
  have ext:o∉range E:=by
    rintro ⟨z,eq⟩
    apply away (mem_range_self z)
    exact (congrArg T eq).symm ▸ by simp [E]
  let C:=closure ((OnePoint.some:s.carrier→OnePoint s.carrier) '' A)
  have finite:(OnePoint.some:s.carrier→OnePoint s.carrier) ⁻¹' C=A:=by
    change _ ⁻¹' closure _=_
    rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe,preimage_image_eq _ OnePoint.coe_injective,acl.closure_eq]
  have physical(q:s.carrier):(q:OnePoint s.carrier)∈C ↔ q∈A:=Set.ext_iff.mp finite q
  have pp:pole∈C:=by
    by_contra absent
    have eq:C=(OnePoint.some:s.carrier→OnePoint s.carrier) '' A:=by
      apply Subset.antisymm _ subset_closure
      intro z hz
      obtain ⟨q,rfl⟩:=OnePoint.ne_infty_iff_exists.mp (show z≠∞ from fun same=>absent (show ∞∈C by rwa [←same]))
      exact mem_image_of_mem _ ((physical q).mp hz)
    exact anc ((OnePoint.isClosed_image_coe.mp (eq ▸ (show IsClosed C from isClosed_closure))).2)
  have conn:IsPreconnected C:=(acon.image _ OnePoint.continuous_coe.continuousOn).closure.isPreconnected
  let K:=((OnePoint.some:s.carrier→OnePoint s.carrier) ⁻¹' range E)ᶜ
  have ck:IsCompact K:=((OnePoint.isOpen_iff_of_mem (show pole∈range E from ⟨0,at0⟩)).mp eo.isOpen_range).2
  let U:=E ⁻¹' Cᶜ
  let V:=Kᶜ\A
  have exactSets:E '' U=OnePoint.some '' V:=by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have ne:E z≠∞:=fun eq=>hz (eq ▸ pp)
      obtain ⟨p,ep⟩:=OnePoint.ne_infty_iff_exists.mp ne
      refine ⟨p,⟨?_,?_⟩,ep⟩
      · have here:(p:OnePoint s.carrier)∈range E:=⟨z,ep.symm⟩
        exact not_not.mpr here
      · exact fun hn=>hz (ep ▸ (physical p).mpr hn)
    · rintro _ ⟨p,mem,rfl⟩
      obtain ⟨z,ep⟩:=not_not.mp mem.1
      refine ⟨z,?_,ep⟩
      intro zc
      exact mem.2 ((physical p).mp (ep ▸ zc))
  let equiv:U≃ₜV:=(eo.isEmbedding.homeomorphImage U).trans ((Homeomorph.setCongr exactSets).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage V).symm)
  have sc:∀b∈U,IsSimplyConnected (connectedComponentIn U b):=fun _ h=>components_of_a_plane_chart_cut_by_a_connected_obstacle_reaching_its_exterior_are_simply_connected E eo
    isClosed_closure conn ⟨o,(physical _).mpr pA,ext⟩ h
  exact ⟨K,ck,a_homeomorphism_of_surface_regions_preserves_simple_connectivity_of_all_relative_components equiv sc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_closed_connected_noncompact_original_material_set_cuts_a_cofinal_end_neighborhood_into_simply_connected_open_regions
