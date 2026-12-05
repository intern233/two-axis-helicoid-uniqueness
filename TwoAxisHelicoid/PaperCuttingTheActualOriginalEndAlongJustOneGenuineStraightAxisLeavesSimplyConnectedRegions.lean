import TwoAxisHelicoid.PaperARealEndChartCanBeChosenToAvoidAnyPrescribedFinitePhysicalPoint
import TwoAxisHelicoid.PaperTheCutEndSimpleConnectivityTransfersBetweenItsPhysicalAndPlanarParametrizations
import TwoAxisHelicoid.ProperLineCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology OnePoint
/-- Cut the genuine original end along one complete material axis. In a
cofinal neighborhood all complementary components are simply connected,
even if the second line and the analytic end compactification are not
given. This applies to arbitrary continuous paths in the actual material
surface. -/
theorem cutting_the_original_end_by_one_actual_complete_material_line_gives_simply_connected_regions
    (s:PaperSurface)(m:E3)(mn:m≠0)(line:∀t:ℝ,t • m∈s.image):
    let X:=coordinateToEuclidean ∘ s.position
    ∃K:Set s.carrier,IsCompact K ∧ ∀p∈Kᶜ\(X ⁻¹' range (fun t:ℝ=>t • m)),
      IsSimplyConnected (connectedComponentIn (Kᶜ\(X ⁻¹' range (fun t:ℝ=>t • m))) p):=by
  intro X
  have embedding:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have actual(t:ℝ):t • m∈range X:=line t
  obtain ⟨γ,cg,param⟩:=embedded_straight_line_parameter embedding 0 m mn (fun t=>by rw [zero_add];exact actual t)
  have Xγ(t:ℝ):X (γ t)=t • m:=by simpa only [zero_add] using param t
  let :LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let :T1Space (PeriodTorus s.modelTorus):=QuotientAddGroup.t1Space_iff.mpr s.modelTorus.isClosed_lattice
  let T:=s.topologicalCompactification
  let pole:OnePoint s.carrier:=∞
  let o:OnePoint s.carrier:=OnePoint.some (γ 0)
  have po:T pole∈({T o}:Set (PeriodTorus s.modelTorus))ᶜ:=fun eq=>OnePoint.infty_ne_coe (γ 0) (T.injective eq)
  obtain ⟨d,de,dp,away⟩:=any_open_surface_neighborhood_contains_a_whole_plane_chart_centered_at_the_point (T pole) isClosed_singleton.isOpen_compl po
  let E:ℂ→OnePoint s.carrier:=T.symm ∘ d
  have eo:IsOpenEmbedding E:=T.symm.isOpenEmbedding.comp de
  have at0:E 0=pole:=by simp only [E,Function.comp_apply,dp,T.symm_apply_apply]
  have ext:o∉range E:=by
    rintro ⟨z,eq⟩
    apply away (mem_range_self z)
    exact (congrArg T eq).symm ▸ by simp [E]
  let u:=OnePoint.map γ ∘ onePointRealOrientationCircle.symm
  let C:=range u
  have cu:Continuous u:=(closed_embedding_onePoint_map cg).continuous.comp onePointRealOrientationCircle.symm.continuous
  have pp:pole∈C:=⟨onePointRealOrientationCircle ∞,by simp [u,pole]⟩
  have cm(q:s.carrier):(q:OnePoint s.carrier)∈C ↔ q∈range γ:=compactified_axis_circle_finite_membership (Homeomorph.refl _) γ q
  have physical(q:s.carrier):(q:OnePoint s.carrier)∈C ↔ X q∈range (fun t:ℝ=>t • m):=by
    rw [cm]
    exact ⟨by rintro ⟨t,rfl⟩;exact ⟨t,(Xγ t).symm⟩,by rintro ⟨t,eq⟩;exact ⟨t,embedding.injective ((Xγ t).trans eq)⟩⟩
  let K:=((OnePoint.some:s.carrier→OnePoint s.carrier) ⁻¹' range E)ᶜ
  have ck:IsCompact K:=((OnePoint.isOpen_iff_of_mem (show pole∈range E from ⟨0,at0⟩)).mp eo.isOpen_range).2
  let U:=E ⁻¹' Cᶜ
  let V:=Kᶜ\(X ⁻¹' range (fun t:ℝ=>t • m))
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
    (isCompact_range cu).isClosed (isConnected_range cu).isPreconnected ⟨o,(cm _).mpr (mem_range_self 0),ext⟩ h
  exact ⟨K,ck,a_homeomorphism_of_surface_regions_preserves_simple_connectivity_of_all_relative_components equiv sc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cutting_the_original_end_by_one_actual_complete_material_line_gives_simply_connected_regions
