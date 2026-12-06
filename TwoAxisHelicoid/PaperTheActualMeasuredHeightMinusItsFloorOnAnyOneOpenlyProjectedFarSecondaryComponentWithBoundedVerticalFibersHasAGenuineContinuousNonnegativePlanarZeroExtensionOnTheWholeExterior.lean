import TwoAxisHelicoid.PaperOnEverySingleSheetFarComponentOfANonprincipalOriginalHeightSuperlevelEveryCutStrictlyAboveItsFloorVanishesInANeighborhoodOfEachMissingPhysicalOrLogarithmicProjectionPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem the_true_unraised_height_difference_of_any_openly_projected_far_original_superlevel_component_with_locally_bounded_physical_material_heights_extends_by_zero_continuously_across_every_missing_fiber_of_the_whole_exterior
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(c T:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let H(q:s.carrier):=inner ℝ (X q) m
    ∀p:s.carrier,c<H p→T<‖P p‖→
    let C:=connectedComponentIn {q:s.carrier|c<H q ∧ T<‖P q‖} p
    let f(q:C):=P q.val
    IsOpenEmbedding f → (∀z:ℂ,T<‖z‖→∃B:ℝ,∀q∈C,dist (P q) z<1→H q≤B) →
    ∃u:ℂ→ℝ,ContinuousOn u {z|T<‖z‖} ∧ (∀q:C,u (f q)=H q.val-c) ∧
      (∀z∉range f,u z=0) ∧ (∀z,0≤u z) ∧ ∀z,0<u z↔z∈range f:=by
  classical
  intro X P H p up out C f emb caps
  let D:=range f
  let e:C≃ₜD:=emb.isEmbedding.toHomeomorph
  let g:D→ℝ:=fun z=>H (e.symm z).val-c
  let u(z:ℂ):=if hz:z∈D then g ⟨z,hz⟩ else 0
  have xemb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have hc:Continuous H:=xemb.continuous.inner continuous_const
  have gc:Continuous g:=(hc.comp (continuous_subtype_val.comp e.symm.continuous)).sub continuous_const
  have data(q:C):u (f q)=H q.val-c:=by
    rw [show u (f q)=g ⟨f q,mem_range_self q⟩ from dite_eq_left (mem_range_self q)]
    have eq:(⟨f q,mem_range_self q⟩:D)=e q:=Subtype.ext rfl
    change H (e.symm ⟨f q,mem_range_self q⟩).val-c=_
    rw [eq,Homeomorph.symm_apply_apply]
  have zer(z:ℂ)(hz:z∉D):u z=0:=dite_eq_right hz
  have both(z:ℂ):0≤u z ∧ (0<u z ↔ z∈D):=by
    by_cases hz:z∈D
    · obtain ⟨q,rfl⟩:=hz
      have pc:c<H q.val:=(connectedComponentIn_subset _ _ q.property).1
      rw [data]
      exact ⟨(sub_pos.mpr pc).le,iff_of_true (sub_pos.mpr pc) (mem_range_self q)⟩
    · rw [zer z hz]
      exact ⟨le_rfl,iff_of_false (lt_irrefl _) hz⟩
  let V:={z:ℂ|T<‖z‖}
  let A:={q:s.carrier|P q∈V ∧ c<H q}
  have seteq:A={q:s.carrier|c<H q ∧ T<‖P q‖}:=by ext;exact and_comm
  have same:connectedComponentIn A p=C:=by rw [seteq]
  have pc:Continuous P:=(concentrationPlaneProjection mu).continuous.comp xemb.continuous
  have wallcap(z:ℂ)(hz:z∈V):∃R>0,∃B:ℝ,∀q∈connectedComponentIn A p,P q∈ball z R→H q≤B:=by
    obtain ⟨B,fit⟩:=caps z hz
    exact ⟨1,zero_lt_one,B,same ▸ fit⟩
  have lawful(z:ℂ)(zv:z∈V)(miss:z∉D)(ε:ℝ)(ep:0<ε):
      ∀ᶠ w in 𝓝 z,∀q∈C,P q=w→H q≤c+ε/2:=by
    have raw:=above_a_raised_height_floor_a_true_original_component_has_no_projected_accumulation_at_any_missing_interior_point_of_its_projection P H pc (on_any_original_material_in_a_unit_plane_frame_the_joint_physical_horizontal_projection_and_true_height_form_a_proper_map s mu) (U:=V) c (c+ε/2) (by linarith) p ⟨out,up⟩ wallcap z zv
    have absent:z∉P '' connectedComponentIn A p:=by
      rw [same];rintro ⟨q,qc,hq⟩;exact miss ⟨⟨q,qc⟩,hq⟩
    have ev:∀ᶠ w in 𝓝 z,∀q∈connectedComponentIn A p,P q=w→H q≤c+ε/2:=raw absent
    rwa [same] at ev
  have cu:ContinuousOn u V:=by
    intro z zv
    by_cases hit:z∈D
    · have cc:ContinuousOn u D:=continuousOn_iff_continuous_domRestrict.mpr (by
        have eq:D.domRestrict u=g:=by funext v;exact dite_eq_left v.property
        rw [eq];exact gc)
      exact ((cc z hit).continuousAt (emb.isOpen_range.mem_nhds hit)).continuousWithinAt
    · apply ContinuousAt.continuousWithinAt
      apply Metric.continuousAt_iff.mpr
      intro ε ep
      have ev:∀ᶠ w in 𝓝 z,dist (u w) (u z)<ε:=by
        filter_upwards [lawful z zv hit ε ep] with w bd
        rw [zer z hit,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (both w).1]
        by_cases inside:w∈D
        · obtain ⟨q,rfl⟩:=inside
          rw [data];linarith only [bd q.val q.property rfl,ep]
        · rw [zer w inside];exact ep
      obtain ⟨δ,dp,subset⟩:=Metric.mem_nhds_iff.mp ev
      exact ⟨δ,dp,fun _ hw=>subset hw⟩
  exact ⟨u,cu,data,zer,fun z=>(both z).1,fun z=>(both z).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_unraised_height_difference_of_any_openly_projected_far_original_superlevel_component_with_locally_bounded_physical_material_heights_extends_by_zero_continuously_across_every_missing_fiber_of_the_whole_exterior
