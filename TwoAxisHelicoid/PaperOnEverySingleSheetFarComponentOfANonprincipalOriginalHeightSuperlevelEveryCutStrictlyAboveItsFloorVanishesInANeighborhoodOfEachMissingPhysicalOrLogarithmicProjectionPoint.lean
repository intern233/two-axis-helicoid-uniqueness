import TwoAxisHelicoid.PaperTheRaisedPartOfAnyTrueProjectedOriginalSuperlevelComponentIsLocallyClosedAtItsPhysicalPhaseWallWheneverHeightIsBoundedInFixedProjectionCylinders
import TwoAxisHelicoid.PaperOutsideOneFixedPhysicalCylinderEachFarConnectedPartOfEveryNonprincipalOriginalHeightSuperlevelComponentIsAGenuineSingleSheetEmbeddedOverAnOpenPlanarDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology RealInnerProductSpace

theorem on_any_original_material_in_a_unit_plane_frame_the_joint_physical_horizontal_projection_and_true_height_form_a_proper_map
    (s:PaperSurface){m:E3}(mu:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    IsProperMap (fun q:s.carrier=>(concentrationPlaneProjection mu (X q),inner ℝ (X q) m)):=by
  intro X
  let P:=concentrationPlaneProjection mu
  let Q:=fun q:s.carrier=>(P (X q),inner ℝ (X q) m)
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have qc:Continuous Q:=(P.continuous.comp emb.continuous).prodMk (emb.continuous.inner continuous_const)
  have split:= (the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1
  refine isProperMap_iff_isCompact_preimage.mpr ⟨qc,?_⟩
  intro K ck
  have cc:Continuous (fun v:ℂ×ℝ=>‖v.1‖+|v.2|):=continuous_fst.norm.add continuous_snd.abs
  obtain ⟨R,bound⟩:=ck.exists_bound_of_continuousOn cc.continuousOn
  apply (emb.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) R)).of_isClosed_subset (ck.isClosed.preimage qc)
  intro q hq
  have big:=bound (Q q) hq
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))] at big
  apply mem_closedBall_zero_iff.mpr
  calc ‖X q‖=‖concentrationPlaneInclusion mu (P (X q))+inner ℝ (X q) m • m‖:=congrArg norm (split (X q)).symm
       _≤‖P (X q)‖+|inner ℝ (X q) m|:=(norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,norm_smul,Real.norm_eq_abs,mu,mul_one])
       _≤R:=big

/-- The original physical single-sheet components carry genuine zero
neighborhoods for every raised cutoff, directly at all missing projected
points of either the planar or logarithmic chart. -/
theorem the_actual_far_graphs_of_nonprincipal_height_components_have_genuine_zero_neighborhoods_for_each_raised_floor_at_every_missing_planar_or_logarithmic_projection_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let H:=fun q:s.carrier=>inner ℝ (X q) m
    ∃o:s.carrier,c<H o ∧ ∃R>0,∀T≥R,∀p:s.carrier,c<H p → T<‖P p‖ → p∉connectedComponentIn {w:s.carrier|c<H w} o →
    let C:=connectedComponentIn {w:s.carrier|c<H w ∧ T<‖P w‖} p
    IsOpen C ∧ IsOpenEmbedding (fun q:C=>P q.val) ∧
    ∀d>c,(∀z:ℂ,T<‖z‖ → z∉P '' C → ∀ᶠ w in 𝓝 z,∀q∈C,P q=w → H q≤d) ∧
      (∀z:ℂ,T<‖exp z‖ → exp z∉P '' C → ∀ᶠ w in 𝓝 z,∀q∈C,P q=exp w → H q≤d):=by
  classical
  intro X P H
  obtain ⟨o,above,thin,R,rp,graphs⟩:=beyond_one_physical_cylinder_each_connected_far_part_of_every_nonprincipal_original_height_superlevel_component_is_openly_embedded_by_its_true_horizontal_projection s normal mu fixed c
  obtain ⟨B,bp,fit⟩:=thin 1 zero_lt_one
  refine ⟨o,above,max R B,rp.trans_le (le_max_left ..),?_⟩
  intro T tt p ph pf secondary C
  obtain ⟨oc,embedding⟩:=graphs T ((le_max_left ..).trans tt) p ph pf secondary
  refine ⟨oc,embedding,?_⟩
  intro d cd
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have pc:Continuous P:=(concentrationPlaneProjection mu).continuous.comp emb.continuous
  let U:Set ℂ:={w:ℂ|T<‖w‖}
  let S:Set s.carrier:={q:s.carrier|c<H q}
  let V:Set s.carrier:={q:s.carrier|P q∈U ∧ c<H q}
  have same:C=connectedComponentIn V p:=congrArg (fun Z=>connectedComponentIn Z p) (Set.ext fun q=>and_comm)
  have slim(q:s.carrier)(qc:q∈C):|H q|<‖P q‖:=by
    have qv:=connectedComponentIn_subset V p (same ▸ qc)
    have cp:q∈connectedComponentIn S p:=connectedComponentIn_mono p (show V⊆S from fun _ h=>h.2) (same ▸ qc)
    have away:q∉connectedComponentIn S o:=by
      intro oo
      have ee:connectedComponentIn S o=connectedComponentIn S p:=(connectedComponentIn_eq oo).trans (connectedComponentIn_eq cp).symm
      exact secondary (ee ▸ mem_connectedComponentIn (show p∈S from ph))
    simpa only [one_mul] using fit q (((le_max_right ..).trans tt).trans (show T<‖P q‖ from qv.1).le) qv.2 away
  have wall:=above_a_raised_height_floor_a_true_original_component_has_no_projected_accumulation_at_any_missing_interior_point_of_its_projection P H pc (on_any_original_material_in_a_unit_plane_frame_the_joint_physical_horizontal_projection_and_true_height_form_a_proper_map s mu) (U:=U) c d cd p ⟨pf,ph⟩
  have cap(z:ℂ)(_hz:z∈U):∃R>0,∃T':ℝ,∀q∈connectedComponentIn V p,P q∈ball z R → H q≤T':=by
    refine ⟨1,zero_lt_one,‖z‖+1,?_⟩
    intro q qc close
    have n:‖P q‖≤dist (P q) z+‖z‖:=by simpa only [dist_zero_right] using dist_triangle (P q) z 0
    exact (le_abs_self _).trans ((slim q (same.symm ▸ qc)).le.trans (by linarith only [n,(show dist (P q) z<1 from close)]))
  have physical(z:ℂ)(far:T<‖z‖)(miss:z∉P '' C):∀ᶠ w in 𝓝 z,∀q∈C,P q=w → H q≤d:=by
    rw [same] at miss ⊢
    exact wall cap z far miss
  exact ⟨physical,fun z far miss=>continuous_exp.continuousAt.eventually (physical (exp z) far miss)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_original_material_in_a_unit_plane_frame_the_joint_physical_horizontal_projection_and_true_height_form_a_proper_map
#print axioms TwoAxisHelicoid.Paper.the_actual_far_graphs_of_nonprincipal_height_components_have_genuine_zero_neighborhoods_for_each_raised_floor_at_every_missing_planar_or_logarithmic_projection_point
