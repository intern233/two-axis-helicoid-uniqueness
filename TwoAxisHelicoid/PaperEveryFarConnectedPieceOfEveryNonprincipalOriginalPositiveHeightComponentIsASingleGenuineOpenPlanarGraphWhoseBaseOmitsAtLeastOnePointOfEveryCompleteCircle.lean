import TwoAxisHelicoid.PaperAtEverySufficientlyLargeOriginalRadiusNoContinuousMaterialSectionOfTheWholeProjectedCircleCanStayInsideOneUniformlyThinFixedEquatorialCone
import TwoAxisHelicoid.PaperOutsideOneFixedPhysicalCylinderEachFarConnectedPartOfEveryNonprincipalOriginalHeightSuperlevelComponentIsAGenuineSingleSheetEmbeddedOverAnOpenPlanarDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem each_far_piece_of_each_secondary_original_superlevel_component_is_a_single_true_graph_above_an_open_plane_domain_omitting_at_least_one_point_of_every_concentric_circle
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let f:=concentrationPlaneProjection mu ∘ X
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    ∃o:s.carrier,c<H o ∧ (∀ε>0,∃B>0,∀q:s.carrier,B≤‖f q‖→c<H q→q∉connectedComponentIn {w:s.carrier|c<H w} o→|H q|<ε*‖f q‖) ∧
    ∃R>0,∀T≥R,∀p:s.carrier,c<H p→T<‖f p‖→p∉connectedComponentIn {w:s.carrier|c<H w} o→
    let C:=connectedComponentIn {w:s.carrier|c<H w ∧ T<‖f w‖} p
    let P:=fun q:C=>f q.val
    IsOpen C ∧ IsOpenEmbedding P ∧ ∀r>T, ∃θ:OrientationCircle,r • orientationRay θ∉range P:=by
  classical
  intro X f H
  obtain ⟨o,up,thin,R,rp,graph⟩:=beyond_one_physical_cylinder_each_connected_far_part_of_every_nonprincipal_original_height_superlevel_component_is_openly_embedded_by_its_true_horizontal_projection s normal mu fixed c
  obtain ⟨ε,ep,Q,qp,forbid⟩:=at_every_sufficiently_large_physical_radius_the_whole_projected_circle_admits_no_continuous_section_in_the_actual_original_surface_staying_inside_a_fixed_thin_equatorial_cone s normal mu fixed
  obtain ⟨B,bp,bound⟩:=thin ε ep
  refine ⟨o,up,thin,max R (max Q B),rp.trans_le (le_max_left ..),?_⟩
  intro T far p pos out secondary C P
  obtain ⟨co,emb⟩:=graph T ((le_max_left ..).trans far) p pos out secondary
  refine ⟨co,emb,?_⟩
  intro r tr
  have rQ:Q≤r:=(le_max_left Q B).trans ((le_max_right ..).trans (far.trans tr.le))
  have rB:B≤r:=(le_max_right Q B).trans ((le_max_right ..).trans (far.trans tr.le))
  by_contra! all
  let D:=range P
  let Z:OrientationCircle→D:=fun t=>⟨r • orientationRay t,all t⟩
  have cont:Continuous Z:=(orientationRay_continuous.const_smul r).subtype_mk _
  let e:C≃ₜD:=emb.isEmbedding.toHomeomorph
  let u:C(OrientationCircle,s.carrier):=⟨fun t=>(e.symm (Z t)).val,continuous_subtype_val.comp (e.symm.continuous.comp cont)⟩
  apply forbid r rQ u
  intro θ
  have frame:f (u θ)=r • orientationRay θ:=congrArg Subtype.val (e.apply_symm_apply (Z θ))
  have radius:‖f (u θ)‖=r:=by rw [frame,norm_smul,Real.norm_of_nonneg (qp.le.trans rQ),orientationRay_norm,mul_one]
  have inside:u θ∈C:=(e.symm (Z θ)).property
  have side:=connectedComponentIn_subset _ _ inside
  let U:={v:s.carrier|c<H v}
  have related:u θ∈connectedComponentIn U p:=connectedComponentIn_mono p (show {w:s.carrier|c<H w ∧ T<‖f w‖}⊆U from fun _ h=>h.1) inside
  have outside:u θ∉connectedComponentIn U o:=by
    intro hit
    have eq:connectedComponentIn U o=connectedComponentIn U p:=(connectedComponentIn_eq hit).trans (connectedComponentIn_eq related).symm
    exact secondary (eq ▸ mem_connectedComponentIn pos)
  have near:=bound (u θ) (radius ▸ rB) side.1 outside
  refine ⟨frame,?_⟩
  change |H (u θ)|≤ε*r
  apply le_of_lt
  change |H (u θ)|<ε*‖f (u θ)‖ at near
  rwa [radius] at near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_far_piece_of_each_secondary_original_superlevel_component_is_a_single_true_graph_above_an_open_plane_domain_omitting_at_least_one_point_of_every_concentric_circle
