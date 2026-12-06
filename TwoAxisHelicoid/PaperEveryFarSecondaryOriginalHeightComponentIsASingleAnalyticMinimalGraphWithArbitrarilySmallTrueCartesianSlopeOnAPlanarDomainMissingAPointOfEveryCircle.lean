import TwoAxisHelicoid.PaperEveryFarConnectedPieceOfEveryNonprincipalOriginalPositiveHeightComponentIsASingleGenuineOpenPlanarGraphWhoseBaseOmitsAtLeastOnePointOfEveryCompleteCircle
import TwoAxisHelicoid.PaperTheActualSignedHeightOfEveryOpenlyProjectedTransverseOriginalSheetSatisfiesTheAnalyticCartesianMinimalGraphEquationWithExactMaterialSlopeForAnyExtensionOffItsTrueDomain
import TwoAxisHelicoid.PaperAllOriginalMaterialInOneFixedUnscaledEquatorialConeHasArbitrarilySmallPhysicalPolarNormalErrorAndRadiusWeightedCurvatureOutsideOneUniformCylinder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff

/-- The same true secondary-sheet height can be extended arbitrarily off
its domain. On the domain all its jets are the actual minimal graph jets
and the measured material normal controls the physical Cartesian slope. -/
theorem all_far_secondary_components_of_one_original_height_superlevel_are_single_analytic_minimal_graphs_of_arbitrarily_small_actual_cartesian_slope_on_open_domains_with_a_hole_on_every_circle
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let F:=fun v:s.carrier=>P (X v)
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    ∃o:s.carrier,c<H o ∧ (∀ε>0,∃B>0,∀q:s.carrier,B≤‖F q‖→c<H q→q∉connectedComponentIn {w:s.carrier|c<H w} o→|H q|<ε*‖F q‖) ∧
    ∀τ>0,∃R>0,∀T≥R,∀p:s.carrier,c<H p→T<‖F p‖→p∉connectedComponentIn {w:s.carrier|c<H w} o→
    let C:=connectedComponentIn {w:s.carrier|c<H w ∧ T<‖F w‖} p
    let f:=fun q:C=>F q.val
    IsOpen C ∧ IsOpenEmbedding f ∧ (∀r>T,∃θ:OrientationCircle,r • orientationRay θ∉range f) ∧
      ∀u:ℂ→ℝ,(∀q:C,u (f q)=H q.val-c) → ∀q:C,AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧
      ‖utsMgGrad u (f q)‖≤τ ∧ P (N (X q.val))= -(inner ℝ (N (X q.val)) m) • utsMgGrad u (f q):=by
  intro X P F H
  obtain ⟨o,ho,thin,R,rp,graph⟩:=each_far_piece_of_each_secondary_original_superlevel_component_is_a_single_true_graph_above_an_open_plane_domain_omitting_at_least_one_point_of_every_concentric_circle s normal mu fixed c
  obtain ⟨η,ηp,atFar⟩:=in_one_fixed_physical_equatorial_cone_of_the_original_surface_the_material_polar_normal_error_and_radius_weighted_curvature_simultaneously_tend_uniformly_to_zero s normal mu fixed
  obtain ⟨B,bp,band⟩:=thin η ηp
  refine ⟨o,ho,thin,?_⟩
  intro τ tp
  let ε:=min (τ/4) (1/8)
  have ep:0<ε:=lt_min (by positivity) (by norm_num)
  have es:ε≤1/8:=min_le_right .. 
  obtain ⟨S,sp,read⟩:=atFar ε ep
  refine ⟨max R (max B S),rp.trans_le (le_max_left ..),?_⟩
  intro T far p up out sec C f
  obtain ⟨co,emb,miss⟩:=graph T ((le_max_left ..).trans far) p up out sec
  let U:={v:s.carrier|c<H v}
  have poles(q:C):‖N (X q.val)-m‖≤ε ∨ ‖N (X q.val)+m‖≤ε:=by
    have raw:c<H q.val ∧ T<‖F q.val‖:=connectedComponentIn_subset {w:s.carrier|c<H w ∧ T<‖F w‖} p q.property
    have related:q.val∈connectedComponentIn U p:=connectedComponentIn_mono p (show {w:s.carrier|c<H w ∧ T<‖F w‖}⊆U from fun _ h=>h.1) q.property
    have non:q.val∉connectedComponentIn U o:=by
      intro hit
      have eq:connectedComponentIn U o=connectedComponentIn U p:=(connectedComponentIn_eq hit).trans (connectedComponentIn_eq related).symm
      exact sec (eq ▸ mem_connectedComponentIn up)
    have lower:(max B S)≤‖F q.val‖:=(le_max_right ..).trans (far.trans raw.2.le)
    have small:=band q.val ((le_max_left ..).trans lower) raw.1 non
    exact (read q.val ((le_max_right ..).trans lower) small.le).2.imp LT.lt.le LT.lt.le
  have near(q:C):1-ε≤|inner ℝ (N (X q.val)) m| ∧ ‖P (N (X q.val))‖≤ε:=
    near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu (poles q)
  have tr(q:C):inner ℝ (N (X q.val)) m≠0:=abs_pos.mp (lt_of_lt_of_le (by linarith only [es]) (near q).1)
  refine ⟨co,emb,miss,?_⟩
  intro u values q
  obtain ⟨ana,eq,geom⟩:=the_original_material_height_minus_any_real_floor_of_a_transversely_openly_projected_sheet_has_analytic_cartesian_minimal_equation_and_exact_measured_normal_on_its_true_domain s normal mu C u c emb tr values q
  change P (N (X q.val))= -(inner ℝ (N (X q.val)) m) • utsMgGrad u (f q) at geom
  refine ⟨ana,eq,?_,geom⟩
  have exactNorm:=congrArg norm geom
  rw [norm_smul,Real.norm_eq_abs,abs_neg] at exactNorm
  have paid:|inner ℝ (N (X q.val)) m| * ‖utsMgGrad u (f q)‖≤ε:=exactNorm ▸ (near q).2
  have half:(1/2:ℝ)≤|inner ℝ (N (X q.val)) m|:=by linarith only [es,(near q).1]
  have bound:=mul_le_mul_of_nonneg_right half (norm_nonneg (utsMgGrad u (f q)))
  linarith only [bound,paid,min_le_left (τ/4) (1/8:ℝ),tp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_far_secondary_components_of_one_original_height_superlevel_are_single_analytic_minimal_graphs_of_arbitrarily_small_actual_cartesian_slope_on_open_domains_with_a_hole_on_every_circle
