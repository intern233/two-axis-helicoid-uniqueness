import TwoAxisHelicoid.PaperTheActualMeasuredHeightMinusItsFloorOnAnyOneOpenlyProjectedFarSecondaryComponentWithBoundedVerticalFibersHasAGenuineContinuousNonnegativePlanarZeroExtensionOnTheWholeExterior
import TwoAxisHelicoid.PaperTheContinuousZeroExtensionOfEachGenuineSecondaryOriginalPhysicalHeightGraphWhoseProjectedDomainMissesOnePointOfEachCircleHasUniformFourthRootAmplitudeRegardlessOfItsNumberOfBoundaryCrossings
import TwoAxisHelicoid.PaperEveryFarSecondaryOriginalHeightComponentIsASingleAnalyticMinimalGraphWithArbitrarilySmallTrueCartesianSlopeOnAPlanarDomainMissingAPointOfEveryCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem all_far_secondary_original_superlevel_pieces_are_genuine_single_analytic_minimal_graphs_whose_true_unraised_height_above_the_floor_extends_continuously_by_zero_to_the_entire_exterior_with_uniform_fourth_root_growth
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let F:=P ∘ X
    let H(q:s.carrier):=inner ℝ (X q) m
    ∃o:s.carrier,c<H o ∧ (∀ε>0,∃B>0,∀q:s.carrier,B≤‖F q‖→c<H q→q∉connectedComponentIn {w:s.carrier|c<H w} o→|H q|<ε*‖F q‖) ∧
    ∃M>0,∀τ>0,∃B>0,∀T≥B,∀p:s.carrier,c<H p→T<‖F p‖→p∉connectedComponentIn {w:s.carrier|c<H w} o→
    let C:=connectedComponentIn {q:s.carrier|c<H q ∧ T<‖F q‖} p
    let f(q:C):=F q.val
    IsOpen C ∧ IsOpenEmbedding f ∧ (∀r>T,∃θ:OrientationCircle,r • orientationRay θ∉range f) ∧
    ∃u:ℂ→ℝ,ContinuousOn u {z|T<‖z‖} ∧ (∀q:C,u (f q)=H q.val-c) ∧ (∀z∉range f,u z=0) ∧
      (∀z,0≤u z) ∧ (∀z,0<u z↔z∈range f) ∧
      (∀q:C,AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧ ‖utsMgGrad u (f q)‖≤τ ∧ utsMgGrad u (f q)=cartesianSlopeFromPhysicalNormal mu (N (X q.val))) ∧
      ∀z:ℂ,T<‖z‖→u z≤M*‖z‖^(1/4:ℝ):=by
  intro X P F H
  obtain ⟨d,dp,B,Bp,M,Mp,amp⟩:=every_continuous_zero_extended_original_material_height_on_a_far_circle_that_misses_one_point_of_its_positive_domain_obeys_a_uniform_fourth_root_bound_from_its_true_positive_material_slope_on_that_circle_alone s normal mu fixed c
  obtain ⟨o,ou,thin,graph⟩:=all_far_secondary_components_of_one_original_height_superlevel_are_single_analytic_minimal_graphs_of_arbitrarily_small_actual_cartesian_slope_on_open_domains_with_a_hole_on_every_circle s normal mu fixed c
  obtain ⟨S,_,low⟩:=thin d dp
  refine ⟨o,ou,thin,M,Mp,?_⟩
  intro τ τp
  obtain ⟨K,_,go⟩:=graph τ τp
  refine ⟨max B (max S K),Bp.trans_le (le_max_left ..),?_⟩
  intro T cut p above far outside C f
  have tB:B≤T:=(le_max_left ..).trans cut
  have tS:S≤T:=((le_max_left ..).trans (le_max_right ..)).trans cut
  have tK:K≤T:=((le_max_right ..).trans (le_max_right ..)).trans cut
  obtain ⟨co,emb,miss,analytic⟩:=go T tK p above far outside
  have cone(q:s.carrier)(qc:q∈C):|H q|≤d*‖F q‖:=by
    have qs:c<H q ∧ T<‖F q‖:=connectedComponentIn_subset {w:s.carrier|c<H w ∧ T<‖F w‖} p qc
    let U:={w:s.carrier|c<H w}
    have related:q∈connectedComponentIn U p:=connectedComponentIn_mono p (show {w:s.carrier|c<H w ∧ T<‖F w‖}⊆U from fun _ h=>h.1) qc
    have neq:q∉connectedComponentIn U o:=by
      intro hit
      have eq:connectedComponentIn U o=connectedComponentIn U p:=(connectedComponentIn_eq hit).trans (connectedComponentIn_eq related).symm
      exact outside (eq ▸ mem_connectedComponentIn above)
    exact (low q (tS.trans qs.2.le) qs.1 neq).le
  have cap(z:ℂ)(_ht:T<‖z‖):∃B:ℝ,∀q∈C,dist (F q) z<1→H q≤B:=by
    refine ⟨d*(‖z‖+1),?_⟩
    intro q qc near
    have len:‖F q‖≤‖z‖+1:=by
      have tri:=dist_triangle (F q) z 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [tri,near]
    exact (le_abs_self _).trans ((cone q qc).trans (mul_le_mul_of_nonneg_left len dp.le))
  obtain ⟨u,cu,read,zero,nn,positive⟩:=the_true_unraised_height_difference_of_any_openly_projected_far_original_superlevel_component_with_locally_bounded_physical_material_heights_extends_by_zero_continuously_across_every_missing_fiber_of_the_whole_exterior s mu c T p above far emb cap
  have jet(q:C):AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧ ‖utsMgGrad u (f q)‖≤τ ∧ utsMgGrad u (f q)=cartesianSlopeFromPhysicalNormal mu (N (X q.val)):=by
    obtain ⟨an,mn,sl,law⟩:=analytic u read q
    change P (N (X q.val))= -(inner ℝ (N (X q.val)) m) • utsMgGrad u (f q) at law
    have vert:inner ℝ (N (X q.val)) m≠0:=by
      intro bad
      have proj:P (N (X q.val))=0:=by simpa only [bad,neg_zero,zero_smul] using law
      have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 (N (X q.val))
      change concentrationPlaneInclusion mu (P (N (X q.val)))+inner ℝ (N (X q.val)) m • m=N (X q.val) at dec
      rw [proj,bad,map_zero,zero_smul,add_zero] at dec
      have unit:‖N (X q.val)‖=1:=normal.unit _ (mem_range_self q.val)
      rw [←dec,norm_zero] at unit;norm_num at unit
    exact ⟨an,mn,sl,(the_fixed_frame_normal_slope_identity_recovers_the_cartesian_gradient_from_either_orientation mu vert law).symm⟩
  refine ⟨co,emb,miss,u,cu,read,zero,nn,positive,jet,?_⟩
  intro z zz
  let r:=‖z‖
  have rp:0<r:=Bp.trans (tB.trans_lt zz)
  have within:sphere (0:ℂ) r⊆{w|T<‖w‖}:=by intro w hw;change T<‖w‖;rw [mem_sphere_zero_iff_norm.mp hw];exact zz
  obtain ⟨θ,no⟩:=miss r zz
  have dz:∃w:ℂ,‖w‖=r ∧ u w=0:=⟨r • orientationRay θ,by rw [norm_smul,Real.norm_of_nonneg rp.le,orientationRay_norm,mul_one],zero _ no⟩
  apply amp r (tB.trans_lt zz) u (cu.mono within) (fun w _=>nn w) dz _ z rfl
  intro w hw pos
  obtain ⟨q,rfl⟩:=(positive w).mp pos
  have now:=jet q
  refine ⟨now.1.differentiableAt,q.val,rfl,read q,?_,now.2.2.2⟩
  have small:=cone q.val q.property
  change ‖F q.val‖=r at hw
  rwa [hw] at small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_far_secondary_original_superlevel_pieces_are_genuine_single_analytic_minimal_graphs_whose_true_unraised_height_above_the_floor_extends_continuously_by_zero_to_the_entire_exterior_with_uniform_fourth_root_growth
