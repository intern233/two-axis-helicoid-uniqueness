import TwoAxisHelicoid.PaperOneGenuineIntermediateZoomAtEveryNonzeroFirstMergerColumnRetainsAllIdealAnglesWithUnboundedExactFiberMultiplicityThroughoutItsEntirePuncturedCentralPlane
import TwoAxisHelicoid.PaperAllRectifiableOriginalPathsOfBoundedSecondaryLengthAvoidingTheActualCurvatureConcentrationsOfAnyOffOriginIntermediateZoomRetainTheirIdealAngle
import TwoAxisHelicoid.PaperInEverySecondaryZoomNearANonzeroOriginalFirstMergerFlatLevelTheEntireTrueCurvatureSingularSetIsOneProperClosedBilipschitzGraphOverItsTrueNormalHeights
import TwoAxisHelicoid.PaperEveryOpenIdealAngleWindowOfAnOriginalFiniteModulusCollarHasArbitrarilyManyUniformlySeparatedActualIdealMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal ENNReal unitInterval
/-- Unlike arbitrarily high fiber counts alone, these points occupy pairwise different connected components of the same actual spatial ball. The window and the desired number of components are chosen after fixing both the secondary scale and the regular ball. -/
theorem FirstMergerRawBlowdown.one_genuine_secondary_zoom_has_arbitrarily_many_actual_ball_components_marked_in_every_ideal_window_on_each_punctured_central_fiber
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w m=0):
    let J:=concentrationPlaneInclusion flat.1
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
      (0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ) ∧
      ∀z:ℂ,z≠0→∃D₀>0,∀ρ>0,ρ≤D₀→∀ε>0,∀v:RoundEndIdealCircle r₀,∀V∈𝓝 (v:ℂ),∀n:ℕ,∀ᶠ i in (D.l:Filter ℕ),
        let Z:=fun q:s.carrier=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-w)
        ∃p:Fin n→s.carrier,(∀k,∃b:ℝ,|b|<ε ∧ Z (p k)=J z+b • m ∧ dist (Z (p k)) (J z)<ρ ∧
          j (p k)∈d.source ∧ d (j (p k))∈V) ∧
          Pairwise (fun k h=>p h∉connectedComponentIn (Z ⁻¹' ball (J z) (2*ρ)) (p k)):=by
  classical
  intro J
  obtain ⟨t,tp,tz,az,sing,fibers⟩:=D.some_intermediate_zoom_of_each_true_nonzero_column_has_a_genuine_central_curvature_concentration_and_unbounded_exact_fiber_multiplicity_for_all_ideal_marks_throughout_the_punctured_plane normal hS j jp d rpos rR ad target cofinal core lim flat nz ws level
  refine ⟨t,tp,tz,az,sing,?_⟩
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have inject:= (graph D nz level flat normal (t:=t) (o:=fun _=>w) (Eventually.of_forall tp) tz tendsto_const_nhds).2.2.1
  intro z zn
  have nzJ:J z≠0:=by
    intro e;apply zn
    apply norm_eq_zero.mp
    rw [←(concentrationPlaneProjection_properties flat.1).2.2.2 z,show concentrationPlaneInclusion flat.1 z=0 from e,norm_zero]
  have normalJ:inner ℝ (J z) m=0:=(normalReferencePlane_mem _ _).mp ((normalReferencePlaneCoordinates flat.1) z).property
  have reg:J z∉ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ):=by
    intro bad
    exact nzJ (inject bad sing (normalJ.trans (inner_zero_left _).symm))
  obtain ⟨D₀,Dp,small⟩:=all_regular_secondary_ball_components_at_an_off_origin_primary_core_retain_their_original_ideal_angle s rfl j jp normal hS d ad core rpos target lim D.l a t (fun _=>w) D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz tendsto_const_nhds reg
  refine ⟨D₀,Dp,?_⟩
  intro ρ ρp room ε ep v V withinV n
  obtain ⟨η,ηp,inV⟩:=Metric.mem_nhds_iff.mp withinV
  obtain ⟨u,δ,δp,near,apart⟩:=every_positive_round_end_ideal_window_contains_arbitrarily_large_finite_strictly_separated_families rpos v (half_pos ηp) n
  let ξ:=min δ (η/2)
  have ξp:0<ξ:=lt_min δp (half_pos ηp)
  let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-w)
  filter_upwards [small ρ ρp room δ δp,fibers ‖z‖ (norm_pos_iff.mpr zn) ‖z‖ (min ε ρ) (lt_min ep ρp) ξ ξp 1] with i osc all
  have seed(k:Fin n):∃b:ℝ,∃p:s.carrier,|b| < min ε ρ ∧ Z i p=J z+b • m ∧ j p∈d.source ∧ dist (d (j p)) (u k:ℂ)<ξ:=by
    obtain ⟨F,order,fit⟩:=all z le_rfl le_rfl (u k)
    obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<F.card by omega)
    obtain ⟨sz,p,eq,src,ang⟩:=fit b hb
    exact ⟨b,p,sz,eq,src,ang⟩
  choose b p size pos source lab using seed
  have here(k:Fin n):dist (Z i (p k)) (J z)<ρ:=by
    rw [pos,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,flat.1,mul_one]
    exact (size k).trans_le (min_le_right _ _)
  refine ⟨p,fun k=>⟨b k,(size k).trans_le (min_le_left _ _),pos k,here k,source k,inV (mem_ball.mpr ?_)⟩,?_⟩
  · exact (dist_triangle (d (j (p k))) (u k:ℂ) (v:ℂ)).trans_lt (by linarith only [(lab k).trans_le (min_le_right _ _),near k])
  · intro k h kh mem
    have hold:dist (d (j (p h))) (d (j (p k)))<δ:=(osc (p k) (here k) (p h) mem).2
    have triangle:=dist_triangle (u h:ℂ) (d (j (p h))) (u k:ℂ)
    have triangle':=dist_triangle (d (j (p h))) (d (j (p k))) (u k:ℂ)
    rw [dist_comm (u h:ℂ) (d (j (p h)))] at triangle
    linarith only [triangle,triangle',hold,(lab k).trans_le (min_le_left _ _),(lab h).trans_le (min_le_left _ _),apart h k kh.symm,δp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_genuine_secondary_zoom_has_arbitrarily_many_actual_ball_components_marked_in_every_ideal_window_on_each_punctured_central_fiber
