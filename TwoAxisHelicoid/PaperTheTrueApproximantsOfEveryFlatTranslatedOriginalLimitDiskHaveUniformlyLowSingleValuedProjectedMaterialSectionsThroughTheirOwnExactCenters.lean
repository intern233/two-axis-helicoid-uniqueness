import TwoAxisHelicoid.PaperUniformFirstDerivativeConvergenceToAFlatBilipschitzDiskProducesPhysicalInverseSectionsOverOneFixedProjectionRadiusThroughTheExactOriginalCenters
import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

theorem orthogonal_complex_projection_preserves_distances_between_points_of_the_same_physical_height
    {n:E3}(un:‖n‖=1)(u v:E3)(height:inner ℝ n u=inner ℝ n v):
    dist (concentrationPlaneProjection un u) (concentrationPlaneProjection un v)=dist u v := by
  let P:=concentrationPlaneProjection un
  let J:=concentrationPlaneInclusion un
  have per:inner ℝ (u-v) n=0:=by rw [real_inner_comm n (u-v),inner_sub_right,height,sub_self]
  have eq:J (P (u-v))=u-v:=plane_projection_and_height_separate_points un ((concentrationPlaneProjection_properties un).1 _)
    (((normalReferencePlane_mem n _).mp (normalReferencePlaneCoordinates un (P (u-v))).property).trans per.symm)
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact ((concentrationPlaneProjection_properties un).2.2.2 _).symm.trans (congrArg norm eq)

/-- The projection of each real material chart has a continuous inverse
of geometrically determined radius. Its height tends uniformly to the
target plane and its center is exactly the original marked point. -/
theorem CenteredOriginalLimitDisk.a_flat_limit_disk_with_uniform_chords_has_eventual_true_projected_material_sections_of_exact_radius_and_vanishing_height
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){n:E3}(un:‖n‖=1){r c h:ℝ}(rp:0<r)(small:r<Q.radius)(cp:0<c)
    (flat:∀z∈ball (0:ℂ) Q.radius,inner ℝ n (coordinateToEuclidean (Q.position z))=h)
    (chord:∀u∈closedBall (0:ℂ) r,∀v∈closedBall (0:ℂ) r,
      c*dist u v≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    let P:=concentrationPlaneProjection un
    ∀ε>0,∀ᶠ i in (l:Filter ℕ),∃g:ℂ→s.carrier,
      let z₀:=P (Z i (Q.parameter i 0))
      ContinuousOn g (ball z₀ ((c/2)*r)) ∧ g z₀=Q.parameter i 0 ∧
      ∀z∈ball z₀ ((c/2)*r),P (Z i (g z))=z ∧ |inner ℝ n (Z i (g z))-h|<ε := by
  intro Y Z P ε ep
  let D:=P.comp coordinateToEuclidean
  let F:=fun i=>D ∘ (Y i ∘ Q.parameter i)
  let A:=D ∘ Q.position
  let W:=(ContinuousLinearMap.compL ℝ ℂ (Fin 3→ℝ) ℂ) D
  have dom:=closedBall_subset_ball (x:=(0:ℂ)) small
  have df(i:ℕ)(z:ℂ)(hz:z∈ball (0:ℂ) Q.radius):HasFDerivAt (F i) (W (fderiv ℝ (Y i ∘ Q.parameter i) z)) z:=
    D.hasFDerivAt.comp z (Q.differentiable i z hz).hasFDerivAt
  have da(z:ℂ)(hz:z∈ball (0:ℂ) Q.radius):HasFDerivAt A (W (fderiv ℝ Q.position z)) z:=
    D.hasFDerivAt.comp z (Q.analytic z hz).differentiableAt.hasFDerivAt
  have allJet:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (F i)) (fderiv ℝ A) (l:Filter ℕ) (ball 0 Q.radius):=by
    apply ((W.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.derivatives).congr_inseparable ?_).congr_right
      (fun z hz=>(da z hz).fderiv.symm)
    exact .of_forall fun i z hz=>Inseparable.of_eq (df i z hz).fderiv.symm
  have lower(u:ℂ)(hu:u∈closedBall (0:ℂ) r)(v:ℂ)(hv:v∈closedBall (0:ℂ) r):c*dist u v≤dist (A u) (A v):=by
    exact (chord u hu v hv).trans_eq (orthogonal_complex_projection_preserves_distances_between_points_of_the_same_physical_height un _ _ ((flat u (dom hu)).trans (flat v (dom hv)).symm)).symm
  have inv:=a_common_index_c_one_limit_with_a_lower_planar_chord_bound_supplies_uniform_projected_inverse_disks F A rp cp
    (fun i z hz=>(df i z (dom hz)).differentiableAt) (fun z hz=>(da z (dom hz)).differentiableAt)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) r)).mp (allJet.mono dom)) lower
  let T:=(innerSL ℝ n).comp coordinateToEuclidean
  have hu:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) r)).mp
    ((T.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono dom)
  filter_upwards [inv,Metric.tendstoUniformlyOn_iff.mp hu ε ep] with i ⟨g,cg,g0,law⟩ low
  have cont:ContinuousOn (Q.parameter i) (ball 0 Q.radius):=by
    apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding.continuousOn_iff.mpr
    exact fun z hz=>(Q.differentiable i z hz).continuousAt.continuousWithinAt
  refine ⟨Q.parameter i ∘ g,cont.comp cg (fun z hz=>dom (ball_subset_closedBall (law z hz).1)),congrArg (Q.parameter i) g0,?_⟩
  intro z hz
  obtain ⟨inside,get⟩:=law z hz
  refine ⟨get,?_⟩
  have d:=low (g z) (ball_subset_closedBall inside)
  change dist (inner ℝ n (coordinateToEuclidean (Q.position (g z)))) (inner ℝ n (Z i (Q.parameter i (g z))))<ε at d
  rw [flat _ (dom (ball_subset_closedBall inside)),dist_comm,Real.dist_eq] at d
  exact d

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.a_flat_limit_disk_with_uniform_chords_has_eventual_true_projected_material_sections_of_exact_radius_and_vanishing_height
