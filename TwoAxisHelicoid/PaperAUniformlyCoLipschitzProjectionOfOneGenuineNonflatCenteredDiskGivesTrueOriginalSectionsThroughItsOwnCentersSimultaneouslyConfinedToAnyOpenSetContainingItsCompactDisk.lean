import TwoAxisHelicoid.PaperTheTrueApproximantsOfEveryFlatTranslatedOriginalLimitDiskHaveUniformlyLowSingleValuedProjectedMaterialSectionsThroughTheirOwnExactCenters
import Mathlib.Topology.MetricSpace.Thickening
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Lower projected chord estimates are enough to continue the actual
index-matched sections through their prescribed marks. Any open spatial
restriction that holds on the entire compact limit disk persists on all
of these sections. -/
theorem CenteredOriginalLimitDisk.one_true_disk_with_a_lower_projected_chord_bound_supplies_original_sections_in_every_open_spatial_neighborhood_of_its_closed_subdisk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){n:E3}(un:‖n‖=1){r c:ℝ}(rp:0<r)(small:r<Q.radius)(cp:0<c)(U:Set E3)(op:IsOpen U):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    let P:=concentrationPlaneProjection un
    let X:=coordinateToEuclidean ∘ Q.position
    (∀u∈closedBall (0:ℂ) r,X u∈U) →
    (∀u∈closedBall (0:ℂ) r,∀v∈closedBall (0:ℂ) r,c*dist u v≤dist (P (X u)) (P (X v))) →
    ∀ᶠ i in (l:Filter ℕ),∃g:ℂ→s.carrier,
      let z₀:=P (Z i (Q.parameter i 0))
      ContinuousOn g (ball z₀ ((c/2)*r)) ∧ g z₀=Q.parameter i 0 ∧
      ∀z∈ball z₀ ((c/2)*r),P (Z i (g z))=z ∧ Z i (g z)∈U := by
  intro Y Z P X inU lo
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
  have inv:=a_common_index_c_one_limit_with_a_lower_planar_chord_bound_supplies_uniform_projected_inverse_disks F A rp cp
    (fun i z hz=>(df i z (dom hz)).differentiableAt) (fun z hz=>(da z (dom hz)).differentiableAt)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) r)).mp (allJet.mono dom)) lo
  have ct:ContinuousOn X (closedBall 0 r):=(coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono dom
  obtain ⟨ε,ep,inside⟩:=((isCompact_closedBall 0 r).image_of_continuousOn ct).exists_thickening_subset_open op (image_subset_iff.mpr inU)
  have cv:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) r)).mp
    ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono dom)
  filter_upwards [inv,Metric.tendstoUniformlyOn_iff.mp cv ε ep] with i ⟨g,cg,g0,law⟩ close
  have cont:ContinuousOn (Q.parameter i) (ball 0 Q.radius):=by
    apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding.continuousOn_iff.mpr
    exact fun z hz=>(Q.differentiable i z hz).continuousAt.continuousWithinAt
  refine ⟨Q.parameter i ∘ g,cont.comp cg (fun z hz=>dom (ball_subset_closedBall (law z hz).1)),congrArg (Q.parameter i) g0,?_⟩
  intro z hz
  obtain ⟨u,get⟩:=law z hz
  refine ⟨get,inside (mem_thickening_iff.mpr ⟨X (g z),mem_image_of_mem _ (ball_subset_closedBall u),?_⟩)⟩
  exact (dist_comm _ _).trans_lt (close _ (ball_subset_closedBall u))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.one_true_disk_with_a_lower_projected_chord_bound_supplies_original_sections_in_every_open_spatial_neighborhood_of_its_closed_subdisk
