import TwoAxisHelicoid.PaperLipschitzLiftsOfConvergentTrueMaterialChartsGiveOpenParametersForTheSameLocallyUniformGeodesicPlaneLimit
import TwoAxisHelicoid.PaperEveryMarkedPointOfASpatiallyCurvatureBoundedOriginalZoomHasAnActualCommonIndexConformalMinimalDiskWithUniformPhysicalChords
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- Every parameter mark on the entire geodesic plane has an open parameter chart in which
its physical position is an actual regular conformal minimal disk, with common-index C¹
convergence from the original surfaces. -/
theorem every_parameter_of_a_locally_uniform_original_geodesic_plane_limit_has_a_true_common_index_analytic_minimal_disk_as_an_open_parameter_chart
    (s:PaperSurface)(l:Ultrafilter ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)(F:ℂ→E3)(cf:Continuous F)
    (lim:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ))
    (normal:∀R>0,∀ᶠ i in (l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (q i) (R/b i))
    (curv:∀R>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<R→
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2)
    (u:ℂ):
    ∃Q:CenteredOriginalLimitDisk s q b l,∃r:ℝ,∃rp:0<r,r<Q.radius ∧ ∃G:C(ball (0:ℂ) r,ℂ),IsOpenEmbedding G ∧
      G ⟨0,mem_ball_self rp⟩=u ∧ (∀x:ball (0:ℂ) r,F (G x)=coordinateToEuclidean (Q.position x)) ∧
      InjOn Q.position (ball 0 r):=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let Z:=fun i=>coordinateToEuclidean ∘ Y i
  let t:=fun i=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • u)
  let P:=fun i=>s.pointedPhysicalExponential (q i) (b i)
  have pos(i:ℕ)(w:s.carrier):Z i w=b i • (X w-X (q i)):=by simp only [Z,Y,X,comp_apply,centeredCurvatureDilation,map_smul,map_sub]
  have val(i:ℕ):Z i (t i)=P i u:=pos i (t i)
  have cv:Tendsto (fun i=>P i u) (l:Filter ℕ) (𝓝 (F u)):=(lim.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ u)
  have center:Tendsto (fun i=>Y i (t i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv (F u))):=by
    apply (surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp cv).congr
    intro i
    change surfaceCartesianEquiv (P i u)=Y i (t i)
    rw [←val];exact surfaceCartesian_toEuclidean _
  have bound:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)‖≤1→
      surfaceCurvatureScale (centeredCurvatureDilation s.position (t i) (b i)) w≤2:=by
    filter_upwards [curv (‖F u‖+3) (by positivity),cv.norm.eventually_lt_const (by linarith:‖F u‖<‖F u‖+1)] with i c near w hw
    have difference:coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)=Z i w-P i u:=by
      rw [←val,pos,pos]
      simp only [centeredCurvatureDilation,X,comp_apply,map_smul,map_sub,smul_sub]
      abel
    rw [difference,←dist_eq_norm] at hw
    have nw:‖Z i w‖<‖F u‖+3:=by
      have tri:=dist_triangle (Z i w) (P i u) 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [tri,hw,near]
    have h:=c w ((pos i w) ▸ nw)
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal _ _ (bp i)]
    rwa [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))] at h
  obtain ⟨Q,_,lower,rows⟩:=any_centered_sequence_with_curvature_control_around_prescribed_material_marks_has_a_true_common_index_minimal_disk_with_uniform_physical_chords s l q t b bp (surfaceCartesianEquiv (F u)) center bound
  let r:=Q.radius/2
  have rp:0<r:=half_pos Q.positive
  have small:r<Q.radius:=half_lt_self Q.positive
  have sub:closedBall (0:ℂ) r⊆ball 0 Q.radius:=closedBall_subset_ball small
  let H:=coordinateToEuclidean ∘ Q.position
  let V:=fun i=>Z i ∘ Q.parameter i
  have lo(x:ℂ)(ix:x∈ball (0:ℂ) r)(y:ℂ)(iy:y∈ball (0:ℂ) r):dist x y/4≤dist (H x) (H y):=
    lower x (ball_subset_closedBall (ball_subset_ball small.le ix)) y (ball_subset_closedBall (ball_subset_ball small.le iy))
  have inj:InjOn H (ball 0 r):=by
    intro x ix y iy eq
    have h:=lo x ix y iy
    rw [eq,dist_self] at h
    exact dist_le_zero.mp (by linarith)
  have vc(x:ℂ)(ix:x∈closedBall (0:ℂ) r):Tendsto (fun i=>V i x) (l:Filter ℕ) (𝓝 (H x)):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (sub ix))
  have lifts:∀ᶠ i in (l:Filter ℕ),∃g:ℂ→ℂ,g 0=u ∧ (∀x∈closedBall (0:ℂ) r,P i (g x)=V i x) ∧
      ∀x∈closedBall (0:ℂ) r,∀y∈closedBall (0:ℂ) r,dist (g x) (g y)≤20*dist x y:=by
    filter_upwards [rows,normal (‖u‖+3*20*r+1) (by positivity)] with i row n
    have inclu:closedBall (0:ℂ) r⊆closedBall 0 Q.radius:=closedBall_subset_closedBall small.le
    obtain ⟨G,anchor,get,lip⟩:=each_bounded_speed_original_material_disk_has_a_centered_normal_parameter_lift_with_the_same_rescaled_speed_bound s (q i) (b i) (bp i) u (Q.parameter i) rp (by norm_num:0≤(20:ℝ)) (row.2.1.mono inclu) row.1 n (fun x ix y iy=>row.2.2 x (inclu ix) y (inclu iy))
    refine ⟨G,anchor,?_,lip⟩
    intro x ix
    change b i • (X (framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • G x))-X (q i))=Z i (Q.parameter i x)
    rw [get x ix,pos]
  obtain ⟨G,op,g0,_,factor⟩:=a_limit_of_uniformly_lifted_injective_material_disks_provides_an_open_chart_of_the_same_limit_plane l P F cf lim u V H rp (by norm_num:0≤(20:ℝ)) inj vc lifts
  refine ⟨Q,r,rp,small,G,op,g0,factor,?_⟩
  exact fun x ix y iy eq=>inj ix iy (congrArg coordinateToEuclidean eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_parameter_of_a_locally_uniform_original_geodesic_plane_limit_has_a_true_common_index_analytic_minimal_disk_as_an_open_parameter_chart
