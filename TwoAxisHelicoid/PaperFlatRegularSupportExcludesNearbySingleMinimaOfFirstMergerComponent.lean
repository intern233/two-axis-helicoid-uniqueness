import TwoAxisHelicoid.PaperLowOriginalCurvatureIsolatesSameSphereMinimaOnARealLimitDisk
import TwoAxisHelicoid.PaperSingleUnitSupportMinimumHasOtherMinimaOnEachActualDisk
import TwoAxisHelicoid.PaperAllMaterialCurvatureVanishesOnOneFlatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology RealInnerProductSpace

/-- At a regular flat leaf the original curvature is too small for nonisolated
same-sphere minima on any nearby single leaf of the critical-ball component.
This applies even if the center itself has double sheets. -/
theorem FirstMergerRawBlowdown.flat_regular_leaf_excludes_nearby_single_unit_component_minima
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){x m:E3}(reg:x∈D.L\D.P)
    (mu:‖m‖=1)(flat:∀w∈D.atlas.leaf x,∀v∈D.atlas.tangentPlane w,inner ℝ (coordinateToEuclidean v) m=0):
    let K:=connectedComponentIn (closedBall (0:E3) 1∩D.L) 0
    ∀ᶠ z in 𝓝 x,z∈K→z∉D.P→‖z‖=1→
      ¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L z→
      ¬IsLocalMinOn (fun w:E3=>‖w‖^2) D.L z:=by
  intro K
  obtain ⟨η,d,c,C,ep,dp,db,cp,up,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas reg.2
    (D.regular x reg.2) D.hits D.outside
  let h:=C+‖coordinateToEuclidean‖
  have hp:0<h:=add_pos_of_pos_of_nonneg up (norm_nonneg _)
  let B:=c/(2*h)
  have bp:0<B:=div_pos cp (by positivity)
  have low:B*h<c:=by dsimp [B];field_simp;linarith
  obtain ⟨R,rp,small⟩:=all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature
    D.atlas D.finer D.regular D.outside reg mu flat bp
  filter_upwards [ball_mem_nhds x ep,ball_mem_nhds x (half_pos rp)] with z close near zk off unit single minimum
  have zl:z∈D.L:=(connectedComponentIn_subset (closedBall (0:E3) 1∩D.L) 0 zk).2
  obtain ⟨Q,_,_,chord,_⟩:=disks z zl (mem_ball.mp close)
  have curv:∀ᶠ i in (D.l:Filter ℕ),∀w:s.carrier,dist (a i • coordinateToEuclidean (s.position w)) z<R/2→
      surfaceCurvatureScale (fun q=>a i • s.position q) w≤B:=by
    filter_upwards [small] with i bd
    intro w wz
    have inside:dist (a i • coordinateToEuclidean (s.position w)) x<R:=by
      linarith only [dist_triangle (a i • coordinateToEuclidean (s.position w)) z x,mem_ball.mp near,wz]
    have v:=bd w inside
    have eq:surfaceCurvatureScale (fun q=>a i • s.position q) w=surfaceCurvatureScale s.position w/a i:=by
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 w
    rw [eq]
    exact (div_le_iff₀ (D.marks.positive i)).mpr v.le
  have forbidden:=Q.small_original_curvature_isolates_unit_support_minima D.marks.positive normal dp db up bp.le (half_pos rp) low chord curv unit minimum
  obtain ⟨w,test,nz,wunit,wm⟩:=D.unit_single_support_minimum_is_nonisolated_on_its_actual_disk ⟨zl,off⟩ normal single Q zk unit minimum _ forbidden
  exact nz (test wunit wm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.flat_regular_leaf_excludes_nearby_single_unit_component_minima
