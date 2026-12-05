import TwoAxisHelicoid.PaperACompactGenuineShallowMaterialGraphPreventsEveryConnectedOriginalSetWhoseMiddleHeightBandProjectsIntoItsInteriorFromCrossingBothSidesRegardlessOfPathLength
import TwoAxisHelicoid.PaperOneSidedCurvatureAtActualTransverseDiskCuts
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold

/-- A continuous transverse section of the actual surface over a compact
projected disk controls every sheet near its central height. The center and
the origin used to describe the graph may both be translated freely. -/
theorem a_compact_actual_projection_section_controls_the_curvature_of_every_nearby_sheet_at_any_moving_origin
    (cm:OneSidedEmbeddedMinimalDiskEstimate)
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y:M→Fin 3→ℝ}(emb:IsClosedEmbedding Y)(reg:∀p,RegularImmersionChart Y (chartAt ℂ p))
    (minimal:∀p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (v y n:E3)(unit:‖n‖=1){r:ℝ}(rp:0<r):
    let X:=coordinateToEuclidean ∘ Y
    let Z:=fun p:M=>X p-v
    let P:=concentrationPlaneProjection unit
    let H:=fun x:E3=>inner ℝ n x
    let δ:=min cm.choose 1*r/8
    let W:=closedBall (P y) (8*r)
    (∀d∈ball (y+v) r,∃R∈Ioo (2*r) (3*r),regularDiskCutAt Y d R) →
    (∃F:C(W,M),∀u:W,P (Z (F u))=u.val ∧ |H (Z (F u))-H y|<δ ∧ F u∈OriginalProjectionChartRegion (P ∘ Z)) →
    ∀p:M,dist (Z p) y<δ→surfaceCurvatureScale Y p≤1/r := by
  intro X Z P H δ W cuts sect p near
  obtain ⟨F,sec⟩:=sect
  have ep:0 < min cm.choose 1:=lt_min cm.choose_spec.1 zero_lt_one
  have dp:0<δ:=by dsimp only [δ];positivity
  have sm:8*δ≤r:=by dsimp only [δ];linarith only [mul_le_mul_of_nonneg_right (min_le_right cm.choose 1) rp.le]
  have cmroom:8*δ≤cm.choose*r:=by dsimp only [δ];linarith only [mul_le_mul_of_nonneg_right (min_le_left cm.choose 1) rp.le]
  have Xe:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp emb.isEmbedding
  have Ze:IsEmbedding Z:=(Homeomorph.subRight v).isEmbedding.comp Xe
  have dis(q:M)(d:E3):dist (X q) (d+v)=dist (Z q) d:=by
    change dist (X q) (d+v)=dist (X q-v) d
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  let T:=connectedComponentIn (X ⁻¹' ball (y+v) (6*r)) p
  have sub:closure T⊆X ⁻¹' closedBall (y+v) (6*r):=closure_minimal
    ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage Xe.continuous)
  have sep:=a_compact_shallow_material_section_blocks_every_connected_material_set_whose_middle_height_band_projects_inside_its_domain
    Z Ze unit (H y) (isCompact_closedBall (P y) (8*r)) F dp sec (C:=closure T) isPreconnected_connectedComponentIn.closure
  have guard(q:M)(hq:q∈closure T)(_h:|H (Z q)-H y|≤δ):P (Z q)∈interior W:=by
    apply ball_subset_interior_closedBall
    have b:=mem_closedBall.mp (sub hq)
    rw [dis] at b
    have norm:dist (P (Z q)) (P y)≤dist (Z q) y:=by
      rw [dist_eq_norm,dist_eq_norm,←map_sub]
      exact (concentrationPlaneProjection_properties unit).2.2.1 _
    exact mem_ball.mpr (norm.trans_lt (by linarith))
  have sides:=sep guard
  have choose:∃m:E3,‖m‖=1 ∧ ∀q∈closure T,-δ ≤ inner ℝ m (Z q-y):=by
    by_cases low:∃q∈closure T,H (Z q)<H y-δ
    · refine ⟨-n,by simpa using unit,?_⟩
      intro q hq
      have h:H (Z q)≤H y+δ:=le_of_not_gt (fun g=>sides ⟨low,q,hq,g⟩)
      dsimp only [H] at h
      rw [inner_neg_left,inner_sub_right]
      linarith
    · refine ⟨n,unit,?_⟩
      intro q hq
      have h:H y-δ≤H (Z q):=le_of_not_gt (fun g=>low ⟨q,hq,g⟩)
      dsimp only [H] at h
      rw [inner_sub_right]
      linarith
  obtain ⟨m,mu,side⟩:=choose
  let d:=(y+v)-(2*δ) • m
  have step:dist d (y+v)=2*δ:=by
    simp [d,norm_smul,Real.norm_of_nonneg (show 0≤2*δ by positivity),mu]
  have hit:dist (X p) d<3*δ:=by
    have tri:=dist_triangle (X p) (y+v) d
    rw [dis,dist_comm (y+v) d,step] at tri
    linarith
  obtain ⟨R,⟨Rb,Rt⟩,cut⟩:=cuts d (mem_ball.mpr (step.trans_lt (by linarith)))
  have small:connectedComponentIn (X ⁻¹' ball d R) p⊆T:=by
    apply connectedComponentIn_mono
    apply preimage_mono
    intro z hz
    exact mem_ball.mpr ((dist_triangle z d (y+v)).trans_lt (by linarith only [mem_ball.mp hz,step,Rt,sm,dp,rp]))
  have half:∀q∈closure (connectedComponentIn (X ⁻¹' ball d R) p),0 < inner ℝ (X q-d) m:=by
    intro q hq
    have bd:=side q (closure_mono small hq)
    have eq:X q-d=(Z q-y)+(2*δ) • m:=by dsimp only [Z,d];abel
    rw [eq,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,real_inner_comm m (Z q-y)]
    linarith
  have Rpos:0<R:=by linarith
  have er:=mul_lt_mul_of_pos_left (show r<R/2 by linarith) cm.choose_spec.1
  have est:=curvature_bound_of_single_transverse_disk_on_one_side cm emb reg minimal p d m mu Rpos cut
    (by change dist (X p) d<R/2;linarith) (by change dist (X p) d<cm.choose*(R/2);linarith) half
  exact est.trans (by rw [one_div];exact inv_anti₀ rp (by linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_actual_projection_section_controls_the_curvature_of_every_nearby_sheet_at_any_moving_origin
