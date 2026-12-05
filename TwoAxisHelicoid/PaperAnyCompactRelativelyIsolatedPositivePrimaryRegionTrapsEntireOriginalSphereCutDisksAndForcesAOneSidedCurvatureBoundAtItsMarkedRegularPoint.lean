import TwoAxisHelicoid.PaperEverySpatiallyConvergingOriginalMaterialSequenceAtARegularFirstMergerPointHasExactCurvatureConvergenceToThePrincipalCurvatureOfItsTrueIntrinsicLeaf
import TwoAxisHelicoid.PaperOneSidedCurvatureAtActualTransverseDiskCuts
import TwoAxisHelicoid.PaperEveryRemoteMaterialPointWithLargeCurvatureHasAQuantitativeExcursionInEveryDirectionInsideTheSameExtrinsicBallComponentAtEverySufficientScale
import TwoAxisHelicoid.PaperCompactConnectedWindowIsolation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A compact piece of primary support open relative to the support on a closed
spatial window traps the entire original connected disk cut, including its frontier. -/
theorem any_compact_primary_piece_relatively_open_throughout_a_spatial_window_and_above_its_center_plane_controls_the_actual_principal_curvature_of_every_nearby_mark_on_that_piece
    {s:PaperSurface}{core:s.carrier}{a:ℕ → ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃ε>0,∀{w n:E3}{r:ℝ},‖n‖=1 → 0<r → 3*r<‖w‖ → ∀{K:Set E3},IsCompact K →
      (∀y∈K,0< inner ℝ (y-w) n) →
      (∀y∈K∩closedBall w (3*r),∀ᶠ z in 𝓝 y,z∈D.L → z∈K) →
      ∀{x:E3},∀xr:x∈D.L\D.P,x∈K → dist x w<ε*r →
      letI:=D.atlas.intrinsicLeafTopology xr
      letI:=D.atlas.intrinsicLeafChartedSpace xr
      surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩≤r⁻¹:=by
  classical
  let cm:=paper_unconditional_one_sided_disk_estimate
  let ε:=min (1:ℝ) cm.choose
  have ep:0<ε:=lt_min zero_lt_one cm.choose_spec.1
  refine ⟨ε,ep,?_⟩
  intro w n r un rp far K ck pos capture x xr xk dx
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeafChartedSpace xr
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  obtain ⟨p,approach⟩:=local_set_hits_have_full_converging_selection X (D.hits x xr.1)
  have conv:=approach.mono_left D.finer
  have cur:=every_original_mark_sequence_converging_spatially_to_a_regular_primary_point_has_curvature_converging_to_the_actual_principal_curvature_of_its_intrinsic_leaf D xr p conv
  let W:=closedBall w (3*r)
  let C:=K∩W
  let E:=closure ((W∩D.L)\K)
  let O:={v:E3|0< inner ℝ (v-w) n}
  have op:IsOpen O:=isOpen_lt continuous_const (by fun_prop)
  have sep:Disjoint C E:=Set.disjoint_left.mpr (by
    intro y hy bad
    obtain ⟨z,hz,hz'⟩:=mem_closure_iff_nhds.mp bad _ (capture y hy)
    exact hz'.2 (hz hz'.1.2))
  have split:W∩D.L⊆C∪E:=by
    intro z hz
    by_cases zk:z∈K
    · exact Or.inl ⟨zk,hz.1⟩
    · exact Or.inr (subset_closure ⟨hz,zk⟩)
  obtain ⟨U,uo,cu,_,trap⟩:=captured_connected_pieces_in_compact_window
    (isCompact_closedBall w (3*r)) (ck.isClosed.inter isClosed_closedBall) isClosed_closure split sep op
    (fun v hv=>pos v hv.1) X D.outside
  have dr:dist x w<r:=dx.trans_le (by simpa using mul_le_mul_of_nonneg_right (show ε≤1 from min_le_left _ _) rp.le)
  have xu:x∈U:=cu ⟨xk,mem_closedBall.mpr (by linarith only [dr,rp])⟩
  obtain ⟨B,_,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  have shrink:Tendsto (fun i=>a i*B+3*r) (D.l:Filter ℕ) (𝓝 (0*B+3*r)):=
    (((D.marks.shrinks.mono_left D.finer).mul_const B).add_const (3*r))
  have small:=shrink.eventually_lt_const (by simpa using far : 0*B+3*r<‖w‖)
  have near:=conv.eventually ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds dx)
  apply le_of_tendsto cur
  filter_upwards [D.finer trap,conv.eventually (uo.mem_nhds xu),small,near] with i catches pi remote gap
  let Y:=fun q=>a i • s.position q
  let Z:=coordinateToEuclidean ∘ Y
  have coord:Z=X i:=funext (fun q=>map_smul _ _ _)
  have ap:=D.atlas.positive i
  obtain ⟨t,ts,cuts'⟩:=cuts (a i) ap w (2*r) (3*r) (by positivity) (by linarith only [rp]) remote.le
  have tp:0<t:=lt_trans (by positivity) ts.1
  have truecut:regularDiskCutAt Y w t:=by
    unfold regularDiskCutAt
    change (∀q:s.carrier,dist (Z q) w=t→_) ∧ _
    rw [coord];exact cuts'
  have clos:dist (Z (p i)) w<ε*r:=by rw [coord];exact gap
  have dreg:dist (Z (p i)) w<t/2:=by
    have b:ε*r≤r:=by simpa using mul_le_mul_of_nonneg_right (show ε≤1 from min_le_left _ _) rp.le
    linarith only [clos,b,ts.1]
  have dos:dist (Z (p i)) w<cm.choose*(t/2):=clos.trans_le ((mul_le_mul_of_nonneg_right (show ε≤cm.choose from min_le_right _ _) rp.le).trans
    (mul_le_mul_of_nonneg_left (by linarith only [ts.1]) cm.choose_spec.1.le))
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a i) ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) ap 0
  have minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal q)
  let V:=connectedComponentIn (Z ⁻¹' ball w t) (p i)
  have pin:p i∈V:=mem_connectedComponentIn (dreg.trans (half_lt_self tp))
  have cz:Continuous Z:=coordinateToEuclidean.continuous.comp emb.continuous
  have compactWindow:closure V⊆Z ⁻¹' closedBall w t:=closure_minimal
    ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage cz)
  have cap:=catches (Z '' closure V) (isPreconnected_connectedComponentIn.closure.image _ cz.continuousOn)
    (image_subset_iff.mpr (compactWindow.trans (preimage_mono (closedBall_subset_closedBall ts.2.le))))
    (by rw [coord];exact image_subset_range ..)
    ⟨Z (p i),⟨p i,subset_closure pin,rfl⟩,by rw [coord];exact pi⟩
  exact (curvature_bound_of_single_transverse_disk_on_one_side cm emb reg minimal (p i) w n un tp truecut dreg dos
    (fun q hq=>cap ⟨q,hq,rfl⟩)).trans (inv_anti₀ rp (by linarith only [ts.1]))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_compact_primary_piece_relatively_open_throughout_a_spatial_window_and_above_its_center_plane_controls_the_actual_principal_curvature_of_every_nearby_mark_on_that_piece
