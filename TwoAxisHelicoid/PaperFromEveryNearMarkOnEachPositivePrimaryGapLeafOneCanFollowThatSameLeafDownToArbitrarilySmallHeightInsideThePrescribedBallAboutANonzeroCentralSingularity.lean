import TwoAxisHelicoid.PaperEveryPrimaryGapLeafSpatialBallComponentThatEntersAUniformlySmallerBallAboutANonzeroGenuineSingularityEscapesEveryIntrinsicCompactSubsetInsideTheSameBall
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem the_same_local_component_of_each_positive_gap_leaf_at_every_mark_near_a_nonzero_central_singularity_reaches_arbitrarily_small_positive_height :
    ∃ε>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a),
      ∀{w n:E3},w∈D.P → w≠0 → inner ℝ w n=0 → IsFlatBlowdownPlane D.atlas n 0 →
      ∀{H r:ℝ},(∀h∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n h) → 0<r → r<H → r≤‖w‖/2 →
      ∀{y:E3},∀yr:y∈D.L\D.P,inner ℝ y n∈Ioo (0:ℝ) H →
      letI:=D.atlas.intrinsicLeafTopology yr
      ∀p:IntrinsicBlowdownLeaf D.atlas y,dist p.position w<ε*r →
      ∀b>0,∃q:IntrinsicBlowdownLeaf D.atlas y,inner ℝ q.position n∈Ioo (0:ℝ) b ∧
        JoinedIn {z:IntrinsicBlowdownLeaf D.atlas y|dist z.position w<r} p q:=by
  classical
  obtain ⟨ε,ep,esc⟩:=for_each_nearby_mark_on_any_nonflat_leaf_the_leaf_component_of_the_prescribed_extrinsic_ball_about_a_nonzero_singularity_escapes_every_intrinsic_compact_subset
  refine ⟨ε,ep,?_⟩
  intro s core a D w n ws nz wh flat H r gap rp small far y yr yy
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:LocallyPathConnectedSpace (IntrinsicBlowdownLeaf D.atlas y):=ChartedSpace.locallyPathConnectedSpace ℂ _
  intro p near b bp
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  let h:=fun v:E3=>inner ℝ v n
  have hc:Continuous h:=continuous_id.inner continuous_const
  let U:=h ⁻¹' Ioo (0:ℝ) H
  have uo:IsOpen U:=isOpen_Ioo.preimage hc
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have ns(z:E3)(zz:z∈U):z∉D.P:=by
    intro sz
    by_cases eq:z=0
    · have low:=zz.1
      change 0< inner ℝ z n at low
      simp [eq] at low
    exact gap _ zz (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.atlas.closedL flat z sz eq)
  have nd(z:E3)(zz:z∈D.L∩U):¬HasDoubleNormalSheets s N a D.l D.P D.L z:=fun d=>
    gap _ zz.2 (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nc nu no flat d)
  have rel:=single_sheet_leaf_closed_in_regular_open_set D.finer D.atlas D.regular D.hits D.outside nc nu no uo ns nd (show y∈D.L∩U from ⟨yr.1,yy⟩)
  have single:=(every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr (gap _ yy)).1
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun z zr=>D.regular z zr.2) D.hits N nc nu no single
  let C:=closedBall w r∩h ⁻¹' Icc b r
  have compact:IsCompact C:=(isCompact_closedBall w r).inter_right (isClosed_Icc.preimage hc)
  have pos:∀v∈D.atlas.leaf y,0< inner ℝ v n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yy.1.ne' with plus|minus
    · exact plus
    · exact (yy.1.not_gt (minus y (D.atlas.mem_leaf_self y))).elim
  have eq:X '' (X ⁻¹' C)=C∩closure (D.atlas.leaf y):=by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq,subset_closure q.mem_leaf⟩
    · rintro ⟨zc,zl⟩
      have zu:z∈U:=⟨bp.trans_le zc.2.1,zc.2.2.trans_lt small⟩
      have zmem:z∈D.atlas.leaf y:=((rel ▸ (show z∈closure (D.atlas.leaf y)∩U from ⟨zl,zu⟩))).1
      exact ⟨⟨z,zmem⟩,zc,rfl⟩
  have ck:IsCompact (X ⁻¹' C):=emb.isCompact_iff.mpr (eq ▸ compact.inter_right isClosed_closure)
  obtain ⟨q,member,miss⟩:=esc D ws nz flat rp far yr (gap _ yy) p near _ ck
  let W:={z:IntrinsicBlowdownLeaf D.atlas y|dist z.position w<r}
  have openW:IsOpen W:=isOpen_lt ((D.atlas.intrinsicLeaf_position_continuous yr).dist continuous_const) continuous_const
  have close:dist q.position w<r:=connectedComponentIn_subset W p member
  have upper:inner ℝ q.position n≤r:=by
    have bd:=abs_real_inner_le_norm (q.position-w) n
    rw [inner_sub_left,wh,sub_zero,flat.1,mul_one,abs_of_pos (pos _ q.mem_leaf)] at bd
    exact bd.trans close.le
  have low:inner ℝ q.position n<b:=by
    by_contra! high
    exact miss ⟨mem_closedBall.mpr close.le,high,upper⟩
  refine ⟨q,⟨pos _ q.mem_leaf,low⟩,?_⟩
  have make:p∈W:=connectedComponentIn_nonempty_iff.mp ⟨q,member⟩
  have pc:IsPathConnected (connectedComponentIn W p):=openW.connectedComponentIn.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr make)
  exact (pc.joinedIn p (mem_connectedComponentIn make) q member).mono (connectedComponentIn_subset _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_local_component_of_each_positive_gap_leaf_at_every_mark_near_a_nonzero_central_singularity_reaches_arbitrarily_small_positive_height
