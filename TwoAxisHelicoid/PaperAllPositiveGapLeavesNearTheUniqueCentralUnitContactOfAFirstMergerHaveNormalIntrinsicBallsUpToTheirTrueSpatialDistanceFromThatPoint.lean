import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperDoubleLeafSingularDistanceCurvature
import TwoAxisHelicoid.DiskCutLocusFreeLocal
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The primary gap leaves already satisfy the linear injectivity-radius
estimate at their singular face. No finite energy, stability, extension
or global metric completeness is needed for the leaf. -/
theorem above_the_unique_central_singular_contact_of_any_first_merger_every_positive_gap_leaf_has_normal_exponential_coordinates_out_to_the_full_spatial_distance_from_the_contact
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃H>0,(∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) ∧ ∃ρ>0,
      ∀{y:E3}(yr:y∈D.L\D.P),inner ℝ y n∈Ioo (0:ℝ) H→
        letI:=D.atlas.intrinsicLeafTopology yr
        letI:=D.atlas.intrinsicLeafChartedSpace yr
        letI:=D.atlas.intrinsicLeaf_isManifold yr
        letI:=D.atlas.intrinsicLeaf_hausdorff yr
        letI:=(D.atlas.intrinsicLeaf_countability yr).1
        ∀p:IntrinsicBlowdownLeaf D.atlas y,dist p.position w<ρ→
          ∀r>0,r< dist p.position w→IsNormalIntrinsicBall (D.atlas.intrinsicLeafInducedMetric yr) p r := by
  classical
  obtain ⟨n,sg,cn,_,_,_,_,H,hp,gap,clean,_⟩:=every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact D flat
  obtain ⟨w,ws,wh,wu,_,_,tight,_⟩:=the_origin_is_an_isolated_spatial_curvature_singularity_of_every_genuine_first_merger_and_all_remaining_singular_points_form_one_closed_global_lipschitz_graph D cn
  let ρ:=min H 1/4
  have rp:0<ρ:=div_pos (lt_min hp zero_lt_one) (by norm_num)
  have roomH:2*ρ<H:=by dsimp only [ρ];linarith only [min_le_left H (1:ℝ),hp]
  have roomOne:2*ρ<1:=by dsimp only [ρ];linarith only [min_le_right H (1:ℝ)]
  refine ⟨n,sg,cn,w,ws.1,wh,wu,H,hp,gap,ρ,rp,?_⟩
  intro y yr yp
  let A:=D.atlas
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeafChartedSpace yr
  let _:=A.intrinsicLeaf_isManifold yr
  let _:=A.intrinsicLeaf_hausdorff yr
  let _:=(A.intrinsicLeaf_countability yr).1
  let _:=A.intrinsicLeaf_pathConnected yr
  let g:=A.intrinsicLeafInducedMetric yr
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨_,_,⟨plane⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside N nc nu no cn yr (gap _ yp)
  have side:∀z∈A.leaf y,0< inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside cn yr yp.1.ne' with pos|neg
    · exact pos
    · exact (yp.1.not_gt (neg y (A.mem_leaf_self y))).elim
  have cl:closure (A.leaf y)⊆{z:E3|0≤ inner ℝ z n}:=closure_minimal (fun z hz=>(side z hz).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
  intro p near r positive small
  let R:=(r+dist p.position w)/2
  have sr:r≤R:=by dsimp only [R];linarith only [small]
  have back:R< dist p.position w:=by dsimp only [R];linarith only [small]
  have away:Disjoint (closedBall p.position R) (closure (A.leaf y)∩D.P):=by
    apply Set.disjoint_left.mpr
    intro q qp qh
    have nearW:dist q w<2*ρ:=by
      have tr:=dist_triangle q p.position w
      have qr:=mem_closedBall.mp qp
      linarith only [tr,qr,back,near]
    have nz:q≠0:=by rintro rfl;rw [dist_zero_left,wu] at nearW;linarith only [nearW,roomOne]
    have low:0≤ inner ℝ q n:=cl qh.1
    have upper:inner ℝ q n<H:=by
      have est:=real_inner_le_norm (q-w) n
      rw [inner_sub_left,show inner ℝ w n=0 from wh,sub_zero,cn.1,mul_one,←dist_eq_norm] at est
      exact (est.trans_lt nearW).trans roomH
    have zero:inner ℝ q n=0:=by
      by_contra nonzero
      exact clean q qh.2 ⟨lt_of_le_of_ne low (Ne.symm nonzero),upper⟩
    have bound:=tight q ⟨qh.2,nz⟩ w ws
    change dist q w≤_ * |inner ℝ q n-inner ℝ w n| at bound
    rw [zero,show inner ℝ w n=0 from wh,sub_self,abs_zero,mul_zero] at bound
    have same:q=w:=dist_le_zero.mp bound
    have bad:=mem_closedBall.mp qp
    rw [same,dist_comm] at bad
    exact back.not_ge bad
  have compact:=A.regular_leaf_compact_ball_away_from_accumulated_singularities yr D.finer D.regular D.hits D.outside p (positive.le.trans sr) away
  exact disk_cut_locus_free_local_normal_ball g p sr compact (A.intrinsicLeaf_sectional_nonpositive yr) isOpen_univ
    (((Homeomorph.Set.univ _).trans plane.symm).trans Homeomorph.unitBall) (subset_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.above_the_unique_central_singular_contact_of_any_first_merger_every_positive_gap_leaf_has_normal_exponential_coordinates_out_to_the_full_spatial_distance_from_the_contact
