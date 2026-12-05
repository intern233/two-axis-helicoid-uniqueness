import TwoAxisHelicoid.EmbeddedCurvaturePointPicking
import TwoAxisHelicoid.PaperEachIntrinsicallyControlledOriginalBlowupCoreExhibitsItsActualCapturedDiskItsMacroscopicCutRadiusAndOneWholeOrderedInterleavingSpiralGapInOneFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
/-- Point picking preserves the prescribed spatial window and controls every
original sheet in the resulting closed extrinsic ball, in the selected curvature units. -/
theorem a_sufficiently_hot_original_sample_selects_a_true_extrinsically_doubled_pair_of_any_desired_own_radius_inside_the_same_fixed_window
    (s:PaperSurface){ρ A:ℝ}(rp:0<ρ)(hp:0<A)(H:ℝ):
    ∃K>0,∀a:ℝ,0<a → ∀c:E3,∀p:s.carrier,
      let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
      let κ:=surfaceCurvatureScale (fun w=>a • s.position w)
      dist (X p) c<ρ/4 → K<κ p → ∃q:s.carrier,dist (X q) c<ρ ∧
        κ p≤κ q ∧ H<κ q ∧ 0<κ q ∧
        ∀v:s.carrier,dist (X v) (X q)≤A/κ q → dist (X v) c<ρ ∧ κ v≤2*κ q:=by
  let r:=ρ/4
  have rpos:0<r:=div_pos rp (by norm_num)
  let K:=max (max H 0) (A/r)+1
  have kpos:0<K:=by dsimp [K];exact add_pos ((div_pos hp rpos).trans_le (le_max_right _ _)) zero_lt_one
  have hH:H<K:=((le_max_left H 0).trans (le_max_left (max H 0) (A/r))).trans_lt (lt_add_one _)
  have hA:A/r<K:=(le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨K,kpos,?_⟩
  intro a ap c p X κ loc high
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have value(v:s.carrier):κ v=surfaceCurvatureScale s.position v/a:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 v
  have cont:Continuous κ:=((surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const a).congr (fun v=>(value v).symm)
  obtain ⟨q,d,dp,dr,near,inside,large,qp,control⟩:=closed_embedding_linear_point_selection emb cont p rpos (kpos.trans high)
  have gain:κ p≤κ q:=by
    apply (mul_le_mul_iff_right₀ rpos).mp
    exact large.trans (mul_le_mul_of_nonneg_right dr qp.le)
  have room:A<r*κ p:=by
    simpa only [mul_comm (κ p) r] using ((div_lt_iff₀ rpos).mp (hA.trans high))
  have span:A/κ q≤d:=(div_le_iff₀ qp).mpr (room.le.trans large)
  have close(v:s.carrier)(distp:dist (X v) (X p)≤2*r):dist (X v) c<ρ:=by
    have tri:=dist_triangle (X v) (X p) c
    dsimp [r] at distp
    linarith only [tri,distp,loc,rp]
  refine ⟨q,close q near,gain,?_,qp,fun v vq=>⟨close v (inside v (vq.trans span)),control v (vq.trans span)⟩⟩
  exact (hH.trans high).trans_le gain
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_sufficiently_hot_original_sample_selects_a_true_extrinsically_doubled_pair_of_any_desired_own_radius_inside_the_same_fixed_window
