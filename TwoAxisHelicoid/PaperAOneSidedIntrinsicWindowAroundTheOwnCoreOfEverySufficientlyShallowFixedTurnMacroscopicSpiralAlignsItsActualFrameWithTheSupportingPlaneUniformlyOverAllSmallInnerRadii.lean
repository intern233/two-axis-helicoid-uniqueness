import TwoAxisHelicoid.PaperEveryPointOfAnActualFixedTurnSmallSlopeOriginalMacroscopicBlowupGraphHasAShortTruePhysicalPathFromItsOwnCurvatureCoreWithOneBudgetIndependentOfItsInnerCurvatureRadiusAndDilation
import TwoAxisHelicoid.PaperMacroscopicGraphRingOnOneSideOfAPlaneBoundsItsFrameTilt
import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem a_single_true_one_sided_physical_path_window_at_the_core_of_a_sufficiently_shallow_fixed_turn_anchored_spiral_aligns_its_actual_frame_with_the_physical_supporting_plane {N:ℕ}(turns:1≤N){L σ:ℝ}(Lp:0<L)(sn:0≤σ)(small:σ^2≤1/4)(tiny:σ*(2+2*Real.pi*(N:ℝ))≤1/8):
    ∃δ>0,∀(s:PaperSurface){a:ℝ},0<a→∀(p:s.carrier){ℓ b:ℝ},0<ℓ→ℓ<δ→
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    ∀G:OriginalAnchoredBlowupGraph X (fun v=>a • s.position v) p ℓ L N σ b,
    ∀{n:E3},‖n‖=1→∀c:ℝ,|inner ℝ (X p) n-c|<δ →
    (∀v:s.carrier,HasShortPhysicalPath X p v (2*((4*Real.pi*(N:ℝ)+2*Real.exp 1+4)*L+1)) → inner ℝ (X v) n<c) →
    ‖graphFrameHorizontal G.T n‖≤1/4:=by
  let R:=L/2
  let r:=R/2
  let v:=3*R/4
  let B:=5+σ*(2*Real.pi*(N:ℝ))
  have Rp:0<R:=half_pos Lp
  have rp:0<r:=half_pos Rp
  have rv:r<v:=by dsimp only [r,v];linarith only [Rp]
  have vr:v<R:=by dsimp only [v];linarith only [Rp]
  have RL:R<L:=half_lt_self Lp
  have Bp:0<B:=by dsimp only [B];positivity
  let δ:=min r (R/(16*B))
  have dp:0<δ:=lt_min rp (div_pos Rp (mul_pos (by norm_num) Bp))
  refine ⟨δ,dp,?_⟩
  intro s a ap p ℓ b lp ld X G n unit c mark cap
  have lr:ℓ<r:=ld.trans_le (min_le_left _ _)
  have lL:=lr.trans (rv.trans (vr.trans RL))
  have sub:almostFlatLogRegion r R G.α N⊆almostFlatLogRegion (ℓ/4) L G.α N:=by
    intro z hz
    exact ⟨(Real.log_lt_log (by positivity) (show ℓ/4<r by linarith only [lr,lp])).trans hz.1,hz.2.1.trans (Real.log_lt_log Rp RL),hz.2.2⟩
  let θ:=G.α+Real.pi*(N:ℝ)
  let w:ℂ:=⟨Real.log v,θ⟩
  have nn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have w0:w∈almostFlatLogRegion r R G.α N:=⟨Real.log_lt_log rp rv,Real.log_lt_log (rp.trans rv) vr,by dsimp only [w,θ];linarith only [mul_pos Real.pi_pos nn],by dsimp only [w,θ];nlinarith only [mul_pos Real.pi_pos nn]⟩
  have val:=G.height_le_of_inner_anchor (fun q=>(map_smul _ _ _).symm) lp lL sn (sub w0) (Real.log_le_log lp (lr.trans rv).le)
  change |G.u w|≤3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+Real.exp (Real.log v)) at val
  rw [Real.exp_log (rp.trans rv)] at val
  have path:=all_material_points_of_a_genuine_anchored_original_small_slope_multigraph_are_reached_from_its_own_core_with_one_true_physical_path_budget_independent_of_its_inner_radius_and_physical_dilation s ap lp lL small G
  have tilt:=one_sided_macroscopic_graph_ring_bounds_its_frame_tilt G rp (rv.trans vr) turns sn sub unit (c:=c) (Or.inr fun z hz=>(cap _ (path z (sub hz))).le) w0
  have rate:ℓ*(16*B)<R:=(lt_div_iff₀ (mul_pos (by norm_num) Bp)).mp (ld.trans_le (min_le_right _ _))
  have rate₂:|inner ℝ (X p) n-c| *(16*B)<R:=(lt_div_iff₀ (mul_pos (by norm_num) Bp)).mp (mark.trans_le (min_le_right _ _))
  have along: (3+σ*(2*Real.pi*(N:ℝ)))*ℓ+|inner ℝ (X p) n-c|≤ R/8:=by
    have bb:1≤B:=by dsimp only [B];nlinarith only [mul_nonneg sn (show 0≤2*Real.pi*(N:ℝ) by positivity)]
    have m:=mul_le_mul_of_nonneg_left bb (abs_nonneg (inner ℝ (X p) n-c))
    dsimp only [B] at rate rate₂ m
    nlinarith only [rate,rate₂,m,lp]
  have top: (|G.u w|+|inner ℝ (X p) n-c|)/R≤1/8+σ:=by
    apply (div_le_iff₀ Rp).mpr
    nlinarith only [along,val,mul_le_mul_of_nonneg_left vr.le sn]
  change ‖graphFrameHorizontal G.T n‖≤(|G.u w|+|inner ℝ (X p) n-c|)/R+σ*(1+2*Real.pi*(N:ℝ)) at tilt
  nlinarith only [top,tiny,tilt]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_true_one_sided_physical_path_window_at_the_core_of_a_sufficiently_shallow_fixed_turn_anchored_spiral_aligns_its_actual_frame_with_the_physical_supporting_plane
