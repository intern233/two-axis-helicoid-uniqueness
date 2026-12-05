import TwoAxisHelicoid.PaperEveryEquatorialPointNearANonzeroFirstMergerSingularityHasASameLeafHarmonicDiskWithUniformUpperAndLowerPhysicalChordsAtItsTrueDistanceScale
import TwoAxisHelicoid.PaperEveryPositiveHarmonicSpatialDiskWithUniformLowerChordsHasAnActualContinuousHorizontalInverseThroughItsLowCenterWithMultiplicativeTwoSidedHeightControl
import TwoAxisHelicoid.PaperEveryFiniteHeightGapAboveANonzeroSingularEndpointContainsEntireOutwardLogarithmicSingleLeafSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_positive_sufficiently_shallow_primary_leaf_seed_near_one_nonzero_true_singularity_has_a_same_leaf_graph_of_proportional_radius_with_two_sided_height_and_small_tangent_slope
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∃c>0,∃B>0,∀{n w:E3},w∈D.P → w≠0 → ∀flat:IsFlatBlowdownPlane D.atlas n (inner ℝ w n),
      let P:=concentrationPlaneProjection flat.1
      let h:=fun z:E3=>inner ℝ (z-w) n
      ∀x∈D.L\D.P,dist x w<‖w‖/8 → 0<h x → h x<η*dist x w →
      ∃G:C(ball (P (x-w)) (c*dist x w),E3),(∀b,P (G b-w)=b.val) ∧
        (∀b,b.val=P (x-w) → G b=x) ∧
        ∀b,G b∈D.atlas.leaf x ∧ dist (G b) x≤dist x w/4 ∧ h x/2≤h (G b) ∧ h (G b)≤2*h x ∧
          ∀v∈D.atlas.tangentPlane (G b),dist x w*|inner ℝ (coordinateToEuclidean v) n|≤B*h x*‖coordinateToEuclidean v‖ ∧
            |inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
  obtain ⟨η,ep,r,rp,k,kp,charts⟩:=every_equatorial_regular_point_near_a_nonzero_true_singularity_has_one_genuine_same_leaf_disk_with_two_sided_physical_chords_at_its_spatial_distance_scale D
  obtain ⟨θ,tp,C,cp,slopes⟩:=near_each_nonzero_central_singularity_the_equatorial_part_of_any_true_primary_leaf_obeys_a_scale_invariant_logarithmic_height_slope_bound_for_every_supporting_normal D
  let R:=min r (1/(80*k))
  have Rp:0<R:=lt_min rp (by positivity)
  let m:=min (min η (θ/4)) (min (k*R/128) (1/(16*C)))
  have mp:0 < m :=lt_min (lt_min ep (by positivity)) (lt_min (by positivity) (by positivity))
  let c:=k*(R/256)/2
  refine ⟨m,mp,c,by dsimp only [c];positivity,4*C,by positivity,?_⟩
  intro n w ws nz flat P h x xr near hp small
  let d:=dist x w
  have ne:x≠w:=by intro eq;simp only [h,eq,sub_self,inner_zero_left,lt_self_iff_false] at hp
  have dp:0<d:=dist_pos.mpr ne
  have e1:m≤η:=(min_le_left _ _).trans (min_le_left _ _)
  have e2:m≤θ/4:=(min_le_left _ _).trans (min_le_right _ _)
  have e3:m≤k*R/128:=(min_le_right _ _).trans (min_le_left _ _)
  have e4:m≤1/(16*C):=(min_le_right _ _).trans (min_le_right _ _)
  have xplus:inner ℝ w n< inner ℝ x n:=by change 0< inner ℝ (x-w) n at hp;rw [inner_sub_left] at hp;linarith
  have side:∀z∈D.atlas.leaf x,inner ℝ w n< inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xplus.ne' with pp|nn
    · exact pp
    · exact False.elim (xplus.asymm (nn _ (D.atlas.mem_leaf_self _)))
  obtain ⟨Z,z0,zc,leaf,harm,bd⟩:=charts ws nz flat x xr ne (by linarith) (by
    change |h x|<η*d;rw [abs_of_pos hp];exact small.trans_le (mul_le_mul_of_nonneg_right e1 dp.le))
  let Y:=fun z=>Z z-w
  have hs(z:ℂ):inner ℝ n (Y z)=h (Z z):=real_inner_comm _ _
  have center:Y 0=x-w:=by simp [Y,z0]
  have cut:closedBall (0:ℂ) R⊆closedBall 0 r:=closedBall_subset_closedBall (min_le_left _ _)
  have ch(u:ℂ)(hu:u∈closedBall 0 R)(v:ℂ)(hv:v∈closedBall 0 R):k*d*dist u v≤dist (Y u) (Y v):=by
    simpa only [Y,dist_sub_right] using (bd u (cut hu) v (cut hv)).1
  have hpos(z:ℂ)(hz:z∈closedBall 0 R):0<h (Z z):=by
    change 0< inner ℝ (Z z-w) n
    rw [inner_sub_left];exact sub_pos.mpr (side _ (leaf z (cut hz)))
  have hy:HarmonicOnNhd (fun z=>inner ℝ n (Y z)) (ball 0 R):=by
    intro z hz
    have hh:=(harm n z (ball_subset_ball (min_le_left _ _) hz)).sub (harmonicAt_const (c:=inner ℝ n w))
    exact (harmonicAt_congr_nhds (.of_forall fun z=>inner_sub_right n (Z z) w)).mpr hh
  have scale:64*h x/R≤k*d/2:=by
    apply (div_le_iff₀ Rp).mpr
    have l:=small.le.trans (mul_le_mul_of_nonneg_right e3 dp.le)
    nlinarith only [l]
  have graph:=a_uniformly_chord_bounded_minimal_disk_admits_a_horizontal_inverse_section_through_its_low_positive_center_with_height_comparable_to_that_center Y flat.1 Rp (mul_pos kp dp) ((zc.mono cut).sub continuousOn_const) ch hy (fun z hz=>by change 0< inner ℝ n (Y z);rw [hs];exact hpos _ (ball_subset_closedBall hz)) (by change 64*inner ℝ n (Y 0)/R≤k*d/2;rw [hs,z0];exact scale)
  have width:k*d*(R/256)/2=c*dist x w:=by dsimp only [c,d];ring
  obtain ⟨T₀,t₀,inv₀⟩:=graph
  let i:ball (P (x-w)) (c*dist x w)→ball (P (Y 0)) (k*d*(R/256)/2):=fun b=>⟨b.val,by rw [center,width];exact b.property⟩
  let T:C(ball (P (x-w)) (c*dist x w),ℂ):=⟨T₀ ∘ i,T₀.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  have t0(b:ball (P (x-w)) (c*dist x w))(v:b.val=P (x-w)):T b=0:=by
    change T₀ (i b)=0
    have e:i b=⟨P (Y 0),mem_ball_self (by positivity)⟩:=Subtype.ext (v.trans (congrArg P center).symm)
    rw [e];exact t₀
  have inv(b:ball (P (x-w)) (c*dist x w)):T b∈closedBall 0 (R/256) ∧ P (Y (T b))=b.val ∧ h x/2≤h (Z (T b)) ∧ h (Z (T b))≤2*h x:=by
    have v:=inv₀ (i b)
    refine ⟨v.1,v.2.1,?_,?_⟩
    · simpa only [T,ContinuousMap.coe_mk,Function.comp_apply,hs,z0] using v.2.2.1
    · simpa only [T,ContinuousMap.coe_mk,Function.comp_apply,hs,z0] using v.2.2.2
  have stay(b):T b∈closedBall (0:ℂ) R:=closedBall_subset_closedBall (by linarith only [Rp] : R/256≤R) (inv b).1
  let G:C(ball (P (x-w)) (c*dist x w),E3):=⟨fun b=>Z (T b),zc.comp_continuous T.continuous (fun b=>cut (stay b))⟩
  have sector:80*k*R≤1:=(le_div_iff₀' (by positivity:0<80*k)).mp (min_le_right r _)
  refine ⟨G,fun b=>(inv b).2.1,?_,?_⟩
  · intro b e
    change Z (T b)=x
    rw [t0 b e,z0]
  · intro b
    let q:=Z (T b)
    have qleaf:q∈D.atlas.leaf x:=leaf _ (cut (stay b))
    have close:dist q x≤d/4:=by
      have lo:=(bd (T b) (cut (stay b)) 0 (mem_closedBall_self rp.le)).2
      rw [z0,dist_zero_right] at lo
      have par:‖T b‖≤R/256:=mem_closedBall_zero_iff.mp (inv b).1
      have non:0≤80*k*d:=by positivity
      exact lo.trans ((mul_le_mul_of_nonneg_left par non).trans (by nlinarith only [mul_le_mul_of_nonneg_right sector dp.le,dp]))
    have hlo:h x/2≤h q:=(inv b).2.2.1
    have hup:h q≤2*h x:=(inv b).2.2.2
    have qrad:3*d/4≤dist q w:=by linarith only [close,dist_triangle_left x w q,dist_comm x q]
    have qnear:dist q w<‖w‖/4:=by linarith only [near,dist_triangle q x w,close,dp]
    have qpos:=hpos _ (stay b)
    change 0<h q at qpos
    have same:D.atlas.leaf q=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) qleaf
    have narrow:|h q|<θ*dist q w:=by
      rw [abs_of_pos qpos]
      have up:=small.trans_le (mul_le_mul_of_nonneg_right e2 dp.le)
      nlinarith only [hup,up,mul_le_mul_of_nonneg_left qrad tp.le,mul_pos tp dp]
    refine ⟨qleaf,close,hlo,hup,?_⟩
    intro v hv
    let A:=|inner ℝ (coordinateToEuclidean v) n|
    let V:=‖coordinateToEuclidean v‖
    have cap:=slopes ws nz flat (D.atlas.leaf_subset_regular xr qleaf) (dist_pos.mp (by linarith only [qrad,dp])) qnear narrow n (inner ℝ w n) (fun z hz=>side z (same ▸ hz)) v hv
    change dist q w*A≤C*(inner ℝ q n-inner ℝ w n)*V at cap
    rw [←inner_sub_left] at cap
    change dist q w*A≤C*h q*V at cap
    have bound:d*A≤4*C*h x*V:=by
      have u:0≤C*V:=mul_nonneg cp.le (norm_nonneg _)
      nlinarith only [cap,mul_le_mul_of_nonneg_right qrad (show 0≤A from abs_nonneg (inner ℝ (coordinateToEuclidean v) n)),mul_le_mul_of_nonneg_left hup u,mul_nonneg (mul_nonneg cp.le hp.le) (norm_nonneg (coordinateToEuclidean v))]
    refine ⟨bound,?_⟩
    have small':h x≤d/(16*C):=by
      have t:=small.le.trans (mul_le_mul_of_nonneg_right e4 dp.le)
      change h x≤1/(16*C)*d at t
      calc h x≤1/(16*C)*d:=t
           _=d/(16*C):=by ring
    have hcoef:= (le_div_iff₀ (by positivity:0<16*C)).mp small'
    have half:=mul_le_mul_of_nonneg_right hcoef (norm_nonneg (coordinateToEuclidean v))
    apply (mul_le_mul_iff_right₀ dp).mp
    nlinarith only [half,bound]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_sufficiently_shallow_primary_leaf_seed_near_one_nonzero_true_singularity_has_a_same_leaf_graph_of_proportional_radius_with_two_sided_height_and_small_tangent_slope
