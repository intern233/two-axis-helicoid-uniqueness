import TwoAxisHelicoid.PaperAlongAnyRegularCentralFaceLoopForbiddingLowClosedLiftsEverySufficientlyLowPointOnAFixedPositiveGapLeafBeginsOneInfiniteOrientedSequenceOfActualWholeTurnsUniformlyDescendingToZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- A physical return is witnessed on every point of a whole continuous path lying on the actual leaf of its initial point. -/
def FirstMergerRawBlowdown.positiveFacePathReturn
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(η:ℝ)(p q:E3):Prop:=
  ∃γ:C(unitInterval,E3),γ 0=p ∧ γ 1=q ∧ ∀t,
    γ t∈D.L\D.P ∧ γ t∈D.atlas.leaf p ∧ concentrationPlaneProjection flat.1 (γ t)=concentrationPlaneProjection flat.1 (β t) ∧ inner ℝ n (γ t)∈Ioo (0:ℝ) η

/-- The order and both directions apply simultaneously to *all* leaves of the primary support, so even intervening sheets on unrelated leaves are transported. -/
theorem FirstMergerRawBlowdown.every_regular_closed_central_face_path_transports_the_entire_ordered_low_positive_support_fiber_by_genuine_bidirectional_leaf_turns
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(loop:β 1=β 0)
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0)
    {b:ℝ}(bp:0<b)(gap:∀t∈Ioc (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n t):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let S:={q:E3|q∈D.L ∧ P q=P (β 0) ∧ 0<H q}
    ∃η>0,∃d>0,d≤η ∧ η≤b ∧
      (∀p∈S,H p<d→(∃q∈S,D.positiveFacePathReturn flat β η p q) ∧ (∃q∈S,D.positiveFacePathReturn flat β η q p)) ∧
      (∀{p q v w:E3},D.positiveFacePathReturn flat β η p q→D.positiveFacePathReturn flat β η v w→(H p<H v ↔ H q<H w)) ∧
      ∀α>0,∃N:ℕ,∀k:ℕ,∀u:Fin k→E3,Injective u→(∀i,u i∈S ∧ α≤H (u i) ∧ H (u i)≤d)→k≤N:=by
  classical
  intro P H S
  let τ:=unitInterval.symm
  let β':C(unitInterval,E3):=⟨β ∘ τ,β.continuous.comp unitInterval.continuous_symm⟩
  obtain ⟨C₁,c1,d₁,dp1,fwd⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β regular level
  obtain ⟨C₂,c2,d₂,dp2,rev⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β' (fun t=>regular _) (fun t=>level _)
  obtain ⟨r,rp,inject⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  obtain ⟨c,cp,bands⟩:=D.each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights flat (regular 0) (level 0)
  let η:=min r b
  have ep:0<η:=lt_min rp bp
  let d:=min (min d₁ d₂) (min (min (η/C₁) (η/C₂)) (min η (c/2)))
  have dp:0<d:=lt_min (lt_min dp1 dp2) (lt_min (lt_min (div_pos ep c1) (div_pos ep c2)) (lt_min ep (half_pos cp)))
  have de:d≤η:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have db:d≤b:=de.trans (min_le_right _ _)
  refine ⟨η,ep,d,dp,de,min_le_right _ _,?_,?_,?_⟩
  · intro p ps low
    have pr:P p=P (β 0):=ps.2.1
    have hp:0<H p:=ps.2.2
    have ns:p∉D.P:=by
      intro singular
      have nz:p≠0:=by rintro rfl;simp [H] at hp
      apply gap (H p) ⟨hp,low.le.trans db⟩
      rw [show H p=inner ℝ p n from real_inner_comm p n]
      exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat p singular nz
    have prg:p∈D.L\D.P:=⟨ps.1,ns⟩
    have sd:d≤ min (η/C₁) (η/C₂):=(min_le_right _ _).trans (min_le_left _ _)
    constructor
    · obtain ⟨g,g0,all⟩:=fwd p prg pr hp (low.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have ceiling:C₁*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ c1).mp (low.trans_le (sd.trans (min_le_left _ _)))
      have pos(t:unitInterval):0<H (g t):=(div_pos hp c1).trans_le (all t).2.2.1
      have regularG(t:unitInterval):=D.atlas.leaf_subset_regular prg (all t).1
      exact ⟨g 1,⟨(regularG 1).1,(all 1).2.1.trans (congrArg P loop),pos 1⟩,g,g0,rfl,fun t=>⟨regularG t,(all t).1,(all t).2.1,pos t,(all t).2.2.2.trans_lt ceiling⟩⟩
    · have start:P p=P (β' 0):=by simpa only [β',ContinuousMap.coe_mk,Function.comp_apply,τ,unitInterval.symm_zero,loop] using pr
      obtain ⟨g,g0,all⟩:=rev p prg start hp (low.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      let f:C(unitInterval,E3):=⟨g ∘ τ,g.continuous.comp unitInterval.continuous_symm⟩
      have f1:f 1=p:=by simpa [f,τ] using g0
      have own(t:unitInterval):f t∈D.atlas.leaf p:=(all (τ t)).1
      have same:D.atlas.leaf (f 0)=D.atlas.leaf p:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) (own 0)
      have proj(t:unitInterval):P (f t)=P (β t):=by simpa [f,β',τ] using (all (τ t)).2.1
      have ceiling:C₂*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ c2).mp (low.trans_le (sd.trans (min_le_right _ _)))
      have pos(t:unitInterval):0<H (f t):=(div_pos hp c2).trans_le (all (τ t)).2.2.1
      refine ⟨f 0,⟨(D.atlas.leaf_subset_regular prg (own 0)).1,proj 0,pos 0⟩,f,rfl,f1,?_⟩
      intro t
      exact ⟨D.atlas.leaf_subset_regular prg (own t),same.symm ▸ own t,proj t,pos t,(all (τ t)).2.2.2.trans_lt ceiling⟩
  · rintro p q v w ⟨g,rfl,rfl,gp⟩ ⟨f,rfl,rfl,fp⟩
    apply on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time P H (continuous_const.inner continuous_id) D.L g f
    · exact fun t=>⟨(gp t).1.1,(fp t).1.1⟩
    · exact fun t=>(gp t).2.2.1.trans (fp t).2.2.1.symm
    · intro t
      obtain ⟨fr,_,pr,lo,hi⟩:=fp t
      have small:H (f t)<r:=hi.trans_le (min_le_left _ _)
      have near:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (f t) (β t)
      change _≤dist (P (f t)) (P (β t))+|H (f t)-inner ℝ n (β t)| at near
      rw [pr,dist_self,zero_add,level,sub_zero,abs_of_pos lo] at near
      exact inject (β t) (mem_range_self _) _ fr (near.trans_lt small) lo small (gap _ ⟨lo,hi.le.trans (min_le_right _ _)⟩)
    · intro v _ w _ pr eq
      have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v w
      change _≤dist (P v) (P w)+|H v-H w| at line
      exact dist_le_zero.mp (by simpa only [pr,eq,dist_self,sub_self,abs_zero,add_zero] using line)
  · intro α ap
    have dc:d<c:=((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self cp)
    obtain ⟨N,count⟩:=bands d dp dc (fun v vh=>gap _ ⟨vh.1,vh.2.trans db⟩) α ap
    exact ⟨N,fun k u ui test=>count k u ui (fun j=>⟨(test j).1.1,(test j).1.2.1,(test j).2⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_regular_closed_central_face_path_transports_the_entire_ordered_low_positive_support_fiber_by_genuine_bidirectional_leaf_turns

