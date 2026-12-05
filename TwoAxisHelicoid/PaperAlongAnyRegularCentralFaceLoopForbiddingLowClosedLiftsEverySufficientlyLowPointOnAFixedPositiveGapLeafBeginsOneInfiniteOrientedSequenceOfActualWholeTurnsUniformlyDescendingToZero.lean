import TwoAxisHelicoid.PaperEveryPathInTheRegularPartOfTheCentralFlatFaceLiftsOnTheVerySamePositivePrimaryLeafFromEverySufficientlyLowTrueSeedWithMultiplicativelyControlledHeight
import TwoAxisHelicoid.PaperOnAnyTwoActualLowLiftsInALocallyInjectivelyProjectedSpatialSupportTheStrictHeightOrderIsTheSameAtEveryPairOfTimes
import TwoAxisHelicoid.PaperEveryFixedVerticalFiberAboveACompactRegularPieceOfTheCentralFaceContainsOnlyFinitelyManyPointsOfTheEntirePrimarySupportInEachPositiveLowNonflatHeightBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- An oriented infinite spiral of whole true primary-leaf lifts starts at every sufficiently low exact seed if low closed turns are geometrically excluded. The height of the entire k-th turn is bounded by one fixed multiple of its starting level. -/
theorem FirstMergerRawBlowdown.every_sufficiently_low_exact_point_of_a_fixed_positive_gap_leaf_above_a_regular_face_loop_with_no_low_closed_lift_begins_an_infinite_oriented_spiral_of_whole_turns_uniformly_descending_to_zero
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(loop:β 1=β 0)
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀a∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n a):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    (∃ε>0,∀γ:C(unitInterval,E3),(∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=P (β t) ∧ H (γ t)<ε)→γ 0≠γ 1)→
    ∃C>0,∃d>0,∀p∈D.atlas.leaf x,P p=P (β 0)→H p<d→
     ∃z:ℕ→E3,∃γ:ℕ→C(unitInterval,E3),z 0=p ∧
       (∀k,z k∈D.atlas.leaf x ∧ P (z k)=P (β 0)) ∧
       StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
       (∀k t,γ k t∈D.atlas.leaf x ∧ P (γ k t)=P (β t) ∧ 0<H (γ k t) ∧ H (γ k t)≤C*H (z k)) ∧
       ((∀k,γ k 0=z k ∧ γ k 1=z (k+1)) ∨ (∀k,γ k 1=z k ∧ γ k 0=z (k+1))):=by
  classical
  intro P H noTurn
  obtain ⟨ε,ep,pin⟩:=noTurn
  let τ:=unitInterval.symm
  let β':C(unitInterval,E3):=⟨β ∘ τ,β.continuous.comp unitInterval.continuous_symm⟩
  obtain ⟨C₁,c1,d₁,dp1,fwd⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β regular level
  obtain ⟨C₂,c2,d₂,dp2,rev⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β' (fun t=>regular _) (fun t=>level _)
  obtain ⟨r,rp,inj⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  obtain ⟨b,bp,bands⟩:=D.each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights flat (regular 0) (level 0)
  let C:=max 1 (max C₁ C₂)
  have oneC:1≤C:=le_max_left _ _
  have cp:0<C:=zero_lt_one.trans_le oneC
  let u:=min r (min ε (inner ℝ x n))
  have up:0<u:=lt_min rp (lt_min ep xp)
  let d:=min (u/C) (min b (min d₁ d₂))
  have dp:0<d:=lt_min (div_pos up cp) (lt_min bp (lt_min dp1 dp2))
  let S:={v:E3|v∈D.atlas.leaf x ∧ P v=P (β 0)}
  let G:=fun γ:C(unitInterval,E3)=>(∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=P (β t) ∧ H (γ t)<u) ∧ ∀t,H (γ t)≤C*max (H (γ 0)) (H (γ 1))
  have positive(v:E3)(inLeaf:v∈D.atlas.leaf x):0<H v:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    change 0 < inner ℝ n v
    rw [real_inner_comm];exact all _ inLeaf
  have equal {y z:E3}(pr:P y=P z)(ht:H y=H z):y=z:=by
    apply dist_le_zero.mp
    have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 y z
    change dist y z≤dist (P y) (P z)+|H y-H z| at line
    simpa only [pr,ht,dist_self,sub_self,abs_zero,add_zero] using line
  have strict(γ:C(unitInterval,E3))(g:G γ):H (γ 0)≠H (γ 1):=by
    apply mt (equal ((g.1 0).2.1.trans ((congrArg P loop).symm.trans (g.1 1).2.1.symm)))
    exact pin γ (fun t=>⟨(g.1 t).1,(g.1 t).2.1,(g.1 t).2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  have order(γ:C(unitInterval,E3))(g:G γ)(η:C(unitInterval,E3))(j:G η):H (γ 0)<H (η 0) ↔ H (γ 1)<H (η 1):=by
    apply on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time P H (continuous_const.inner continuous_id) D.L γ η
    · exact fun t=>⟨(D.atlas.leaf_subset_regular xr (g.1 t).1).1,(D.atlas.leaf_subset_regular xr (j.1 t).1).1⟩
    · exact fun t=>(g.1 t).2.1.trans (j.1 t).2.1.symm
    · intro t
      obtain ⟨leaf,project,top⟩:=j.1 t
      have pos:=positive _ leaf
      have small:H (η t)<r:=top.trans_le (min_le_left _ _)
      have near:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (η t) (β t)
      change _≤dist (P (η t)) (P (β t))+|H (η t)-inner ℝ n (β t)| at near
      rw [project,dist_self,zero_add,level,sub_zero,abs_of_pos pos] at near
      exact inj (β t) (mem_range_self _) _ (D.atlas.leaf_subset_regular xr leaf) (near.trans_lt small) pos small (gap _ ⟨pos,top.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
    · exact fun _ _ _ _=>equal
  refine ⟨C,cp,d,dp,?_⟩
  intro p pl proj low
  have pm:p∈S:=⟨pl,proj⟩
  have hp:=positive p pl
  have lim:C*H p<u:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (low.trans_le (min_le_left _ _))
  have pBound:H p<b:=low.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have small₁:H p<d₁:=low.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have small₂:H p<d₂:=low.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have inside(q:E3)(qs:q∈S):D.atlas.leaf q=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint q x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) qs.1
  obtain ⟨z,γ,z0,spec,dec,limit,ends⟩:=sufficiently_low_bidirectional_ordered_nonclosed_loop_lifts_with_finite_positive_fiber_bands_have_an_infinite_coherent_sequence_of_whole_turns_descending_to_zero H S G (fun v hv=>positive v hv.1) pm (by
    intro q qs cut
    have pq:=positive q qs.1
    obtain ⟨g,g0,all⟩:=fwd q (D.atlas.leaf_subset_regular xr qs.1) qs.2 pq (cut.trans_lt small₁)
    have ceiling(t:unitInterval):H (g t)≤C*H q:=(all t).2.2.2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) pq.le)
    refine ⟨g,⟨fun t=>⟨inside q qs ▸ (all t).1,(all t).2.1,(ceiling t).trans_lt ((mul_le_mul_of_nonneg_left cut cp.le).trans_lt lim)⟩,?_⟩,g0,inside q qs ▸ (all 1).1,(all 1).2.1.trans (congrArg P loop)⟩
    intro t;rw [g0];exact (ceiling t).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) cp.le)) (by
    intro q qs cut
    have pq:=positive q qs.1
    have pstart:P q=P (β' 0):=by simpa only [β',ContinuousMap.coe_mk,Function.comp_apply,τ,unitInterval.symm_zero,loop] using qs.2
    obtain ⟨g,g0,all⟩:=rev q (D.atlas.leaf_subset_regular xr qs.1) pstart pq (cut.trans_lt small₂)
    let f:C(unitInterval,E3):=⟨g ∘ τ,g.continuous.comp unitInterval.continuous_symm⟩
    have f0:f 0=g 1:=by simp [f,τ]
    have f1:f 1=q:=by simpa [f,τ] using g0
    have own(t:unitInterval):f t∈D.atlas.leaf x:=inside q qs ▸ (all (τ t)).1
    have pr(t:unitInterval):P (f t)=P (β t):=by simpa [f,β',τ] using (all (τ t)).2.1
    have ceiling(t:unitInterval):H (f t)≤C*H q:=(all (τ t)).2.2.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) pq.le)
    refine ⟨f,⟨fun t=>⟨own t,pr t,(ceiling t).trans_lt ((mul_le_mul_of_nonneg_left cut cp.le).trans_lt lim)⟩,?_⟩,f1,own 0,pr 0⟩
    intro t;rw [f1];exact (ceiling t).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) cp.le)) strict order (by
    intro t tp
    have ph:H p < inner ℝ x n:=by
      have coeff:H p≤C*H p:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right oneC hp.le
      exact (coeff.trans_lt lim).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨N,Nbound⟩:=bands (H p) hp pBound (fun v vh=>gap v ⟨vh.1,vh.2.trans ph.le⟩) t tp
    exact ⟨N,fun k f fi test=>Nbound k f fi (fun j=>⟨(D.atlas.leaf_subset_regular xr (test j).1.1).1,(test j).1.2,(test j).2⟩)⟩)
  refine ⟨z,γ,z0,fun i=>(spec i).1,dec,limit,?_,ends⟩
  intro k t
  have g: G (γ k):=(spec k).2
  have h:H (z (k+1))≤H (z k):=dec.antitone (Nat.le_succ k)
  have ht:max (H (γ k 0)) (H (γ k 1))=H (z k):=by
    rcases ends with pos|neg
    · rw [(pos k).1,(pos k).2,max_eq_left h]
    · rw [(neg k).1,(neg k).2,max_eq_right h]
  exact ⟨(g.1 t).1,(g.1 t).2.1,positive _ (g.1 t).1,ht ▸ g.2 t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_sufficiently_low_exact_point_of_a_fixed_positive_gap_leaf_above_a_regular_face_loop_with_no_low_closed_lift_begins_an_infinite_oriented_spiral_of_whole_turns_uniformly_descending_to_zero

