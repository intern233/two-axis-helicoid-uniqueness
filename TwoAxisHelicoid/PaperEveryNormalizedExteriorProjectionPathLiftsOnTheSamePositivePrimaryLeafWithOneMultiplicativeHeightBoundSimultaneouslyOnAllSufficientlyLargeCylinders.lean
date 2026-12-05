import TwoAxisHelicoid.PaperOneFiniteTimeSubdivisionPropagatesAOneSidedMultiplicativeHeightBoundOnTrueLiftedPathsUsingOnlyTheInitialHeightAndLocalGrowthFactor
import TwoAxisHelicoid.PaperEachLowExteriorPointOfAnyPositiveFirstMergerLeafEvenWithUnboundedHeightStartsAProportionalProjectionSectionWhoseHeightIsControlledByTheSeedAlone
set_option maxHeartbeats 1050000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- One normalized path in the closed exterior disk can be followed at
arbitrarily large physical radii, with the same height factor. -/
theorem one_time_modulus_gives_the_same_multiplicative_height_control_for_all_normalized_exterior_paths_on_all_sufficiently_large_primary_cylinders
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃B>0,∃ρ>0,∀τ>0,∃A≥(1:ℝ),∃d>0,∀β:C(unitInterval,ℂ),β 0=1 → (∀u,1≤‖β u‖) →
      (∀s t:unitInterval,dist s t<τ → dist (β s) (β t)<ρ) → ∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=β t*P y ∧ inner ℝ (γ t) n≤A*inner ℝ y n := by
  classical
  obtain ⟨B,bp,ρ,rp,δ,dp,chart⟩:=on_every_actual_positive_first_merger_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height D flat
  refine ⟨B,bp,ρ,rp,?_⟩
  intro τ τp
  obtain ⟨k,_,lift⟩:=a_fixed_subdivision_of_one_base_path_propagates_one_sided_multiplicative_height_bounds_on_every_continuous_local_lift (ContinuousMap.id unitInterval) τp
  let A:ℝ:=8^k
  have a1:1≤A:=one_le_pow₀ (by norm_num)
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨A,a1,δ/A,div_pos dp ap,?_⟩
  intro β base ext modulus y yr far hy
  let h:=fun z:E3=>inner ℝ z n
  let H:=innerSL ℝ n
  have act(z:E3):H z=h z:=real_inner_comm z n
  have pos:∀z∈D.atlas.leaf y,0<h z:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr hy.1.ne').resolve_right (fun bad=>hy.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  let rel:=fun (u:unitInterval) (z:E3)=>z∈D.atlas.leaf y ∧ P z=β u*P y
  have start:rel 0 y:=⟨D.atlas.mem_leaf_self _,by rw [base,one_mul]⟩
  obtain ⟨γ,sy,lifts⟩:=lift rel h y (A:=8) (by norm_num) hy.1.le start (by
    intro t q info bound
    have ql:=info.1
    have pr:=info.2
    have drop:‖P y‖≤‖q‖:=calc
      ‖P y‖=1*‖P y‖:=(one_mul _).symm
      _≤‖β t‖*‖P y‖:=mul_le_mul_of_nonneg_right (ext t) (norm_nonneg _)
      _=‖P q‖:=by rw [pr,norm_mul]
      _≤‖q‖:=pn q
    have bz:B<‖q‖:=far.trans_le drop
    have low:H q<δ*‖q‖:=by
      rw [act]
      have init:h y<(δ*‖P y‖)/A:=by simpa only [div_mul_eq_mul_div] using hy.2
      have mul:= (lt_div_iff₀ ap).mp init
      exact bound.trans_lt ((by simpa only [mul_comm (h y) A] using mul : A*h y<δ*‖P y‖).trans_le (mul_le_mul_of_nonneg_left drop dp.le))
    have eq:D.atlas.leaf q=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint q y).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) ql
    obtain ⟨F,fc,center,sec⟩:=chart q (D.atlas.leaf_subset_regular yr ql) bz P H act (fun v=>by rw [act];exact split v) (fun v hv=>by rw [act];exact pos _ (eq ▸ hv)) low
    let U:=(ContinuousMap.id unitInterval) ⁻¹' ball t τ
    have into(j:unitInterval)(hj:j∈U):β j*P y∈ball (P q) (ρ*‖q‖):=by
      apply mem_ball.mpr
      rw [pr,dist_eq_norm,←sub_mul,norm_mul]
      exact (mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using (modulus j t (mem_ball.mp hj)) : ‖β j-β t‖<ρ) (bp.trans far)).trans_le (mul_le_mul_of_nonneg_left drop rp.le)
    let f(j:unitInterval):E3:=if hj:j∈U then F ⟨β j*P y,into j hj⟩ else q
    have cs:Continuous (fun j:U=>(⟨β j.val*P y,into _ j.property⟩:ball (P q) (ρ*‖q‖))):=Continuous.subtype_mk ((β.continuous.comp continuous_subtype_val).mul continuous_const) _
    have cont:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (fc.comp cs).congr (fun j=>by simp [f,j.property])
    have ts:t∈U:=mem_ball_self τp
    refine ⟨f,cont,?_,?_⟩
    · rw [show f t=F ⟨β t*P y,into t ts⟩ from dite_eq_left ts];exact center _ pr.symm
    · intro j close
      have ju:j∈U:=mem_ball.mpr close
      rw [show f j=F ⟨β j*P y,into j ju⟩ from dite_eq_left ju]
      obtain ⟨leaf,proj,upper⟩:=sec (⟨β j*P y,into j ju⟩:ball (P q) (ρ*‖q‖))
      exact ⟨⟨eq ▸ leaf,proj⟩,by simpa only [act] using upper⟩)
  exact ⟨γ,sy,fun t=>⟨(lifts t).1.1,(lifts t).1.2,(lifts t).2⟩⟩
/-- One normalized path in the closed exterior disk can be followed at
arbitrarily large physical radii, with the same height factor. -/
theorem every_normalized_exterior_path_lifts_on_any_sufficiently_low_positive_primary_first_merger_leaf_with_one_height_factor_independent_of_its_physical_radius
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃B>0,∀β:C(unitInterval,ℂ),β 0=1 → (∀u,1≤‖β u‖) →
      ∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=β t*P y ∧ inner ℝ (γ t) n≤A*inner ℝ y n := by
  obtain ⟨B,bp,ρ,rp,all⟩:=one_time_modulus_gives_the_same_multiplicative_height_control_for_all_normalized_exterior_paths_on_all_sufficiently_large_primary_cylinders D flat P pn split
  refine ⟨B,bp,?_⟩
  intro β base exterior
  obtain ⟨τ,τp,modulus⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous β.continuous) ρ rp
  obtain ⟨A,a1,d,dp,lift⟩:=all τ τp
  exact ⟨A,a1,d,dp,lift β base exterior (fun j u near=>modulus near)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_time_modulus_gives_the_same_multiplicative_height_control_for_all_normalized_exterior_paths_on_all_sufficiently_large_primary_cylinders
#print axioms TwoAxisHelicoid.Paper.every_normalized_exterior_path_lifts_on_any_sufficiently_low_positive_primary_first_merger_leaf_with_one_height_factor_independent_of_its_physical_radius
