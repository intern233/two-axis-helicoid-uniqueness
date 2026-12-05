import TwoAxisHelicoid.PaperAtEveryActualNonflatPositivePrimarySeedItsTrueHorizontalLevelComponentMeetsEveryLargerExactCylinderCenteredAtAnySpatialPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_positive_nonflat_height_mark_near_a_nonzero_central_singularity_forces_an_exact_conical_wall_contact_in_its_own_leaf_at_a_controlled_physical_distance
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀ε>0,ε≤η → ∃A>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 →
      ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let h:=fun z:E3=>inner ℝ (z-w) n
      ∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      A*dist x w<‖w‖ → 0<h x →
      ∃q∈D.atlas.leaf x,0<dist q w ∧ dist q w≤A*dist x w ∧ h q=ε*‖P (q-w)‖:=by
  obtain ⟨η,ep,K,k1,wall⟩:=every_sufficiently_shallow_positive_seed_of_a_nonflat_primary_leaf_near_a_true_nonzero_central_singularity_forces_an_actual_same_leaf_contact_with_the_conical_wall_within_a_universal_multiple_of_its_starting_radius D
  refine ⟨η,ep,?_⟩
  intro ε εp εs
  let B:=max K ε⁻¹
  let A:=max (16*K) ((1+ε)*B)
  have kp:=zero_lt_one.trans k1
  have bp:=kp.trans_le (le_max_left K ε⁻¹)
  have ap:0<A:=(mul_pos (by norm_num : 0<(16:ℝ)) kp).trans_le (le_max_left _ _)
  refine ⟨A,ap,?_⟩
  intro n w ws nz plane flat P h x xr gap near hp
  have px:‖P (x-w)‖≤dist x w:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
  have heq(v:E3):h v=inner ℝ v n:=by change inner ℝ (v-w) n=_;rw [inner_sub_left,plane,sub_zero]
  have hbound:h x≤dist x w:=by
    have g:=real_inner_le_norm (x-w) n
    rw [dist_eq_norm];change inner ℝ (x-w) n≤‖x-w‖;simpa only [flat.1,mul_one] using g
  have h1:K*‖P (x-w)‖<‖w‖/16:=by
    have big:=mul_le_mul_of_nonneg_right (show 16*K≤A from le_max_left _ _) (dist_nonneg (x:=x) (y:=w))
    have bound:=mul_le_mul_of_nonneg_left px kp.le
    linarith only [big,bound,near]
  have contact:∃q∈D.atlas.leaf x,0<‖P (q-w)‖ ∧ ‖P (q-w)‖≤B*dist x w ∧ h q=ε*‖P (q-w)‖:=by
    by_cases small:h x<ε*‖P (x-w)‖
    · obtain ⟨q,ql,rad,eq⟩:=wall ε εp εs ws nz plane flat x xr gap h1 ⟨hp,small⟩
      exact ⟨q,ql,rad.1,rad.2.le.trans (mul_le_mul (le_max_left _ _) px (norm_nonneg _) bp.le),eq⟩
    have enough:‖P (x-w)‖≤h x/ε:=(le_div_iff₀ εp).mpr (by rw [mul_comm];exact le_of_not_gt small)
    obtain ⟨C,_,_,inc,lev,hit⟩:=through_an_actual_nonflat_height_mark_one_connected_physical_horizontal_slice_meets_every_larger_cylinder_about_every_spatial_center D flat xr gap
    obtain ⟨q,qm,rad⟩:=hit w (h x/ε) enough
    refine ⟨q,inc qm,rad ▸ div_pos hp εp,?_,?_⟩
    · rw [rad,div_eq_inv_mul]
      exact mul_le_mul (le_max_right _ _) hbound hp.le bp.le
    · rw [rad,mul_div_cancel₀ _ εp.ne',heq q,heq x];exact lev q qm
  obtain ⟨q,ql,qp,bound,eq⟩:=contact
  have hq:0<h q:=eq ▸ mul_pos εp qp
  have pq:‖P (q-w)‖≤dist q w:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
  have estimate:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (q-w) 0
  change dist (q-w) 0≤dist (P (q-w)) (P 0)+|inner ℝ n (q-w)-inner ℝ n 0| at estimate
  rw [map_zero,inner_zero_right,sub_zero,dist_zero_right,show inner ℝ n (q-w)=h q from real_inner_comm _ _,abs_of_pos hq,eq] at estimate
  rw [dist_zero_right] at estimate
  refine ⟨q,ql,qp.trans_le pq,?_,eq⟩
  have e:dist q w≤(1+ε)*‖P (q-w)‖:=by rw [add_mul,one_mul,dist_eq_norm];exact estimate
  calc dist q w≤(1+ε)*(B*dist x w):=e.trans (mul_le_mul_of_nonneg_left bound (by linarith))
       _ = ((1+ε)*B)*dist x w:=(mul_assoc _ _ _).symm
       _ ≤ A*dist x w:=mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_nonflat_height_mark_near_a_nonzero_central_singularity_forces_an_exact_conical_wall_contact_in_its_own_leaf_at_a_controlled_physical_distance
