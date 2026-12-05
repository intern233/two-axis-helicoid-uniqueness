import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralRegularFaceLifts
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem over_any_affine_flat_face_nearby_exterior_physical_tangents_have_tilt_bounded_by_their_relative_height_excess_and_at_most_one_quarter {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}{c:ℝ}(flat:IsFlatBlowdownPlane D.atlas n c):
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,B<‖x‖ → |inner ℝ x n-c|<d*‖x‖ → ∀v∈D.atlas.tangentPlane x,
      let u:=coordinateToEuclidean v
      ‖x‖*|inner ℝ u n|≤K*|inner ℝ x n-c| *‖u‖ ∧ |inner ℝ u n|≤‖u‖/4:=by
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fm flat
  obtain ⟨e,ef,eabs,veq⟩:∃e:ℝ,IsFlatBlowdownPlane D.atlas m e ∧ (∀q:E3,|inner ℝ q m-e|=|inner ℝ q n-c|) ∧ ∀u:E3,|inner ℝ u m|=|inner ℝ u n|:=by
    rcases parallel with same|opp
    · subst n;exact ⟨c,flat,fun _=>rfl,fun _=>rfl⟩
    · have eq:m= -n:=opp
      rw [eq]
      exact ⟨-c,flat_plane_neg_normal D.atlas flat,fun q=>by rw [inner_neg_right,neg_sub_neg,abs_sub_comm],fun u=>by rw [inner_neg_right,abs_neg]⟩
  refine ⟨max B (2*|c|/η),bp.trans_le (le_max_left _ _),min (η/2) ((1/4)/K),lt_min (half_pos ep) (div_pos (by norm_num) kp),K,kp,?_⟩
  intro x xr far hx v vt u
  have hB:= (le_max_left _ _).trans_lt far
  have xp:=bp.trans hB
  have deep:2*|c|<‖x‖*η:=(div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt far)
  have sx:=hx.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le)
  have kx:=hx.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) xp.le)
  have cone:|inner ℝ x m|<η*‖x‖:=by
    rw [veq]
    have triangle:|inner ℝ x n|≤|inner ℝ x n-c|+|c|:=by simpa only [sub_add_cancel] using abs_add_le (inner ℝ x n-c) c
    nlinarith only [triangle,sx,deep]
  have bound:=tilt x xr hB cone e ef v vt
  rw [veq,eabs] at bound
  refine ⟨bound,?_⟩
  have small:K*|inner ℝ x n-c|≤(1/4)*‖x‖:=calc
    _≤K*(((1/4)/K)*‖x‖):=mul_le_mul_of_nonneg_left kx kp.le
    _=_:=by field_simp
  apply le_of_mul_le_mul_left (a:=‖x‖) _ xp
  exact bound.trans ((mul_le_mul_of_nonneg_right small (norm_nonneg _)).trans_eq (by dsimp [u];ring))
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.over_any_affine_flat_face_nearby_exterior_physical_tangents_have_tilt_bounded_by_their_relative_height_excess_and_at_most_one_quarter
