import TwoAxisHelicoid.PaperOnePairOfStrictlyInterleavedTrueInfiniteSpiralsOnTheVerySamePrimaryGapLeafHasTheSameHandednessAndOppositeOriginalOrientedNormalSignsEverywhereAlongEveryWholeTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- One ordinary spatial ball misses the origin, yet captures with a fixed margin both an arbitrary positive compact connector and arbitrarily many lifts over the whole indicated bottom disk. No convexity assumption on the connector is made. -/
theorem one_euclidean_ball_disjoint_from_the_origin_contains_with_a_fixed_margin_an_arbitrary_strictly_positive_compact_set_and_all_bounded_positive_vertical_lifts_of_a_floor_disk_away_from_the_origin
    {n w:E3}(unit:‖n‖=1)(floor:inner ℝ n w=0){ρ M:ℝ}(rad:0≤ρ)(outside:ρ<‖w‖){K:Set E3}
    (compact:IsCompact K)(nonempty:K.Nonempty)(positive:∀x∈K,0 < inner ℝ n x):
    ∃(c:E3)(r R:ℝ),0<r ∧ r<R ∧ R<‖c‖ ∧ K⊆ball c r ∧
      ∀y:E3,inner ℝ n y=0→dist y w≤ρ→∀h∈Icc (0:ℝ) M,y+h • n∈ball c r:=by
  classical
  let H:=innerSL ℝ n
  obtain ⟨p,pk,low⟩:=compact.exists_isMinOn nonempty H.continuous.continuousOn
  obtain ⟨q,qk,top⟩:=compact.exists_isMaxOn nonempty (continuous_id.dist continuous_const).continuousOn (f:=fun x:E3=>dist x w)
  let h:=H p
  have hp:0<h:=positive p pk
  let L:=dist q w
  let T:=max 1 M+L^2/(2*h)
  have tp:0<T:=(lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))
  have mt:M≤T:=(le_max_right _ _).trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))
  have bound:L^2≤2*T*h:=by
    have den:0<2*h:=by positivity
    have part:L^2/(2*h)≤T:=le_add_of_nonneg_left ((le_max_left 1 M).trans' zero_le_one)
    nlinarith only [(div_le_iff₀ den).mp part]
  let S:=(ρ+‖w‖)/2
  let B:=(S+‖w‖)/2
  have rs:ρ<S:=by dsimp [S];linarith only [outside]
  have sw:S<‖w‖:=by dsimp [S];linarith only [outside]
  have sb:S<B:=by dsimp [B];linarith only [sw]
  have bw:B<‖w‖:=by dsimp [B];linarith only [sw]
  let c:=w+T • n
  let r:=Real.sqrt (T^2+S^2)
  let R:=Real.sqrt (T^2+B^2)
  have sqr:r^2=T^2+S^2:=Real.sq_sqrt (by positivity)
  have sqR:R^2=T^2+B^2:=Real.sq_sqrt (by positivity)
  have sqc:‖c‖^2=‖w‖^2+T^2:=by
    change ‖w+T • n‖^2=_
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm n w,floor,mul_zero,mul_zero,add_zero,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
  have rp:0<r:=Real.sqrt_pos.mpr (by positivity)
  have Rn:0≤R:=Real.sqrt_nonneg _
  have sq(x:E3):dist x c^2=dist x w^2+T^2-2*T*H x:=by
    have ex:x-c=(x-w)-T • n:=by dsimp [c];abel
    rw [dist_eq_norm,ex,dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,real_inner_comm n w,floor,sub_zero,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
    change _=_+_ -2*T*inner ℝ n x
    rw [real_inner_comm x n];ring
  refine ⟨c,r,R,rp,?_,?_,?_,?_⟩
  · exact (sq_lt_sq₀ rp.le Rn).mp (by rw [sqr,sqR];linarith only [(sq_lt_sq₀ (rad.trans rs.le) (rad.trans (rs.le.trans sb.le))).mpr sb])
  · exact (sq_lt_sq₀ Rn (norm_nonneg c)).mp (by rw [sqR,sqc];linarith only [(sq_lt_sq₀ (rad.trans (rs.le.trans sb.le)) (norm_nonneg w)).mpr bw])
  · intro x xk
    apply (sq_lt_sq₀ dist_nonneg rp.le).mp
    rw [sq,sqr]
    have xh:h≤H x:=low xk
    have xl:dist x w≤L:=top xk
    nlinarith only [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr xl,bound,mul_le_mul_of_nonneg_left xh (show 0≤2*T by positivity),sq_pos_of_pos (rad.trans_lt rs)]
  · intro y yh yw u ub
    have ex:y+u • n-c=(y-w)+(u-T) • n:=by dsimp [c];rw [sub_smul];abel
    have d:dist (y+u • n) c^2=dist y w^2+(u-T)^2:=by
      rw [dist_eq_norm,ex,norm_add_sq_real,real_inner_smul_right,inner_sub_left,real_inner_comm n y,real_inner_comm n w,yh,floor,sub_zero,mul_zero,mul_zero,add_zero,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,dist_eq_norm]
    apply (sq_lt_sq₀ dist_nonneg rp.le).mp
    rw [d,sqr]
    have ut:u≤T:=ub.2.trans mt
    nlinarith only [(sq_le_sq₀ dist_nonneg rad).mpr yw,(sq_lt_sq₀ rad (rad.trans rs.le)).mpr rs,mul_nonneg ub.1 (sub_nonneg.mpr ut),mul_nonneg ub.1 tp.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_euclidean_ball_disjoint_from_the_origin_contains_with_a_fixed_margin_an_arbitrary_strictly_positive_compact_set_and_all_bounded_positive_vertical_lifts_of_a_floor_disk_away_from_the_origin

