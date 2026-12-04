import TwoAxisHelicoid.PaperCutLeafLogarithm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex

/-- Compactness of an actual fixed-cone annulus follows from positive
half-space closedness of the leaf. Consequently an ambient continuous
logarithm on the cut leaf is uniformly bounded on every such annulus. -/
theorem cone_leaf_compact_annulus_log_bound (Λ:Set E3)(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)
    (split:∀v,‖v‖≤‖P v‖+|T v|)(closed:∀v∈closure Λ,0<T v→v∈Λ)
    (L:E3→ℂ)(cl:ContinuousOn L {v:E3|v∈Λ ∧ P v≠0}) {d r:ℝ}(dp:0<d)(rp:0<r)(R:ℝ):
    let K:={v:E3|v∈Λ ∧ T v=d*‖P v‖ ∧ r≤‖P v‖ ∧ ‖P v‖≤R}
    IsCompact K ∧ ∃B:ℝ,∀v∈K,‖L v‖≤B:=by
  let D:={v:E3|T v=d*‖P v‖ ∧ r≤‖P v‖ ∧ ‖P v‖≤R}
  let K:={v:E3|v∈Λ ∧ T v=d*‖P v‖ ∧ r≤‖P v‖ ∧ ‖P v‖≤R}
  have cd:IsClosed D:=(isClosed_eq T.continuous (continuous_const.mul P.continuous.norm)).inter
    ((isClosed_le continuous_const P.continuous.norm).inter (isClosed_le P.continuous.norm continuous_const))
  have eq:K=closure Λ∩D:=by
    ext v
    constructor
    · intro hv
      exact ⟨subset_closure hv.1,hv.2⟩
    · rintro ⟨vc,hd⟩
      have h0:0<T v:=hd.1 ▸ mul_pos dp (rp.trans_le hd.2.1)
      exact ⟨closed v vc h0,hd⟩
  have ck:IsClosed K:=eq ▸ isClosed_closure.inter cd
  have inc:K⊆closedBall 0 (R+d*R):=by
    intro v hv
    have bd:=split v
    rw [hv.2.1,abs_of_nonneg (mul_nonneg dp.le (norm_nonneg _))] at bd
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact bd.trans (add_le_add hv.2.2.2 (mul_le_mul_of_nonneg_left hv.2.2.2 dp.le))
  have comp:= (isCompact_closedBall (0:E3) (R+d*R)).of_isClosed_subset ck inc
  refine ⟨comp,comp.exists_bound_of_continuousOn (cl.mono (fun v hv=>⟨hv.1,norm_pos_iff.mp (rp.trans_le hv.2.2.1)⟩))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cone_leaf_compact_annulus_log_bound
