import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

/-- If ρ is a smooth boundary defining function, its squared gradient J is
strictly positive on the zero set. For bounded normalized Laplacian L the
identity Δlog ρ=(ρL−J)/ρ² therefore has a uniform upper bound throughout
the positive part of any compact set, including points approaching the boundary. -/
theorem compact_regular_boundary_log_weight_bound {M:Type*} [TopologicalSpace M]
    {K:Set M} (ck:IsCompact K) {ρ J L:M→ℝ}
    (cr:Continuous ρ) (cj:Continuous J) (cl:Continuous L)
    (regular:∀ q∈K,ρ q=0→0<J q) :
    ∃ C:ℝ,0≤C ∧ ∀ q∈K,0<ρ q→(ρ q*L q-J q)/(ρ q)^2≤C := by
  let B:=K ∩ {q|0≤ρ q*L q-J q} ∩ {q|0≤ρ q}
  have compactB:IsCompact B:=by
    exact (ck.inter_right (isClosed_le continuous_const ((cr.mul cl).sub cj))).inter_right (isClosed_le continuous_const cr)
  have positive(q:M)(hq:q∈B):0<ρ q:=by
    apply lt_of_le_of_ne hq.2
    intro eq
    have bad:=hq.1.2
    change 0≤ρ q*L q-J q at bad
    rw [←eq,zero_mul,zero_sub] at bad
    linarith only [regular q hq.1.1 eq.symm,bad]
  by_cases empty:B.Nonempty
  · have sub:B⊆K:=fun _ h=>h.1.1
    have ct:ContinuousOn (fun q=>(ρ q*L q-J q)/(ρ q)^2) B:=
      ((cr.continuousOn.mul cl.continuousOn).sub cj.continuousOn).div (cr.continuousOn.pow 2)
        (fun q h=>pow_ne_zero 2 (positive q h).ne')
    obtain ⟨p,hp,maxp⟩:=compactB.exists_isMaxOn empty ct
    exact ⟨max 0 ((ρ p*L p-J p)/(ρ p)^2),le_max_left _ _,fun q hq rp=>by
      by_cases sign:0≤ρ q*L q-J q
      · exact (maxp ⟨⟨hq,sign⟩,rp.le⟩).trans (le_max_right _ _)
      · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) (sq_nonneg _)).trans (le_max_left _ _)⟩
  · exact ⟨0,le_rfl,fun q hq rp=>by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      by_contra! sign
      exact empty ⟨q,⟨hq,sign.le⟩,rp.le⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_regular_boundary_log_weight_bound
