import TwoAxisHelicoid.PaperEveryEssentialTruePunctureHeightRepeatsAResidualSetOfExactRealFiberValues
import TwoAxisHelicoid.EvenMeromorphicDoublePole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- The character of the actual half-turn is the parity of the Laurent order. -/
theorem the_half_turn_character_of_a_meromorphic_puncture_is_the_parity_of_its_order
    {H:ℂ→ℂ}{c:ℂ}{n:ℤ}(mer:MeromorphicAt H 0)(hn:meromorphicOrderAt H 0=n)
    (symm:∀ᶠ z in 𝓝[≠] (0:ℂ),H (-z)=c*H z):
    (-1:ℂ)^n=c:=by
  obtain ⟨u,au,un,rep⟩:=(meromorphicOrderAt_eq_int_iff mer).mp hn
  have tn:Tendsto (fun z:ℂ=>-z) (𝓝[≠] (0:ℂ)) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [neg_zero] using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz using (neg_ne_zero.mpr hz)
  have eq:∀ᶠ z in 𝓝[≠] (0:ℂ), (-1:ℂ)^n*u (-z)=c*u z:=by
    filter_upwards [rep,tn.eventually rep,symm,self_mem_nhdsWithin] with z d e h zn
    rw [d,e] at h
    simp only [sub_zero,smul_eq_mul] at h
    rw [show -z=(-1:ℂ)*z by ring,mul_zpow] at h
    simp only [neg_one_mul] at h
    apply mul_left_cancel₀ (zpow_ne_zero n (show z≠0 from zn))
    linear_combination h
  have lim:Tendsto (fun z:ℂ=>(-1:ℂ)^n*u (-z)) (𝓝[≠] 0) (𝓝 ((-1:ℂ)^n*u 0)):=by
    have an:Tendsto (fun z:ℂ=>u (-z)) (𝓝[≠] (0:ℂ)) (𝓝 (u 0)):=au.continuousAt.continuousWithinAt.tendsto.comp tn
    exact tendsto_const_nhds.mul an
  have right:Tendsto (fun z:ℂ=>c*u z) (𝓝[≠] 0) (𝓝 (c*u 0)):=tendsto_const_nhds.mul au.continuousAt.continuousWithinAt.tendsto
  exact mul_right_cancel₀ un (tendsto_nhds_unique (lim.congr' eq) right)

/-- At an unbounded genuine odd height, the sole alternatives are a pole
of negative odd integral order and repeated exact real levels arbitrarily
close to the puncture. -/
theorem a_nonremovable_odd_axial_puncture_height_has_odd_pole_degree_or_residual_exact_fibers
    {H:ℂ→ℂ}{R:ℝ}(rp:0<R)(hol:∀z:ℂ,0<‖z‖→‖z‖<R→DifferentiableAt ℂ H z)
    (odd:∀ᶠ z in 𝓝[≠] (0:ℂ),H (-z)= -H z)(high:∀K:ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ),K<‖H z‖):
    (MeromorphicAt H 0 ∧ ∃n:ℤ,n<0 ∧ Odd n ∧ meromorphicOrderAt H 0=n) ∨
    (¬MeromorphicAt H 0 ∧ ∃U:ℕ→Set ℝ,(∀n,IsOpen (U n) ∧ Dense (U n)) ∧ Dense (⋂n,U n) ∧
      ∀a∈⋂n,U n,∀r>0,∃z:ℂ,0<‖z‖ ∧ ‖z‖<r ∧ H z=(a:ℂ)):=by
  by_cases mer:MeromorphicAt H 0
  · left
    have neg:meromorphicOrderAt H 0<0:=by
      by_contra! nn
      obtain ⟨c,lim⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg mer nn
      have eventual:=lim.norm.eventually_lt_const (show ‖c‖<‖c‖+1 by linarith)
      exact ((high (‖c‖+1)).and_eventually eventual).exists.elim (fun z h=>(lt_asymm h.1 h.2).elim)
    obtain ⟨n,e⟩:=WithTop.ne_top_iff_exists.mp neg.ne_top
    have sign:=the_half_turn_character_of_a_meromorphic_puncture_is_the_parity_of_its_order mer e.symm (c:=(-1:ℂ)) (odd.mono (fun z h=>by simpa only [neg_one_mul] using h))
    have no:¬Even n:=fun ev=>by rw [ev.neg_one_zpow] at sign;norm_num at sign
    exact ⟨mer,n,by exact_mod_cast (e ▸ neg),Int.not_even_iff_odd.mp no,e.symm⟩
  · exact Or.inr ⟨mer,an_essential_puncture_has_a_dense_residual_family_of_cofinally_repeated_real_fibers rp hol mer⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_half_turn_character_of_a_meromorphic_puncture_is_the_parity_of_its_order
#print axioms TwoAxisHelicoid.Paper.a_nonremovable_odd_axial_puncture_height_has_odd_pole_degree_or_residual_exact_fibers
