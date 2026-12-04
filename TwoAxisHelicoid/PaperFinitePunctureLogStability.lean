import TwoAxisHelicoid.PaperLogCoverJacobiTrace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

/-- The Jacobi integral of the actual compact lifted tests converges to that
of the original test with inverse-square error in the window size. -/
theorem finite_puncture_log_cover_energy_approximation {ι:Type} [Fintype ι]
    (p:ι→ℂ) {U:Set ℂ} (op:IsOpen U) (P φ:ℂ→ℝ) (cP:ContinuousOn P U)
    (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆U)
    (away:∀ z∈tsupport φ,∀i,z≠p i) :
    ∃ M:ℝ,0≤M ∧ ∀ (n:ℕ) [NeZero n],
      HasCompactSupport (totalLogCoverTest p n φ) ∧ Integrable (logCoverJacobiTrace p n P φ) ∧
      (∫ z,planeGradientSq φ z-P z*φ z^2) ≤ ∫ z,logCoverJacobiTrace p n P φ z ∧
      (∫ z,logCoverJacobiTrace p n P φ z) ≤ (∫ z,planeGradientSq φ z-P z*φ z^2)+M/(n:ℝ)^2 := by
  classical
  obtain ⟨M,a0,first⟩:=compact_log_trace_integral_error p φ sf.continuous cf away 1
  obtain ⟨N,b0,second⟩:=compact_log_trace_integral_error p φ sf.continuous cf away Complex.I
  have bi:=compact_log_base_jacobi_integrable op P φ cP sf cf sub
  refine ⟨M+N,add_nonneg a0 b0,?_⟩
  intro n nn
  have A:=first n
  have B:=second n
  have trace : logCoverJacobiTrace p n P φ=
      fun z=>planeGradientSq φ z-P z*φ z^2+φ z^2*deckLogTraceError p n z 1+φ z^2*deckLogTraceError p n z Complex.I:=
    funext (logCoverJacobiTrace_eq p n P φ (sf.differentiable (by simp)) away)
  refine ⟨totalLogCoverTest_compact p n φ cf away,?_,?_⟩
  · rw [trace]
    exact (bi.add A.1).add B.1
  · let f:=fun z=>planeGradientSq φ z-P z*φ z^2
    let g:=fun z=>φ z^2*deckLogTraceError p n z 1
    let h:=fun z=>φ z^2*deckLogTraceError p n z Complex.I
    have intSum:(∫ z,logCoverJacobiTrace p n P φ z)=(∫ z,f z)+(∫ z,g z)+(∫ z,h z):=by
      calc
        _ = ∫ z,(f z+g z)+h z := by rw [trace]
        _ = (∫ z,f z+g z)+(∫ z,h z) := integral_add (show Integrable (fun z=>f z+g z) from bi.add A.1) B.1
        _ = _ := by rw [integral_add (f:=f) (g:=g) bi A.1]
    simp only [intSum,f,g,h,add_div]
    constructor
    · linarith only [A.2.1,B.2.1]
    · linarith only [A.2.2,B.2.2]

/-- For an arbitrary finite puncture set, nonnegativity on the genuine
compact logarithm-cover test sequence implies stability for the base test. -/
theorem finite_puncture_log_stability_descent {ι:Type} [Fintype ι]
    (p:ι→ℂ) {U:Set ℂ} (op:IsOpen U) (P φ:ℂ→ℝ) (cP:ContinuousOn P U)
    (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆U)
    (away:∀ z∈tsupport φ,∀i,z≠p i)
    (stable:∀ (n:ℕ) [NeZero n],0≤∫ z,logCoverJacobiTrace p n P φ z) :
    0≤∫ z,planeGradientSq φ z-P z*φ z^2 := by
  let Q:=∫ z,planeGradientSq φ z-P z*φ z^2
  change 0≤Q
  obtain ⟨M,M0,estimate⟩:=finite_puncture_log_cover_energy_approximation p op P φ cP sf cf sub away
  by_contra! neg
  have e:0< -Q:=neg_pos.mpr neg
  obtain ⟨n,large⟩:=exists_nat_gt (M/(-Q)+1)
  have npos:0<(n:ℝ):=by linarith only [large,div_nonneg M0 e.le]
  let _ : NeZero n:=⟨by exact_mod_cast npos.ne'⟩
  have one:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have small: M/(-Q)<(n:ℝ)^2:=by nlinarith only [large,mul_nonneg npos.le (sub_nonneg.mpr one)]
  have product: M<(n:ℝ)^2*(-Q):=(div_lt_iff₀ e).mp small
  have less: M/(n:ℝ)^2< -Q:=(div_lt_iff₀ (sq_pos_of_pos npos)).mpr (by linarith only [product])
  have zero:0≤Q+M/(n:ℝ)^2:=(stable n).trans (estimate n).2.2.2
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_puncture_log_cover_energy_approximation
#print axioms TwoAxisHelicoid.Paper.finite_puncture_log_stability_descent
