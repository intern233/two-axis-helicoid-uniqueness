import TwoAxisHelicoid.PaperMaterialCompactJetBounds
import TwoAxisHelicoid.PaperLogCoverJacobiTrace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set MeasureTheory Filter Topology
open scoped Topology ContDiff

theorem exists_material_rank_tolerance {ε:ℝ} (ep:0<ε) : ∃ n:ℕ,
    Real.sqrt (2/((n:ℝ)+1)) ≤ 1 ∧ Real.sqrt (2/((n:ℝ)+1))≤ε := by
  let d:=min 1 ε
  have dp:0<d:=lt_min zero_lt_one ep
  obtain ⟨n,hn⟩:=exists_nat_gt (2/d^2)
  have le:(2:ℝ)≤((n:ℝ)+1)*d^2:=by
    have h:=(div_lt_iff₀ (sq_pos_of_pos dp)).mp hn
    nlinarith only [h,sq_nonneg d]
  have sm:Real.sqrt (2/((n:ℝ)+1))≤d:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨dp.le,(div_le_iff₀ (by positivity)).mpr (by linarith [mul_comm ((n:ℝ)+1) (d^2)])⟩
  exact ⟨n,sm.trans (min_le_left _ _),sm.trans (min_le_right _ _)⟩

/-- The test energy inherits nonnegativity when actual nonnegative
energies approach it from below up to any uniform error on a fixed compact
set and agree with it outside that set. -/
theorem material_compact_energy_limit {K:Set ℂ} (kc:IsCompact K)
    (B:ℂ→ℝ) (bi:Integrable B) (C:ℝ)
    (approx:∀ ε>0,∃ Q:ℂ→ℝ,Integrable Q ∧ 0≤(∫ z,Q z) ∧
      (∀ z∈K,Q z≤B z+ε*C) ∧ (∀ z∉K,Q z=B z)) : 0≤∫ z,B z := by
  classical
  let h:=K.indicator (fun _ :ℂ=>(1:ℝ))
  have hi:Integrable h:=(integrable_indicator_iff kc.measurableSet).2 (integrableOn_const kc.measure_ne_top)
  let M:=C*∫ z,h z
  have bound (ε:ℝ) (ep:0<ε):0≤(∫ z,B z)+ε*M:=by
    obtain ⟨Q,qi,pos,localBound,outside⟩:=approx ε ep
    have ti:=hi.const_mul (ε*C)
    have cmp:=integral_mono qi (bi.add ti) (fun z=>show Q z≤B z+ε*C*h z by
      by_cases hz:z∈K
      · simpa [h,hz] using localBound z hz
      · simp [h,hz,outside z hz])
    have eq:(∫ z,B z+ε*C*h z)=(∫ z,B z)+ε*M:=by
      rw [integral_add bi ti,integral_const_mul]
      dsimp [M]
      ring
    exact pos.trans (cmp.trans_eq eq)
  have ev:∀ᶠ ε:ℝ in 𝓝[>] 0,0≤(∫ z,B z)+ε*M:=mem_of_superset self_mem_nhdsWithin bound
  have lim:Tendsto (fun ε:ℝ=>(∫ z,B z)+ε*M) (𝓝[>] 0) (𝓝 ((∫ z,B z)+0*M)):=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.continuousWithinAt
  simpa using ge_of_tendsto lim ev

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_material_rank_tolerance
#print axioms TwoAxisHelicoid.Paper.material_compact_energy_limit
