import TwoAxisHelicoid.SecondCountableLocalSetLimits
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric

/-- Eventual neighborhood hits by actual positioned points yield a
strict subsequence of actual points converging to the prescribed limit. -/
theorem local_set_hits_have_converging_points {E M : Type*} [PseudoMetricSpace E]
    (X : ℕ → M → E) {x : E}
    (hits : ∀ V∈𝓝 x, ∀ᶠ n in atTop, ∃ p : M, X n p∈V) :
    ∃ (φ : ℕ → ℕ) (p : ℕ → M), StrictMono φ ∧
      Tendsto (fun n => X (φ n) (p n)) atTop (𝓝 x) := by
  classical
  let V (k : ℕ) : Set ℕ := {n | ∃ p : M, dist (X n p) x<1/((k:ℝ)+1)}
  have eventual (k : ℕ) : V k∈(atTop : Filter ℕ) :=
    hits (ball x (1/((k:ℝ)+1))) (ball_mem_nhds x (by positivity))
  obtain ⟨φ,mono,near⟩ := (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop).subseq_mem eventual
  choose p distance using near
  refine ⟨φ,p,mono,Metric.tendsto_nhds.mpr ?_⟩
  intro ε εp
  have small : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1)<ε :=
    (tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 _ εp
  exact small.mono fun n hn => (distance n).trans hn

/-- A limit of actual points belongs to any local spatial set limit,
along any nontrivial filter finer than the original sequence filter. -/
theorem limit_of_actual_points_mem_spatial_limit {E M J : Type*} [TopologicalSpace E]
    {l : Filter J} [NeBot l] {X : J → M → E} {L : Set E}
    (outside : ∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in l, ∀ p : M, X n p∉V)
    (p : J → M) {x : E} (converges : Tendsto (fun n => X n (p n)) l (𝓝 x)) : x∈L := by
  by_contra absent
  obtain ⟨V,near,miss⟩ := outside x absent
  have visits : ∀ᶠ n in l, X n (p n)∈V := converges near
  obtain ⟨n,visit,avoid⟩ := (visits.and miss).exists
  exact avoid (p n) visit

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.local_set_hits_have_converging_points
#print axioms TwoAxisHelicoid.limit_of_actual_points_mem_spatial_limit
