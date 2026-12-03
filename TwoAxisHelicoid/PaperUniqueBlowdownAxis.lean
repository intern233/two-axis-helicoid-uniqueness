import TwoAxisHelicoid.PaperCurvatureProbeDominance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

variable {P E ι : Type*} [TopologicalSpace P] [Nonempty P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] [Finite ι]

/-- The singular and regular assertions are precisely pointwise assertions
about rescaled *physical* curvature. Compact uniformity at the other
markers and a common curvature constant are consequences. -/
def DetectsCurvatureDirection (markers : ι → E) (r : ℝ) (X : P → E) (κ : P → ℝ)
    (a : ℕ → ℝ) (i : ι) : Prop :=
  (∀ V∈𝓝 (markers i), ∀ B : ℝ, ∀ᶠ n in atTop,
    ∃ p, a n • X p ∈ V ∧ B < κ p / a n) ∧
  ∀ j, j≠i → ∀ x∈closedBall (markers j) r, ∃ V∈𝓝 x, ∃ B : ℝ,
    ∀ᶠ n in atTop, ∀ p, a n • X p ∈ V → κ p / a n ≤ B

theorem winner_of_detected_curvature_direction (markers : ι → E) (X : P → E)
    (proper : IsProperMap X) {κ : P → ℝ} (ck : Continuous κ) {r : ℝ} (rp : 0<r)
    {a : ℕ → ℝ} (pos : ∀ n, 0<a n) {i : ι}
    (detected : DetectsCurvatureDirection markers r X κ a i) :
    ∀ᶠ n in atTop, ∀ j, j≠i → blowdownCurvatureScore X κ (markers j) r (a n) <
      blowdownCurvatureScore X κ (markers i) r (a n) := by
  classical
  let K := ⋃ j : {j : ι // j≠i}, closedBall (markers j.val) r
  have compact : IsCompact K := isCompact_iUnion (fun j => isCompact_closedBall (markers j.val) r)
  obtain ⟨B,hB⟩ := eventual_uniform_bound_on_regular_compact atTop
    (fun n p => a n • X p) (fun n p => κ p / a n) compact (by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact detected.2 j.val j.property x hj)
  let C := max B 0
  have cp : 0≤C := le_max_right _ _
  have high := detected.1 (ball (markers i) (r/2)) (ball_mem_nhds _ (by linarith)) (2*C)
  filter_upwards [hB,high] with n lo hi
  obtain ⟨p,near,big⟩ := hi
  have h := (lt_div_iff₀ (pos n)).mp big
  have large : 2*(a n*C)<κ p := by linarith [show 2*(a n*C) = (2*C)*a n by ring]
  intro j other
  apply rescaled_curvature_mark_strictly_wins X proper ck rp (pos n) cp ⟨p,near,large⟩
  intro q hq
  have k : a n • X q ∈ K := mem_iUnion.mpr ⟨⟨j,other⟩,mem_closedBall.mpr (le_of_lt hq)⟩
  have b := (div_le_iff₀ (pos n)).mp ((lo q k).trans (le_max_left B 0))
  simpa only [C,mul_comm] using b

/-- Every convergent physical blowdown has the same candidate axis under
the subsequence, singularity and local regularity conclusions. No uniform
constants, normals, convergence rates, or chosen orientation are assumed. -/
theorem one_axis_for_all_blowdown_subsequences (markers : ι → E) (X : P → E)
    (proper : IsProperMap X) {κ : P → ℝ} (ck : Continuous κ) {r : ℝ} (rp : 0<r)
    (extract : ∀ a : ℕ → ℝ, (∀ n, 0<a n) → Tendsto a atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (i : ι), StrictMono φ ∧ DetectsCurvatureDirection markers r X κ (a ∘ φ) i) :
    ∃ i : ι,
      (∀ a : ℕ → ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
        ∀ j, DetectsCurvatureDirection markers r X κ a j → j=i) ∧
      ∀ a : ℕ → ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ DetectsCurvatureDirection markers r X κ (a ∘ φ) i := by
  let score := fun i => blowdownCurvatureScore X κ (markers i) r
  obtain ⟨i,R,rpos,all⟩ := continuous_scores_select_one_direction score
    (fun i _ tp => (proper_scale_curvature_score X proper ck (markers i) r tp).2) (by
      intro a pos shrink
      obtain ⟨φ,j,_,det⟩ := extract a pos shrink
      obtain ⟨n,hn⟩ := (winner_of_detected_curvature_direction markers X proper ck rp
        (fun n => pos (φ n)) det).exists
      exact ⟨φ n,j,hn⟩)
  have only (a : ℕ → ℝ) (pos : ∀ n,0<a n) (shrink : Tendsto a atTop (𝓝 0))
      (j : ι) (det : DetectsCurvatureDirection markers r X κ a j) : j=i := by
    by_contra other
    obtain ⟨n,small,win⟩ := ((shrink.eventually (gt_mem_nhds rpos)).and
      (winner_of_detected_curvature_direction markers X proper ck rp pos det)).exists
    exact (all (a n) ⟨pos n,small⟩ j other).asymm (win i (Ne.symm other))
  refine ⟨i,only,?_⟩
  intro a pos shrink
  obtain ⟨φ,j,mono,det⟩ := extract a pos shrink
  exact ⟨φ,mono,only _ (fun n => pos (φ n)) (shrink.comp mono.tendsto_atTop) j det ▸ det⟩

end TwoAxisHelicoid.Paper
