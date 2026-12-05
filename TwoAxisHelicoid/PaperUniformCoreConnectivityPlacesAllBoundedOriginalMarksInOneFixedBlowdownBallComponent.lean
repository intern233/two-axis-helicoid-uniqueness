import TwoAxisHelicoid.PaperAnyPositiveFlatLevelOfAnIsolatedUnmarkedBlowdownConfinesAllBoundedOriginalCoreComponentsBelowEveryPositiveHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The fixed proportion in the physical connectivity hypothesis converts directly
to a fixed observation radius, uniform in all the points of each rescaled ball. -/
theorem uniform_physical_core_connectivity_joins_all_bounded_marks_in_one_fixed_rescaled_ball
    (s : PaperSurface) (core : s.carrier)
    (conn : ∃ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ R ≥ B, ∀ q : s.carrier,
      ‖coordinateToEuclidean (s.position q)‖ < ε * R →
        q ∈ connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 R) core)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (pos : ∀ i, 0 < a i)
    (shrinks : Tendsto a l (𝓝 0)) (K : ℝ) (kp : 0 < K) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ T > (0:ℝ), ∀ᶠ i in l, ∀ q : s.carrier, ‖a i • X q‖ < K →
      q ∈ connectedComponentIn ((fun z => a i • X z) ⁻¹' ball 0 T) core := by
  intro X
  obtain ⟨ε,ep,B,bp,cover⟩ := conn
  let T := K / ε
  have tp : 0 < T := div_pos kp ep
  refine ⟨T,tp,?_⟩
  filter_upwards [shrinks.eventually_lt_const (div_pos tp bp)] with i hi q hq
  have ai := pos i
  have radius : B ≤ T / a i := ((le_div_iff₀ ai).2 (by
    simpa [mul_comm] using ((lt_div_iff₀ bp).1 hi).le))
  rw [norm_smul,Real.norm_of_nonneg ai.le] at hq
  have bound : ‖X q‖ < ε * (T / a i) := by
    rw [← mul_div_assoc,lt_div_iff₀ ai]
    have id : ε * T = K := by dsimp [T];field_simp
    rw [id,mul_comm]
    exact hq
  have domains : (fun z => a i • X z) ⁻¹' ball 0 T = X ⁻¹' ball 0 (T / a i) := by
    ext z
    simp only [mem_preimage,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ai.le]
    rw [lt_div_iff₀ ai,mul_comm]
  rw [domains]
  exact cover _ radius q bound

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_physical_core_connectivity_joins_all_bounded_marks_in_one_fixed_rescaled_ball
