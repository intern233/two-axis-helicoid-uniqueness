import TwoAxisHelicoid.PStarSurfaceSCStep
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Matrix
/-- Projected points at equal height must have equal winding number on an ordered graph over a log rectangle. -/
theorem a_strictly_ordered_material_logarithmic_graph_is_injective_on_every_open_rectangle_it_contains
    {M : Type*} {Y : M→Fin 3→ℝ} {y : M} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {φ : ℂ→M} {u : ℂ→ℝ} {U : Set ℂ}
    (graph : ∀z∈U,E (Y (φ z)-Y y)=logarithmicGraph u z)
    (ordered : ∀z∈U,z+logarithmicGraphStep∈U →sublinearSepSeparation u z<0)
    {a b c d : ℝ} (incl : {z:ℂ|a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d}⊆U) :
    Set.InjOn φ {z:ℂ|a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d} := by
  let R_box : Set ℂ := {z:ℂ|a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d}
  have hpi := Real.pi_pos
  change Set.InjOn φ R_box
  intro w₁ hw₁ w₂ hw₂ heq
  have hgr1 := graph w₁ (incl hw₁)
  have hgr2 := graph w₂ (incl hw₂)
  rw [heq] at hgr1
  have hlog := hgr1.symm.trans hgr2
  have hexp : Complex.exp w₁ = Complex.exp w₂ := Complex.ext (congrFun hlog 0) (congrFun hlog 1)
  have hu_eq : u w₁ = u w₂ := congrFun hlog 2
  have hdiff : Complex.exp (w₂ - w₁) = 1 := by rw [Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiff
  have hshift_lt : ∀ (a b : ℂ) (k_nat : ℕ), a ∈ R_box → b ∈ R_box → 0 < k_nat →
      b = a + ((k_nat : ℝ) : ℂ) * logarithmicGraphStep → u b < u a := by
    intro a b k_nat ha hb hk hba
    have hind : ∀ j : ℕ, j ≤ k_nat →
        u (a + ((j : ℝ) : ℂ) * logarithmicGraphStep) ≤ u a ∧
        (1 ≤ j → u (a + ((j : ℝ) : ℂ) * logarithmicGraphStep) < u a) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        obtain ⟨hle, _⟩ := ihj (by omega)
        have hj_box : a + ((j : ℝ) : ℂ) * logarithmicGraphStep ∈ R_box := by
          have hj_le : (j : ℝ) ≤ (k_nat : ℝ) := by exact_mod_cast (by omega : j ≤ k_nat)
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hbe : b.im = a.im + (k_nat : ℝ) * (2 * Real.pi) := by rw [hba]; simp [logarithmicGraphStep]
          have hje : (a + ((j : ℝ) : ℂ) * logarithmicGraphStep).im = a.im + (j : ℝ) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          exact ⟨by simp [logarithmicGraphStep]; exact ha.1, by simp [logarithmicGraphStep]; exact ha.2.1,
            by rw [hje]; nlinarith only [ha.2.2.1, hj_nn, hpi],
            by rw [hje]; nlinarith only [hb.2.2.2, hbe, hj_le, hpi]⟩
        have hj1_box : a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep ∈ R_box := by
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (k_nat : ℝ) := by exact_mod_cast hj
          have hj_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg (j + 1)
          have hbe : b.im = a.im + (k_nat : ℝ) * (2 * Real.pi) := by rw [hba]; simp [logarithmicGraphStep]
          have hje : (a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep).im =
              a.im + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          exact ⟨by simp [logarithmicGraphStep]; exact ha.1, by simp [logarithmicGraphStep]; exact ha.2.1,
            by rw [hje]; nlinarith only [ha.2.2.1, hj_nn, hpi],
            by rw [hje]; nlinarith only [hb.2.2.2, hbe, hj_le, hpi]⟩
        have hstep := ordered (a + ((j : ℝ) : ℂ) * logarithmicGraphStep) (incl hj_box)
          (by have h1 : a + ((j : ℝ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
                  a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep := by push_cast; ring
              rw [h1]; exact incl hj1_box)
        unfold sublinearSepSeparation at hstep
        have h1 : a + ((j : ℝ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
            a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep := by push_cast; ring
        rw [h1] at hstep
        exact ⟨by linarith only [hle, hstep], fun _ => by linarith only [hle, hstep]⟩
    rw [hba]; exact (hind k_nat le_rfl).2 hk
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · lift (-m) to ℕ using (by omega) with k_nat hk_nat
    have h1 : w₁ = w₂ + ((k_nat : ℝ) : ℂ) * logarithmicGraphStep := by
      have hm_eq : m = -(k_nat : ℤ) := by omega
      have hdiff_k : w₂ - w₁ = -(((k_nat : ℝ) : ℂ) * logarithmicGraphStep) := by
        rw [hm, hm_eq]; unfold logarithmicGraphStep; push_cast; ring
      linear_combination -hdiff_k
    exact absurd hu_eq (ne_of_lt (hshift_lt w₂ w₁ k_nat hw₂ hw₁ (by omega) h1))
  · simp at hm; exact (sub_eq_zero.mp hm).symm
  · lift m to ℕ using hm_pos.le with k_nat hk_nat
    have h1 : w₂ = w₁ + ((k_nat : ℝ) : ℂ) * logarithmicGraphStep := by
      have : w₂ - w₁ = ((k_nat : ℝ) : ℂ) * logarithmicGraphStep := by
        rw [hm]; unfold logarithmicGraphStep; push_cast; ring
      linear_combination this
    exact absurd hu_eq.symm (ne_of_lt (hshift_lt w₁ w₂ k_nat hw₁ hw₂ (by omega) h1))
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.a_strictly_ordered_material_logarithmic_graph_is_injective_on_every_open_rectangle_it_contains
