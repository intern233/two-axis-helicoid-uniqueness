import TwoAxisHelicoid.SectorHarnackChain
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
/-- A two-sided first exit is taken in the real angular covering coordinate. Every smaller angle is an actual point of the open chart; both endpoints lie in its closure. -/
theorem the_first_angular_side_of_an_open_logarithmic_chart_is_a_true_frontier_point_unless_the_prescribed_cutoff_is_reached
    {U : Set ℂ} (op : IsOpen U) {x C : ℝ} (cp : 0 < C) (seed : (⟨x,0⟩:ℂ)∈U) :
    ∃ b : ℝ, 0 < b ∧ b ≤ C ∧
    (∀ θ : ℝ, |θ| < b → (⟨x,θ⟩:ℂ)∈U) ∧
    (∀ θ : ℝ, |θ| ≤ b → (⟨x,θ⟩:ℂ)∈closure U) ∧
    (b=C ∨ (⟨x,b⟩:ℂ)∈frontier U ∨ (⟨x,-b⟩:ℂ)∈frontier U) := by
  let F := fun t : ℝ => (⟨x,t⟩:ℂ)
  have cf : Continuous F := by
    rw [show F=(fun t : ℝ => (x:ℂ)+(t:ℂ)*I) by funext t;apply Complex.ext <;> simp [F]]
    fun_prop
  let A := Icc (-C) C ∩ F ⁻¹' Uᶜ
  have compact : IsCompact A := isCompact_Icc.inter_right (op.isClosed_compl.preimage cf)
  by_cases bad : A.Nonempty
  · obtain ⟨t,ht,mn⟩ := compact.exists_isMinOn bad (f:=abs) continuous_abs.continuousOn
    have bp : 0 < |t| := abs_pos.mpr (fun e => ht.2 (by simpa [e,F] using seed))
    have bc : |t| ≤ C := abs_le.mpr ht.1
    have ins : ∀ θ : ℝ, |θ| < |t| → F θ ∈ U := by
      intro θ lt
      by_contra no
      have mem : θ∈A := ⟨abs_le.mp (lt.le.trans bc),no⟩
      exact lt.not_ge (mn mem)
    have m : MapsTo F (Ioo (-|t|) |t|) U := fun θ h => ins θ (abs_lt.mpr h)
    have cl := m.closure cf
    rw [closure_Ioo (by linarith only [bp] : -|t| ≠ |t|)] at cl
    have fe : F t ∈ frontier U := by
      rw [frontier,op.interior_eq]
      exact ⟨cl (abs_le.mp le_rfl),ht.2⟩
    refine ⟨|t|,bp,bc,ins,fun θ h => cl (abs_le.mp h),Or.inr ?_⟩
    rcases le_total 0 t with h|h
    · left;simpa only [abs_of_nonneg h] using fe
    · right;simpa only [abs_of_nonpos h,neg_neg] using fe
  · have inside : ∀ θ : ℝ, |θ|≤C → F θ ∈ U := by
      intro θ h
      by_contra no
      exact bad ⟨θ,abs_le.mp h,no⟩
    exact ⟨C,cp,le_rfl,fun θ h=>inside θ h.le,fun θ h=>subset_closure (inside θ h),Or.inl rfl⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_first_angular_side_of_an_open_logarithmic_chart_is_a_true_frontier_point_unless_the_prescribed_cutoff_is_reached
