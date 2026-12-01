import TwoAxisHelicoid.PaperWeakMinimalAtlas

/-! Transport between an original smooth surface carrier and its actual
embedded image preserves the weak chart predicate and its derived harmonicity. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000

theorem homeomorph_chart_target {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (j : T ≃ₜ M) (d : OpenPartialHomeomorph M ℂ) :
    (j.toOpenPartialHomeomorph.trans d).target=d.target := by
  ext w
  change (w∈d.target ∧ d.symm w∈(univ : Set M)) ↔ w∈d.target
  simp

theorem homeomorph_chart_position {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (j : T ≃ₜ M) (d : OpenPartialHomeomorph M ℂ) (F : M → Fin 3 → ℝ) :
    (F ∘ j) ∘ (j.toOpenPartialHomeomorph.trans d).symm=F ∘ d.symm := by
  funext w
  change F (j (j.symm (d.symm w)))=F (d.symm w)
  rw [j.apply_symm_apply]

theorem weak_isothermal_chart_pullback {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (j : T ≃ₜ M) {F N : M → Fin 3 → ℝ} {d : OpenPartialHomeomorph M ℂ}
    (hd : WeakOrientedIsothermalChart F N d) :
    WeakOrientedIsothermalChart (F ∘ j) (N ∘ j) (j.toOpenPartialHomeomorph.trans d) := by
  intro w hw
  rw [homeomorph_chart_target] at hw
  have normal : (N ∘ j) ((j.toOpenPartialHomeomorph.trans d).symm w)=N (d.symm w) := by
    change N (j (j.symm (d.symm w)))=N (d.symm w)
    rw [j.apply_symm_apply]
  rw [homeomorph_chart_position,normal]
  exact hd w hw

theorem weak_minimal_chart_harmonic_transport {M T : Type*}
    [TopologicalSpace M] [TopologicalSpace T] [ChartedSpace ℂ T]
    (j : T ≃ₜ M) {F N : M → Fin 3 → ℝ}
    (embedded : IsEmbedding (F ∘ j))
    (regular : ∀ x,RegularImmersionChart (F ∘ j) (chartAt ℂ x))
    (minimal : ∀ x,coordinateMeanCurvature ((F ∘ j) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)=0)
    (normal : Continuous N)
    (weakCover : ∀ x : M,∃ d : OpenPartialHomeomorph M ℂ,
      WeakOrientedIsothermalChart F N d ∧ x∈d.source)
    {d : OpenPartialHomeomorph M ℂ} (hd : WeakOrientedIsothermalChart F N d) :
    RegularImmersionChart F d ∧ ∀ y∈d.target,
      HarmonicAt (F ∘ d.symm) y ∧ ConformalCoordinateDerivatives (F ∘ d.symm) y := by
  have cover : ∀ x : T,∃ e : OpenPartialHomeomorph T ℂ,
      WeakOrientedIsothermalChart (F ∘ j) (N ∘ j) e ∧ x∈e.source := by
    intro x
    obtain ⟨e,he,inside⟩ := weakCover (j x)
    exact ⟨j.toOpenPartialHomeomorph.trans e,weak_isothermal_chart_pullback j he,mem_univ x,inside⟩
  have h := weak_minimal_chart_harmonic embedded regular minimal (normal.comp j.continuous) cover
    (weak_isothermal_chart_pullback j hd)
  have hr := h.1
  have hh := h.2
  unfold RegularImmersionChart at hr ⊢
  rw [homeomorph_chart_target,homeomorph_chart_position] at hr hh
  exact ⟨hr,hh⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.weak_isothermal_chart_pullback
#print axioms TwoAxisHelicoid.Paper.weak_minimal_chart_harmonic_transport
