import TwoAxisHelicoid.PaperMultiplierSpinCharacter

/-! Removing the torus puncture does not identify distinct actual compact
spin models. The argument transports literal positive lifts along the two
actual generator curves which avoid the puncture. It proves injectivity of
restriction; existence for every arbitrary punctured spin line is separate. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 1200000
variable (L : PeriodPair) (χ ψ : L.lattice →+ ZMod 2)

abbrev PuncturedMultiplierLine :=
  {v : (analyticMultiplierBundleCore L χ).TotalSpace // v.1≠0}

variable (K : PuncturedMultiplierLine L χ ≃ₜ PuncturedMultiplierLine L ψ)
  (hμ : ∀ v,multiplierSpinCotangentMap L ψ (K v).1=multiplierSpinCotangentMap L χ v.1)

include hμ in
theorem puncturedMultiplierHomeomorph_base (v : PuncturedMultiplierLine L χ) :
    (K v).1.1=v.1.1 := congrArg (fun q : TorusCotangentTotal L => q.1) (hμ v)

theorem puncturedMultiplierHomeomorph_positive_lift
    (hμ : ∀ v,multiplierSpinCotangentMap L ψ (K v).1=multiplierSpinCotangentMap L χ v.1)
    (γ : unitInterval → PeriodTorus L) (hγ : ∀ s,γ s≠0)
    (h : HasClosedPositiveUnitLift L χ γ) : HasClosedPositiveUnitLift L ψ γ := by
  obtain ⟨g,hg,hclosed⟩ := h
  let v : C(unitInterval,PuncturedMultiplierLine L χ) :=
    ⟨fun s => ⟨(g s).1,by rw [congrFun hg s];exact hγ s⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk
        (fun s => by change (g s).1.1 ≠ 0; rw [congrFun hg s]; exact hγ s)⟩
  have hc : v 1=v 0 := by
    apply Subtype.ext
    change (g 1).1=(g 0).1
    exact congrArg (fun q : MultiplierPositiveUnit L χ => q.1) hclosed
  have hp (s : unitInterval) : MultiplierPositiveAtUnit L ψ (K (v s)).1 := by
    obtain ⟨r,hr,he⟩ := (g s).2
    refine ⟨r,hr,?_⟩
    change (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L ψ (K (v s)).1).2) 1=(r:ℂ)
    rw [hμ]
    exact he
  let f : C(unitInterval,MultiplierPositiveUnit L ψ) :=
    ⟨fun s => ⟨(K (v s)).1,hp s⟩,
      ((continuous_subtype_val.comp K.continuous).comp v.continuous).subtype_mk _⟩
  refine ⟨f,?_,?_⟩
  · funext s
    exact (puncturedMultiplierHomeomorph_base L χ ψ K hμ (v s)).trans (congrFun hg s)
  · exact Subtype.ext (congrArg (fun q => (K q).1) hc)

include hμ in
theorem puncturedMultiplierHomeomorph_positive_lift_iff
    (γ : unitInterval → PeriodTorus L) (hγ : ∀ s,γ s≠0) :
    HasClosedPositiveUnitLift L χ γ ↔ HasClosedPositiveUnitLift L ψ γ := by
  have hμi (v : PuncturedMultiplierLine L ψ) :
      multiplierSpinCotangentMap L χ (K.symm v).1=multiplierSpinCotangentMap L ψ v.1 := by
    have h := hμ (K.symm v)
    rw [K.apply_symm_apply] at h
    exact h.symm
  exact ⟨puncturedMultiplierHomeomorph_positive_lift L χ ψ K hμ γ hγ,
    puncturedMultiplierHomeomorph_positive_lift L ψ χ K.symm hμi γ hγ⟩

include hμ in
theorem puncturedMultiplierHomeomorph_character_eq : χ=ψ := by
  have hi (i : Fin 2) : χ (periodGeneratorPeriod L i)=ψ (periodGeneratorPeriod L i) := by
    let γ := (puncturedTorusGeneratorLoop L i).map continuous_subtype_val
    have hγ (s : unitInterval) : γ s≠0 := (puncturedTorusGeneratorLoop L i s).2
    have h := puncturedMultiplierHomeomorph_positive_lift_iff L χ ψ K hμ γ hγ
    rw [closedPositiveUnitLift_generator,closedPositiveUnitLift_generator] at h
    rcases zmod_two_cases (χ (periodGeneratorPeriod L i)) with hχ | hχ <;>
      rcases zmod_two_cases (ψ (periodGeneratorPeriod L i)) with hψ | hψ <;> simp_all
  apply (latticeCharacterPairEquiv L).injective
  exact Prod.ext (hi 0) (hi 1)

theorem compact_multiplier_restriction_injective :
    (∃ K : PuncturedMultiplierLine L χ ≃ₜ PuncturedMultiplierLine L ψ,
      ∀ v,multiplierSpinCotangentMap L ψ (K v).1=multiplierSpinCotangentMap L χ v.1) ↔ χ=ψ := by
  constructor
  · rintro ⟨K,hK⟩
    exact puncturedMultiplierHomeomorph_character_eq L χ ψ K hK
  · rintro rfl
    exact ⟨Homeomorph.refl _,fun _ => rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.puncturedMultiplierHomeomorph_character_eq
#print axioms TwoAxisHelicoid.Paper.compact_multiplier_restriction_injective
