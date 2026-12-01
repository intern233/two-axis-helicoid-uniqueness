import TwoAxisHelicoid.HolomorphicSpinSectionBundle

/-! Global holomorphic sections for every multiplier spin line on every
marked complex torus. Both periods and all four sign characters are allowed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped Classical

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

theorem holomorphicMultiplierSection_constant
    (S : holomorphicMultiplierSections L χ) (z w : ℂ) :
    multiplierSectionPlane L χ S.1 z=multiplierSectionPlane L χ S.1 w := by
  let f := multiplierSectionPlane L χ S.1
  have hf : Differentiable ℂ f := S.property
  have hL : ∀ z u,u∈L.lattice → ‖f (z+u)‖=‖f z‖ := by
    intro z u hu
    have h := multiplierSectionPlane_translate L χ S.1 z ⟨u,hu⟩
    change f (z+u)=paritySign (χ ⟨u,hu⟩)*f z at h
    rw [h,norm_mul]
    rcases zmod_two_cases (χ ⟨u,hu⟩) with he | he <;>
      simp [he,paritySign_zero,paritySign_one]
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice
    (fun z => ‖f z‖) hf.continuous.norm hL).isBounded
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hfB : Bornology.IsBounded (range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C,?_⟩
    rintro _ ⟨v,rfl⟩
    simpa only [norm_norm] using hC ‖f v‖ ⟨v,rfl⟩
  exact hf.apply_eq_apply_of_bounded hfB z w

theorem holomorphicMultiplierSection_zero_of_character_ne_zero
    (hne : χ≠0) (S : holomorphicMultiplierSections L χ) : S=0 := by
  have hn : ∃ ν : L.lattice,χ ν≠0 := by
    by_contra h
    push Not at h
    exact hne (AddMonoidHom.ext h)
  obtain ⟨ν,hν⟩ := hn
  have hc : χ ν=1 := (zmod_two_cases (χ ν)).resolve_left hν
  have h := multiplierSectionPlane_translate L χ S.1 0 ν
  rw [holomorphicMultiplierSection_constant L χ S (0+ν.1) 0,hc,paritySign_one] at h
  have hzero : multiplierSectionPlane L χ S.1 0=0 := by linear_combination h / 2
  apply Subtype.ext
  apply multiplierSectionPlane_injective L χ
  funext z
  change multiplierSectionPlane L χ S.1 z=0
  exact (holomorphicMultiplierSection_constant L χ S z 0).trans hzero

def trivialMultiplierSectionsEquiv : holomorphicMultiplierSections L 0 ≃ₗ[ℂ] ℂ where
  toFun S := multiplierSectionPlane L 0 S.1 0
  invFun c := ⟨multiplierSectionFromScalar L 0 (fun _ => c) (by simp [paritySign_zero]),by
    change Differentiable ℂ (multiplierSectionPlane L 0 _)
    rw [multiplierSectionFromScalar_plane]
    exact differentiable_const c⟩
  left_inv S := by
    apply Subtype.ext
    apply multiplierSectionPlane_injective L 0
    rw [multiplierSectionFromScalar_plane]
    funext z
    exact (holomorphicMultiplierSection_constant L 0 S z 0).symm
  right_inv c := by
    change multiplierSectionPlane L 0 (multiplierSectionFromScalar L 0 (fun _ => c) _) 0=c
    rw [multiplierSectionFromScalar_plane]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem holomorphicMultiplierSections_finrank :
    Module.finrank ℂ (holomorphicMultiplierSections L χ)=if χ=0 then 1 else 0 := by
  classical
  by_cases h : χ=0
  · subst χ
    rw [ite_eq_left rfl,(trivialMultiplierSectionsEquiv L).finrank_eq]
    exact Module.finrank_self ℂ
  · rw [ite_eq_right h]
    let : Subsingleton (holomorphicMultiplierSections L χ) :=
      ⟨fun a b => (holomorphicMultiplierSection_zero_of_character_ne_zero L χ h a).trans
        (holomorphicMultiplierSection_zero_of_character_ne_zero L χ h b).symm⟩
    exact Module.finrank_zero_of_subsingleton

theorem analyticMultiplierSections_finrank :
    Module.finrank ℂ (MultiplierAnalyticSection L χ)=if χ=0 then 1 else 0 := by
  rw [← (holomorphicMultiplierSectionBundleEquiv L χ).finrank_eq,
    holomorphicMultiplierSections_finrank]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.holomorphicMultiplierSection_constant
#print axioms TwoAxisHelicoid.Paper.holomorphicMultiplierSections_finrank
#print axioms TwoAxisHelicoid.Paper.analyticMultiplierSections_finrank
