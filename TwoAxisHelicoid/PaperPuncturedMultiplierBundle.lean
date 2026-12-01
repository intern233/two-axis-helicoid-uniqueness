import TwoAxisHelicoid.PaperPuncturedSignCoverGenerators
import TwoAxisHelicoid.PaperPuncturedSpinModelUniqueness
import TwoAxisHelicoid.PaperTorusSpinLineClassification
import Mathlib.Topology.VectorBundle.Constructions

/-! The ordinary pullback of the actual compact multiplier line to the
punctured torus, identified with the literal open subspace of its total
space. Its root cover is the restriction of the actual compact sign cover. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def puncturedTorusInclusion : C(PuncturedPeriodTorus L,PeriodTorus L) :=
  ⟨Subtype.val,continuous_subtype_val⟩

abbrev PuncturedMultiplierFiber :=
  (puncturedTorusInclusion L : PuncturedPeriodTorus L → PeriodTorus L) *ᵖ
    (analyticMultiplierBundleCore L χ).Fiber

instance : ∀ b,AddCommGroup (PuncturedMultiplierFiber L χ b) :=
  fun _ => inferInstanceAs (AddCommGroup ℂ)

def puncturedMultiplierTotalHomeomorph :
    Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) ≃ₜ PuncturedMultiplierLine L χ where
  toFun v := ⟨⟨v.1.1,v.2⟩,v.1.2⟩
  invFun v := ⟨⟨v.1.1,v.2⟩,v.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Pullback.continuous_lift ℂ (analyticMultiplierBundleCore L χ).Fiber
      (puncturedTorusInclusion L)).subtype_mk _
  continuous_invFun := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ (analyticMultiplierBundleCore L χ).Fiber
      (puncturedTorusInclusion L)).continuous_iff.mpr
    change Continuous (fun v : PuncturedMultiplierLine L χ =>
      ((⟨v.1.1,v.2⟩ : PuncturedPeriodTorus L),v.1))
    exact (((FiberBundle.continuous_proj ℂ (analyticMultiplierBundleCore L χ).Fiber).comp
      continuous_subtype_val).subtype_mk _).prodMk continuous_subtype_val

def puncturedMultiplierCoefficient (v : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ)) : ℂ :=
  multiplierQuadraticCoefficient L χ (puncturedMultiplierTotalHomeomorph L χ v).1

theorem puncturedMultiplierCoefficient_continuous : Continuous (puncturedMultiplierCoefficient L χ) :=
  (multiplierQuadraticCoefficient_continuous L χ).comp
    (continuous_subtype_val.comp (puncturedMultiplierTotalHomeomorph L χ).continuous)

theorem puncturedMultiplierCoefficient_homogeneous (b : PuncturedPeriodTorus L) (a : ℂ)
    (v : PuncturedMultiplierFiber L χ b) :
    puncturedMultiplierCoefficient L χ ⟨b,a • v⟩=a^2*puncturedMultiplierCoefficient L χ ⟨b,v⟩ := by
  change (a*(show ℂ from v))^2=a^2*(show ℂ from v)^2
  ring

theorem puncturedMultiplierCoefficient_surjective (b : PuncturedPeriodTorus L) :
    Function.Surjective (fun v : PuncturedMultiplierFiber L χ b =>
      puncturedMultiplierCoefficient L χ ⟨b,v⟩) := by
  intro c
  exact ⟨Complex.sqrt c,complex_sqrt_square c⟩

def puncturedMultiplierRootHomeomorph : PuncturedSignCover L χ ≃ₜ
    QuadraticLineRoots (PuncturedMultiplierFiber L χ) (puncturedMultiplierCoefficient L χ) := by
  let H₀ := multiplierSquareRootHomeomorph L χ
  let H₁ : PuncturedSignCover L χ ≃ₜ
      {r : MultiplierSquareRootCover L χ // r.1.1≠0} :=
    H₀.subtype (fun v => by
      exact (congrArg (fun b : PeriodTorus L => b≠0)
        (latticeSignToSquareRoot_projection L χ v)).symm.to_iff)
  let H₂ : {r : MultiplierSquareRootCover L χ // r.1.1≠0} ≃ₜ
      {v : PuncturedMultiplierLine L χ // multiplierQuadraticCoefficient L χ v.1=1} :=
    { toFun := fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩
      invFun := fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let H₃ : QuadraticLineRoots (PuncturedMultiplierFiber L χ) (puncturedMultiplierCoefficient L χ) ≃ₜ
      {v : PuncturedMultiplierLine L χ // multiplierQuadraticCoefficient L χ v.1=1} :=
    (puncturedMultiplierTotalHomeomorph L χ).subtype (fun _ => Iff.rfl)
  exact H₁.trans (H₂.trans H₃.symm)

theorem puncturedMultiplierRootHomeomorph_base (v : PuncturedSignCover L χ) :
    (puncturedMultiplierRootHomeomorph L χ v).1.1=puncturedSignCoverProjection L χ v := by
  apply Subtype.ext
  exact latticeSignToSquareRoot_projection L χ v.1

theorem puncturedMultiplierRootHomeomorph_deck (v : PuncturedSignCover L χ) :
    puncturedMultiplierRootHomeomorph L χ (puncturedSignDeck L χ v)=
      quadraticLineRootDeck (PuncturedMultiplierFiber L χ) (puncturedMultiplierCoefficient L χ)
        (puncturedMultiplierCoefficient_homogeneous L χ) (puncturedMultiplierRootHomeomorph L χ v) := by
  apply Subtype.ext
  apply (Bundle.TotalSpace.toProd (PuncturedPeriodTorus L) ℂ).injective
  apply Prod.ext
  · change (puncturedMultiplierRootHomeomorph L χ (puncturedSignDeck L χ v)).1.1=
      (puncturedMultiplierRootHomeomorph L χ v).1.1
    rw [puncturedMultiplierRootHomeomorph_base,puncturedMultiplierRootHomeomorph_base,
      puncturedSignDeck_projection]
  · let H₀ := multiplierSquareRootHomeomorph L χ
    have he := multiplierSquareRootDeck_neg L χ (H₀ v.1)
    change (H₀ (latticeSignCoverDeck L χ (H₀.symm (H₀ v.1)))).1=
      (⟨(H₀ v.1).1.1,-(H₀ v.1).1.2⟩ : (analyticMultiplierBundleCore L χ).TotalSpace) at he
    rw [H₀.symm_apply_apply] at he
    change (show ℂ from (H₀ (latticeSignCoverDeck L χ v.1)).1.2)=
      -(show ℂ from (H₀ v.1).1.2)
    exact congrArg (fun r : (analyticMultiplierBundleCore L χ).TotalSpace => (show ℂ from r.2)) he

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.puncturedMultiplierTotalHomeomorph
#print axioms TwoAxisHelicoid.Paper.puncturedMultiplierRootHomeomorph
#print axioms TwoAxisHelicoid.Paper.puncturedMultiplierRootHomeomorph_deck
