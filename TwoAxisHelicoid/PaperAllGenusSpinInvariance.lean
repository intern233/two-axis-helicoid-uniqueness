import TwoAxisHelicoid.PaperActualCompactSpinSectionDimension
import TwoAxisHelicoid.PaperSpinDifferenceDetectedByRegularCurves
import TwoAxisHelicoid.PaperCompactSurfaceSingularH1Finite
import TwoAxisHelicoid.PaperHolomorphicMapCotangentPullback

/-! All-genus (`g ≥ 0`) invariance of smooth spin structures (Section 8 Lemma 8.2(2)–(3)):
1. Smooth spin-isomorphic bundles over any Riemann surface have `ℂ`-linearly isomorphic
   `H⁰(Y, E)`, identical `finrank ℂ H⁰`, identical curve spin values, and vanishing
   `H¹(Y; ℤ/2)` difference class.
2. Pulling back a smooth spin bundle along any biholomorphism `F₀ : Y₁ ≃ₘ^ω Y` produces
   `ℂ`-linearly isomorphic `H⁰` spaces with identical `finrank ℂ H⁰`.
3. Any homeomorphism (in particular any biholomorphism) between compact connected Riemann
   surfaces of arbitrary genus induces a `ℤ/2`-linear equivalence on genuine singular
   `H₁(·; ℤ/2)` that preserves the literal normalized Gauss sum (Arf sign). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold BigOperators
set_option maxHeartbeats 2000000

section SpinIsomorphismInvariance

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E F : Y → Type*)
variable [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
  [∀ b, Module ℝ (F b)] [∀ b, IsScalarTower ℝ ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)) (hμ : IsSurfaceSpinSquare E μ)
  (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y := Y)) (hν : IsSurfaceSpinSquare F ν)

/-- Smoothly isomorphic spin bundles over any Riemann surface have `ℂ`-linearly isomorphic
original holomorphic-section spaces `H⁰`. -/
theorem surfaceSpinIsomorphic_H0_equiv (hiso : SurfaceSpinIsomorphic E F μ ν) :
    Nonempty (surfaceOriginalSpinH0 E μ hμ ≃ₗ[ℂ] surfaceOriginalSpinH0 F ν hν) := by
  obtain ⟨G, hG, hμν, _, _⟩ := hiso
  choose g hg using hG
  have hG_inv (b : Y) (w : F b) : G.symm ⟨b, w⟩ = ⟨b, (g b).symm w⟩ := by
    apply G.injective
    rw [G.apply_symm_apply, hg b ((g b).symm w), (g b).apply_symm_apply]
  have hνμ (v : Bundle.TotalSpace ℂ F) : μ (G.symm v) = ν v := by
    simpa only [G.apply_symm_apply] using (hμν (G.symm v)).symm
  let toFun : surfaceOriginalSpinH0 E μ hμ → surfaceOriginalSpinH0 F ν hν := fun s =>
    ⟨fun y => g y (s.1 y), by
      rw [surfaceOriginalSpinH0_mem]
      obtain ⟨hcont, hhol⟩ := (surfaceOriginalSpinH0_mem E μ hμ s.1).mp s.2
      have htot : (fun y => (⟨y, g y (s.1 y)⟩ : Bundle.TotalSpace ℂ F)) =
          G ∘ (fun y => (⟨y, s.1 y⟩ : Bundle.TotalSpace ℂ E)) := by
        funext y; exact (hg y (s.1 y)).symm
      refine ⟨htot ▸ G.continuous.comp hcont, ?_⟩
      have hsq : (fun y => ν ⟨y, g y (s.1 y)⟩) = (fun y => μ ⟨y, s.1 y⟩) := by
        funext y; rw [← hg y (s.1 y), hμν]
      exact hsq ▸ hhol⟩
  let invFun : surfaceOriginalSpinH0 F ν hν → surfaceOriginalSpinH0 E μ hμ := fun t =>
    ⟨fun y => (g y).symm (t.1 y), by
      rw [surfaceOriginalSpinH0_mem]
      obtain ⟨hcont, hhol⟩ := (surfaceOriginalSpinH0_mem F ν hν t.1).mp t.2
      have htot : (fun y => (⟨y, (g y).symm (t.1 y)⟩ : Bundle.TotalSpace ℂ E)) =
          G.symm ∘ (fun y => (⟨y, t.1 y⟩ : Bundle.TotalSpace ℂ F)) := by
        funext y; exact (hG_inv y (t.1 y)).symm
      refine ⟨htot ▸ G.symm.continuous.comp hcont, ?_⟩
      have hsq : (fun y => μ ⟨y, (g y).symm (t.1 y)⟩) = (fun y => ν ⟨y, t.1 y⟩) := by
        funext y; rw [← hG_inv y (t.1 y), hνμ]
      exact hsq ▸ hhol⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    map_add' := fun s₁ s₂ => by
      apply Subtype.ext; funext y; exact (g y).map_add (s₁.1 y) (s₂.1 y)
    map_smul' := fun c s => by
      apply Subtype.ext; funext y; exact (g y).map_smul c (s.1 y)
    left_inv := fun s => by
      apply Subtype.ext; funext y; exact (g y).symm_apply_apply (s.1 y)
    right_inv := fun t => by
      apply Subtype.ext; funext y; exact (g y).apply_symm_apply (t.1 y)
  }⟩

/-- Smoothly isomorphic spin bundles have equal `finrank ℂ H⁰` on any Riemann surface. -/
theorem surfaceSpinIsomorphic_H0_finrank_eq (hiso : SurfaceSpinIsomorphic E F μ ν) :
    Module.finrank ℂ (surfaceOriginalSpinH0 E μ hμ) =
      Module.finrank ℂ (surfaceOriginalSpinH0 F ν hν) := by
  obtain ⟨e⟩ := surfaceSpinIsomorphic_H0_equiv E F μ hμ ν hν hiso
  exact e.finrank_eq

/-- On any path-connected Riemann surface of arbitrary genus, smoothly isomorphic spin
bundles have vanishing homological spin-difference class in `H¹(Y; ℤ/2)`. -/
theorem surfaceSpinIsomorphic_differenceH1_eq_zero [PathConnectedSpace Y]
    (hiso : SurfaceSpinIsomorphic E F μ ν) :
    surfaceSpinDifferenceH1 E F μ ν hμ hν = 0 := by
  rw [surfaceSpinDifferenceH1_zero_iff_regular_winding_agrees]
  intro k _
  exact paper_lemma_8_2_part_4_general_surface_curve E F μ ν hμ hν hiso k.map k.smooth k.regular

end SpinIsomorphismInvariance

section BiholomorphicInvariance

/-- Pulling back a smooth spin structure along any biholomorphism `F₀ : Y₁ ≃ₘ^ω Y` induces
a `ℂ`-linear equivalence between original `H⁰` spaces (all genera, compact or noncompact). -/
theorem biholomorphic_pullback_H0_equiv {Y₁ Y : Type*}
    [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (F₀ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    Nonempty (surfaceOriginalSpinH0 (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ' ≃ₗ[ℂ]
      surfaceOriginalSpinH0 E μ hμ) := by
  intro hμ'
  let φ : ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) Y₁ Y ω := ⟨F₀, F₀.contMDiff⟩
  let ψ : ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) Y Y₁ ω := ⟨F₀.symm, F₀.symm.contMDiff⟩
  let pull : (∀ y, E y) → (∀ y₁, BiholomorphicSpinPullbackFiber F₀ E y₁) :=
    fun s y₁ => s (F₀ y₁)
  let push : (∀ y₁, BiholomorphicSpinPullbackFiber F₀ E y₁) → (∀ y, E y) :=
    fun t y => F₀.apply_symm_apply y ▸ (t (F₀.symm y) : E (F₀ (F₀.symm y)))
  have hpush_tot (t : ∀ y₁, BiholomorphicSpinPullbackFiber F₀ E y₁) (y : Y) :
      (⟨y, push t y⟩ : Bundle.TotalSpace ℂ E) = ⟨F₀ (F₀.symm y), t (F₀.symm y)⟩ := by
    have haux : ∀ (z : Y) (hz : z = y) (v : E z),
        (⟨y, hz ▸ v⟩ : Bundle.TotalSpace ℂ E) = ⟨z, v⟩ := by
      rintro _ rfl v; rfl
    exact haux (F₀ (F₀.symm y)) (F₀.apply_symm_apply y) (t (F₀.symm y))
  have hpull_eq (s : ∀ y, E y) :
      (fun y₁ => surfaceSpinPullbackTotal F₀ E μ ⟨y₁, pull s y₁⟩) =
      holomorphicMapCotangentPullback φ ∘
        (fun y₁ => (⟨y₁, (μ ⟨F₀ y₁, s (F₀ y₁)⟩).2⟩ : HolomorphicMapPulledBackCotangent φ)) := by
    funext y₁; rfl
  have hpush_eq (t : ∀ y₁, BiholomorphicSpinPullbackFiber F₀ E y₁) :
      (fun y => μ ⟨y, push t y⟩) =
      holomorphicMapCotangentPullback ψ ∘
        (fun y => (⟨y, (surfaceSpinPullbackTotal F₀ E μ ⟨F₀.symm y, t (F₀.symm y)⟩).2⟩ :
          HolomorphicMapPulledBackCotangent ψ)) := by
    funext y
    have hb : (μ ⟨y, push t y⟩).1 = y := hμ.1 _
    apply Bundle.TotalSpace.ext hb
    rw [hpush_tot t y]
    refine heq_of_eq ?_
    have hcomp := biholomorphic_mfderiv_right_inverse F₀ (F₀.symm y)
    have hfy : F₀ (F₀.symm y) = y := F₀.apply_symm_apply y
    have hcomp' : (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (F₀.symm y)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm y) =
        ContinuousLinearMap.id ℂ _ := by
      have haux : ∀ (z : Y) (hz : z = y),
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (F₀.symm y)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm z) =
            ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ) z) →
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (F₀.symm y)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm y) =
            ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ) y) := by
        rintro _ rfl h; exact h
      exact haux (F₀ (F₀.symm y)) hfy hcomp
    let α : ℂ →L[ℂ] ℂ := (μ ⟨F₀ (F₀.symm y), t (F₀.symm y)⟩).2
    change α = (α.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (F₀.symm y))).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm y)
    apply ContinuousLinearMap.ext
    intro v
    change α v = α ((mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (F₀.symm y)) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm y) v))
    have hv := congrArg (fun L : ℂ →L[ℂ] ℂ => L v) hcomp'
    exact (congrArg α hv).symm
  have invFun_mem (s : surfaceOriginalSpinH0 E μ hμ) :
      pull s.1 ∈ surfaceOriginalSpinH0 (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ' := by
    rw [surfaceOriginalSpinH0_mem]
    obtain ⟨hcont, hhol⟩ := (surfaceOriginalSpinH0_mem E μ hμ s.1).mp s.2
    refine ⟨?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro y₁
      have h := (FiberBundle.continuousAt_totalSpace _ _).mp ((hcont.comp F₀.continuous).continuousAt (x := y₁))
      exact (FiberBundle.continuousAt_totalSpace _ _).mpr ⟨continuousAt_id, h.2⟩
    · rw [hpull_eq s.1]
      have hsec : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
          (fun y₁ : Y₁ => (⟨y₁, (μ ⟨F₀ y₁, s.1 (F₀ y₁)⟩).2⟩ : HolomorphicMapPulledBackCotangent φ)) := by
        intro y₁
        have hcomp := (hhol (F₀ y₁)).comp y₁ (F₀.contMDiff y₁)
        have h2 := (Bundle.contMDiffAt_totalSpace.mp hcomp).2
        refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, ?_⟩
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        have hx : (μ ⟨F₀ x, s.1 (F₀ x)⟩).1 = F₀ x := hμ.1 _
        have hy : (μ ⟨F₀ y₁, s.1 (F₀ y₁)⟩).1 = F₀ y₁ := hμ.1 _
        change (trivializationAt (ℂ →L[ℂ] ℂ) (fun z => SurfaceCanonicalFiber z) (F₀ y₁)
            ⟨F₀ x, (μ ⟨F₀ x, s.1 (F₀ x)⟩).2⟩).2 =
          (trivializationAt (ℂ →L[ℂ] ℂ) (fun z => SurfaceCanonicalFiber z) (μ ⟨F₀ y₁, s.1 (F₀ y₁)⟩).1
            (μ ⟨F₀ x, s.1 (F₀ x)⟩)).2
        rw [hy]
        congr 1
        cases hm : μ ⟨F₀ x, s.1 (F₀ x)⟩ with
        | mk b v =>
          rw [hm] at hx; dsimp only at hx; subst b; rfl
      exact (holomorphicMapCotangentPullback_holomorphic φ).comp hsec
  have toFun_mem (t : surfaceOriginalSpinH0 (BiholomorphicSpinPullbackFiber F₀ E)
      (surfaceSpinPullbackTotal F₀ E μ) hμ') :
      push t.1 ∈ surfaceOriginalSpinH0 E μ hμ := by
    rw [surfaceOriginalSpinH0_mem]
    obtain ⟨hcont, hhol⟩ := (surfaceOriginalSpinH0_mem _ _ hμ' t.1).mp t.2
    refine ⟨?_, ?_⟩
    · have hlift := (Pullback.continuous_lift ℂ E (⟨F₀, F₀.continuous⟩ : C(Y₁, Y))).comp
        (hcont.comp F₀.symm.continuous)
      exact hlift.congr fun y => (hpush_tot t.1 y).symm
    · rw [hpush_eq t.1]
      have hsec : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
          (fun y : Y => (⟨y, (surfaceSpinPullbackTotal F₀ E μ ⟨F₀.symm y, t.1 (F₀.symm y)⟩).2⟩ :
            HolomorphicMapPulledBackCotangent ψ)) := by
        intro y
        have hcomp := (hhol (F₀.symm y)).comp y (F₀.symm.contMDiff y)
        have h2 := (Bundle.contMDiffAt_totalSpace.mp hcomp).2
        refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, ?_⟩
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        rfl
      exact (holomorphicMapCotangentPullback_holomorphic ψ).comp hsec
  have hpush_add (t₁ t₂ : ∀ y₁, BiholomorphicSpinPullbackFiber F₀ E y₁) :
      push (t₁ + t₂) = push t₁ + push t₂ := by
    funext y; dsimp only [push, Pi.add_apply]
    have haux : ∀ (z : Y) (hz : z = y) (v₁ v₂ : E z), hz ▸ (v₁ + v₂) = (hz ▸ v₁) + (hz ▸ v₂) := by
      rintro _ rfl v₁ v₂; rfl
    exact haux _ (F₀.apply_symm_apply y) _ _
  have hpush_smul (c : ℂ) (t : ∀ y₁, BiholomorphicSpinPullbackFiber F₀ E y₁) :
      push (c • t) = c • push t := by
    funext y; dsimp only [push, Pi.smul_apply]
    have haux : ∀ (z : Y) (hz : z = y) (v : E z), hz ▸ (c • v) = c • (hz ▸ v) := by
      rintro _ rfl v; rfl
    exact haux _ (F₀.apply_symm_apply y) _
  refine ⟨{
    toFun := fun t => ⟨push t.1, toFun_mem t⟩
    invFun := fun s => ⟨pull s.1, invFun_mem s⟩
    map_add' := fun t₁ t₂ => Subtype.ext (hpush_add t₁.1 t₂.1)
    map_smul' := fun c t => Subtype.ext (hpush_smul c t.1)
    left_inv := fun t => by
      apply Subtype.ext; funext y₁
      change @Eq.rec Y (F₀ (F₀.symm (F₀ y₁))) (fun a _ => E a) (t.1 (F₀.symm (F₀ y₁))) (F₀ y₁)
        (F₀.apply_symm_apply (F₀ y₁)) = (t.1 y₁ : E (F₀ y₁))
      have haux : ∀ (z₁ : Y₁) (hz : z₁ = y₁) (h2 : F₀ z₁ = F₀ y₁),
          @Eq.rec Y (F₀ z₁) (fun a _ => E a) (t.1 z₁) (F₀ y₁) h2 = (t.1 y₁ : E (F₀ y₁)) := by
        rintro _ rfl h2; rfl
      exact haux (F₀.symm (F₀ y₁)) (F₀.symm_apply_apply y₁) (F₀.apply_symm_apply (F₀ y₁))
    right_inv := fun s => by
      apply Subtype.ext; funext y
      change F₀.apply_symm_apply y ▸ s.1 (F₀ (F₀.symm y)) = s.1 y
      have haux : ∀ (z : Y) (hz : z = y), (hz ▸ s.1 z) = s.1 y := by
        rintro _ rfl; rfl
      exact haux (F₀ (F₀.symm y)) (F₀.apply_symm_apply y)
  }⟩

theorem biholomorphic_pullback_H0_finrank_eq {Y₁ Y : Type*}
    [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (F₀ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    Module.finrank ℂ (surfaceOriginalSpinH0 (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ') =
      Module.finrank ℂ (surfaceOriginalSpinH0 E μ hμ) := by
  intro hμ'
  obtain ⟨e⟩ := biholomorphic_pullback_H0_equiv F₀ E μ hμ
  exact e.finrank_eq

/-- Any homeomorphism induces a `ℤ/2`-linear equivalence on genuine singular `H₁(·; ℤ/2)`. -/
def homeomorphSingularH1Equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) : geometricSingularH1 X ≃ₗ[ZMod 2] geometricSingularH1 Y :=
  let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient
  let iso : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo φ
  (F.mapIso iso).toLinearEquiv

/-- On arbitrary compact connected Riemann surfaces of any genus `g ≥ 0`, any homeomorphism
(in particular any biholomorphism) preserves the literal normalized Gauss sum on `H₁(·; ℤ/2)`. -/
theorem homeomorph_normalized_gauss_sum_eq {X Y : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [ConnectedSpace Y]
    (φ : X ≃ₜ Y) (q : geometricSingularH1 Y → ZMod 2) :
    compactSingularH1NormalizedGaussSum (fun c => q (homeomorphSingularH1Equiv φ c)) =
      compactSingularH1NormalizedGaussSum q := by
  classical
  have _ := compact_riemann_surface_singular_H1_finite (X := X)
  have _ := compact_riemann_surface_singular_H1_finite (X := Y)
  let _ : Fintype (geometricSingularH1 X) := Fintype.ofFinite _
  let _ : Fintype (geometricSingularH1 Y) := Fintype.ofFinite _
  let e := (homeomorphSingularH1Equiv φ).toEquiv
  change (Real.sqrt (Fintype.card (geometricSingularH1 X)))⁻¹ *
      (∑ c : geometricSingularH1 X, (-1 : ℝ) ^ (q (e c)).val) =
    (Real.sqrt (Fintype.card (geometricSingularH1 Y)))⁻¹ *
      (∑ d : geometricSingularH1 Y, (-1 : ℝ) ^ (q d).val)
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun d => (-1 : ℝ) ^ (q d).val)]

end BiholomorphicInvariance

end TwoAxisHelicoid.Paper
