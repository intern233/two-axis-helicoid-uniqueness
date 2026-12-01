import TwoAxisHelicoid.PaperTorusBiholomorphicSpin
import TwoAxisHelicoid.PaperPuncturedSmoothSpinExtension
import TwoAxisHelicoid.PaperPuncturedSmoothSpinUniqueness
import TwoAxisHelicoid.PaperMultiplierSpinStructure
import TwoAxisHelicoid.PaperSpinOriginalHolomorphicSections
import TwoAxisHelicoid.PaperGenusOneIntersectionForm
import TwoAxisHelicoid.PaperFiniteQuadraticGaussSum
import TwoAxisHelicoid.GenusOneFromAnnularUniformization
import TwoAxisHelicoid.ProvedPlaneUniformization

/-!
# Lemma 8.2(1), Lemma 8.2(7), and Intrinsic Genus-1 Spin Structure Theory

This module transports the marked-torus spin extension, singular-`H₁` quadratic form,
holomorphic-section parity, and Arf basis criterion to **every** abstract compact
Hausdorff genus-1 Riemann surface `Ȳ`, using:
* `compact_torus_uniformization_from_an_annulus` + `annular_riemann_surface_uniformization_proved`,
* `compact_uniformization_mark_point`,
* `torus_spin_biholomorphic_pullback_quadratic` (biholomorphic naturality of `actualSpinQuadratic`),
* `punctured_smooth_spin_extension_exists` and `actual_compact_smooth_spin_restriction_injective`.

Main results:
* `paper_lemma_8_2_part_1_exists` and `paper_lemma_8_2_part_1_unique`: **Lemma 8.2(1)**
  (existence and uniqueness up to smooth spin isomorphism of compact smooth spin extension over
  a puncture `y₀ ∈ Ȳ` for every compact genus-1 Riemann surface `Ȳ`).
* `genusOneSpinQuadratic` and `genusOneSpinArf`: uniformization-independent intrinsic
  singular-`H₁` quadratic form and normalized Gauss-sum Arf invariant on every compact
  genus-1 Riemann surface `Ȳ`.
* `paper_lemma_8_2_part_2_genus_one`, `paper_lemma_8_2_part_4_genus_one`,
  `paper_lemma_8_2_part_5_genus_one`, `paper_lemma_8_2_part_6_genus_one`: intrinsic genus-1
  quadratic polarization, isomorphism invariance, biholomorphic naturality, and Atiyah parity.
* `paper_lemma_8_2_part_7`: **Lemma 8.2(7)** (Arf basis criterion on any basis of
  `geometricSingularH1 Ȳ` for every compact genus-1 Riemann surface `Ȳ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold Bundle BigOperators Classical
set_option maxHeartbeats 4000000

section InstancesAndHelpers

private def g1FiberCastEquiv {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) :
    E z₁ ≃ₗ[ℂ] E z₂ := by
  subst h
  exact LinearEquiv.refl ℂ (E z₁)

private theorem g1FiberCastEquiv_heq {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) (v : E z₁) :
    HEq (g1FiberCastEquiv E h v) v := by
  subst h
  rfl

private theorem g1FiberCastEquiv_symm_heq {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) (v : E z₂) :
    HEq ((g1FiberCastEquiv E h).symm v) v := by
  subst h
  rfl

instance analyticMultiplierBundle_moduleReal (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    (b : PeriodTorus L) : Module ℝ ((analyticMultiplierBundleCore L χ).Fiber b) :=
  inferInstanceAs (Module ℝ ℂ)

instance analyticMultiplierBundle_isScalarTower (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    (b : PeriodTorus L) : IsScalarTower ℝ ℂ ((analyticMultiplierBundleCore L χ).Fiber b) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

instance analyticMultiplierBundle_vectorBundleReal (L : PeriodPair) (χ : L.lattice →+ ZMod 2) :
    VectorBundle ℝ ℂ (analyticMultiplierBundleCore L χ).Fiber :=
  complexVectorBundleReal (analyticMultiplierBundleCore L χ).Fiber

instance analyticMultiplierBundle_contMDiffVectorBundleReal (L : PeriodPair)
    (χ : L.lattice →+ ZMod 2) :
    ContMDiffVectorBundle ∞ ℂ (analyticMultiplierBundleCore L χ).Fiber 𝓘(ℝ,ℂ) :=
  complexAnalyticVectorBundleReal (analyticMultiplierBundleCore L χ).Fiber

instance openSubsetSpin_isScalarTower {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] (u : U) :
    IsScalarTower ℝ ℂ (OpenSubsetSpinFiber U E u) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (E u.1))

theorem multiplierSpinCotangentMap_isSurfaceSpinSquare (L : PeriodPair) (χ : L.lattice →+ ZMod 2) :
    IsSurfaceSpinSquare (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ) := by
  obtain ⟨_, hsm, hsurj, hbase, hhom⟩ := multiplier_line_spin_structure L χ
  refine ⟨hbase, fun b a v => ?_, hsurj, hsm⟩
  exact hhom b v a

/-- Every compact Hausdorff Riemann surface homeomorphic to a torus admits a biholomorphic
uniformization `Y ≃ₘ^ω PeriodTorus L`. -/
theorem compact_genus_one_uniformization {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀) :
    AdmitsPeriodTorusUniformization Y :=
  compact_torus_uniformization_from_an_annulus mark annular_riemann_surface_uniformization_proved

/-- The punctured open subset `Y \ {y₀}` of a `T1` space `Y`. -/
def puncturedOpen {Y : Type*} [TopologicalSpace Y] [T1Space Y] (y₀ : Y) :
    TopologicalSpace.Opens Y :=
  ⟨{y : Y | y ≠ y₀}, isOpen_ne⟩

private theorem contMDiff_to_opens {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (U : TopologicalSpace.Opens Z) (f : X → U)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun x => (f x).1)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(hf.continuous.subtype_mk (fun y => (f y).2)).continuousAt, ?_⟩
  exact (contMDiffAt_iff.mp (hf x)).2

/-- Restriction of a biholomorphism `φ : Y ≃ₘ^ω PeriodTorus L` with `φ y₀ = 0` to the
punctured surfaces `Y \ {y₀} ≃ₘ^ω PeriodTorus L \ {0}`. -/
def puncturedBiholomorph {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {L : PeriodPair} (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (y₀ : Y) (hy₀ : φ y₀ = 0) :
    (puncturedOpen y₀) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L) where
  toFun y := ⟨φ y.1, fun h => y.2 (φ.injective (h.trans hy₀.symm))⟩
  invFun q := ⟨φ.symm q.1, fun h => q.2 ((φ.apply_symm_apply q.1).symm.trans ((congrArg φ h).trans hy₀))⟩
  left_inv y := Subtype.ext (φ.symm_apply_apply y.1)
  right_inv q := Subtype.ext (φ.apply_symm_apply q.1)
  contMDiff_toFun := contMDiff_to_opens (puncturedPeriodTorusOpen L) _
    (φ.contMDiff.comp (openSubsetHolomorphicInclusion (puncturedOpen y₀)).contMDiff)
  contMDiff_invFun := contMDiff_to_opens (puncturedOpen y₀) _
    (φ.symm.contMDiff.comp (openSubsetHolomorphicInclusion (puncturedPeriodTorusOpen L)).contMDiff)

/-- On an open subset `U ⊂ Y`, the inclusion of `SurfaceCotangentTotal (Y := U)` into
`SurfaceCotangentTotal (Y := Y)` is holomorphic. -/
theorem openSubset_cotangent_to_ambient_holomorphic {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] (U : TopologicalSpace.Opens Y) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (fun p : SurfaceCotangentTotal (Y := U) =>
        (⟨p.1.1, (show ℂ →L[ℂ] ℂ from p.2)⟩ : SurfaceCotangentTotal (Y := Y))) := by
  intro p₀
  let u₀ : U := p₀.1
  apply (contMDiffAt_hom_bundle
    (fun p : SurfaceCotangentTotal (Y := U) =>
      (⟨p.1.1, (show ℂ →L[ℂ] ℂ from p.2)⟩ : SurfaceCotangentTotal (Y := Y)))).mpr
  refine ⟨(openSubsetHolomorphicInclusion U).contMDiff.contMDiffAt.comp p₀
      (Bundle.contMDiffAt_proj _), ?_⟩
  have hid := ((contMDiffAt_hom_bundle (id : SurfaceCotangentTotal (Y := U) → _)).mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (id : SurfaceCotangentTotal (Y := U) → _) p₀)).2
  refine hid.congr_of_eventuallyEq ?_
  have hnb : ∀ᶠ p : SurfaceCotangentTotal (Y := U) in 𝓝 p₀,
      p.1 ∈ (chartAt ℂ u₀).source :=
    ((FiberBundle.continuous_proj (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := U))).continuousAt).eventually
      ((chartAt ℂ u₀).open_source.mem_nhds (mem_chart_source ℂ u₀))
  filter_upwards [hnb] with p hp
  have hpY : p.1.1 ∈ (chartAt ℂ u₀.1).source := hp.2
  have hsymm_eq : (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : Y → Type _) u₀.1).symmL ℂ p.1.1 =
      (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : U → Type _) u₀).symmL ℂ p.1 := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hpY,
      TangentBundle.symmL_trivializationAt_eq_core hp,
      tangentBundleCore_coordChange_achart,
      tangentBundleCore_coordChange_achart]
    let z : ℂ := chartAt ℂ u₀ p.1
    have hz : z ∈ (chartAt ℂ u₀).target := (chartAt ℂ u₀).map_source hp
    have hEq : ((chartAt ℂ p.1.1) ∘ (chartAt ℂ u₀.1).symm) =ᶠ[𝓝 z]
        ((chartAt ℂ p.1) ∘ (chartAt ℂ u₀).symm) := by
      filter_upwards [(chartAt ℂ u₀).open_target.mem_nhds hz] with w hw
      have hsymm : ((chartAt ℂ u₀).symm w : Y) = (chartAt ℂ u₀.1).symm w :=
        ((chartAt ℂ u₀.1).subtypeRestr_symm_eqOn ⟨u₀⟩ hw).symm
      change chartAt ℂ p.1.1 ((chartAt ℂ u₀.1).symm w) =
        chartAt ℂ p.1.1 (((chartAt ℂ u₀).symm w : Y))
      rw [hsymm]
    have hfd : fderiv ℂ ((chartAt ℂ p.1.1) ∘ (chartAt ℂ u₀.1).symm) z =
        fderiv ℂ ((chartAt ℂ p.1) ∘ (chartAt ℂ u₀).symm) z := hEq.fderiv_eq
    apply ContinuousLinearMap.ext
    intro (w : ℂ)
    simp only [mfld_simps, fderivWithin_univ]
    exact congrArg (fun f : ℂ →L[ℂ] ℂ => f w) hfd
  unfold ContinuousLinearMap.inCoordinates
  apply ContinuousLinearMap.ext
  intro (w : ℂ)
  simp only [ContinuousLinearMap.comp_apply, id_eq]
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ p.1.1
      ((show ℂ →L[ℂ] ℂ from p.2) ((trivializationAt ℂ (TangentSpace 𝓘(ℂ) : Y → Type _) u₀.1).symmL ℂ p.1.1 w)) =
    (Bundle.Trivial.trivialization U ℂ).continuousLinearMapAt ℂ p.1
      ((show ℂ →L[ℂ] ℂ from p.2) ((trivializationAt ℂ (TangentSpace 𝓘(ℂ) : U → Type _) u₀).symmL ℂ p.1 w))
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.continuousLinearMapAt_trivialization, hsymm_eq]
  rfl

/-- On an open subset `U ⊂ Y`, the inclusion of `SurfaceCotangentTotal (Y := U)` into
`SurfaceCotangentTotal (Y := Y)` is smooth. -/
theorem openSubset_cotangent_to_ambient_smooth {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] (U : TopologicalSpace.Opens Y) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun p : SurfaceCotangentTotal (Y := U) =>
        (⟨p.1.1, (show ℂ →L[ℂ] ℂ from p.2)⟩ : SurfaceCotangentTotal (Y := Y))) := by
  intro p
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (openSubset_cotangent_to_ambient_holomorphic U p)
  exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le le_top⟩

/-- Restriction to an open subset commutes with biholomorphic pullback of smooth spin structures. -/
theorem openSubset_pullback_commute {Y Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (U : TopologicalSpace.Opens Y) (V : TopologicalSpace.Opens Z)
    (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z) (φ₀ : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V)
    (hφ : ∀ u : U, (φ₀ u).1 = φ u.1)
    (E : Z → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Z))
    (_hμ : IsSurfaceSpinSquare E μ) :
    SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber U (BiholomorphicSpinPullbackFiber φ E))
      (BiholomorphicSpinPullbackFiber φ₀ (OpenSubsetSpinFiber V E))
      (openSubsetSpinSquare U (BiholomorphicSpinPullbackFiber φ E)
        (surfaceSpinPullbackTotal φ E μ))
      (surfaceSpinPullbackTotal φ₀ (OpenSubsetSpinFiber V E)
        (openSubsetSpinSquare V E μ)) := by
  let e_fib (u : U) :
      OpenSubsetSpinFiber U (BiholomorphicSpinPullbackFiber φ E) u ≃ₗ[ℂ]
        BiholomorphicSpinPullbackFiber φ₀ (OpenSubsetSpinFiber V E) u :=
    g1FiberCastEquiv E (hφ u).symm
  let F_to : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U (BiholomorphicSpinPullbackFiber φ E)) →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ₀ (OpenSubsetSpinFiber V E)) :=
    fun v => ⟨v.1, e_fib v.1 v.2⟩
  let F_inv : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ₀ (OpenSubsetSpinFiber V E)) →
      Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U (BiholomorphicSpinPullbackFiber φ E)) :=
    fun v => ⟨v.1, (e_fib v.1).symm v.2⟩
  have hF_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F_to := by
    intro v
    have hid := (Bundle.contMDiffAt_totalSpace.mp
      (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (id : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U (BiholomorphicSpinPullbackFiber φ E)) → _)
        v)).2
    refine Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, ?_⟩
    refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    have hx : (⟨(φ₀ x.1).1, e_fib x.1 x.2⟩ : Bundle.TotalSpace ℂ E) = ⟨φ x.1.1, x.2⟩ := by
      refine Bundle.TotalSpace.ext (hφ x.1) ?_
      exact g1FiberCastEquiv_heq E (hφ x.1).symm x.2
    change (trivializationAt ℂ E (φ₀ v.1).1 ⟨(φ₀ x.1).1, e_fib x.1 x.2⟩).2 =
      (trivializationAt ℂ E (φ v.1.1) ⟨φ x.1.1, x.2⟩).2
    rw [hφ v.1, hx]
  have hFi_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F_inv := by
    intro v
    have hid := (Bundle.contMDiffAt_totalSpace.mp
      (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (id : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ₀ (OpenSubsetSpinFiber V E)) → _)
        v)).2
    refine Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, ?_⟩
    refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    have hx : (⟨φ x.1.1, (e_fib x.1).symm x.2⟩ : Bundle.TotalSpace ℂ E) = ⟨(φ₀ x.1).1, x.2⟩ := by
      refine Bundle.TotalSpace.ext (hφ x.1).symm ?_
      exact g1FiberCastEquiv_symm_heq E (hφ x.1).symm x.2
    change (trivializationAt ℂ E (φ v.1.1) ⟨φ x.1.1, (e_fib x.1).symm x.2⟩).2 =
      (trivializationAt ℂ E (φ₀ v.1).1 ⟨(φ₀ x.1).1, x.2⟩).2
    rw [hφ v.1, hx]
  let K : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U (BiholomorphicSpinPullbackFiber φ E)) ≃ₜ
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ₀ (OpenSubsetSpinFiber V E)) :=
    { toFun := F_to
      invFun := F_inv
      left_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((e_fib v.1).symm_apply_apply v.2))
      right_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((e_fib v.1).apply_symm_apply v.2))
      continuous_toFun := hF_sm.continuous
      continuous_invFun := hFi_sm.continuous }
  refine ⟨K, fun u => ⟨e_fib u, fun _ => rfl⟩, fun v => ?_, hF_sm, hFi_sm⟩
  cases v with
  | mk u w =>
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have hmf_eq : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ u.1 = mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₀ u := by
      have h1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ ∘ (Subtype.val : U → Y)) u =
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ u.1).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u) :=
        mfderiv_comp u (φ.contMDiff.mdifferentiable (by simp) _)
          ((openSubsetHolomorphicInclusion U).contMDiff.mdifferentiable (by simp) _)
      have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) ((Subtype.val : V → Z) ∘ φ₀) u =
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : V → Z) (φ₀ u)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₀ u) :=
        mfderiv_comp u ((openSubsetHolomorphicInclusion V).contMDiff.mdifferentiable (by simp) _)
          (φ₀.contMDiff.mdifferentiable (by simp) _)
      have hfun : (φ ∘ (Subtype.val : U → Y)) = ((Subtype.val : V → Z) ∘ φ₀) :=
        funext fun x => (hφ x).symm
      rw [hfun, h2, mfderiv_openSubset_val U u, mfderiv_openSubset_val V (φ₀ u)] at h1
      apply ContinuousLinearMap.ext
      intro (z : ℂ)
      exact (congrArg (fun f : ℂ →L[ℂ] ℂ => f z) h1).symm
    have hpt : (⟨(φ₀ u).1, e_fib u w⟩ : Bundle.TotalSpace ℂ E) = ⟨φ u.1, w⟩ := by
      refine Bundle.TotalSpace.ext (hφ u) ?_
      exact g1FiberCastEquiv_heq E (hφ u).symm w
    have hmu : (show ℂ →L[ℂ] ℂ from (μ ⟨(φ₀ u).1, e_fib u w⟩).2) =
        (show ℂ →L[ℂ] ℂ from (μ ⟨φ u.1, w⟩).2) :=
      congrArg (fun p : SurfaceCotangentTotal (Y := Z) => (show ℂ →L[ℂ] ℂ from p.2))
        (congrArg μ hpt)
    apply ContinuousLinearMap.ext
    intro (z : ℂ)
    change (show ℂ →L[ℂ] ℂ from (μ ⟨(φ₀ u).1, e_fib u w⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : V → Z) (φ₀ u)) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₀ u) z)) =
      (show ℂ →L[ℂ] ℂ from (μ ⟨φ u.1, w⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ u.1) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u) z))
    rw [mfderiv_openSubset_val U u, mfderiv_openSubset_val V (φ₀ u), hmf_eq, hmu]
    rfl

/-- Pullback of a spin structure along a composition of biholomorphisms is smoothly isomorphic
to the iterated pullback. -/
theorem surfaceSpinIsomorphic_pullback_comp {X Y Z : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (φ : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (ψ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z)
    (E : Z → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Z)) :
    SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber φ (BiholomorphicSpinPullbackFiber ψ E))
      (BiholomorphicSpinPullbackFiber (φ.trans ψ) E)
      (surfaceSpinPullbackTotal φ (BiholomorphicSpinPullbackFiber ψ E)
        (surfaceSpinPullbackTotal ψ E μ))
      (surfaceSpinPullbackTotal (φ.trans ψ) E μ) := by
  let F_to : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ (BiholomorphicSpinPullbackFiber ψ E)) →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber (φ.trans ψ) E) :=
    fun v => ⟨v.1, v.2⟩
  let F_inv : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber (φ.trans ψ) E) →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ (BiholomorphicSpinPullbackFiber ψ E)) :=
    fun v => ⟨v.1, v.2⟩
  have hF_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F_to := by
    intro v
    have hid := (Bundle.contMDiffAt_totalSpace.mp
      (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (id : Bundle.TotalSpace ℂ
          (BiholomorphicSpinPullbackFiber φ (BiholomorphicSpinPullbackFiber ψ E)) → _) v)).2
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, hid⟩
  have hFi_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F_inv := by
    intro v
    have hid := (Bundle.contMDiffAt_totalSpace.mp
      (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (id : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber (φ.trans ψ) E) → _) v)).2
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, hid⟩
  let K : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ (BiholomorphicSpinPullbackFiber ψ E)) ≃ₜ
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber (φ.trans ψ) E) :=
    { toFun := F_to
      invFun := F_inv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := hF_sm.continuous
      continuous_invFun := hFi_sm.continuous }
  refine ⟨K, fun x => ⟨LinearEquiv.refl ℂ (E (ψ (φ x))), fun _ => rfl⟩, fun v => ?_, hF_sm, hFi_sm⟩
  cases v with
  | mk x w =>
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have hcomp : mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ.trans ψ) x =
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (φ x)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x) :=
      mfderiv_comp x (ψ.contMDiff.mdifferentiable (by simp) _)
        (φ.contMDiff.mdifferentiable (by simp) _)
    apply ContinuousLinearMap.ext
    intro (u : ℂ)
    change (show ℂ →L[ℂ] ℂ from (μ ⟨ψ (φ x), w⟩).2) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ.trans ψ) x) u) =
      (show ℂ →L[ℂ] ℂ from (μ ⟨ψ (φ x), w⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (φ x)) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x) u))
    rw [hcomp]
    rfl

end InstancesAndHelpers

section Lemma82Part1

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private theorem marked_uniformization_exists {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀)
    (y₀ : Y) :
    ∃ (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L), φ y₀ = 0 := by
  obtain ⟨L, H, hy₀, hH, hHi⟩ :=
    compact_uniformization_mark_point (compact_genus_one_uniformization mark) y₀
  exact ⟨L, biholomorphOfHomeomorph H hH hHi, hy₀⟩

private theorem punctured_open_smooth_spin_extension_exists (L : PeriodPair)
    (E : (puncturedPeriodTorusOpen L) → Type*)
    [instT : ∀ b, TopologicalSpace (E b)] [instA : ∀ b, AddCommGroup (E b)]
    [instM : ∀ b, Module ℂ (E b)] [instMR : ∀ b, Module ℝ (E b)]
    [instS : ∀ b, IsScalarTower ℝ ℂ (E b)]
    [instTS : TopologicalSpace (Bundle.TotalSpace ℂ E)] [instFB : FiberBundle ℂ E]
    [instVB : VectorBundle ℂ ℂ E] [instVBR : VectorBundle ℝ ℂ E]
    [instCVB : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)
    (hμ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (fun v => (μ v).1))
    (hbase : ∀ v : Bundle.TotalSpace ℂ E, (μ v).1.1 = v.1.1)
    (hhom : ∀ (b : puncturedPeriodTorusOpen L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b, a • v⟩).1.2) =
        a ^ 2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b, v⟩).1.2))
    (hsurj : Function.Surjective μ) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : Bundle.TotalSpace ℂ
          (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber) ≃ₜ
          Bundle.TotalSpace ℂ E,
        (∀ b, ∃ g : OpenSubsetSpinFiber (puncturedPeriodTorusOpen L)
            (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
          ∀ v, G ⟨b, v⟩ = ⟨b, g v⟩) ∧
        (∀ v, (μ (G v)).1 = multiplierSpinCotangentMap L χ ⟨v.1.1, v.2⟩) ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm :=
  @punctured_smooth_spin_extension_exists L E
    instT instA instM instMR instS instTS instFB instVB instVBR instCVB
    μ hμ hbase hhom hsurj

/-- On a compact genus-1 Riemann surface `Y` with a marked point `y₀`, the punctured smooth
spin extension data produced from `punctured_smooth_spin_extension_exists`. -/
theorem paper_lemma_8_2_part_1_data {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ) :
    ∃ (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L) (χ : L.lattice →+ ZMod 2),
      IsSurfaceSpinSquare
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
        (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
          (multiplierSpinCotangentMap L χ)) ∧
      SurfaceSpinIsomorphic
        (OpenSubsetSpinFiber (puncturedOpen y₀)
          (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber))
        E
        (openSubsetSpinSquare (puncturedOpen y₀)
          (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
          (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
            (multiplierSpinCotangentMap L χ)))
        μ := by
  obtain ⟨L, φ, hy₀⟩ := marked_uniformization_exists mark y₀
  let φ₀ : (puncturedOpen y₀) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L) :=
    puncturedBiholomorph φ y₀ hy₀
  let E_pt := BiholomorphicSpinPullbackFiber φ₀.symm E
  let μ_pt := surfaceSpinPullbackTotal φ₀.symm E μ
  have hμ_pt : IsSurfaceSpinSquare E_pt μ_pt := paper_definition_8_1_part_2 φ₀.symm E μ hμ
  let μ_tor : Bundle.TotalSpace ℂ E_pt → PuncturedTorusCotangentTotal L :=
    fun v => ⟨⟨v.1.1, (show ℂ →L[ℂ] ℂ from (μ_pt v).2)⟩, v.1.2⟩
  have hμ_tor_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v => (μ_tor v).1) := by
    have hcomp := (openSubset_cotangent_to_ambient_smooth (puncturedPeriodTorusOpen L)).comp
      hμ_pt.2.2.2
    refine hcomp.congr fun v => ?_
    have hb : (μ_pt v).1 = v.1 := hμ_pt.1 v
    cases h : μ_pt v with
    | mk b η =>
      have hbv : b = v.1 := by simpa only [h] using hb
      subst b
      rfl
  have hμ_tor_base : ∀ v : Bundle.TotalSpace ℂ E_pt, (μ_tor v).1.1 = v.1.1 := fun _ => rfl
  have hμ_tor_hom : ∀ (b : puncturedPeriodTorusOpen L) (a : ℂ) (v : E_pt b),
      (show ℂ →L[ℂ] ℂ from (μ_tor ⟨b, a • v⟩).1.2) =
      a ^ 2 • (show ℂ →L[ℂ] ℂ from (μ_tor ⟨b, v⟩).1.2) :=
    hμ_pt.2.1
  have hμ_tor_surj : Function.Surjective μ_tor := by
    rintro ⟨⟨q, η⟩, hq⟩
    obtain ⟨v, hv⟩ := hμ_pt.2.2.1 ⟨⟨q, hq⟩, η⟩
    refine ⟨v, Subtype.ext ?_⟩
    have hb : v.1 = ⟨q, hq⟩ := (hμ_pt.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    have h2 : (show ℂ →L[ℂ] ℂ from (μ_pt v).2) = η :=
      congrArg (fun p : SurfaceCotangentTotal (Y := puncturedPeriodTorusOpen L) =>
        (show ℂ →L[ℂ] ℂ from p.2)) hv
    refine Bundle.TotalSpace.ext (congrArg Subtype.val hb) (heq_of_eq h2)
  obtain ⟨χ, G, hG, hGsq, hGsm, hGism⟩ :=
    punctured_open_smooth_spin_extension_exists L E_pt μ_tor
      hμ_tor_sm hμ_tor_base hμ_tor_hom hμ_tor_surj
  have hsq_ext := paper_definition_8_1_part_2 φ (analyticMultiplierBundleCore L χ).Fiber
    (multiplierSpinCotangentMap L χ) (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ)
  refine ⟨L, φ, χ, hsq_ext, ?_⟩
  have hiso_pt : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
      E_pt
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
        (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ))
      μ_pt := by
    refine ⟨G, hG, fun v => ?_, hGsm, hGism⟩
    have h1 := hGsq v
    have hbaseG : (μ_pt (G v)).1 = (G v).1 := hμ_pt.1 (G v)
    obtain ⟨g, hg⟩ := hG v.1
    have hGv_base : (G v).1 = v.1 := by
      cases v with
      | mk b w => exact congrArg Bundle.TotalSpace.proj (hg w)
    refine Bundle.TotalSpace.ext (hbaseG.trans hGv_base) (heq_of_eq ?_)
    have h2 := congrArg (fun p : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from p.2)) h1
    apply ContinuousLinearMap.ext
    intro (z : ℂ)
    change (show ℂ →L[ℂ] ℂ from (μ_pt (G v)).2) z =
      (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ ⟨v.1.1, v.2⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : (puncturedPeriodTorusOpen L) → PeriodTorus L) v.1) z)
    rw [mfderiv_openSubset_val (puncturedPeriodTorusOpen L) v.1]
    exact congrArg (fun f : ℂ →L[ℂ] ℂ => f z) h2
  have hstep1 := openSubset_pullback_commute (puncturedOpen y₀) (puncturedPeriodTorusOpen L)
    φ φ₀ (fun _ => rfl) (analyticMultiplierBundleCore L χ).Fiber
    (multiplierSpinCotangentMap L χ) (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ)
  have hstep2 := surfaceSpinIsomorphic_pullback φ₀
    (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
    E_pt hiso_pt
  have hstep3 := surfaceSpinIsomorphic_pullback_symm_cancel φ₀.symm E μ hμ
  have hstep3' : SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber φ₀ E_pt) E
      (surfaceSpinPullbackTotal φ₀ E_pt μ_pt) μ := hstep3
  exact surfaceSpinIsomorphic_trans _ _ _ hstep1
    (surfaceSpinIsomorphic_trans _ _ _ hstep2 hstep3')

/-- Canonical compact extension fiber bundle on `Y` for a smooth spin structure `(E, μ)`
on `Y \ {y₀}` (Lemma 8.2(1)). -/
abbrev PuncturedGenusOneExtensionFiber {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ) : Y → Type :=
  let h := paper_lemma_8_2_part_1_data mark y₀ E μ hμ
  BiholomorphicSpinPullbackFiber h.choose_spec.choose
    (analyticMultiplierBundleCore h.choose h.choose_spec.choose_spec.choose).Fiber

/-- Canonical compact extension square map on `Y` (Lemma 8.2(1)). -/
def puncturedGenusOneExtensionSquare {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ) :
    Bundle.TotalSpace ℂ (PuncturedGenusOneExtensionFiber mark y₀ E μ hμ) →
      SurfaceCotangentTotal (Y := Y) :=
  let h := paper_lemma_8_2_part_1_data mark y₀ E μ hμ
  surfaceSpinPullbackTotal h.choose_spec.choose
    (analyticMultiplierBundleCore h.choose h.choose_spec.choose_spec.choose).Fiber
    (multiplierSpinCotangentMap h.choose h.choose_spec.choose_spec.choose)

/-- **Lemma 8.2(1) (Existence)**: every smooth spin structure `(E, μ)` on `Y \ {y₀}` extends
to a smooth spin structure on the compact genus-1 Riemann surface `Y`. -/
theorem paper_lemma_8_2_part_1_exists {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ) :
    IsSurfaceSpinSquare
      (PuncturedGenusOneExtensionFiber mark y₀ E μ hμ)
      (puncturedGenusOneExtensionSquare mark y₀ E μ hμ) ∧
    SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀) (PuncturedGenusOneExtensionFiber mark y₀ E μ hμ))
      E
      (openSubsetSpinSquare (puncturedOpen y₀)
        (PuncturedGenusOneExtensionFiber mark y₀ E μ hμ)
        (puncturedGenusOneExtensionSquare mark y₀ E μ hμ))
      μ :=
  (paper_lemma_8_2_part_1_data mark y₀ E μ hμ).choose_spec.choose_spec.choose_spec

/-- Canonical homeomorphism between the total space of `OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) F`
and `PuncturedActualSpinLine L F`. -/
private def openSubsetToPuncturedLine (L : PeriodPair) (F : PeriodTorus L → Type*)
    [∀ b, TopologicalSpace (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] :
    Bundle.TotalSpace ℂ (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) F) ≃ₜ
      PuncturedActualSpinLine L F where
  toFun v := ⟨⟨v.1.1, v.2⟩, v.1.2⟩
  invFun v := ⟨⟨v.1.1, v.2⟩, v.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Pullback.continuous_lift ℂ F
      (⟨Subtype.val, continuous_subtype_val⟩ : C((puncturedPeriodTorusOpen L), PeriodTorus L))).subtype_mk _
  continuous_invFun := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ F
      (⟨Subtype.val, continuous_subtype_val⟩ : C((puncturedPeriodTorusOpen L), PeriodTorus L))).continuous_iff.mpr
    change Continuous (fun v : PuncturedActualSpinLine L F =>
      ((⟨v.1.1, v.2⟩ : (puncturedPeriodTorusOpen L)), v.1))
    exact (((FiberBundle.continuous_proj ℂ F).comp
      continuous_subtype_val).subtype_mk _).prodMk continuous_subtype_val

/-- **Lemma 8.2(1) (Uniqueness)**: on any compact genus-1 Riemann surface `Y`, two smooth spin
structures `(E₁, μ₁)` and `(E₂, μ₂)` whose restrictions to `Y \ {y₀}` are smoothly spin-isomorphic
are smoothly spin-isomorphic on all of `Y`. -/
theorem paper_lemma_8_2_part_1_unique {L₀ : PeriodPair} (mark : Y ≃ₜ PeriodTorus L₀) (y₀ : Y)
    (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (hres : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀) E₁)
      (OpenSubsetSpinFiber (puncturedOpen y₀) E₂)
      (openSubsetSpinSquare (puncturedOpen y₀) E₁ μ₁)
      (openSubsetSpinSquare (puncturedOpen y₀) E₂ μ₂)) :
    SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂ := by
  obtain ⟨L, φ, hy₀⟩ := marked_uniformization_exists mark y₀
  let φ₀ : (puncturedOpen y₀) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L) :=
    puncturedBiholomorph φ y₀ hy₀
  let F₁ := BiholomorphicSpinPullbackFiber φ.symm E₁
  let F₂ := BiholomorphicSpinPullbackFiber φ.symm E₂
  let ν₁ := surfaceSpinPullbackTotal φ.symm E₁ μ₁
  let ν₂ := surfaceSpinPullbackTotal φ.symm E₂ μ₂
  have hν₁ : IsSurfaceSpinSquare F₁ ν₁ := paper_definition_8_1_part_2 φ.symm E₁ μ₁ hμ₁
  have hν₂ : IsSurfaceSpinSquare F₂ ν₂ := paper_definition_8_1_part_2 φ.symm E₂ μ₂ hμ₂
  have hc₁ := openSubset_pullback_commute (puncturedPeriodTorusOpen L) (puncturedOpen y₀)
    φ.symm φ₀.symm (fun _ => rfl) E₁ μ₁ hμ₁
  have hc₂ := openSubset_pullback_commute (puncturedPeriodTorusOpen L) (puncturedOpen y₀)
    φ.symm φ₀.symm (fun _ => rfl) E₂ μ₂ hμ₂
  have hpull := surfaceSpinIsomorphic_pullback φ₀.symm
    (OpenSubsetSpinFiber (puncturedOpen y₀) E₁)
    (OpenSubsetSpinFiber (puncturedOpen y₀) E₂) hres
  have hpt_iso : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) F₁)
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) F₂)
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L) F₁ ν₁)
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L) F₂ ν₂) :=
    surfaceSpinIsomorphic_trans _ _ _ hc₁
      (surfaceSpinIsomorphic_trans _ _ _ hpull (surfaceSpinIsomorphic_symm _ _ hc₂))
  obtain ⟨K₀, hK₀lin, hK₀sq, _, _⟩ := hpt_iso
  let e₁ := openSubsetToPuncturedLine L F₁
  let e₂ := openSubsetToPuncturedLine L F₂
  let K : PuncturedActualSpinLine L F₁ ≃ₜ PuncturedActualSpinLine L F₂ :=
    e₁.symm.trans (K₀.trans e₂)
  have hK : ∀ v : PuncturedActualSpinLine L F₁, ν₂ (K v).1 = ν₁ v.1 := by
    intro v
    have hsq := hK₀sq (e₁.symm v)
    obtain ⟨k, hk⟩ := hK₀lin (e₁.symm v).1
    have hK0_eq : K₀ (e₁.symm v) = ⟨(e₁.symm v).1, k (e₁.symm v).2⟩ := hk (e₁.symm v).2
    have hK_val : (K v).1 = ⟨v.1.1, k v.1.2⟩ := by
      change (e₂ (K₀ (e₁.symm v))).1 = ⟨v.1.1, k v.1.2⟩
      rw [hK0_eq]
      rfl
    have hbase2 : (ν₂ (K v).1).1 = v.1.1 := by rw [hν₂.1, hK_val]
    have hbase1 : (ν₁ v.1).1 = v.1.1 := hν₁.1 v.1
    refine Bundle.TotalSpace.ext (hbase2.trans hbase1.symm) (heq_of_eq ?_)
    have h2 := congrArg (fun p : SurfaceCotangentTotal (Y := puncturedPeriodTorusOpen L) =>
      (show ℂ →L[ℂ] ℂ from p.2)) hsq
    change (show ℂ →L[ℂ] ℂ from (ν₂ ⟨(K₀ (e₁.symm v)).1.1, (K₀ (e₁.symm v)).2⟩).2).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : (puncturedPeriodTorusOpen L) → PeriodTorus L)
          (K₀ (e₁.symm v)).1) =
      (show ℂ →L[ℂ] ℂ from (ν₁ v.1).2).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : (puncturedPeriodTorusOpen L) → PeriodTorus L)
          (e₁.symm v).1) at h2
    rw [mfderiv_openSubset_val, mfderiv_openSubset_val] at h2
    apply ContinuousLinearMap.ext
    intro (z : ℂ)
    exact congrArg (fun f : ℂ →L[ℂ] ℂ => f z) h2
  obtain ⟨J, hJlin, hJsq, hJsm, hJism⟩ :=
    actual_compact_smooth_spin_restriction_injective L F₁ F₂ ν₁ ν₂
      hν₁.2.2.2 hν₂.2.2.2 hν₁.1 hν₂.1 hν₁.2.1 hν₂.2.1 hν₁.2.2.1 hν₂.2.2.1 K hK
  have hF_iso : SurfaceSpinIsomorphic F₁ F₂ ν₁ ν₂ := ⟨J, hJlin, hJsq, hJsm, hJism⟩
  have hpull_back := surfaceSpinIsomorphic_pullback φ F₁ F₂ hF_iso
  have hcanc₁ := surfaceSpinIsomorphic_pullback_symm_cancel φ.symm E₁ μ₁ hμ₁
  have hcanc₂ := surfaceSpinIsomorphic_pullback_symm_cancel φ.symm E₂ μ₂ hμ₂
  exact surfaceSpinIsomorphic_trans _ _ _
    (surfaceSpinIsomorphic_symm _ _ hcanc₁)
    (surfaceSpinIsomorphic_trans _ _ _ hpull_back hcanc₂)

end Lemma82Part1

section IntrinsicGenusOneSpin

/-- A compact topological surface of genus 1 (homeomorphic to a period torus). -/
def IsCompactGenusOne (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ L₀ : PeriodPair, Nonempty (Y ≃ₜ PeriodTorus L₀)

private theorem isCompactGenusOne_admits_uniformization {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y) :
    AdmitsPeriodTorusUniformization Y := by
  obtain ⟨_, ⟨mark⟩⟩ := hY
  exact compact_genus_one_uniformization mark

/-- Chosen period pair for a compact genus-1 Riemann surface (all invariants below are proved
independent of this choice). -/
def genusOneUniformizationPair {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y) : PeriodPair :=
  (isCompactGenusOne_admits_uniformization hY).choose

/-- Chosen biholomorphic uniformization `Y ≃ₘ^ω PeriodTorus L`. -/
def genusOneUniformization {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y) :
    Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus (genusOneUniformizationPair hY) :=
  let h := (isCompactGenusOne_admits_uniformization hY).choose_spec
  biholomorphOfHomeomorph h.choose h.choose_spec.1 h.choose_spec.2

/-- Smooth spin isomorphism preserves `actualSpinQuadratic` on a period torus. -/
theorem actualSpinQuadratic_eq_of_iso (L : PeriodPair) (E F : PeriodTorus L → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L)
    (hμc : Continuous μ) (hμb : ∀ v, (μ v).1 = v.1)
    (hμh : ∀ b (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b, a • v⟩).2) = a ^ 2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b, v⟩).2))
    (hμs : Function.Surjective μ)
    (hνc : Continuous ν) (hνb : ∀ v, (ν v).1 = v.1)
    (hνh : ∀ b (a : ℂ) (v : F b),
      (show ℂ →L[ℂ] ℂ from (ν ⟨b, a • v⟩).2) = a ^ 2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b, v⟩).2))
    (hνs : Function.Surjective ν)
    (hiso : SurfaceSpinIsomorphic E F μ ν) :
    actualSpinQuadratic L E μ hμc hμb hμh hμs =
    actualSpinQuadratic L F ν hνc hνb hνh hνs := by
  obtain ⟨K, _, hμK, _, _⟩ := hiso
  let χ := actualSpinCharacter L E μ hμc hμb hμh hμs
  let G := actualSpinModel L E μ hμc hμb hμh hμs
  have hGsq := actualSpinModel_square L E μ hμc hμb hμh hμs
  have hFsq : ∀ v, ν ((G.trans K) v) = multiplierSpinCotangentMap L χ v := by
    intro v
    change ν (K (G v)) = multiplierSpinCotangentMap L χ v
    rw [hμK (G v), hGsq v]
  exact (actualSpinQuadratic_model_independent L F ν hνc hνb hνh hνs χ (G.trans K) hFsq).symm

/-- Intrinsic singular-`H₁` intersection form on a compact genus-1 Riemann surface `Y`. -/
def genusOneIntersection {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y) :
    LinearMap.BilinForm (ZMod 2) (geometricSingularH1 Y) :=
  markedGenusOneIntersectionBilinear (genusOneUniformizationPair hY)
    (genusOneUniformization hY).toHomeomorph

/-- Intrinsic singular-`H₁` spin quadratic form `q_S : H₁(Y; ℤ/2) → ℤ/2` on an arbitrary
compact genus-1 Riemann surface `Y`. -/
def genusOneSpinQuadratic {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (a : geometricSingularH1 Y) : ZMod 2 :=
  let φ := genusOneUniformization hY
  let hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
  actualSpinQuadratic (genusOneUniformizationPair hY)
    (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ)
    hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
    (geometricHomeomorphSingularH1Equiv φ.toHomeomorph a)

/-- `genusOneSpinQuadratic` is completely independent of the chosen uniformization `φ`. -/
theorem genusOneSpinQuadratic_eq_of_uniformization {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) (a : geometricSingularH1 Y) :
    let hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
    genusOneSpinQuadratic hY E μ hμ a =
    actualSpinQuadratic L
      (BiholomorphicSpinPullbackFiber φ.symm E)
      (surfaceSpinPullbackTotal φ.symm E μ)
      hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
      (geometricHomeomorphSingularH1Equiv φ.toHomeomorph a) := by
  intro hμ'
  let L₀ := genusOneUniformizationPair hY
  let φ₀ := genusOneUniformization hY
  let ψ : PeriodTorus L₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L := φ₀.symm.trans φ
  have hψ_comp : φ₀.toHomeomorph.trans ψ.toHomeomorph = φ.toHomeomorph := by
    ext y
    change φ (φ₀.symm (φ₀ y)) = φ y
    rw [φ₀.symm_apply_apply]
  have hH1 : torusHomeomorphSingularH1Equiv L₀ L ψ.toHomeomorph
      (geometricHomeomorphSingularH1Equiv φ₀.toHomeomorph a) =
      geometricHomeomorphSingularH1Equiv φ.toHomeomorph a := by
    have hfun : (⟨ψ.toHomeomorph, ψ.continuous⟩ : C(PeriodTorus L₀, PeriodTorus L)).comp
        (⟨φ₀.toHomeomorph, φ₀.continuous⟩ : C(Y, PeriodTorus L₀)) =
        (⟨φ.toHomeomorph, φ.continuous⟩ : C(Y, PeriodTorus L)) := by
      ext y; exact congrArg (fun f => f y) hψ_comp
    change geometricSingularH1Map ⟨ψ.toHomeomorph, ψ.continuous⟩
        (geometricSingularH1Map ⟨φ₀.toHomeomorph, φ₀.continuous⟩ a) =
      geometricSingularH1Map ⟨φ.toHomeomorph, φ.continuous⟩ a
    rw [← hfun]
    have hcomp := (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp
      (TopCat.ofHom (⟨φ₀.toHomeomorph, φ₀.continuous⟩ : C(Y, PeriodTorus L₀)))
      (TopCat.ofHom (⟨ψ.toHomeomorph, ψ.continuous⟩ : C(PeriodTorus L₀, PeriodTorus L))))
    exact (ConcreteCategory.congr_hom hcomp a).symm
  have hpull := torus_spin_biholomorphic_pullback_quadratic L₀ L ψ
    (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ) hμ'
    (geometricHomeomorphSingularH1Equiv φ₀.toHomeomorph a)
  rw [← hH1, ← hpull]
  have hcomp_iso := surfaceSpinIsomorphic_pullback_comp ψ φ.symm E μ
  have htrans_eq : ψ.trans φ.symm = φ₀.symm := by
    ext q
    change φ.symm (φ (φ₀.symm q)) = φ₀.symm q
    exact φ.symm_apply_apply _
  have hpull_eq : SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber ψ (BiholomorphicSpinPullbackFiber φ.symm E))
      (BiholomorphicSpinPullbackFiber φ₀.symm E)
      (surfaceSpinPullbackTotal ψ (BiholomorphicSpinPullbackFiber φ.symm E)
        (surfaceSpinPullbackTotal φ.symm E μ))
      (surfaceSpinPullbackTotal φ₀.symm E μ) := by
    rw [← htrans_eq]
    exact hcomp_iso
  have hμ0 := paper_definition_8_1_part_2 φ₀.symm E μ hμ
  have hμ1 := paper_definition_8_1_part_2 ψ (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ) hμ'
  have hqeq := actualSpinQuadratic_eq_of_iso L₀ _ _ _ _
    hμ0.2.2.2.continuous hμ0.1 hμ0.2.1 hμ0.2.2.1
    hμ1.2.2.2.continuous hμ1.1 hμ1.2.1 hμ1.2.2.1
    (surfaceSpinIsomorphic_symm _ _ hpull_eq)
  exact congrFun hqeq (geometricHomeomorphSingularH1Equiv φ₀.toHomeomorph a)

/-- `Fintype` instance on `geometricSingularH1 Y` for any compact genus-1 Riemann surface `Y`. -/
@[instance_reducible] def genusOneSingularH1Fintype {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y) : Fintype (geometricSingularH1 Y) :=
  Fintype.ofEquiv (torusSingularH1 (genusOneUniformizationPair hY))
    (geometricHomeomorphSingularH1Equiv (genusOneUniformization hY).toHomeomorph).symm.toEquiv

/-- Intrinsic normalized Gauss-sum Arf invariant `Arf(q_S) ∈ {+1, -1}` (Definition 8.1(5))
on an arbitrary compact genus-1 Riemann surface `Y`. -/
def genusOneSpinArf {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) : ℝ :=
  letI : Fintype (geometricSingularH1 Y) := genusOneSingularH1Fintype hY
  (Real.sqrt (Fintype.card (geometricSingularH1 Y)))⁻¹ *
    ∑ a : geometricSingularH1 Y, (-1 : ℝ) ^ (genusOneSpinQuadratic hY E μ hμ a).val

/-- `genusOneSpinArf` equals `actualSpinArf` under any uniformization `φ : Y ≃ₘ^ω PeriodTorus L`. -/
theorem genusOneSpinArf_eq_of_uniformization {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) :
    let hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
    genusOneSpinArf hY E μ hμ =
    actualSpinArf L
      (BiholomorphicSpinPullbackFiber φ.symm E)
      (surfaceSpinPullbackTotal φ.symm E μ)
      hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1 := by
  intro hμ'
  let _ : Fintype (geometricSingularH1 Y) := genusOneSingularH1Fintype hY
  let e : geometricSingularH1 Y ≃ torusSingularH1 L :=
    (geometricHomeomorphSingularH1Equiv φ.toHomeomorph).toEquiv
  have hcard : Fintype.card (geometricSingularH1 Y) = Fintype.card (torusSingularH1 L) :=
    Fintype.card_congr e
  unfold genusOneSpinArf actualSpinArf
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  have hq := genusOneSpinQuadratic_eq_of_uniformization hY L φ E μ hμ a
  dsimp only at hq
  rw [hq]
  rfl

/-- On `PeriodTorus L` itself, `genusOneSpinQuadratic` coincides literally with
`actualSpinQuadratic L`. -/
theorem genusOneSpinQuadratic_torus_eq (L : PeriodPair) (hL : IsCompactGenusOne (PeriodTorus L))
    (E : PeriodTorus L → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (hμ : IsSurfaceSpinSquare E μ) (a : torusSingularH1 L) :
    genusOneSpinQuadratic hL E μ hμ a =
    actualSpinQuadratic L E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 a := by
  let idφ : PeriodTorus L ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L := Diffeomorph.refl 𝓘(ℂ) (PeriodTorus L) ω
  have h1 := genusOneSpinQuadratic_eq_of_uniformization hL L idφ E μ hμ a
  dsimp only at h1
  rw [h1]
  have hid_iso : SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber idφ.symm E) E
      (surfaceSpinPullbackTotal idφ.symm E μ) μ := by
    have hF_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (fun v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber idφ.symm E) =>
          (⟨v.1, v.2⟩ : Bundle.TotalSpace ℂ E)) :=
      biholomorphicSpinPullback_total_smooth idφ.symm E
    have hFi_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (fun v : Bundle.TotalSpace ℂ E =>
          (⟨v.1, v.2⟩ : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber idφ.symm E))) := by
      intro v
      have hid := (Bundle.contMDiffAt_totalSpace.mp
        (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
          (id : Bundle.TotalSpace ℂ E → _) v)).2
      exact Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, hid⟩
    let K : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber idφ.symm E) ≃ₜ
        Bundle.TotalSpace ℂ E :=
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := hF_sm.continuous
        continuous_invFun := hFi_sm.continuous }
    refine ⟨K, fun b => ⟨LinearEquiv.refl ℂ (E b), fun _ => rfl⟩, fun v => ?_, hF_sm, hFi_sm⟩
    cases v with
    | mk b w =>
      have hb : (μ ⟨b, w⟩).1 = b := hμ.1 ⟨b, w⟩
      refine Bundle.TotalSpace.ext hb (heq_of_eq ?_)
      have hmf : mfderiv 𝓘(ℂ) 𝓘(ℂ) idφ.symm b = ContinuousLinearMap.id ℂ ℂ := mfderiv_id
      apply ContinuousLinearMap.ext
      intro (u : ℂ)
      change (show ℂ →L[ℂ] ℂ from (μ ⟨b, w⟩).2) u =
        (show ℂ →L[ℂ] ℂ from (μ ⟨b, w⟩).2) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) idφ.symm b) u)
      rw [hmf]
      rfl
  have hμ' := paper_definition_8_1_part_2 idφ.symm E μ hμ
  have hqeq := actualSpinQuadratic_eq_of_iso L _ _ _ _
    hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
    hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 hid_iso
  have hH1 : geometricHomeomorphSingularH1Equiv idφ.toHomeomorph a = a := by
    have hiso : TopCat.isoOfHomeo (X := TopCat.of (PeriodTorus L))
        (Y := TopCat.of (PeriodTorus L)) idφ.toHomeomorph = Iso.refl _ := by
      ext; rfl
    change (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (PeriodTorus L))
        (Y := TopCat.of (PeriodTorus L)) idφ.toHomeomorph)).hom a = a
    rw [hiso, Functor.mapIso_refl]
    rfl
  rw [hH1]
  exact congrFun hqeq a

/-- On `PeriodTorus L` itself, `genusOneSpinArf` coincides literally with `actualSpinArf L`. -/
theorem genusOneSpinArf_torus_eq (L : PeriodPair) (hL : IsCompactGenusOne (PeriodTorus L))
    (E : PeriodTorus L → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (hμ : IsSurfaceSpinSquare E μ) :
    genusOneSpinArf hL E μ hμ =
    actualSpinArf L E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 := by
  unfold genusOneSpinArf actualSpinArf
  rw [Subsingleton.elim (genusOneSingularH1Fintype hL) (torusSingularH1Fintype L)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [genusOneSpinQuadratic_torus_eq L hL E μ hμ a]

/-- **Lemma 8.2(2) (Genus 1)**: quadratic polarization identity
`q_S(c₁ + c₂) = q_S(c₁) + q_S(c₂) + c₁ · c₂` on every compact genus-1 Riemann surface `Y`. -/
theorem paper_lemma_8_2_part_2_genus_one {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) (c₁ c₂ : geometricSingularH1 Y) :
    genusOneSpinQuadratic hY E μ hμ (c₁ + c₂) =
    genusOneSpinQuadratic hY E μ hμ c₁ + genusOneSpinQuadratic hY E μ hμ c₂ +
      genusOneIntersection hY c₁ c₂ := by
  dsimp only [genusOneSpinQuadratic, genusOneIntersection, actualSpinQuadratic,
    markedGenusOneIntersectionBilinear]
  rw [map_add]
  exact torusHomologySpinQuadratic_polar (genusOneUniformizationPair hY) _ _ _

/-- **Lemma 8.2(4) (Genus 1)**: isomorphic smooth spin structures on a compact genus-1 Riemann
surface have identical singular-`H₁` quadratic forms and identical Arf invariants. -/
theorem paper_lemma_8_2_part_4_genus_one {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (hiso : SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂) :
    (∀ a, genusOneSpinQuadratic hY E₁ μ₁ hμ₁ a = genusOneSpinQuadratic hY E₂ μ₂ hμ₂ a) ∧
    genusOneSpinArf hY E₁ μ₁ hμ₁ = genusOneSpinArf hY E₂ μ₂ hμ₂ := by
  let φ := genusOneUniformization hY
  have hpull := surfaceSpinIsomorphic_pullback φ.symm E₁ E₂ hiso
  have hμ₁' := paper_definition_8_1_part_2 φ.symm E₁ μ₁ hμ₁
  have hμ₂' := paper_definition_8_1_part_2 φ.symm E₂ μ₂ hμ₂
  have hqeq := actualSpinQuadratic_eq_of_iso (genusOneUniformizationPair hY) _ _ _ _
    hμ₁'.2.2.2.continuous hμ₁'.1 hμ₁'.2.1 hμ₁'.2.2.1
    hμ₂'.2.2.2.continuous hμ₂'.1 hμ₂'.2.1 hμ₂'.2.2.1 hpull
  have hq : ∀ a, genusOneSpinQuadratic hY E₁ μ₁ hμ₁ a = genusOneSpinQuadratic hY E₂ μ₂ hμ₂ a :=
    fun a => congrFun hqeq (geometricHomeomorphSingularH1Equiv φ.toHomeomorph a)
  refine ⟨hq, ?_⟩
  unfold genusOneSpinArf
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hq a]

/-- **Lemma 8.2(5) (Genus 1)**: biholomorphic naturality `q_{F₀^* S} = q_S ∘ (F₀)_*` and
Arf invariance under any biholomorphism `F₀ : Y₁ ≃ₘ^ω Y` of compact genus-1 Riemann surfaces. -/
theorem paper_lemma_8_2_part_5_genus_one {Y₁ Y : Type}
    [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (F₀ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    (∀ a, genusOneSpinQuadratic hY₁ (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ' a =
      genusOneSpinQuadratic hY E μ hμ (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph a)) ∧
    genusOneSpinArf hY₁ (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ' =
      genusOneSpinArf hY E μ hμ := by
  intro hμ'
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  let φ₁ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L := F₀.trans φ
  have hcomp_iso := surfaceSpinIsomorphic_pullback_comp φ₁.symm F₀ E μ
  have hsymm_eq : φ₁.symm.trans F₀ = φ.symm := by
    ext q
    change F₀ (F₀.symm (φ.symm q)) = φ.symm q
    exact F₀.apply_symm_apply _
  have hpull_iso : SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber φ₁.symm (BiholomorphicSpinPullbackFiber F₀ E))
      (BiholomorphicSpinPullbackFiber φ.symm E)
      (surfaceSpinPullbackTotal φ₁.symm (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ))
      (surfaceSpinPullbackTotal φ.symm E μ) := by
    rw [← hsymm_eq]
    exact hcomp_iso
  have hμ1 := paper_definition_8_1_part_2 φ₁.symm (BiholomorphicSpinPullbackFiber F₀ E)
    (surfaceSpinPullbackTotal F₀ E μ) hμ'
  have hμ2 := paper_definition_8_1_part_2 φ.symm E μ hμ
  have hqeq := actualSpinQuadratic_eq_of_iso L _ _ _ _
    hμ1.2.2.2.continuous hμ1.1 hμ1.2.1 hμ1.2.2.1
    hμ2.2.2.2.continuous hμ2.1 hμ2.2.1 hμ2.2.2.1 hpull_iso
  have hH1 (a : geometricSingularH1 Y₁) :
      geometricHomeomorphSingularH1Equiv φ₁.toHomeomorph a =
      geometricHomeomorphSingularH1Equiv φ.toHomeomorph
        (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph a) := by
    have hfun : (⟨φ.toHomeomorph, φ.continuous⟩ : C(Y, PeriodTorus L)).comp
        (⟨F₀.toHomeomorph, F₀.continuous⟩ : C(Y₁, Y)) =
        (⟨φ₁.toHomeomorph, φ₁.continuous⟩ : C(Y₁, PeriodTorus L)) := by
      ext y; rfl
    change geometricSingularH1Map ⟨φ₁.toHomeomorph, φ₁.continuous⟩ a =
      geometricSingularH1Map ⟨φ.toHomeomorph, φ.continuous⟩
        (geometricSingularH1Map ⟨F₀.toHomeomorph, F₀.continuous⟩ a)
    rw [← hfun]
    have hcomp := (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp
      (TopCat.ofHom (⟨F₀.toHomeomorph, F₀.continuous⟩ : C(Y₁, Y)))
      (TopCat.ofHom (⟨φ.toHomeomorph, φ.continuous⟩ : C(Y, PeriodTorus L))))
    exact ConcreteCategory.congr_hom hcomp a
  have hq : ∀ a, genusOneSpinQuadratic hY₁ (BiholomorphicSpinPullbackFiber F₀ E)
      (surfaceSpinPullbackTotal F₀ E μ) hμ' a =
      genusOneSpinQuadratic hY E μ hμ (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph a) := by
    intro a
    have h1 := genusOneSpinQuadratic_eq_of_uniformization hY₁ L φ₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ' a
    dsimp only at h1
    rw [h1, congrFun hqeq, hH1 a]
    rfl
  refine ⟨hq, ?_⟩
  let _ : Fintype (geometricSingularH1 Y₁) := genusOneSingularH1Fintype hY₁
  let _ : Fintype (geometricSingularH1 Y) := genusOneSingularH1Fintype hY
  let e : geometricSingularH1 Y₁ ≃ geometricSingularH1 Y :=
    (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph).toEquiv
  have hcard : Fintype.card (geometricSingularH1 Y₁) = Fintype.card (geometricSingularH1 Y) :=
    Fintype.card_congr e
  unfold genusOneSpinArf
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  rw [hq a]
  rfl

/-- **Lemma 8.2(6) (Genus 1)**: for every compact genus-1 Riemann surface `Y` and every
holomorphic spin structure `(E, μ)` on `Y`, `Arf(q_S) = (-1)^{dim_ℂ H⁰(Y, E)}`. -/
theorem paper_lemma_8_2_part_6_genus_one {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (hμ_hol : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω μ) :
    genusOneSpinArf hY E μ hμ =
      (-1 : ℝ) ^ (Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E)) := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  have hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
  rw [genusOneSpinArf_eq_of_uniformization hY L φ E μ hμ]
  have hμ'_hol : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (surfaceSpinPullbackTotal φ.symm E μ) := by
    let μf : ∀ y, E y → SurfaceCanonicalFiber y := fun y v => (μ ⟨y, v⟩).2
    have hnorm : (fun v : Bundle.TotalSpace ℂ E =>
        (⟨v.1, μf v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) = μ := by
      funext v
      cases h : μ v with
      | mk b η =>
        have hb : b = v.1 := by simpa only [h] using hμ.1 v
        subst b
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        change (show ℂ →L[ℂ] ℂ from (μ ⟨v.1, v.2⟩).2) = η
        have hv : (⟨v.1, v.2⟩ : Bundle.TotalSpace ℂ E) = v := rfl
        rw [hv, h]
    have hμf_hol : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
        (fun v : Bundle.TotalSpace ℂ E =>
          (⟨v.1, μf v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) := by
      rw [hnorm]; exact hμ_hol
    exact biholomorphicSpinPullbackSquare_holomorphic φ.symm E μf hμf_hol
  have harf := actualSpinArf_eq_original_holomorphic_sections L
    (BiholomorphicSpinPullbackFiber φ.symm E) (surfaceSpinPullbackTotal φ.symm E μ)
    hμ'_hol hμ'.1 hμ'.2.1 hμ'.2.2.1
  rw [harf]
  let secEquiv : ContMDiffSection 𝓘(ℂ) ℂ ω E ≃ₗ[ℂ]
      ContMDiffSection 𝓘(ℂ) ℂ ω (BiholomorphicSpinPullbackFiber φ.symm E) :=
    { toFun := fun s => ⟨fun q => s (φ.symm q),
        biholomorphicSpinPullback_section_holomorphic φ.symm E s s.contMDiff⟩
      invFun := fun t => ⟨fun y => g1FiberCastEquiv E (φ.symm_apply_apply y) (t (φ y)), by
        have hcomp := biholomorphicSpinPullback_section_holomorphic φ
          (BiholomorphicSpinPullbackFiber φ.symm E) t t.contMDiff
        intro y
        have h1 := (Bundle.contMDiffAt_totalSpace.mp (hcomp.contMDiffAt (x := y))).2
        refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, ?_⟩
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        have hx : (⟨φ.symm (φ x), t (φ x)⟩ : Bundle.TotalSpace ℂ E) =
            ⟨x, g1FiberCastEquiv E (φ.symm_apply_apply x) (t (φ x))⟩ := by
          refine Bundle.TotalSpace.ext (φ.symm_apply_apply x) ?_
          exact (g1FiberCastEquiv_heq E (φ.symm_apply_apply x) (t (φ x))).symm
        change (trivializationAt ℂ E y ⟨x, g1FiberCastEquiv E (φ.symm_apply_apply x) (t (φ x))⟩).2 =
          (trivializationAt ℂ E (φ.symm (φ y)) ⟨φ.symm (φ x), t (φ x)⟩).2
        rw [φ.symm_apply_apply y, hx]⟩
      left_inv := fun s => by
        ext y
        have h := g1FiberCastEquiv_heq E (φ.symm_apply_apply y) (s (φ.symm (φ y)))
        have h2 : HEq (s (φ.symm (φ y))) (s y) := by
          rw [φ.symm_apply_apply y]
        exact eq_of_heq (h.trans h2)
      right_inv := fun t => by
        ext q
        have h := g1FiberCastEquiv_heq E (φ.symm_apply_apply (φ.symm q)) (t (φ (φ.symm q)))
        have h2 : HEq (t (φ (φ.symm q))) (t q) := by
          rw [φ.apply_symm_apply q]
        exact eq_of_heq (h.trans h2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [secEquiv.finrank_eq]

/-- **Lemma 8.2(7)**: on every compact genus-1 Riemann surface `Y` and for every basis
`B = (c₁, c₂)` of `H₁(Y; ℤ/2)`, `Arf(q_S) = -1` if and only if `q_S(c₁) = q_S(c₂) = 1`. -/
theorem paper_lemma_8_2_part_7 {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (B : Module.Basis (Fin 2) (ZMod 2) (geometricSingularH1 Y)) :
    genusOneSpinArf hY E μ hμ = -1 ↔
      genusOneSpinQuadratic hY E μ hμ (B 0) = 1 ∧
      genusOneSpinQuadratic hY E μ hμ (B 1) = 1 := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  let e : geometricSingularH1 Y ≃ₗ[ZMod 2] torusSingularH1 L :=
    geometricHomeomorphSingularH1Equiv φ.toHomeomorph
  let B' : Module.Basis (Fin 2) (ZMod 2) (torusSingularH1 L) := B.map e
  rw [genusOneSpinArf_eq_of_uniformization hY L φ E μ hμ]
  have h0 := genusOneSpinQuadratic_eq_of_uniformization hY L φ E μ hμ (B 0)
  have h1 := genusOneSpinQuadratic_eq_of_uniformization hY L φ E μ hμ (B 1)
  dsimp only at h0 h1
  rw [h0, h1]
  have hB0 : B' 0 = e (B 0) := by simp [B']
  have hB1 : B' 1 = e (B 1) := by simp [B']
  rw [← hB0, ← hB1]
  exact actualSpinArf_basis L
    (BiholomorphicSpinPullbackFiber φ.symm E) (surfaceSpinPullbackTotal φ.symm E μ) _ _ _ _ B'

end IntrinsicGenusOneSpin

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_1_exists
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_1_unique
#print axioms TwoAxisHelicoid.Paper.genusOneSpinQuadratic_eq_of_uniformization
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_2_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_4_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_6_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_7
