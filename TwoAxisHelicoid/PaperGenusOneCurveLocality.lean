import TwoAxisHelicoid.PaperGenusOneSpin
import TwoAxisHelicoid.PaperActualCurveSpinLocality
import TwoAxisHelicoid.PaperActualCurveSpinWinding

/-!
# Genus-1 Curve Winding Formula, Open-Subset Locality, and Punctured Quadratic Form

This module upgrades Definition 8.1(4), Lemma 8.2(3), Lemma 8.2(4), and Lemma 8.2(5) from
coordinate period tori `PeriodTorus L` to **every** abstract compact Hausdorff genus-1 Riemann
surface `Y`, its open subsets `U ⊂ Y`, and its punctured surfaces `Y \ {y₀}`:

* `paper_definition_8_1_part_4_genus_one`: for every compact genus-1 Riemann surface `Y`, every
  uniformization `φ : Y ≃ₘ^ω PeriodTorus L`, every smooth spin structure `(E, μ)` on `Y`, and
  every actual regular `C¹` embedded closed curve `u : C(OrientationCircle, Y)`, the intrinsic
  singular-`H₁` quadratic value `genusOneSpinQuadratic hY E μ hμ (geometricCircleHomologyClass u)`
  equals the winding formula `wind(γ, w) + 1` with constructed plane lift `γ` and closed positive
  spin lifting field `w`.
* `paper_lemma_8_2_part_3_4_open_subset_genus_one`: for every compact genus-1 Riemann surface `Y`,
  every open subset `U : TopologicalSpace.Opens Y`, and any two smooth spin structures on `Y`
  whose restrictions to `U` are smoothly spin-isomorphic, their intrinsic singular-`H₁` quadratic
  forms agree on every regular `C¹` embedded closed curve `u` with `range u ⊆ U`.
* `puncturedGenusOneSpinQuadratic`, `paper_lemma_8_2_part_3_punctured_genus_one`,
  `paper_lemma_8_2_part_4_punctured_genus_one`, and `paper_lemma_8_2_part_5_punctured_genus_one`:
  intrinsic singular-`H₁` quadratic form on any punctured compact genus-1 Riemann surface `Y \ {y₀}`,
  its restriction compatibility `q_S(ι_* c) = q_{S|_{Y \ {y₀}}}(c)`, isomorphism invariance, and
  biholomorphic naturality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold Bundle

set_option maxHeartbeats 800000

section Helpers

private def locFiberCastEquiv {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) :
    E z₁ ≃ₗ[ℂ] E z₂ := by
  subst h
  exact LinearEquiv.refl ℂ (E z₁)

private theorem locFiberCastEquiv_heq {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) (v : E z₁) :
    HEq (locFiberCastEquiv E h v) v := by
  subst h
  rfl

/-- Transport of a regular `C¹` embedded circle along any biholomorphism of Riemann surfaces. -/
private theorem biholomorph_regular_curve {Y Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z)
    (u : C(OrientationCircle, Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) t ≠ 0) :
    let v : C(OrientationCircle, Z) := (⟨φ, φ.continuous⟩ : C(Y, Z)).comp u
    IsEmbedding v ∧
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => v (t : OrientationCircle)) ∧
    ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (v (t : OrientationCircle)) (v (r : OrientationCircle))) t ≠ 0 := by
  intro v
  have hφ_real : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 φ := by
    intro y
    obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (φ.contMDiff y)
    exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  refine ⟨φ.toHomeomorph.isEmbedding.comp embedded, hφ_real.comp smooth, ?_⟩
  intro t
  let y : Y := u (t : OrientationCircle)
  let z : Z := φ y
  let f : ℝ → ℂ := fun r => chartAt ℂ y (u (r : OrientationCircle))
  let g : ℂ → ℂ := chartAt ℂ z ∘ φ ∘ (chartAt ℂ y).symm
  let g_inv : ℂ → ℂ := chartAt ℂ y ∘ φ.symm ∘ (chartAt ℂ z).symm
  let h : ℝ → ℂ := fun r => chartAt ℂ z (v (r : OrientationCircle))
  have hft : f t = chartAt ℂ y y := rfl
  have hgft : g (f t) = chartAt ℂ z z := by
    change chartAt ℂ z (φ ((chartAt ℂ y).symm (chartAt ℂ y y))) = chartAt ℂ z (φ y)
    rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
  have hf : HasDerivAt f (deriv f t) t := (hf_cd.differentiableAt (by simp)).hasDerivAt
  have hg_cd : ContDiffAt ℂ ω g (f t) := by
    have h1 := (contMDiffAt_iff.mp (φ.contMDiff y)).2
    have h2 : ContDiffWithinAt ℂ ω g Set.univ (f t) := by
      simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
        range_id, g, f, z, y] using h1
    exact contDiffWithinAt_univ.mp h2
  have hg : HasDerivAt g (deriv g (f t)) (f t) := (hg_cd.differentiableAt (by simp)).hasDerivAt
  have hgi_cd : ContDiffAt ℂ ω g_inv (g (f t)) := by
    have h1 := (contMDiffAt_iff.mp (φ.symm.contMDiff z)).2
    have h2 : ContDiffWithinAt ℂ ω g_inv Set.univ (chartAt ℂ z z) := by
      have hφy : φ.symm z = y := φ.symm_apply_apply y
      simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
        range_id, hφy, g_inv] using h1
    rw [hgft]
    exact contDiffWithinAt_univ.mp h2
  have hgi : HasDerivAt g_inv (deriv g_inv (g (f t))) (g (f t)) :=
    (hgi_cd.differentiableAt (by simp)).hasDerivAt
  have hcomp_id : (g_inv ∘ g) =ᶠ[𝓝 (f t)] id := by
    have hmem_tgt : f t ∈ (chartAt ℂ y).target :=
      (chartAt ℂ y).map_source (mem_chart_source ℂ y)
    have h1 : ∀ᶠ w in 𝓝 (f t), w ∈ (chartAt ℂ y).target :=
      (chartAt ℂ y).open_target.mem_nhds hmem_tgt
    have hsymm_cont : ContinuousAt (fun w => φ ((chartAt ℂ y).symm w)) (f t) := by
      have hc1 : ContinuousAt (chartAt ℂ y).symm (f t) :=
        ((chartAt ℂ y).continuousOn_symm.continuousAt
          ((chartAt ℂ y).open_target.mem_nhds hmem_tgt))
      have hc2 : ContinuousAt φ ((chartAt ℂ y).symm (f t)) := φ.continuous.continuousAt
      exact hc2.comp hc1
    have h2 : ∀ᶠ w in 𝓝 (f t), φ ((chartAt ℂ y).symm w) ∈ (chartAt ℂ z).source := by
      have hz_mem : φ ((chartAt ℂ y).symm (f t)) ∈ (chartAt ℂ z).source := by
        rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
        exact mem_chart_source ℂ z
      exact hsymm_cont ((chartAt ℂ z).open_source.mem_nhds hz_mem)
    filter_upwards [h1, h2] with w hw1 hw2
    change chartAt ℂ y (φ.symm ((chartAt ℂ z).symm (chartAt ℂ z (φ ((chartAt ℂ y).symm w))))) = w
    rw [(chartAt ℂ z).left_inv hw2, φ.symm_apply_apply, (chartAt ℂ y).right_inv hw1]
  have hdg_ne : deriv g (f t) ≠ 0 := by
    have hderiv_id : HasDerivAt (id : ℂ → ℂ) (deriv g_inv (g (f t)) * deriv g (f t)) (f t) :=
      (hgi.comp (f t) hg).congr_of_eventuallyEq hcomp_id.symm
    have h1 : deriv g_inv (g (f t)) * deriv g (f t) = 1 :=
      hderiv_id.unique (hasDerivAt_id (f t))
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hh_eq : h =ᶠ[𝓝 t] (g ∘ f) := by
    have hu_cont : ContinuousAt (fun r : ℝ => u (r : OrientationCircle)) t :=
      smooth.continuous.continuousAt
    have hsrc : ∀ᶠ (r : ℝ) in 𝓝 t, u (r : OrientationCircle) ∈ (chartAt ℂ y).source :=
      hu_cont ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
    filter_upwards [hsrc] with r hr
    change chartAt ℂ z (φ (u (r : OrientationCircle))) =
      chartAt ℂ z (φ ((chartAt ℂ y).symm (chartAt ℂ y (u (r : OrientationCircle)))))
    rw [(chartAt ℂ y).left_inv hr]
  have hgf_fd : HasFDerivAt (g ∘ f)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g (f t))).restrictScalars ℝ).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f t))) t :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp t hf.hasFDerivAt
  have hgf_d : HasDerivAt (g ∘ f) (deriv f t * deriv g (f t)) t := by
    convert hgf_fd.hasDerivAt using 1
    simp [smul_eq_mul]
  have hh_d : HasDerivAt h (deriv f t * deriv g (f t)) t :=
    hgf_d.congr_of_eventuallyEq hh_eq
  change deriv h t ≠ 0
  rw [hh_d.deriv]
  exact mul_ne_zero (regular t) hdg_ne

/-- Canonical continuous inclusion `U → Y` of an open subset `U : TopologicalSpace.Opens Y`. -/
def openSubsetContinuousInclusion {Y : Type*} [TopologicalSpace Y]
    (U : TopologicalSpace.Opens Y) : C(U, Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Homeomorphism identifying the restriction of `φ.symm^* E` to `φ '' U` with `OpenSubsetSpinFiber U E`. -/
private def pullbackRestrictedHomeomorph {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {L : PeriodPair} (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] :
    {v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ.symm E) //
        v.1 ∈ (φ '' (U : Set Y))} ≃ₜ
      Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) where
  toFun v :=
    ⟨⟨φ.symm v.1.1, by
        rcases v.2 with ⟨y, hy, hyq⟩
        rw [← hyq, φ.symm_apply_apply]
        exact hy⟩,
      v.1.2⟩
  invFun w :=
    ⟨⟨φ w.1.1, locFiberCastEquiv E (φ.symm_apply_apply w.1.1).symm w.2⟩,
      ⟨w.1.1, w.1.2, rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    refine Bundle.TotalSpace.ext (φ.apply_symm_apply v.1.1) ?_
    exact locFiberCastEquiv_heq E (φ.symm_apply_apply (φ.symm v.1.1)).symm v.1.2
  right_inv w := by
    refine Bundle.TotalSpace.ext (Subtype.ext (φ.symm_apply_apply w.1.1)) ?_
    exact locFiberCastEquiv_heq E (φ.symm_apply_apply w.1.1).symm w.2
  continuous_toFun := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ E
      (openSubsetContinuousInclusion U)).continuous_iff.mpr
    have h1 : Continuous (fun v : {v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ.symm E) //
        v.1 ∈ (φ '' (U : Set Y))} =>
      (⟨φ.symm v.1.1, by
        rcases v.2 with ⟨y, hy, hyq⟩
        rw [← hyq, φ.symm_apply_apply]; exact hy⟩ : U)) :=
      (φ.symm.continuous.comp ((FiberBundle.continuous_proj ℂ _).comp continuous_subtype_val)).subtype_mk _
    have h2 : Continuous (fun v : {v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ.symm E) //
        v.1 ∈ (φ '' (U : Set Y))} =>
      (⟨φ.symm v.1.1, v.1.2⟩ : Bundle.TotalSpace ℂ E)) :=
      (Pullback.continuous_lift ℂ E (⟨φ.symm, φ.symm.continuous⟩ : C(PeriodTorus L, Y))).comp
        continuous_subtype_val
    exact h1.prodMk h2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (inducing_pullbackTotalSpaceEmbedding ℂ E
      (⟨φ.symm, φ.symm.continuous⟩ : C(PeriodTorus L, Y))).continuous_iff.mpr
    have h1 : Continuous (fun w : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) => φ w.1.1) :=
      φ.continuous.comp (continuous_subtype_val.comp (FiberBundle.continuous_proj ℂ _))
    have h2_eq : (fun w : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
        (⟨φ.symm (φ w.1.1), locFiberCastEquiv E (φ.symm_apply_apply w.1.1).symm w.2⟩ :
          Bundle.TotalSpace ℂ E)) =
        (fun w : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
          (⟨w.1.1, w.2⟩ : Bundle.TotalSpace ℂ E)) := by
      funext w
      refine Bundle.TotalSpace.ext (φ.symm_apply_apply w.1.1) ?_
      exact locFiberCastEquiv_heq E (φ.symm_apply_apply w.1.1).symm w.2
    have h2 : Continuous (fun w : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
        (⟨φ.symm (φ w.1.1), locFiberCastEquiv E (φ.symm_apply_apply w.1.1).symm w.2⟩ :
          Bundle.TotalSpace ℂ E)) := by
      rw [h2_eq]
      exact Pullback.continuous_lift ℂ E (openSubsetContinuousInclusion U)
    exact h1.prodMk h2

end Helpers

section GenusOneCurveWindingAndLocality

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Definition 8.1(4) (Genus 1)**: on every abstract compact genus-1 Riemann surface `Y`, for
every uniformization `φ : Y ≃ₘ^ω PeriodTorus L`, every smooth spin structure `(E, μ)` on `Y`, and
every actual regular `C¹` embedded circle `u : C(OrientationCircle, Y)`, the intrinsic singular-`H₁`
quadratic value `genusOneSpinQuadratic hY E μ hμ (geometricCircleHomologyClass u)` satisfies the
winding formula with constructed plane lift `γ`, period `ν`, and closed positive spin lifting
field `w`. -/
theorem paper_definition_8_1_part_4_genus_one
    (hY : IsCompactGenusOne Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) t ≠ 0) :
    let v : C(OrientationCircle, PeriodTorus L) := (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)).comp u
    ∃ (γ : ℝ → ℂ) (ν : L.lattice) (hγ : ContDiff ℝ 1 γ)
      (period : ∀ t, γ (t + 1) = γ t + ν.1),
      (∀ t, periodTorusProjection L (γ t) = v (t : OrientationCircle)) ∧
      ∃ (hregular : ∀ t, deriv γ t ≠ 0) (w : C(unitInterval, Circle)) (hw : w 1 = w 0),
        HasClosedSpinDirectionLift L (BiholomorphicSpinPullbackFiber φ.symm E)
          (surfaceSpinPullbackTotal φ.symm E μ)
          (periodicPlaneCurveLoop L γ hγ.continuous ν period) w ∧
        genusOneSpinQuadratic hY E μ hμ (geometricCircleHomologyClass u) =
          (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
            (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ period hregular) hw) :
            ZMod 2) + 1 := by
  intro v
  obtain ⟨hv_emb, hv_sm, hv_reg⟩ := biholomorph_regular_curve φ u embedded smooth regular
  have hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
  have hq := genusOneSpinQuadratic_eq_of_uniformization hY L φ E μ hμ
    (geometricCircleHomologyClass u)
  dsimp only at hq
  have hH1 : geometricHomeomorphSingularH1Equiv φ.toHomeomorph (geometricCircleHomologyClass u) =
      torusCircleHomologyClass L v := by
    rw [geometricHomeomorphSingularH1Equiv_apply, geometricCircleHomologyClass_map]
    rfl
  rw [hq, hH1]
  exact actualSpinQuadratic_original_curve_winding L
    (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ)
    hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
    v hv_emb hv_sm hv_reg

/-- **Lemma 8.2(3)–(4) (Open-Subset Locality on Genus 1)**: on every abstract compact genus-1
Riemann surface `Y`, if two smooth spin structures `(E₁, μ₁)` and `(E₂, μ₂)` on `Y` have smoothly
spin-isomorphic restrictions to an open subset `U : TopologicalSpace.Opens Y`, then their intrinsic
singular-`H₁` quadratic forms agree on every regular `C¹` embedded closed curve `u` with
`range u ⊆ U`. -/
theorem paper_lemma_8_2_part_3_4_open_subset_genus_one
    (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y)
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
    (hiso : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber U E₁) (OpenSubsetSpinFiber U E₂)
      (openSubsetSpinSquare U E₁ μ₁) (openSubsetSpinSquare U E₂ μ₂))
    (u : C(OrientationCircle, Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) t ≠ 0)
    (inU : range u ⊆ (U : Set Y)) :
    genusOneSpinQuadratic hY E₁ μ₁ hμ₁ (geometricCircleHomologyClass u) =
      genusOneSpinQuadratic hY E₂ μ₂ hμ₂ (geometricCircleHomologyClass u) := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  let v : C(OrientationCircle, PeriodTorus L) := (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)).comp u
  obtain ⟨hv_emb, hv_sm, hv_reg⟩ := biholomorph_regular_curve φ u embedded smooth regular
  obtain ⟨K_U, hK_U_lin, hK_U_sq, -, -⟩ := hiso
  let e₁ := pullbackRestrictedHomeomorph φ U E₁
  let e₂ := pullbackRestrictedHomeomorph φ U E₂
  let K : {x : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ.symm E₁) //
      x.1 ∈ (φ '' (U : Set Y))} ≃ₜ
    {x : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ.symm E₂) //
      x.1 ∈ (φ '' (U : Set Y))} :=
    e₁.trans (K_U.trans e₂.symm)
  have hK_U_base : ∀ w : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E₁), (K_U w).1 = w.1 := by
    intro w
    obtain ⟨f, hf⟩ := hK_U_lin w.1
    rw [hf w.2]
  have hKbase : ∀ x, (K x).1.1 = x.1.1 := by
    intro x
    change φ (K_U (e₁ x)).1.1 = x.1.1
    rw [hK_U_base (e₁ x)]
    exact φ.apply_symm_apply x.1.1
  have hKμ : ∀ x,
      surfaceSpinPullbackTotal φ.symm E₂ μ₂ (K x).1 =
        surfaceSpinPullbackTotal φ.symm E₁ μ₁ x.1 := by
    intro x
    let w₁ : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E₁) := e₁ x
    let w₂ : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E₂) := K_U w₁
    have hw_base : w₂.1 = w₁.1 := hK_U_base w₁
    have hsq_eq := hK_U_sq w₁
    have hcov_eq : (show ℂ →L[ℂ] ℂ from (μ₂ ⟨w₂.1.1, w₂.2⟩).2) =
        (show ℂ →L[ℂ] ℂ from (μ₁ ⟨w₁.1.1, w₁.2⟩).2) := by
      have hfib : (show ℂ →L[ℂ] ℂ from (openSubsetSpinSquare U E₂ μ₂ w₂).2) =
          (show ℂ →L[ℂ] ℂ from (openSubsetSpinSquare U E₁ μ₁ w₁).2) :=
        congrArg (fun p : SurfaceCotangentTotal (Y := U) => (show ℂ →L[ℂ] ℂ from p.2)) hsq_eq
      apply ContinuousLinearMap.ext
      intro (z : ℂ)
      have hz := congrArg (fun f : ℂ →L[ℂ] ℂ => f z) hfib
      change (show ℂ →L[ℂ] ℂ from (μ₂ ⟨w₂.1.1, w₂.2⟩).2)
          ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) w₂.1) z) =
        (show ℂ →L[ℂ] ℂ from (μ₁ ⟨w₁.1.1, w₁.2⟩).2)
          ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) w₁.1) z) at hz
      rw [mfderiv_openSubset_val U w₂.1, mfderiv_openSubset_val U w₁.1] at hz
      exact hz
    have hpt2 : (⟨φ.symm (K x).1.1, (K x).1.2⟩ : Bundle.TotalSpace ℂ E₂) = ⟨w₂.1.1, w₂.2⟩ := by
      refine Bundle.TotalSpace.ext (by
        change φ.symm (φ w₂.1.1) = w₂.1.1
        exact φ.symm_apply_apply w₂.1.1) ?_
      exact locFiberCastEquiv_heq E₂ (φ.symm_apply_apply w₂.1.1).symm w₂.2
    have hmu2_eq : (show ℂ →L[ℂ] ℂ from (μ₂ ⟨φ.symm (K x).1.1, (K x).1.2⟩).2) =
        (show ℂ →L[ℂ] ℂ from (μ₂ ⟨w₂.1.1, w₂.2⟩).2) :=
      congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2))
        (congrArg μ₂ hpt2)
    refine Bundle.TotalSpace.ext (hKbase x) (heq_of_eq ?_)
    apply ContinuousLinearMap.ext
    intro (z : ℂ)
    change (show ℂ →L[ℂ] ℂ from (μ₂ ⟨φ.symm (K x).1.1, (K x).1.2⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (K x).1.1) z) =
      (show ℂ →L[ℂ] ℂ from (μ₁ ⟨φ.symm x.1.1, x.1.2⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm x.1.1) z)
    rw [hmu2_eq, hcov_eq, hKbase x]
    rfl
  have hμ₁' := paper_definition_8_1_part_2 φ.symm E₁ μ₁ hμ₁
  have hμ₂' := paper_definition_8_1_part_2 φ.symm E₂ μ₂ hμ₂
  have hv_in : range v ⊆ (φ '' (U : Set Y)) := by
    rintro q ⟨s, rfl⟩
    exact ⟨u s, inU ⟨s, rfl⟩, rfl⟩
  have hH1 : geometricHomeomorphSingularH1Equiv φ.toHomeomorph (geometricCircleHomologyClass u) =
      torusCircleHomologyClass L v := by
    rw [geometricHomeomorphSingularH1Equiv_apply, geometricCircleHomologyClass_map]
    rfl
  have hq₁ := genusOneSpinQuadratic_eq_of_uniformization hY L φ E₁ μ₁ hμ₁
    (geometricCircleHomologyClass u)
  have hq₂ := genusOneSpinQuadratic_eq_of_uniformization hY L φ E₂ μ₂ hμ₂
    (geometricCircleHomologyClass u)
  dsimp only at hq₁ hq₂
  rw [hq₁, hq₂, hH1]
  exact actualSpinQuadratic_original_curve_locality L
    (BiholomorphicSpinPullbackFiber φ.symm E₁) (BiholomorphicSpinPullbackFiber φ.symm E₂)
    (surfaceSpinPullbackTotal φ.symm E₁ μ₁) hμ₁'.2.2.2.continuous
    (surfaceSpinPullbackTotal φ.symm E₂ μ₂) hμ₂'.2.2.2.continuous
    hμ₁'.1 hμ₂'.1 hμ₁'.2.1 hμ₂'.2.1 hμ₁'.2.2.1 hμ₂'.2.2.1
    (φ '' (U : Set Y)) K hKbase hKμ v hv_emb hv_sm hv_reg hv_in

end GenusOneCurveWindingAndLocality

section PuncturedGenusOneQuadratic

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Intrinsic singular-`H₁` quadratic form `q_S : H₁(Y \ {y₀}; ℤ/2) → ℤ/2` on a punctured
compact genus-1 Riemann surface `Y \ {y₀}`, defined via the unique compact multiplier extension of
Lemma 8.2(1). -/
def puncturedGenusOneSpinQuadratic (hY : IsCompactGenusOne Y) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 (puncturedOpen y₀)) : ZMod 2 :=
  let h := paper_lemma_8_2_part_1_data hY.choose_spec.some y₀ E μ hμ
  torusHomologySpinQuadratic h.choose h.choose_spec.choose_spec.choose
    (geometricHomeomorphSingularH1Equiv h.choose_spec.choose.toHomeomorph
      (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀)) c))

private theorem torus_quadratic_eq_genusOne_of_punctured_iso
    (hY : IsCompactGenusOne Y) (y₀ : Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L) (χ : L.lattice →+ ZMod 2)
    (hsq_ext : IsSurfaceSpinSquare
      (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
      (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
        (multiplierSpinCotangentMap L χ)))
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hres_ext : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀)
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber))
      E
      (openSubsetSpinSquare (puncturedOpen y₀)
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
        (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
          (multiplierSpinCotangentMap L χ)))
      μ)
    (Ebar : Y → Type*)
    [∀ b, TopologicalSpace (Ebar b)] [∀ b, AddCommGroup (Ebar b)] [∀ b, Module ℂ (Ebar b)]
    [∀ b, Module ℝ (Ebar b)] [∀ b, IsScalarTower ℝ ℂ (Ebar b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ Ebar)] [FiberBundle ℂ Ebar] [VectorBundle ℂ ℂ Ebar]
    [VectorBundle ℝ ℂ Ebar] [ContMDiffVectorBundle ∞ ℂ Ebar 𝓘(ℝ,ℂ)]
    (μbar : Bundle.TotalSpace ℂ Ebar → SurfaceCotangentTotal (Y := Y))
    (hμbar : IsSurfaceSpinSquare Ebar μbar)
    (hres : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar) E
      (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar) μ)
    (a : geometricSingularH1 Y) :
    torusHomologySpinQuadratic L χ (geometricHomeomorphSingularH1Equiv φ.toHomeomorph a) =
      genusOneSpinQuadratic hY Ebar μbar hμbar a := by
  have hres_both : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀)
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber))
      (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar)
      (openSubsetSpinSquare (puncturedOpen y₀)
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
        (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
          (multiplierSpinCotangentMap L χ)))
      (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar) :=
    surfaceSpinIsomorphic_trans _ _ _ hres_ext (surfaceSpinIsomorphic_symm _ _ hres)
  have hiso := paper_lemma_8_2_part_1_unique hY.choose_spec.some y₀
    (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber) Ebar
    (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ)) μbar hsq_ext hμbar hres_both
  have hpull := surfaceSpinIsomorphic_pullback φ.symm _ _ hiso
  have hcanc := surfaceSpinIsomorphic_symm _ _
    (surfaceSpinIsomorphic_pullback_symm_cancel φ (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ) (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ))
  have htot := surfaceSpinIsomorphic_trans _ _ _ hcanc hpull
  obtain ⟨G, -, hGμ, -, -⟩ := htot
  have hμbar' := paper_definition_8_1_part_2 φ.symm Ebar μbar hμbar
  have hq_torus := actualSpinQuadratic_model_independent L
    (BiholomorphicSpinPullbackFiber φ.symm Ebar)
    (surfaceSpinPullbackTotal φ.symm Ebar μbar)
    hμbar'.2.2.2.continuous hμbar'.1 hμbar'.2.1 hμbar'.2.2.1 χ G hGμ
  have hq := genusOneSpinQuadratic_eq_of_uniformization hY L φ Ebar μbar hμbar a
  dsimp only at hq
  rw [hq]
  exact (congrFun hq_torus (geometricHomeomorphSingularH1Equiv φ.toHomeomorph a)).symm

/-- `puncturedGenusOneSpinQuadratic` equals the quadratic form of ANY compact extension `(Ē, μ̄)`
evaluated on the pushed-forward singular-`H₁` class `ι_* c`. -/
theorem puncturedGenusOneSpinQuadratic_eq_of_extension (hY : IsCompactGenusOne Y) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (Ebar : Y → Type*)
    [∀ b, TopologicalSpace (Ebar b)] [∀ b, AddCommGroup (Ebar b)] [∀ b, Module ℂ (Ebar b)]
    [∀ b, Module ℝ (Ebar b)] [∀ b, IsScalarTower ℝ ℂ (Ebar b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ Ebar)] [FiberBundle ℂ Ebar] [VectorBundle ℂ ℂ Ebar]
    [VectorBundle ℝ ℂ Ebar] [ContMDiffVectorBundle ∞ ℂ Ebar 𝓘(ℝ,ℂ)]
    (μbar : Bundle.TotalSpace ℂ Ebar → SurfaceCotangentTotal (Y := Y))
    (hμbar : IsSurfaceSpinSquare Ebar μbar)
    (hres : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar) E
      (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar) μ)
    (c : geometricSingularH1 (puncturedOpen y₀)) :
    puncturedGenusOneSpinQuadratic hY y₀ E μ hμ c =
      genusOneSpinQuadratic hY Ebar μbar hμbar
        (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀)) c) := by
  let h := paper_lemma_8_2_part_1_data hY.choose_spec.some y₀ E μ hμ
  exact torus_quadratic_eq_genusOne_of_punctured_iso hY y₀
    h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.1 E μ
    h.choose_spec.choose_spec.choose_spec.2 Ebar μbar hμbar hres
    (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀)) c)

/-- **Lemma 8.2(3) (Punctured Genus 1)**: for every smooth spin structure `(Ebar, μbar)` on a
compact genus-1 Riemann surface `Y` and every class `c ∈ H₁(Y \ {y₀}; ℤ/2)`,
`q_{Ebar}(ι_* c) = q_{Ebar|_{Y \ {y₀}}}(c)`. In particular, for any closed curve `u` in
`Y \ {y₀}`, `q_{Ebar}([ι ∘ u]_Y) = q_{Ebar|_{Y \ {y₀}}}([u]_{Y \ {y₀}})`. -/
theorem paper_lemma_8_2_part_3_punctured_genus_one (hY : IsCompactGenusOne Y) (y₀ : Y)
    (Ebar : Y → Type*)
    [∀ b, TopologicalSpace (Ebar b)] [∀ b, AddCommGroup (Ebar b)] [∀ b, Module ℂ (Ebar b)]
    [∀ b, Module ℝ (Ebar b)] [∀ b, IsScalarTower ℝ ℂ (Ebar b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ Ebar)] [FiberBundle ℂ Ebar] [VectorBundle ℂ ℂ Ebar]
    [VectorBundle ℝ ℂ Ebar] [ContMDiffVectorBundle ∞ ℂ Ebar 𝓘(ℝ,ℂ)]
    (μbar : Bundle.TotalSpace ℂ Ebar → SurfaceCotangentTotal (Y := Y))
    (hμbar : IsSurfaceSpinSquare Ebar μbar)
    (c : geometricSingularH1 (puncturedOpen y₀)) :
    genusOneSpinQuadratic hY Ebar μbar hμbar
      (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀)) c) =
    puncturedGenusOneSpinQuadratic hY y₀
      (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar)
      (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar)
      (openSubsetSpinSquare_isSurfaceSpinSquare (puncturedOpen y₀) Ebar μbar hμbar) c :=
  (puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀
    (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar)
    (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar)
    (openSubsetSpinSquare_isSurfaceSpinSquare (puncturedOpen y₀) Ebar μbar hμbar)
    Ebar μbar hμbar (surfaceSpinIsomorphic_refl _ _) c).symm

/-- **Lemma 8.2(4) (Punctured Genus 1)**: isomorphic smooth spin structures on a punctured
compact genus-1 Riemann surface `Y \ {y₀}` have identical singular-`H₁` quadratic forms. -/
theorem paper_lemma_8_2_part_4_punctured_genus_one (hY : IsCompactGenusOne Y) (y₀ : Y)
    (E₁ E₂ : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (hiso : SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂)
    (c : geometricSingularH1 (puncturedOpen y₀)) :
    puncturedGenusOneSpinQuadratic hY y₀ E₁ μ₁ hμ₁ c =
      puncturedGenusOneSpinQuadratic hY y₀ E₂ μ₂ hμ₂ c := by
  obtain ⟨L, φ, χ, hsq₂, hres₂⟩ := paper_lemma_8_2_part_1_data hY.choose_spec.some y₀ E₂ μ₂ hμ₂
  have hres₁ : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀)
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber))
      E₁
      (openSubsetSpinSquare (puncturedOpen y₀)
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
        (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
          (multiplierSpinCotangentMap L χ)))
      μ₁ :=
    surfaceSpinIsomorphic_trans _ _ _ hres₂ (surfaceSpinIsomorphic_symm _ _ hiso)
  rw [puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E₁ μ₁ hμ₁
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
        (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
          (multiplierSpinCotangentMap L χ)) hsq₂ hres₁ c,
      puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E₂ μ₂ hμ₂
        (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
        (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
          (multiplierSpinCotangentMap L χ)) hsq₂ hres₂ c]

private theorem puncturedGenusOneSpinQuadratic_pullback_of_extension {Y₁ : Type}
    [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (y₁ : Y₁) (y₀ : Y)
    (F : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (F₀ : (puncturedOpen y₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen y₀))
    (hF : ∀ u : puncturedOpen y₁, (F₀ u).1 = F u.1)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (Ebar : Y → Type*)
    [∀ b, TopologicalSpace (Ebar b)] [∀ b, AddCommGroup (Ebar b)] [∀ b, Module ℂ (Ebar b)]
    [∀ b, Module ℝ (Ebar b)] [∀ b, IsScalarTower ℝ ℂ (Ebar b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ Ebar)] [FiberBundle ℂ Ebar] [VectorBundle ℂ ℂ Ebar]
    [VectorBundle ℝ ℂ Ebar] [ContMDiffVectorBundle ∞ ℂ Ebar 𝓘(ℝ,ℂ)]
    (μbar : Bundle.TotalSpace ℂ Ebar → SurfaceCotangentTotal (Y := Y))
    (hμbar : IsSurfaceSpinSquare Ebar μbar)
    (hres : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar) E
      (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar) μ)
    (c : geometricSingularH1 (puncturedOpen y₁)) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    puncturedGenusOneSpinQuadratic hY₁ y₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ' c =
    puncturedGenusOneSpinQuadratic hY y₀ E μ hμ
      (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph c) := by
  intro hμ'
  have hμbar_pb := paper_definition_8_1_part_2 F Ebar μbar hμbar
  have hcomm := openSubset_pullback_commute (puncturedOpen y₁) (puncturedOpen y₀) F F₀ hF Ebar μbar hμbar
  have hres_pb : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₁) (BiholomorphicSpinPullbackFiber F Ebar))
      (BiholomorphicSpinPullbackFiber F₀ E)
      (openSubsetSpinSquare (puncturedOpen y₁) (BiholomorphicSpinPullbackFiber F Ebar)
        (surfaceSpinPullbackTotal F Ebar μbar))
      (surfaceSpinPullbackTotal F₀ E μ) :=
    surfaceSpinIsomorphic_trans _ _ _ hcomm (surfaceSpinIsomorphic_pullback F₀ _ _ hres)
  rw [puncturedGenusOneSpinQuadratic_eq_of_extension hY₁ y₁
    (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ'
    (BiholomorphicSpinPullbackFiber F Ebar) (surfaceSpinPullbackTotal F Ebar μbar)
    hμbar_pb hres_pb c]
  rw [puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E μ hμ Ebar μbar hμbar hres]
  have h5 := (paper_lemma_8_2_part_5_genus_one hY₁ hY F Ebar μbar hμbar).1
  rw [h5]
  have hH1 : geometricHomeomorphSingularH1Equiv F.toHomeomorph
      (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₁)) c) =
      geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀))
        (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph c) := by
    let fC : C(Y₁, Y) := ⟨F.toHomeomorph, F.toHomeomorph.continuous⟩
    let f0C : C(puncturedOpen y₁, puncturedOpen y₀) := ⟨F₀.toHomeomorph, F₀.toHomeomorph.continuous⟩
    have hfun : fC.comp (openSubsetContinuousInclusion (puncturedOpen y₁)) =
        (openSubsetContinuousInclusion (puncturedOpen y₀)).comp f0C := by
      ext u; exact (hF u).symm
    have h1 := ConcreteCategory.congr_hom
      (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp
        (TopCat.ofHom (openSubsetContinuousInclusion (puncturedOpen y₁)))
        (TopCat.ofHom fC)) c
    have h2 := ConcreteCategory.congr_hom
      (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp
        (TopCat.ofHom f0C)
        (TopCat.ofHom (openSubsetContinuousInclusion (puncturedOpen y₀)))) c
    have h1' : geometricSingularH1Map fC
        (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₁)) c) =
        geometricSingularH1Map (fC.comp (openSubsetContinuousInclusion (puncturedOpen y₁))) c :=
      h1.symm
    have h2' : geometricSingularH1Map ((openSubsetContinuousInclusion (puncturedOpen y₀)).comp f0C) c =
        geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀))
          (geometricSingularH1Map f0C c) :=
      h2
    rw [geometricHomeomorphSingularH1Equiv_apply, geometricHomeomorphSingularH1Equiv_apply]
    exact h1'.trans ((congrArg (fun k => geometricSingularH1Map k c) hfun).trans h2')
  rw [hH1]

/-- **Lemma 8.2(5) (Punctured Genus 1)**: biholomorphic naturality of the singular-`H₁` quadratic
form for a punctured-torus biholomorphism `F₀ : (Y₁ \ {y₁}) ≃ₘ^ω (Y \ {y₀})` extending to
`F : Y₁ ≃ₘ^ω Y`. -/
theorem paper_lemma_8_2_part_5_punctured_genus_one {Y₁ : Type}
    [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (y₁ : Y₁) (y₀ : Y)
    (F : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (F₀ : (puncturedOpen y₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen y₀))
    (hF : ∀ u : puncturedOpen y₁, (F₀ u).1 = F u.1)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 (puncturedOpen y₁)) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    puncturedGenusOneSpinQuadratic hY₁ y₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ' c =
    puncturedGenusOneSpinQuadratic hY y₀ E μ hμ
      (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph c) := by
  obtain ⟨L, φ, χ, hsq, hres⟩ := paper_lemma_8_2_part_1_data hY.choose_spec.some y₀ E μ hμ
  exact puncturedGenusOneSpinQuadratic_pullback_of_extension hY₁ hY y₁ y₀ F F₀ hF E μ hμ
    (BiholomorphicSpinPullbackFiber φ (analyticMultiplierBundleCore L χ).Fiber)
    (surfaceSpinPullbackTotal φ (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ)) hsq hres c

end PuncturedGenusOneQuadratic

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_4_open_subset_genus_one
#print axioms TwoAxisHelicoid.Paper.puncturedGenusOneSpinQuadratic_eq_of_extension
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_punctured_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_4_punctured_genus_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_punctured_genus_one
