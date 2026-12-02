import TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor

/-!
# Section 8 Full Homology-Level Spin Quadratic Forms on Arbitrary Open Subsets (Genus 0 & 1)

Building on `TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding` (general 2-sheeted covering monodromy and
coordinate-free curve-level `surfaceCurveSpinValue` on EVERY Riemann surface) and
`TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor` (general `H¹(Y; ℤ/2)` spin-torsor difference class on EVERY
Riemann surface), this module constructs the full singular-`H₁` spin quadratic form on:
1. **EVERY open subset `U : Opens Y` of EVERY compact genus-1 Riemann surface `Y`**
   (`openGenusOneSpinQuadratic`, `openGenusOneIntersection`) — with NO assumption that the spin
   structure extends to `Y` — and proves:
   * uniformization independence (`openGenusOneSpinQuadratic_eq_of_uniformization`),
   * Definition `8.1(4)` agreement with `surfaceCurveSpinValue` on every regular `C¹` embedded
     closed curve (`paper_definition_8_1_part_4_open_genus_one`),
   * Lemma `8.2(2)` quadratic-form polarity (`paper_lemma_8_2_part_2_open_genus_one`),
   * Lemma `8.2(3)` restriction from `Y` to `U` and between arbitrary nested `V ≤ U`
     (`paper_lemma_8_2_part_3_open_genus_one`, `paper_lemma_8_2_part_3_nested_open_genus_one`),
   * Lemma `8.2(4)` spin-isomorphism invariance (`paper_lemma_8_2_part_4_open_genus_one`),
   * Lemma `8.2(5)` curve-level pullback invariance for ARBITRARY non-extending biholomorphisms
     `F₀ : U₁ ≃ₘ^ω U₂` (`paper_lemma_8_2_part_5_open_genus_one_curves`),
   * exact compatibility with `puncturedGenusOneSpinQuadratic` and `genusOneSpinQuadratic`
     (`openGenusOneSpinQuadratic_eq_punctured`, `surfaceCurveSpinValue_eq_genusOneSpinQuadratic`).
2. **EVERY open subset `U : Opens ℂ` of `ℂ`** (`openPlaneSpinQuadratic`) — arbitrary planar
   domains (disks, annuli, multiply punctured planes) — whose Definition `8.1(4)` and Lemma `8.2(2)`
   theorems are proved in `TwoAxisHelicoid.PaperOpenPlaneSpin` and whose homology-level Lemma `8.2(3)–(4)`
   theorems are proved in `TwoAxisHelicoid.PaperGeometricSpinRefinements`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology Convexity
open scoped Topology ContDiff Manifold Bundle BigOperators
set_option maxHeartbeats 800000

section OpenGenusOneSpin

attribute [local instance] Classical.propDecidable

private theorem openSubset_chart_symm_val {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (U : TopologicalSpace.Opens Z) (u : U) {w : ℂ} (hw : w ∈ (chartAt ℂ u).target) :
    ((chartAt ℂ u).symm w).1 = (chartAt ℂ u.1).symm w := by
  have h1 : (chartAt ℂ u.1) ((chartAt ℂ u).symm w).1 = w := (chartAt ℂ u).right_inv hw
  have h2 : ((chartAt ℂ u).symm w).1 ∈ (chartAt ℂ u.1).source := ((chartAt ℂ u).map_target hw).2
  simpa only [(chartAt ℂ u.1).left_inv h2] using congrArg (chartAt ℂ u.1).symm h1

private def fiberCast {B : Type*} {E : B → Type*} {b₁ b₂ : B} (h : b₁ = b₂) (v : E b₂) : E b₁ :=
  h.symm ▸ v

private theorem totalSpace_cast_eq {B F : Type*} {E : B → Type*} {b₁ b₂ : B} (h : b₁ = b₂) (v : E b₂) :
    (⟨b₁, fiberCast h v⟩ : Bundle.TotalSpace F E) = ⟨b₂, v⟩ := by
  subst h; rfl

private theorem cast_eq_of_eq {B : Type*} {E : B → Type*} {b₁ b₂ : B} (h : b₁ = b₂) {v w : E b₂}
    (heq : fiberCast h v = fiberCast h w) : v = w := by
  subst h; exact heq

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- On a period torus `PeriodTorus L`, chart transitions are locally constant translations, so
their `ℂ`-derivative is the identity. -/
private theorem torus_chart_transition_fderiv (L : PeriodPair) (q₀ q : PeriodTorus L)
    (hq : q ∈ (chartAt ℂ q₀).source) :
    fderiv ℂ ((chartAt ℂ q₀) ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) =
      ContinuousLinearMap.id ℂ ℂ := by
  let e₀ := chartAt ℂ q₀
  let eq := chartAt ℂ q
  let z := eq q
  have hz_tgt : z ∈ eq.target := eq.map_source (mem_chart_source ℂ q)
  have hcont_symm : ContinuousAt eq.symm z := eq.continuousOn_symm.continuousAt (eq.open_target.mem_nhds hz_tgt)
  have hinv_z : eq.symm z = q := eq.left_inv (mem_chart_source ℂ q)
  have hcont : ContinuousAt (fun w => e₀ (eq.symm w) - w) z :=
    ((e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds (hinv_z.symm ▸ hq))).comp hcont_symm).sub
      continuousAt_id
  have hmem : ∀ᶠ w in 𝓝 z, e₀ (eq.symm w) - w ∈ L.lattice := by
    filter_upwards [eq.open_target.mem_nhds hz_tgt,
      hcont_symm (e₀.open_source.mem_nhds (hinv_z.symm ▸ hq))] with w hw1 hw2
    apply (periodTorusProjection_eq_iff L _ _).mp
    have h1 : periodTorusProjection L (e₀ (eq.symm w)) = eq.symm w := by
      rw [← periodTorus_chart_symm_eq_projection L q₀]; exact e₀.left_inv hw2
    have h2 : periodTorusProjection L w = eq.symm w := by
      rw [← periodTorus_chart_symm_eq_projection L q]
    exact h2.trans h1.symm
  have hconst : ∀ᶠ w in 𝓝 z, e₀ (eq.symm w) - w = e₀ (eq.symm z) - z := by
    have hz_mem : e₀ (eq.symm z) - z ∈ L.lattice := hmem.self_of_nhds
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
      (isOpen_discrete ({⟨e₀ (eq.symm z) - z, hz_mem⟩} : Set L.lattice))
    have hV_mem : e₀ (eq.symm z) - z ∈ V := by
      have : (⟨e₀ (eq.symm z) - z, hz_mem⟩ : L.lattice) ∈ Subtype.val ⁻¹' V := by rw [hV_eq]; rfl
      exact this
    filter_upwards [hmem, hcont (hV_open.mem_nhds hV_mem)] with w hwm hwV
    have hpt : (⟨e₀ (eq.symm w) - w, hwm⟩ : L.lattice) ∈ Subtype.val ⁻¹' V := hwV
    rw [hV_eq] at hpt
    exact congrArg Subtype.val hpt
  let c : ℂ := e₀ (eq.symm z) - z
  have hev : (e₀ ∘ eq.symm) =ᶠ[𝓝 z] (fun w => w + c) := by
    filter_upwards [hconst] with w hw
    change e₀ (eq.symm w) = w + c; dsimp only [c]; linear_combination hw
  rw [hev.fderiv_eq]
  simp

private theorem torus_unit_tangent_continuous (L : PeriodPair) :
    Continuous (fun q : PeriodTorus L => (⟨q, (1 : ℂ)⟩ : TangentBundle 𝓘(ℂ) (PeriodTorus L))) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hsrc : ∀ᶠ q in 𝓝 q₀, q ∈ (chartAt ℂ q₀).source :=
    (chartAt ℂ q₀).open_source.mem_nhds (mem_chart_source ℂ q₀)
  refine (continuousAt_const (y := (1 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with q hq
  change (tangentBundleCore 𝓘(ℂ) (PeriodTorus L)).coordChange (achart ℂ q) (achart ℂ q₀) q 1 = (1 : ℂ)
  simp [tangentBundleCore, fderivWithin_univ, torus_chart_transition_fderiv L q₀ q hq]

/-- Global `dz`-evaluation function on `Bundle.TotalSpace ℂ E` for any smooth spin structure
`(E, μ)` on an open subset `U : Opens Y` with uniformization `φ : Y ≃ₘ^ω PeriodTorus L`. -/
def openGenusOneFlatSquare (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (v : Bundle.TotalSpace ℂ E) : ℂ :=
  (show ℂ →L[ℂ] ℂ from (μ v).2) (show ℂ from (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1)) (1 : ℂ))

private theorem openGenusOneFlatSquare_continuous (L : PeriodPair)
    (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) :
    Continuous (openGenusOneFlatSquare L φ U E μ) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  let u₀ := v₀.1
  let k₀ := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := U)) u₀
  let t₀ := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) u₀
  let tY := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) u₀.1
  have hμ_triv : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => (k₀ (μ v)).2) v₀ := by
    have h := ((FiberBundle.continuousAt_totalSpace (ℂ →L[ℂ] ℂ) _).mp
      (hμ.2.2.2.continuous.continuousAt (x := v₀))).2
    have hb : (μ v₀).1 = u₀ := hμ.1 v₀
    simpa only [k₀, hb] using h
  have hvec_cont : Continuous (fun u : U =>
      (⟨u.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ)⟩ : TangentBundle 𝓘(ℂ) Y)) := by
    have htm : Continuous (fun u : U => tangentMap 𝓘(ℂ) 𝓘(ℂ) φ.symm ⟨φ u.1, (1 : ℂ)⟩) :=
      (φ.symm.contMDiff.contMDiff_tangentMap (by simp : ω + 1 ≤ ω)).continuous.comp
        ((torus_unit_tangent_continuous L).comp
          (φ.continuous.comp (continuous_subtype_val (p := fun y : Y => y ∈ U))))
    refine htm.congr fun u => Bundle.TotalSpace.ext (φ.symm_apply_apply u.1) (heq_of_eq rfl)
  have hv_triv : ContinuousAt (fun v : Bundle.TotalSpace ℂ E =>
      (tY ⟨v.1.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)⟩).2) v₀ := by
    have h : ContinuousAt (fun u : U =>
        (tY ⟨u.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ)⟩).2) u₀ :=
      ((FiberBundle.continuousAt_totalSpace ℂ _).mp (hvec_cont.continuousAt (x := u₀))).2
    have hproj : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => v.1) v₀ :=
      (FiberBundle.continuous_proj ℂ E).continuousAt
    exact ContinuousAt.comp
      (g := fun u : U => (tY ⟨u.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ)⟩).2)
      (f := fun v : Bundle.TotalSpace ℂ E => v.1) h hproj
  have heval := (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hμ_triv.prodMk hv_triv)
  have hsrc : ∀ᶠ v : Bundle.TotalSpace ℂ E in 𝓝 v₀, v.1 ∈ (chartAt ℂ u₀).source :=
    (FiberBundle.continuous_proj ℂ E).continuousAt
      ((chartAt ℂ u₀).open_source.mem_nhds (mem_chart_source ℂ u₀))
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with v hv
  have hμv : μ v = ⟨v.1, (μ v).2⟩ := Bundle.TotalSpace.ext (hμ.1 v) (heq_of_eq rfl)
  change (show ℂ →L[ℂ] ℂ from (μ v).2) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)) =
    (k₀ (μ v)).2 (tY ⟨v.1.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)⟩).2
  conv_rhs => rw [hμv]
  have ht_eq : (tY ⟨v.1.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)⟩).2 =
      (t₀ ⟨v.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)⟩).2 := by
    change (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ v.1.1) (achart ℂ u₀.1) v.1.1 _ =
      (tangentBundleCore 𝓘(ℂ) U).coordChange (achart ℂ v.1) (achart ℂ u₀) v.1 _
    simp only [tangentBundleCore, achart_def, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    have hev : ((chartAt ℂ u₀) ∘ (chartAt ℂ v.1).symm) =ᶠ[𝓝 (chartAt ℂ v.1 v.1)]
        ((chartAt ℂ u₀.1) ∘ (chartAt ℂ v.1.1).symm) := by
      have htg : (chartAt ℂ v.1).target ∈ 𝓝 (chartAt ℂ v.1 v.1) :=
        (chartAt ℂ v.1).open_target.mem_nhds ((chartAt ℂ v.1).map_source (mem_chart_source ℂ v.1))
      filter_upwards [htg] with w hw
      change chartAt ℂ u₀.1 (((chartAt ℂ v.1).symm w).1) = chartAt ℂ u₀.1 ((chartAt ℂ v.1.1).symm w)
      rw [openSubset_chart_symm_val U v.1 hw]
    rw [hev.fderiv_eq]; rfl
  rw [ht_eq]
  exact (cotangent_tangent_triv_apply hv (μ v).2 (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ))).symm

private theorem openGenusOneFlatSquare_hom (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (u : U) (a : ℂ) (v : E u) :
    openGenusOneFlatSquare L φ U E μ ⟨u, a • v⟩ =
      a ^ 2 * openGenusOneFlatSquare L φ U E μ ⟨u, v⟩ := by
  unfold openGenusOneFlatSquare
  rw [hμ.2.1 u a v]
  rfl

private theorem openGenusOneFlatSquare_surj (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (u : U) :
    Function.Surjective (fun v : E u => openGenusOneFlatSquare L φ U E μ ⟨u, v⟩) := by
  intro c
  have hne : (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ)) ≠ 0 := by
    intro h0
    have hinv := biholomorphic_mfderiv_left_inverse φ.symm (φ u.1)
    have h1 := congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm (φ u.1))) h0
    have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm (φ u.1)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ)) = (1 : ℂ) :=
      congrArg (fun f : ℂ →L[ℂ] ℂ => f (1 : ℂ)) hinv
    rw [h2] at h1
    have h1' : (1 : ℂ) = 0 := h1.trans (map_zero _)
    exact one_ne_zero h1'
  let η : SurfaceCanonicalFiber u :=
    (c / (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ))) • ContinuousLinearMap.id ℂ ℂ
  obtain ⟨w, hw⟩ := hμ.2.2.1 ⟨u, η⟩
  have hb : w.1 = u := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
  cases w with
  | mk b v =>
    dsimp only at hb; subst b
    refine ⟨v, ?_⟩
    have hfib : (show ℂ →L[ℂ] ℂ from (μ ⟨u, v⟩).2) = η :=
      congrArg (fun p : SurfaceCotangentTotal (Y := U) => (show ℂ →L[ℂ] ℂ from p.2)) hw
    unfold openGenusOneFlatSquare
    exact (congrArg (fun f : ℂ →L[ℂ] ℂ => f (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ u.1) (1 : ℂ))) hfib).trans
      (by simp [η]; exact div_mul_cancel₀ c hne)

/-- Canonical `H₁(U; ℤ/2) → ℤ/2` monodromy character of a smooth spin structure `(E, μ)` on an
arbitrary open subset `U : Opens Y` of a compact genus-1 surface `Y`. -/
def openGenusOneSpinCharacter (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) :
    geometricSingularH1 U ⟶ spinCoefficient :=
  doubleCoverMonodromyH1
    (quadraticLineRootProjection E (openGenusOneFlatSquare L φ U E μ))
    (quadraticLineRootProjection_isCoveringMap E _
      (openGenusOneFlatSquare_continuous L φ U E μ hμ)
      (openGenusOneFlatSquare_hom L φ U E μ hμ)
      (openGenusOneFlatSquare_surj L φ U E μ hμ))
    (quadraticLineRootProjection_surjective E _
      (openGenusOneFlatSquare_surj L φ U E μ hμ))
    (quadraticLineRootDeck_free E _ (openGenusOneFlatSquare_hom L φ U E μ hμ))
    (quadraticLineRootProjection_fibers E _
      (openGenusOneFlatSquare_hom L φ U E μ hμ)
      (openGenusOneFlatSquare_surj L φ U E μ hμ))

/-- Mod-2 intersection pairing on `H₁(U; ℤ/2)` for ANY open subset `U : Opens Y` of a compact
genus-1 Riemann surface `Y`, induced by `ι : U ↪ Y`. -/
def openGenusOneIntersection (hY : IsCompactGenusOne Y) (U : TopologicalSpace.Opens Y)
    (c₁ c₂ : geometricSingularH1 U) : ZMod 2 :=
  genusOneIntersection hY
    (geometricSingularH1Map (openSubsetContinuousInclusion U) c₁)
    (geometricSingularH1Map (openSubsetContinuousInclusion U) c₂)

/-- **Intrinsic singular-`H₁` spin quadratic form `q_S : H₁(U; ℤ/2) → ℤ/2`** on **EVERY** open
subset `U : Opens Y` of **EVERY** compact genus-1 Riemann surface `Y` (no extension of `E` to `Y`
assumed!). -/
def openGenusOneSpinQuadratic (hY : IsCompactGenusOne Y) (U : TopologicalSpace.Opens Y)
    (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 U) : ZMod 2 :=
  openGenusOneSpinCharacter (genusOneUniformizationPair hY) (genusOneUniformization hY) U E μ hμ c +
    if geometricSingularH1Map (openSubsetContinuousInclusion U) c = 0 then 0 else 1

/-- `openGenusOneSpinCharacter` is completely independent of the uniformization `φ`. -/
theorem openGenusOneSpinCharacter_eq_of_uniformization
    (L₁ L₂ : PeriodPair)
    (φ₁ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₁)
    (φ₂ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₂)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c : geometricSingularH1 U) :
    openGenusOneSpinCharacter L₁ φ₁ U E μ hμ c =
      openGenusOneSpinCharacter L₂ φ₂ U E μ hμ c := by
  let ψ : PeriodTorus L₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₂ := φ₁.symm.trans φ₂
  obtain ⟨α, _, hα_ne, _, _, hmfψ⟩ := torus_biholomorphism_affine_lift L₁ L₂ ψ
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = α := by
    refine ⟨Complex.exp (Complex.log α / 2), ?_⟩
    rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hα_ne]
  have hs_ne : s ≠ 0 := fun h0 => hα_ne (by rw [← hs, h0]; norm_num)
  have hQ_rel (v : Bundle.TotalSpace ℂ E) :
      openGenusOneFlatSquare L₂ φ₂ U E μ ⟨v.1, s • v.2⟩ =
        openGenusOneFlatSquare L₁ φ₁ U E μ v := by
    have hcomp : (⇑φ₁.symm : PeriodTorus L₁ → Y) = ⇑φ₂.symm ∘ ⇑ψ := by
      funext q; change φ₁.symm q = φ₂.symm (φ₂ (φ₁.symm q)); rw [φ₂.symm_apply_apply]
    have hmf1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₁.symm (φ₁ v.1.1) =
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₂.symm (φ₂ v.1.1)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (φ₁ v.1.1)) := by
      have h1 := mfderiv_comp (φ₁ v.1.1)
        (φ₂.symm.contMDiff.mdifferentiable (by simp) (ψ (φ₁ v.1.1)))
        (ψ.contMDiff.mdifferentiable (by simp) (φ₁ v.1.1))
      have hψv : ψ (φ₁ v.1.1) = φ₂ v.1.1 := by
        change φ₂ (φ₁.symm (φ₁ v.1.1)) = φ₂ v.1.1; rw [φ₁.symm_apply_apply]
      rw [hψv, ← hcomp] at h1
      exact h1
    have hvec : (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₁.symm (φ₁ v.1.1) (1 : ℂ)) =
        α • (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₂.symm (φ₂ v.1.1) (1 : ℂ)) := by
      have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f (1 : ℂ)) hmf1
      change (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₁.symm (φ₁ v.1.1) (1 : ℂ)) =
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₂.symm (φ₂ v.1.1)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (φ₁ v.1.1) (1 : ℂ)) at h1
      rw [hmfψ (φ₁ v.1.1)] at h1
      have hsm := (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₂.symm (φ₂ v.1.1)).map_smul α (1 : ℂ)
      exact h1.trans hsm
    unfold openGenusOneFlatSquare
    rw [hμ.2.1 v.1 s v.2, hs, hvec]
    exact ((show ℂ →L[ℂ] ℂ from (μ v).2).map_smul α (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ₂.symm (φ₂ v.1.1) (1 : ℂ))).symm
  let Φ : C(QuadraticLineRoots E (openGenusOneFlatSquare L₁ φ₁ U E μ),
      QuadraticLineRoots E (openGenusOneFlatSquare L₂ φ₂ U E μ)) :=
    ⟨fun r => ⟨complexLineScale E (s, r.1), (hQ_rel r.1).trans r.2⟩,
      ((complexLineScale_continuous E).comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hinj : ∀ r, Φ (quadraticLineRootDeck E _ (openGenusOneFlatSquare_hom L₁ φ₁ U E μ hμ) r) ≠ Φ r := by
    intro r hEq
    have hsc : s • (-r.1.2) = s • r.1.2 :=
      (Bundle.TotalSpace.mk_injective r.1.1) (congrArg Subtype.val hEq)
    have hneg : -r.1.2 = r.1.2 := smul_right_injective (E r.1.1) hs_ne hsc
    exact quadraticLineRootDeck_free E _ (openGenusOneFlatSquare_hom L₁ φ₁ U E μ hμ) r
      (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq hneg)))
  have hnat := doubleCoverMonodromyH1_natural
    (quadraticLineRootProjection E (openGenusOneFlatSquare L₁ φ₁ U E μ))
    (quadraticLineRootProjection_isCoveringMap E _
      (openGenusOneFlatSquare_continuous L₁ φ₁ U E μ hμ)
      (openGenusOneFlatSquare_hom L₁ φ₁ U E μ hμ)
      (openGenusOneFlatSquare_surj L₁ φ₁ U E μ hμ))
    (quadraticLineRootProjection_surjective E _ (openGenusOneFlatSquare_surj L₁ φ₁ U E μ hμ))
    (quadraticLineRootDeck_free E _ (openGenusOneFlatSquare_hom L₁ φ₁ U E μ hμ))
    (quadraticLineRootProjection_fibers E _
      (openGenusOneFlatSquare_hom L₁ φ₁ U E μ hμ)
      (openGenusOneFlatSquare_surj L₁ φ₁ U E μ hμ))
    (quadraticLineRootProjection E (openGenusOneFlatSquare L₂ φ₂ U E μ))
    (quadraticLineRootProjection_isCoveringMap E _
      (openGenusOneFlatSquare_continuous L₂ φ₂ U E μ hμ)
      (openGenusOneFlatSquare_hom L₂ φ₂ U E μ hμ)
      (openGenusOneFlatSquare_surj L₂ φ₂ U E μ hμ))
    (quadraticLineRootProjection_surjective E _ (openGenusOneFlatSquare_surj L₂ φ₂ U E μ hμ))
    (quadraticLineRootDeck_free E _ (openGenusOneFlatSquare_hom L₂ φ₂ U E μ hμ))
    (quadraticLineRootProjection_fibers E _
      (openGenusOneFlatSquare_hom L₂ φ₂ U E μ hμ)
      (openGenusOneFlatSquare_surj L₂ φ₂ U E μ hμ))
    (ContinuousMap.id U) Φ (fun _ => rfl) hinj c
  have hid : geometricSingularH1Map (ContinuousMap.id U) c = c := by
    have h := ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_id (TopCat.of U)
    exact congrArg (fun f : geometricSingularH1 U ⟶ geometricSingularH1 U => f c) h
  rw [hid] at hnat
  exact hnat.symm

/-- `openGenusOneSpinQuadratic` is completely independent of the uniformization `φ`. -/
theorem openGenusOneSpinQuadratic_eq_of_uniformization (hY : IsCompactGenusOne Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c : geometricSingularH1 U) :
    openGenusOneSpinQuadratic hY U E μ hμ c =
      openGenusOneSpinCharacter L φ U E μ hμ c +
        if geometricSingularH1Map (openSubsetContinuousInclusion U) c = 0 then 0 else 1 := by
  unfold openGenusOneSpinQuadratic
  rw [openGenusOneSpinCharacter_eq_of_uniformization
    (genusOneUniformizationPair hY) L (genusOneUniformization hY) φ U E μ hμ c]

/-- **Lemma 8.2(2) (EVERY Open Subset `U ⊂ Y` of EVERY Compact Genus-1 Surface `Y`)**:
`q_S(c₁ + c₂) = q_S(c₁) + q_S(c₂) + c₁ · c₂` on all of `H₁(U; ℤ/2)`. -/
theorem paper_lemma_8_2_part_2_open_genus_one (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c₁ c₂ : geometricSingularH1 U) :
    openGenusOneSpinQuadratic hY U E μ hμ (c₁ + c₂) =
      openGenusOneSpinQuadratic hY U E μ hμ c₁ +
      openGenusOneSpinQuadratic hY U E μ hμ c₂ +
      openGenusOneIntersection hY U c₁ c₂ := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  let ι := geometricSingularH1Map (openSubsetContinuousInclusion U)
  let e := geometricHomeomorphSingularH1Equiv φ.toHomeomorph
  have hpol := torusHomologySpinQuadratic_polar L 0 (e (ι c₁)) (e (ι c₂))
  have hz0 (x : torusSingularH1 L) : singularHomologyCharacter L 0 x = 0 := by
    rw [torusHomologyCharacter_coordinates]; simp
  have hpol0 : (if e (ι c₁) + e (ι c₂) = 0 then (0 : ZMod 2) else 1) =
      (if e (ι c₁) = 0 then (0 : ZMod 2) else 1) + (if e (ι c₂) = 0 then 0 else 1) +
      torusHomologyIntersectionCoordinates L (e (ι c₁)) (e (ι c₂)) := by
    simpa only [torusHomologySpinQuadratic, hz0, zero_add] using hpol
  have h0 (a : geometricSingularH1 Y) : (e a = 0) ↔ (a = 0) := e.map_eq_zero_iff
  have hpol' : (if ι (c₁ + c₂) = 0 then (0 : ZMod 2) else 1) =
      (if ι c₁ = 0 then 0 else 1) + (if ι c₂ = 0 then 0 else 1) +
      openGenusOneIntersection hY U c₁ c₂ := by
    rw [map_add, ← h0 (ι c₁ + ι c₂), ← h0 (ι c₁), ← h0 (ι c₂), map_add]
    exact hpol0
  unfold openGenusOneSpinQuadratic
  rw [map_add, hpol']
  ring

/-- **Lemma 8.2(3) (Nested Open Subsets `V ≤ U` of EVERY Compact Genus-1 Surface `Y`)**:
restricting any smooth spin structure on `U` to an open subset `V ≤ U` pulls back
`openGenusOneSpinQuadratic` along the inclusion `H₁(V; ℤ/2) → H₁(U; ℤ/2)`. -/
theorem paper_lemma_8_2_part_3_nested_open_genus_one (hY : IsCompactGenusOne Y)
    {V U : TopologicalSpace.Opens Y} (hVU : V ≤ U) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 V) :
    let incl : C(V, U) := ⟨fun x => ⟨x.1, hVU x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let V_in_U : TopologicalSpace.Opens U := ⟨{x : U | x.1 ∈ V}, V.isOpen.preimage continuous_subtype_val⟩
    let eV : V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V_in_U :=
      biholomorphOfHomeomorph
        { toFun := fun x => ⟨⟨x.1, hVU x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
        (by
          intro x
          refine contMDiffAt_iff.mpr ⟨by fun_prop, ?_⟩
          have hsrc : (chartAt ℂ x).target ∈ 𝓝 (chartAt ℂ x x) :=
            (chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
          refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
          filter_upwards [hsrc] with w hw
          change chartAt ℂ x.1 (((chartAt ℂ x).symm w).1) = w
          rw [openSubset_chart_symm_val V x hw, (chartAt ℂ x.1).right_inv hw.1])
        (by
          intro y
          refine contMDiffAt_iff.mpr ⟨by fun_prop, ?_⟩
          have hsrc : (chartAt ℂ y).target ∈ 𝓝 (chartAt ℂ y y) :=
            (chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
          refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
          filter_upwards [hsrc] with w hw
          change chartAt ℂ y.1.1 (((chartAt ℂ y).symm w).1.1) = w
          have hw1 : (((chartAt ℂ y).symm w).1 : U) = (chartAt ℂ y.1).symm w :=
            openSubset_chart_symm_val V_in_U y hw
          rw [hw1, openSubset_chart_symm_val U y.1 hw.1, (chartAt ℂ y.1.1).right_inv hw.1.1])
    let EV := BiholomorphicSpinPullbackFiber eV (OpenSubsetSpinFiber V_in_U E)
    let μV := surfaceSpinPullbackTotal eV (OpenSubsetSpinFiber V_in_U E)
      (openSubsetSpinSquare V_in_U E μ)
    let hμV := paper_definition_8_1_part_2 eV (OpenSubsetSpinFiber V_in_U E)
      (openSubsetSpinSquare V_in_U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare V_in_U E μ hμ)
    openGenusOneSpinQuadratic hY U E μ hμ (geometricSingularH1Map incl c) =
      openGenusOneSpinQuadratic hY V EV μV hμV c := by
  intro incl V_in_U eV EV μV hμV
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  have hQ_eq (v : Bundle.TotalSpace ℂ EV) :
      openGenusOneFlatSquare L φ U E μ ⟨incl v.1, v.2⟩ =
        openGenusOneFlatSquare L φ V EV μV v := by
    have hmf_eV : mfderiv 𝓘(ℂ) 𝓘(ℂ) eV v.1 = ContinuousLinearMap.id ℂ ℂ := by
      have hsrc : (chartAt ℂ v.1).target ∈ 𝓝 (chartAt ℂ v.1 v.1) :=
        (chartAt ℂ v.1).open_target.mem_nhds ((chartAt ℂ v.1).map_source (mem_chart_source ℂ v.1))
      have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) v.1 eV =ᶠ[𝓝 (chartAt ℂ v.1 v.1)] id := by
        filter_upwards [hsrc] with w hw
        change chartAt ℂ v.1.1 (((chartAt ℂ v.1).symm w).1) = w
        rw [openSubset_chart_symm_val V v.1 hw, (chartAt ℂ v.1.1).right_inv hw.1]
      have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) v.1 eV)
          (ContinuousLinearMap.id ℂ ℂ) (range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) v.1 v.1) :=
        ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt
      exact HasMFDerivAt.mfderiv
        (⟨eV.continuous.continuousAt, hfd⟩ : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) eV v.1 (ContinuousLinearMap.id ℂ ℂ))
    unfold openGenusOneFlatSquare μV surfaceSpinPullbackTotal openSubsetSpinSquare
      openSubsetSpinSquareFiber
    change (show ℂ →L[ℂ] ℂ from (μ ⟨incl v.1, v.2⟩).2) _ =
      ((show ℂ →L[ℂ] ℂ from (μ ⟨incl v.1, v.2⟩).2).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : V_in_U → U) (eV v.1))).comp
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) eV v.1) _
    rw [mfderiv_openSubset_val V_in_U (eV v.1), hmf_eV]
    rfl
  let Φ : C(QuadraticLineRoots EV (openGenusOneFlatSquare L φ V EV μV),
      QuadraticLineRoots E (openGenusOneFlatSquare L φ U E μ)) :=
    ⟨fun r => ⟨⟨incl r.1.1, r.1.2⟩, (hQ_eq r.1).trans r.2⟩, by
      have hc : Continuous (fun v : Bundle.TotalSpace ℂ EV => (⟨incl v.1, v.2⟩ : Bundle.TotalSpace ℂ E)) := by
        have h1 := Pullback.continuous_lift ℂ (OpenSubsetSpinFiber V_in_U E)
          (⟨eV, eV.continuous⟩ : C(V, V_in_U))
        have h2 := Pullback.continuous_lift ℂ E (openSubsetContinuousInclusion V_in_U)
        exact h2.comp h1
      exact (hc.comp continuous_subtype_val).subtype_mk _⟩
  have hnat := doubleCoverMonodromyH1_natural
    (quadraticLineRootProjection EV (openGenusOneFlatSquare L φ V EV μV))
    (quadraticLineRootProjection_isCoveringMap EV _
      (openGenusOneFlatSquare_continuous L φ V EV μV hμV)
      (openGenusOneFlatSquare_hom L φ V EV μV hμV)
      (openGenusOneFlatSquare_surj L φ V EV μV hμV))
    (quadraticLineRootProjection_surjective EV _ (openGenusOneFlatSquare_surj L φ V EV μV hμV))
    (quadraticLineRootDeck_free EV _ (openGenusOneFlatSquare_hom L φ V EV μV hμV))
    (quadraticLineRootProjection_fibers EV _
      (openGenusOneFlatSquare_hom L φ V EV μV hμV)
      (openGenusOneFlatSquare_surj L φ V EV μV hμV))
    (quadraticLineRootProjection E (openGenusOneFlatSquare L φ U E μ))
    (quadraticLineRootProjection_isCoveringMap E _
      (openGenusOneFlatSquare_continuous L φ U E μ hμ)
      (openGenusOneFlatSquare_hom L φ U E μ hμ)
      (openGenusOneFlatSquare_surj L φ U E μ hμ))
    (quadraticLineRootProjection_surjective E _ (openGenusOneFlatSquare_surj L φ U E μ hμ))
    (quadraticLineRootDeck_free E _ (openGenusOneFlatSquare_hom L φ U E μ hμ))
    (quadraticLineRootProjection_fibers E _
      (openGenusOneFlatSquare_hom L φ U E μ hμ)
      (openGenusOneFlatSquare_surj L φ U E μ hμ))
    incl Φ (fun _ => rfl)
    (fun r hEq => quadraticLineRootDeck_free EV _ (openGenusOneFlatSquare_hom L φ V EV μV hμV) r
      (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq
        ((Bundle.TotalSpace.mk_injective (incl r.1.1)) (congrArg Subtype.val hEq)))))) c
  have hcomp_incl : (openSubsetContinuousInclusion U).comp incl = openSubsetContinuousInclusion V := by
    ext x; rfl
  have hH1 : geometricSingularH1Map (openSubsetContinuousInclusion U)
      (geometricSingularH1Map incl c) =
      geometricSingularH1Map (openSubsetContinuousInclusion V) c := by
    have h := ConcreteCategory.congr_hom
      (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp
        (TopCat.ofHom incl) (TopCat.ofHom (openSubsetContinuousInclusion U))) c
    exact h.symm.trans (congrArg (fun k => geometricSingularH1Map k c) hcomp_incl)
  unfold openGenusOneSpinQuadratic
  rw [hH1]
  exact congrArg (fun z => z + if geometricSingularH1Map (openSubsetContinuousInclusion V) c = 0 then 0 else 1) hnat

/-- **Lemma 8.2(4) (EVERY Open Subset `U ⊂ Y` of EVERY Compact Genus-1 Surface `Y`)**:
smoothly spin-isomorphic structures on `U` have identical `openGenusOneSpinQuadratic` on all of
`H₁(U; ℤ/2)`. -/
theorem paper_lemma_8_2_part_4_open_genus_one (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E₁ E₂ : U → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
    [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
    [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := U))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := U))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (hiso : SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂) (c : geometricSingularH1 U) :
    openGenusOneSpinQuadratic hY U E₁ μ₁ hμ₁ c =
      openGenusOneSpinQuadratic hY U E₂ μ₂ hμ₂ c := by
  obtain ⟨G, hGlin, hGμ, -, -⟩ := hiso
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  have hGbase (v : Bundle.TotalSpace ℂ E₁) : (G v).1 = v.1 := by
    obtain ⟨f, hf⟩ := hGlin v.1
    exact congrArg Bundle.TotalSpace.proj (hf v.2)
  have hQeq (v : Bundle.TotalSpace ℂ E₁) :
      openGenusOneFlatSquare L φ U E₂ μ₂ (G v) = openGenusOneFlatSquare L φ U E₁ μ₁ v := by
    unfold openGenusOneFlatSquare
    rw [hGμ v, hGbase v]
  let Φ : C(QuadraticLineRoots E₁ (openGenusOneFlatSquare L φ U E₁ μ₁),
      QuadraticLineRoots E₂ (openGenusOneFlatSquare L φ U E₂ μ₂)) :=
    ⟨fun r => ⟨G r.1, (hQeq r.1).trans r.2⟩,
      (G.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hnat := doubleCoverMonodromyH1_natural
    (quadraticLineRootProjection E₁ (openGenusOneFlatSquare L φ U E₁ μ₁))
    (quadraticLineRootProjection_isCoveringMap E₁ _
      (openGenusOneFlatSquare_continuous L φ U E₁ μ₁ hμ₁)
      (openGenusOneFlatSquare_hom L φ U E₁ μ₁ hμ₁)
      (openGenusOneFlatSquare_surj L φ U E₁ μ₁ hμ₁))
    (quadraticLineRootProjection_surjective E₁ _ (openGenusOneFlatSquare_surj L φ U E₁ μ₁ hμ₁))
    (quadraticLineRootDeck_free E₁ _ (openGenusOneFlatSquare_hom L φ U E₁ μ₁ hμ₁))
    (quadraticLineRootProjection_fibers E₁ _
      (openGenusOneFlatSquare_hom L φ U E₁ μ₁ hμ₁)
      (openGenusOneFlatSquare_surj L φ U E₁ μ₁ hμ₁))
    (quadraticLineRootProjection E₂ (openGenusOneFlatSquare L φ U E₂ μ₂))
    (quadraticLineRootProjection_isCoveringMap E₂ _
      (openGenusOneFlatSquare_continuous L φ U E₂ μ₂ hμ₂)
      (openGenusOneFlatSquare_hom L φ U E₂ μ₂ hμ₂)
      (openGenusOneFlatSquare_surj L φ U E₂ μ₂ hμ₂))
    (quadraticLineRootProjection_surjective E₂ _ (openGenusOneFlatSquare_surj L φ U E₂ μ₂ hμ₂))
    (quadraticLineRootDeck_free E₂ _ (openGenusOneFlatSquare_hom L φ U E₂ μ₂ hμ₂))
    (quadraticLineRootProjection_fibers E₂ _
      (openGenusOneFlatSquare_hom L φ U E₂ μ₂ hμ₂)
      (openGenusOneFlatSquare_surj L φ U E₂ μ₂ hμ₂))
    (ContinuousMap.id U) Φ (fun r => hGbase r.1)
    (fun r hEq => quadraticLineRootDeck_free E₁ _ (openGenusOneFlatSquare_hom L φ U E₁ μ₁ hμ₁) r
      (Subtype.ext (G.injective (congrArg Subtype.val hEq)))) c
  have hid : geometricSingularH1Map (ContinuousMap.id U) c = c := by
    have h := ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_id (TopCat.of U)
    exact congrArg (fun f : geometricSingularH1 U ⟶ geometricSingularH1 U => f c) h
  rw [hid] at hnat
  unfold openGenusOneSpinQuadratic openGenusOneSpinCharacter
  rw [hnat]

/-- **Definition 8.1(4) (EVERY Open Subset `U ⊂ Y` of EVERY Compact Genus-1 Surface `Y`)**:
on EVERY open subset `U : Opens Y`, for EVERY regular `C¹` embedded closed curve
`u : C(OrientationCircle, U)`, `openGenusOneSpinQuadratic hY U E μ hμ [u]` equals the intrinsic
curve-level winding value `surfaceCurveSpinValue E μ hμ u smooth regular`. -/
theorem paper_definition_8_1_part_4_open_genus_one (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    openGenusOneSpinQuadratic hY U E μ hμ (geometricCircleHomologyClass u) =
      surfaceCurveSpinValue E μ hμ u smooth regular := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  let uY : C(OrientationCircle, Y) := (openSubsetContinuousInclusion U).comp u
  let vT : C(OrientationCircle, PeriodTorus L) := (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)).comp uY
  have huY_emb : IsEmbedding uY := Topology.IsEmbedding.subtypeVal.comp embedded
  have huY_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uY (t : OrientationCircle)) :=
    ((openSubsetRealInclusion U).contMDiff.of_le (by simp)).comp smooth
  have hvT_emb : IsEmbedding vT := φ.toHomeomorph.isEmbedding.comp huY_emb
  have hφ_real : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 φ := by
    intro y; obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (φ.contMDiff y)
    exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have hvT_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => vT (t : OrientationCircle)) :=
    hφ_real.comp huY_sm
  obtain ⟨γ, ν, hγ, hproj, hperiod, hderiv⟩ := smooth_torus_orientation_circle_period L vT hvT_sm
  have hvelT (t : ℝ) : deriv γ t =
      (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (uY (t : OrientationCircle)) (surfaceCurveVelocity u t)) := by
    rw [hderiv t]
    let y := uY (t : OrientationCircle)
    let z := φ y
    let f : ℝ → ℂ := fun r => chartAt ℂ y (uY (r : OrientationCircle))
    let g : ℂ → ℂ := chartAt ℂ z ∘ φ ∘ (chartAt ℂ y).symm
    have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (huY_sm t)).2.contDiffAt
    have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
      (hf_cd.differentiableAt (by simp)).hasDerivAt
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y := φ.contMDiff.mdifferentiable (by simp) y
    let L_φ : ℂ →L[ℂ] ℂ :=
      (tangentSpaceCastModel 𝓘(ℂ) z).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y).comp (tangentSpaceCastModel 𝓘(ℂ) y).symm.toContinuousLinearMap)
    have hg_fd : HasFDerivAt g L_φ (f t) := by
      have h1 : HasFDerivWithinAt g L_φ univ (f t) := by
        simpa only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
          g, f, z, y, L_φ] using hmd.hasMFDerivAt.2
      exact hasFDerivWithinAt_univ.mp h1
    have hcomp_d : HasDerivAt (g ∘ f) (L_φ (surfaceCurveVelocity u t)) t := by
      simpa [ContinuousLinearMap.comp_apply] using
        ((hg_fd.restrictScalars ℝ).comp t hf.hasFDerivAt).hasDerivAt
    have hev : (fun r : ℝ => chartAt ℂ z (vT (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
      have hsrc : ∀ᶠ r : ℝ in 𝓝 t, uY (r : OrientationCircle) ∈ (chartAt ℂ y).source :=
        huY_sm.continuous.continuousAt ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
      filter_upwards [hsrc] with r hr
      change chartAt ℂ z (φ (uY (r : OrientationCircle))) =
        chartAt ℂ z (φ ((chartAt ℂ y).symm (chartAt ℂ y (uY (r : OrientationCircle)))))
      rw [(chartAt ℂ y).left_inv hr]
    exact (hcomp_d.congr_of_eventuallyEq hev).deriv
  have hγ_reg (t : ℝ) : deriv γ t ≠ 0 := by
    rw [hvelT t]
    intro h0
    have hinv := biholomorphic_mfderiv_left_inverse φ (uY (t : OrientationCircle))
    have h1 := congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (uY (t : OrientationCircle)))) h0
    have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (uY (t : OrientationCircle)))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (uY (t : OrientationCircle)) (surfaceCurveVelocity u t)) =
        surfaceCurveVelocity u t := congrArg (fun f : ℂ →L[ℂ] ℂ => f _) hinv
    rw [h2] at h1
    exact regular t (h1.trans (map_zero _))
  let Q := openGenusOneFlatSquare L φ U E μ
  have hQ_cont := openGenusOneFlatSquare_continuous L φ U E μ hμ
  have hQ_hom := openGenusOneFlatSquare_hom L φ U E μ hμ
  have hQ_surj := openGenusOneFlatSquare_surj L φ U E μ hμ
  have hcov := quadraticLineRootProjection_isCoveringMap E Q hQ_cont hQ_hom hQ_surj
  obtain ⟨r₀, hr₀⟩ := quadraticLineRootProjection_surjective E Q hQ_surj (u 0)
  let F : C(unitInterval, QuadraticLineRoots E Q) :=
    hcov.liftPath (geometricOrientationCircleLoop u) r₀ hr₀.symm
  have hF_proj : ∀ s : unitInterval, quadraticLineRootProjection E Q (F s) = u (s.1 : OrientationCircle) :=
    fun s => congrFun (hcov.liftPath_lifts (geometricOrientationCircleLoop u) r₀ hr₀.symm) s
  have hχ_val : openGenusOneSpinCharacter L φ U E μ hμ (geometricCircleHomologyClass u) =
      doubleCoverFiberDiff (F 1) (F 0) :=
    doubleCoverMonodromyH1_circle _ hcov (quadraticLineRootProjection_surjective E Q hQ_surj)
      (quadraticLineRootDeck_free E Q hQ_hom)
      (quadraticLineRootProjection_fibers E Q hQ_hom hQ_surj) u F hF_proj
  let m : ZMod 2 := doubleCoverFiberDiff (F 1) (F 0)
  let k : ℕ := m.val
  let α : C(unitInterval, ℂ) :=
    ⟨fun s => Complex.exp (-((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
  let β : C(unitInterval, ℂ) :=
    ⟨fun s => Complex.exp (((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
  have hv_flat_cont : Continuous (fun s : unitInterval =>
      (⟨u (s.1 : OrientationCircle), mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1) (1 : ℂ)⟩ :
        TangentBundle 𝓘(ℂ) U)) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [FiberBundle.continuousAt_totalSpace]
    have hbase : ContinuousAt (fun s : unitInterval => u (s.1 : OrientationCircle)) s₀ :=
      smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt
    refine ⟨hbase, ?_⟩
    let u₀ := u (s₀.1 : OrientationCircle)
    let t₀ := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) u₀
    let tY := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) u₀.1
    have hvecY : Continuous (fun s : unitInterval =>
        (⟨(u (s.1 : OrientationCircle)).1,
          mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1) (1 : ℂ)⟩ :
          TangentBundle 𝓘(ℂ) Y)) := by
      have htm : Continuous (fun s : unitInterval =>
          tangentMap 𝓘(ℂ) 𝓘(ℂ) φ.symm ⟨φ (u (s.1 : OrientationCircle)).1, (1 : ℂ)⟩) :=
        (φ.symm.contMDiff.contMDiff_tangentMap (by simp : ω + 1 ≤ ω)).continuous.comp
          ((torus_unit_tangent_continuous L).comp
            (φ.continuous.comp ((continuous_subtype_val (p := fun y : Y => y ∈ U)).comp
              (smooth.continuous.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1))))))
      refine htm.congr fun s => Bundle.TotalSpace.ext (φ.symm_apply_apply _) (heq_of_eq rfl)
    have htY_cont : ContinuousAt (fun s => (tY ⟨(u (s.1 : OrientationCircle)).1,
        mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1) (1 : ℂ)⟩).2) s₀ :=
      ((FiberBundle.continuousAt_totalSpace ℂ _).mp (hvecY.continuousAt (x := s₀))).2
    have hsrc : ∀ᶠ s in 𝓝 s₀, u (s.1 : OrientationCircle) ∈ (chartAt ℂ u₀).source :=
      hbase ((chartAt ℂ u₀).open_source.mem_nhds (mem_chart_source ℂ u₀))
    refine htY_cont.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s hs
    change (tangentBundleCore 𝓘(ℂ) U).coordChange (achart ℂ (u (s.1 : OrientationCircle))) (achart ℂ u₀) _ _ =
      (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ (u (s.1 : OrientationCircle)).1) (achart ℂ u₀.1) _ _
    simp only [tangentBundleCore, achart_def, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    have hev : ((chartAt ℂ u₀) ∘ (chartAt ℂ (u (s.1 : OrientationCircle))).symm) =ᶠ[
        𝓝 (chartAt ℂ (u (s.1 : OrientationCircle)) (u (s.1 : OrientationCircle)))]
        ((chartAt ℂ u₀.1) ∘ (chartAt ℂ (u (s.1 : OrientationCircle)).1).symm) := by
      have htg := (chartAt ℂ (u (s.1 : OrientationCircle))).open_target.mem_nhds
        ((chartAt ℂ (u (s.1 : OrientationCircle))).map_source (mem_chart_source ℂ _))
      filter_upwards [htg] with w hw
      change chartAt ℂ u₀.1 (((chartAt ℂ (u (s.1 : OrientationCircle))).symm w).1) =
        chartAt ℂ u₀.1 ((chartAt ℂ (u (s.1 : OrientationCircle)).1).symm w)
      rw [openSubset_chart_symm_val U (u (s.1 : OrientationCircle)) hw]
    rw [hev.fderiv_eq]; rfl
  let v_flat : C(unitInterval, TangentBundle 𝓘(ℂ) U) := ⟨_, hv_flat_cont⟩
  let v_tw : C(unitInterval, TangentBundle 𝓘(ℂ) U) :=
    ⟨fun s => ⟨u (s.1 : OrientationCircle), α s * (show ℂ from (v_flat s).2)⟩,
      complex_smul_tangentBundle_continuous α v_flat⟩
  have hv_flat_ne (s : unitInterval) : (show ℂ from (v_flat s).2) ≠ 0 := by
    intro h0
    have hinv := biholomorphic_mfderiv_left_inverse φ.symm (φ (u (s.1 : OrientationCircle)).1)
    have h1 := congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm (φ (u (s.1 : OrientationCircle)).1))) h0
    have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm (φ (u (s.1 : OrientationCircle)).1))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1) (1 : ℂ)) = (1 : ℂ) :=
      congrArg (fun f : ℂ →L[ℂ] ℂ => f (1 : ℂ)) hinv
    change mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm (φ (u (s.1 : OrientationCircle)).1))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1) (1 : ℂ)) = _ at h1
    rw [h2] at h1
    have h1' : (1 : ℂ) = 0 := h1.trans (map_zero _)
    exact one_ne_zero h1'
  have hv_tw_ne (s : unitInterval) : (show ℂ from (v_tw s).2) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (hv_flat_ne s)
  have hα0 : α 0 = 1 := by simp [α]
  have hα1 : α 1 = 1 := by
    change Complex.exp (-((2 * Real.pi * (k : ℝ) * 1 : ℝ) : ℂ) * I) = 1
    rw [mul_one, neg_mul, Complex.exp_neg,
      show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  have h01 : ((1 : unitInterval).1 : OrientationCircle) = ((0 : unitInterval).1 : OrientationCircle) := by
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have hv_tw_closed : v_tw 1 = v_tw 0 := by
    refine Bundle.TotalSpace.ext (congrArg u h01) (heq_of_eq ?_)
    change α 1 * (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u ((1 : unitInterval).1 : OrientationCircle)).1) (1 : ℂ)) =
      α 0 * (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u ((0 : unitInterval).1 : OrientationCircle)).1) (1 : ℂ))
    rw [hα1, hα0, h01]
  let g : C(unitInterval, Bundle.TotalSpace ℂ E) :=
    ⟨fun s => complexLineScale E (β s, (F s).1),
      (complexLineScale_continuous E).comp
        (β.continuous.prodMk (continuous_subtype_val.comp F.continuous))⟩
  have hβsq_α (s : unitInterval) : β s ^ 2 * α s = 1 := by
    change Complex.exp (((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I) ^ 2 *
      Complex.exp (-((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I) = 1
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : ((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I +
        ((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I +
        -((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hg_closed : g 1 = g 0 := by
    have hp01 : quadraticLineRootProjection E Q (F 1) = quadraticLineRootProjection E Q (F 0) := by
      rw [hF_proj 1, hF_proj 0, h01]
    rcases (quadraticLineRootProjection_fibers E Q hQ_hom hQ_surj (F 1) (F 0)).mp hp01 with hEq | hDeck
    · have hm0 : m = 0 := by dsimp only [m]; rw [hEq, doubleCoverFiberDiff_self]
      have hk0 : k = 0 := by dsimp only [k]; rw [hm0]; rfl
      change complexLineScale E (β 1, (F 1).1) = complexLineScale E (β 0, (F 0).1)
      rw [hEq]; simp [β, hk0]
    · have hne : F 1 ≠ F 0 := by rw [hDeck]; exact quadraticLineRootDeck_free E Q hQ_hom (F 0)
      have hm1 : m = 1 := by dsimp only [m, doubleCoverFiberDiff]; classical simp [hne]
      have hk1 : k = 1 := by dsimp only [k]; rw [hm1]; rfl
      have hβ1 : β 1 = -1 := by
        change Complex.exp (((Real.pi * (k : ℝ) * 1 : ℝ) : ℂ) * I) = -1
        rw [hk1]; simp [Complex.exp_pi_mul_I]
      have hβ0 : β 0 = 1 := by simp [β]
      change complexLineScale E (β 1, (F 1).1) = complexLineScale E (β 0, (F 0).1)
      rw [hβ1, hβ0, hDeck]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change (-1 : ℂ) • (-(F 0).1.2) = (1 : ℂ) • (F 0).1.2
      simp
  have hlift : HasSurfaceClosedSpinLift E μ u v_tw := by
    refine ⟨g, fun s => hF_proj s, hg_closed, fun s => ⟨1, zero_lt_one, ?_⟩⟩
    change (show ℂ →L[ℂ] ℂ from (μ ⟨(F s).1.1, β s • (F s).1.2⟩).2)
      (α s * (show ℂ from (v_flat s).2)) = 1
    rw [hμ.2.1 (F s).1.1 (β s) (F s).1.2]
    have hlin := map_smul (show ℂ →L[ℂ] ℂ from (μ (F s).1).2) (α s) (show ℂ from (v_flat s).2)
    change β s ^ 2 * (show ℂ →L[ℂ] ℂ from (μ (F s).1).2) (α s * (show ℂ from (v_flat s).2)) = 1
    rw [show α s * (show ℂ from (v_flat s).2) = α s • (show ℂ from (v_flat s).2) from rfl, hlin]
    simp only [smul_eq_mul]
    have hQ1 : (show ℂ →L[ℂ] ℂ from (μ (F s).1).2) (show ℂ from (v_flat s).2) = 1 := by
      have h2 := (F s).2
      change (show ℂ →L[ℂ] ℂ from (μ (F s).1).2)
        (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (F s).1.1.1) (1 : ℂ)) = 1 at h2
      have hb : (F s).1.1 = u (s.1 : OrientationCircle) := hF_proj s
      rw [hb] at h2
      exact h2
    rw [hQ1, mul_one, hβsq_α s]
  rw [(paper_definition_8_1_part_4_general_surface_curve E μ hμ u smooth regular).2
      v_tw (fun _ => rfl) hv_tw_closed hv_tw_ne hlift]
  let w_tw : C(unitInterval, Circle) :=
    ⟨fun s => Circle.exp (-(2 * Real.pi * (k : ℝ) * s.1)), by fun_prop⟩
  have hw_tw_closed : w_tw 1 = w_tw 0 := by
    apply Circle.ext
    change (Circle.exp (-(2 * Real.pi * (k : ℝ) * 1)) : ℂ) = (Circle.exp (-(2 * Real.pi * (k : ℝ) * 0)) : ℂ)
    simp only [Circle.coe_exp, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_neg]
    exact hα1
  have hratio_eq : surfaceCurveTangentRatio u smooth regular v_tw (fun _ => rfl) hv_tw_ne =
      circleLoopQuotient (regularCurveDirection γ hγ hγ_reg) w_tw := by
    ext s
    have hvel_inv : surfaceCurveVelocity u s.1 = deriv γ s.1 * (show ℂ from (v_flat s).2) := by
      rw [hvelT s.1]
      have hinv := biholomorphic_mfderiv_left_inverse φ (uY (s.1 : OrientationCircle))
      have h1 : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (uY (s.1 : OrientationCircle)))
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (uY (s.1 : OrientationCircle)) (surfaceCurveVelocity u s.1)) =
          surfaceCurveVelocity u s.1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f _) hinv
      have hsm := (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1)).map_smul
        (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (u (s.1 : OrientationCircle)).1 (surfaceCurveVelocity u s.1)) (1 : ℂ)
      change mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1)
          ((show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (u (s.1 : OrientationCircle)).1 (surfaceCurveVelocity u s.1)) * (1 : ℂ)) =
        (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (u (s.1 : OrientationCircle)).1 (surfaceCurveVelocity u s.1)) *
          (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (u (s.1 : OrientationCircle)).1) (1 : ℂ)) at hsm
      rw [mul_one] at hsm
      exact h1.symm.trans hsm
    change (unitComplexDirection (surfaceCurveVelocity u s.1 / (α s * (show ℂ from (v_flat s).2)))
        (div_ne_zero (regular s.1) (hv_tw_ne s)) : ℂ) =
      ((unitComplexDirection (deriv γ s.1) (hγ_reg s.1) / w_tw s : Circle) : ℂ)
    rw [Circle.coe_div]
    have hdiv : surfaceCurveVelocity u s.1 / (α s * (show ℂ from (v_flat s).2)) =
        deriv γ s.1 / (w_tw s : ℂ) := by
      rw [hvel_inv, mul_div_mul_right _ _ (hv_flat_ne s)]
      congr 1
      change Complex.exp (-((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I) =
        (Circle.exp (-(2 * Real.pi * (k : ℝ) * s.1)) : ℂ)
      rw [Circle.coe_exp, Complex.ofReal_neg]
    simp only [unitComplexDirection, hdiv, norm_div, Circle.norm_coe, div_one]
    exact div_right_comm _ _ _
  have hw_wind : (circleLoopWinding w_tw hw_tw_closed : ZMod 2) = m := by
    let θ : C(unitInterval, ℝ) := ⟨fun s => -(2 * Real.pi * (k : ℝ) * s.1), by fun_prop⟩
    have hθ := circleLoopWinding_eq_lift w_tw hw_tw_closed θ (fun _ => rfl)
    have hw_int : circleLoopWinding w_tw hw_tw_closed = -(k : ℤ) := by
      apply Int.cast_injective (α := ℝ)
      rw [hθ]
      change (-(2 * Real.pi * (k : ℝ) * (1 : unitInterval).1) -
          -(2 * Real.pi * (k : ℝ) * (0 : unitInterval).1)) / (2 * Real.pi) = ((-(k : ℤ) : ℤ) : ℝ)
      rw [Set.Icc.coe_one, Set.Icc.coe_zero]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hpi]; ring
    rw [hw_int, Int.cast_neg, Int.cast_natCast]
    have hkm : (k : ZMod 2) = m := ZMod.natCast_zmod_val m
    rw [hkm]
    rcases zmod_two_cases m with hm | hm <;> rw [hm] <;> decide
  have hwind_eq : (circleLoopWinding (surfaceCurveTangentRatio u smooth regular v_tw (fun _ => rfl) hv_tw_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v_tw (fun _ => rfl) hv_tw_closed hv_tw_ne) : ZMod 2) =
      (circleLoopWinding (regularCurveDirection γ hγ hγ_reg)
        (regularCurveDirection_closed hγ hperiod hγ_reg) : ZMod 2) + m := by
    have heq : circleLoopWinding (surfaceCurveTangentRatio u smooth regular v_tw (fun _ => rfl) hv_tw_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v_tw (fun _ => rfl) hv_tw_closed hv_tw_ne) =
      circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hγ_reg) w_tw)
        (circleLoopQuotient_closed _ _ (regularCurveDirection_closed hγ hperiod hγ_reg) hw_tw_closed) := by
      have h1 : ∀ (a b : C(unitInterval, Circle)) (ha : a 1 = a 0) (hb : b 1 = b 0),
          a = b → circleLoopWinding a ha = circleLoopWinding b hb := by
        rintro a _ ha hb rfl; rfl
      exact h1 _ _ _ _ hratio_eq
    rw [heq, circleLoopWinding_quotient _ _ (regularCurveDirection_closed hγ hperiod hγ_reg) hw_tw_closed,
      Int.cast_sub, hw_wind]
    have hneg (a : ZMod 2) : -a = a := by rcases zmod_two_cases a with rfl | rfl <;> decide
    rw [sub_eq_add_neg, hneg]
  rw [hwind_eq]
  unfold openGenusOneSpinQuadratic
  rw [hχ_val]
  have hι_eq : geometricHomeomorphSingularH1Equiv φ.toHomeomorph
      (geometricSingularH1Map (openSubsetContinuousInclusion U) (geometricCircleHomologyClass u)) =
      torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) := by
    rw [geometricCircleHomologyClass_map, geometricHomeomorphSingularH1Equiv_apply,
      geometricCircleHomologyClass_map]
    exact torusLoopHomologyClass_congr L _ _ (fun s => (hproj s.1).symm)
  have hsimple : ∀ t h : ℝ, h ∈ Ioo (0 : ℝ) 1 → γ (t + h) ≠ γ t := by
    intro t h hh heq
    have hp : vT ((t + h : ℝ) : OrientationCircle) = vT (t : OrientationCircle) := by
      rw [← hproj (t + h), ← hproj t, heq]
    have hcircle := hvT_emb.injective hp
    have hmem : (h : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have hsub := QuotientAddGroup.eq.mp hcircle
      simpa [sub_eq_add_neg, add_assoc] using hsub
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hnr : (n : ℝ) = h := by simpa using hn
    have h0n : (0 : ℤ) < n := by exact_mod_cast (hnr.symm ▸ hh.1 : (0 : ℝ) < (n : ℝ))
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (hnr.symm ▸ hh.2 : (n : ℝ) < 1)
    omega
  let flift : C(unitInterval, ℂ) := ⟨fun s => γ s.1, hγ.continuous.comp continuous_subtype_val⟩
  have hflift : periodTorusProjection L ∘ flift = periodicPlaneCurveLoop L γ hγ.continuous ν hperiod := rfl
  have hflift1 : flift 1 = γ 0 + ν.1 := by simpa [flift] using hperiod 0
  by_cases hν : ν.1 = 0
  · have hν0 : ν = 0 := Subtype.ext hν
    subst hν0
    have hzero : geometricSingularH1Map (openSubsetContinuousInclusion U)
        (geometricCircleHomologyClass u) = 0 := by
      apply (geometricHomeomorphSingularH1Equiv φ.toHomeomorph).injective
      rw [map_zero, hι_eq]
      exact (torusLoopHomologyClass_eq_zero_iff_twice L (γ 0) _ flift hflift rfl 0 hflift1).mpr ⟨0, by simp⟩
    have hper : Function.Periodic γ 1 := fun t => by simpa using hperiod t
    have hodd := planar_embedded_tangent_winding_odd hγ hper hγ_reg hsimple
    rw [hodd]
    have hif : (if geometricSingularH1Map (openSubsetContinuousInclusion U)
        (geometricCircleHomologyClass u) = 0 then (0 : ZMod 2) else 1) = 0 := by
      split_ifs; rfl
    rw [hif]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    calc m + 0 = m + (1 + 1) := by rw [h2]
      _ = 1 + m + 1 := by ring
  · have hprim := embedded_torus_circle_period_primitive L vT hvT_emb γ hγ.continuous hproj ν.1 hν hperiod
    have hnz : geometricSingularH1Map (openSubsetContinuousInclusion U)
        (geometricCircleHomologyClass u) ≠ 0 := by
      intro hz
      have h0 : torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) = 0 := by
        rw [← hι_eq, hz, map_zero]
      exact torusLoopHomologyClass_ne_zero_of_primitive L (γ 0) _ flift hflift rfl ν hflift1 hprim h0
    have hev := essential_embedded_tangent_winding_even hγ hν hperiod hγ_reg hsimple
    have hif : (if geometricSingularH1Map (openSubsetContinuousInclusion U)
        (geometricCircleHomologyClass u) = 0 then (0 : ZMod 2) else 1) = 1 := by
      split_ifs with hz
      · exact False.elim (hnz hz)
      · rfl
    rw [hif, hev, zero_add]

/-- **Lemma 8.2(3) (EVERY Open Subset `U ⊂ Y` of EVERY Compact Genus-1 Surface `Y`)**:
restricting any smooth spin structure `(E, μ)` on `Y` to `U` satisfies
`q_{E|_U}(c) = q_E(ι_* c)` on ALL of `H₁(U; ℤ/2)`. -/
theorem paper_lemma_8_2_part_3_open_genus_one (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 U) :
    genusOneSpinQuadratic hY E μ hμ
      (geometricSingularH1Map (openSubsetContinuousInclusion U) c) =
    openGenusOneSpinQuadratic hY U
      (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
      (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) c := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  let hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
  let χ := actualSpinCharacter L (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ) hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
  let G := actualSpinModel L (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ) hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
  have hGlin := actualSpinModel_linear L (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ) hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
  have hGsq := actualSpinModel_square L (BiholomorphicSpinPullbackFiber φ.symm E)
    (surfaceSpinPullbackTotal φ.symm E μ) hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
  let Q_U := openGenusOneFlatSquare L φ U (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
  let Q_T : (analyticMultiplierBundleCore L χ).TotalSpace → ℂ := fun w =>
    (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ w).2) (1 : ℂ)
  have hQT_cont : Continuous Q_T := by
    have hm := (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.2.2.continuous
    rw [continuous_iff_continuousAt]
    intro w₀
    let k₀ := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := PeriodTorus L)) w₀.1
    have hc := ((FiberBundle.continuousAt_totalSpace (ℂ →L[ℂ] ℂ) _).mp (hm.continuousAt (x := w₀))).2
    have hb : (multiplierSpinCotangentMap L χ w₀).1 = w₀.1 := rfl
    have hc' : ContinuousAt (fun w => (k₀ (multiplierSpinCotangentMap L χ w)).2 1) w₀ :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.continuousAt).comp (by simpa only [k₀, hb] using hc)
    have hsrc : ∀ᶠ w in 𝓝 w₀, w.1 ∈ (chartAt ℂ w₀.1).source :=
      (FiberBundle.continuous_proj ℂ _).continuousAt
        ((chartAt ℂ w₀.1).open_source.mem_nhds (mem_chart_source ℂ w₀.1))
    refine hc'.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with w hw
    have hpair := cotangent_tangent_triv_apply hw (multiplierSpinCotangentMap L χ w).2 (1 : ℂ)
    have ht1 : (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) w₀.1 ⟨w.1, (1 : ℂ)⟩).2 = 1 := by
      change (tangentBundleCore 𝓘(ℂ) (PeriodTorus L)).coordChange (achart ℂ w.1) (achart ℂ w₀.1) w.1 1 = 1
      simp [tangentBundleCore, fderivWithin_univ, torus_chart_transition_fderiv L w₀.1 w.1 hw]
    rw [ht1] at hpair
    exact hpair.symm
  have hQT_hom : ∀ (b : PeriodTorus L) (a : ℂ) (v : (analyticMultiplierBundleCore L χ).Fiber b),
      Q_T ⟨b, a • v⟩ = a ^ 2 * Q_T ⟨b, v⟩ := by
    intro b a v
    unfold Q_T
    rw [(multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.1 b a v]
    rfl
  have hQT_surj : ∀ b : PeriodTorus L,
      Function.Surjective (fun v : (analyticMultiplierBundleCore L χ).Fiber b => Q_T ⟨b, v⟩) := by
    intro b z
    obtain ⟨w, hw⟩ := (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.2.1
      ⟨b, z • ContinuousLinearMap.id ℂ ℂ⟩
    have hb : w.1 = b := congrArg Bundle.TotalSpace.proj hw
    cases w with
    | mk b' v =>
      dsimp only at hb; subst b'
      refine ⟨v, ?_⟩
      have hf := congrArg (fun p : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from p.2)) hw
      exact (congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hf).trans (by simp)
  let f : C(U, PeriodTorus L) := (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)).comp (openSubsetContinuousInclusion U)
  have hPull_cont : Continuous (fun v : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
      (⟨φ v.1.1, fiberCast (E := E) (φ.symm_apply_apply v.1.1) v.2⟩ :
        Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ.symm E))) := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ E (⟨φ.symm, φ.symm.continuous⟩ : C(PeriodTorus L, Y))).continuous_iff.mpr
    refine (f.continuous.comp (FiberBundle.continuous_proj ℂ _)).prodMk ?_
    exact (Pullback.continuous_lift ℂ E (openSubsetContinuousInclusion U)).congr fun v =>
      (totalSpace_cast_eq (F := ℂ) (φ.symm_apply_apply v.1.1) (v.2 : E v.1.1)).symm
  have hQ_pres (v : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E)) :
      Q_T (G.symm ⟨φ v.1.1, fiberCast (E := E) (φ.symm_apply_apply v.1.1) v.2⟩) = Q_U v := by
    unfold Q_T
    rw [← hGsq, G.apply_symm_apply]
    unfold surfaceSpinPullbackTotal Q_U openGenusOneFlatSquare openSubsetSpinSquare
      openSubsetSpinSquareFiber
    have hpt : (⟨φ.symm (φ v.1.1), fiberCast (E := E) (φ.symm_apply_apply v.1.1) v.2⟩ : Bundle.TotalSpace ℂ E) =
        ⟨v.1.1, v.2⟩ :=
      totalSpace_cast_eq (F := ℂ) (φ.symm_apply_apply v.1.1) (v.2 : E v.1.1)
    change (show ℂ →L[ℂ] ℂ from (μ ⟨φ.symm (φ v.1.1), fiberCast (E := E) (φ.symm_apply_apply v.1.1) v.2⟩).2)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)) =
      (show ℂ →L[ℂ] ℂ from (μ ⟨v.1.1, v.2⟩).2)
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) v.1 (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ v.1.1) (1 : ℂ)))
    rw [hpt, mfderiv_openSubset_val U v.1]
    rfl
  let Φ : C(QuadraticLineRoots (OpenSubsetSpinFiber U E) Q_U,
      QuadraticLineRoots (analyticMultiplierBundleCore L χ).Fiber Q_T) :=
    ⟨fun r => ⟨G.symm ⟨φ r.1.1.1, fiberCast (E := E) (φ.symm_apply_apply r.1.1.1) r.1.2⟩,
        (hQ_pres r.1).trans r.2⟩,
      (G.symm.continuous.comp (hPull_cont.comp continuous_subtype_val)).subtype_mk _⟩
  have hcov_base (r : QuadraticLineRoots (OpenSubsetSpinFiber U E) Q_U) :
      quadraticLineRootProjection _ Q_T (Φ r) = f (quadraticLineRootProjection _ Q_U r) :=
    spinModel_symm_base L _ χ G hGlin _
  have hΦ_inj : ∀ r, Φ (quadraticLineRootDeck _ Q_U
      (openGenusOneFlatSquare_hom L φ U (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
        (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)) r) ≠ Φ r := by
    intro r hEq
    have h1 := G.symm.injective (congrArg Subtype.val hEq)
    have h2 : fiberCast (E := E) (φ.symm_apply_apply r.1.1.1) (-(r.1.2 : E r.1.1.1)) =
        fiberCast (E := E) (φ.symm_apply_apply r.1.1.1) (r.1.2 : E r.1.1.1) :=
      (Bundle.TotalSpace.mk_injective (φ r.1.1.1)) h1
    have h3 : (-(r.1.2 : E r.1.1.1)) = r.1.2 := cast_eq_of_eq (φ.symm_apply_apply r.1.1.1) h2
    exact quadraticLineRootDeck_free _ Q_U
      (openGenusOneFlatSquare_hom L φ U (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
        (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)) r
      (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq h3)))
  have hnat := doubleCoverMonodromyH1_natural
    (quadraticLineRootProjection _ Q_U)
    (quadraticLineRootProjection_isCoveringMap _ Q_U
      (openGenusOneFlatSquare_continuous L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ))
      (openGenusOneFlatSquare_hom L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ))
      (openGenusOneFlatSquare_surj L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)))
    (quadraticLineRootProjection_surjective _ Q_U
      (openGenusOneFlatSquare_surj L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)))
    (quadraticLineRootDeck_free _ Q_U
      (openGenusOneFlatSquare_hom L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)))
    (quadraticLineRootProjection_fibers _ Q_U
      (openGenusOneFlatSquare_hom L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ))
      (openGenusOneFlatSquare_surj L φ U _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)))
    (quadraticLineRootProjection _ Q_T)
    (quadraticLineRootProjection_isCoveringMap _ Q_T hQT_cont hQT_hom hQT_surj)
    (quadraticLineRootProjection_surjective _ Q_T hQT_surj)
    (quadraticLineRootDeck_free _ Q_T hQT_hom)
    (quadraticLineRootProjection_fibers _ Q_T hQT_hom hQT_surj)
    f Φ hcov_base hΦ_inj c
  have hT_eq : ∀ a : torusSingularH1 L,
      doubleCoverMonodromyH1 (quadraticLineRootProjection _ Q_T)
        (quadraticLineRootProjection_isCoveringMap _ Q_T hQT_cont hQT_hom hQT_surj)
        (quadraticLineRootProjection_surjective _ Q_T hQT_surj)
        (quadraticLineRootDeck_free _ Q_T hQT_hom)
        (quadraticLineRootProjection_fibers _ Q_T hQT_hom hQT_surj) a =
      singularHomologyCharacter L χ a := by
    intro a
    have hgen := torusH1Coordinates_leftInverse L a
    have h01 (i : Fin 2) :
        doubleCoverMonodromyH1 (quadraticLineRootProjection _ Q_T)
          (quadraticLineRootProjection_isCoveringMap _ Q_T hQT_cont hQT_hom hQT_surj)
          (quadraticLineRootProjection_surjective _ Q_T hQT_surj)
          (quadraticLineRootDeck_free _ Q_T hQT_hom)
          (quadraticLineRootProjection_fibers _ Q_T hQT_hom hQT_surj) (torusH1Generator L i) =
        singularHomologyCharacter L χ (torusH1Generator L i) := by
      rw [torusH1Generator_character]
      let per := periodGeneratorPeriod L i
      let γ := periodicPlaneCurveLoop L (fun t => (t : ℂ) * per.1) (by fun_prop) per
        (fun t => by push_cast; ring)
      have hgen_eq : torusH1Generator L i = geometricLoopHomologyClass γ := by
        unfold torusH1Generator torusLoopHomologyClass geometricLoopHomologyClass
        congr 1
      have hcovT := quadraticLineRootProjection_isCoveringMap _ Q_T hQT_cont hQT_hom hQT_surj
      obtain ⟨r₀, hr₀⟩ := quadraticLineRootProjection_surjective _ Q_T hQT_surj (γ 0)
      let Fγ := hcovT.liftPath γ r₀ hr₀.symm
      have hFγ_proj : ∀ s, quadraticLineRootProjection _ Q_T (Fγ s) = γ s :=
        fun s => congrFun (hcovT.liftPath_lifts γ r₀ hr₀.symm) s
      rw [hgen_eq, doubleCoverMonodromyH1_loop _ hcovT
        (quadraticLineRootProjection_surjective _ Q_T hQT_surj)
        (quadraticLineRootDeck_free _ Q_T hQT_hom)
        (quadraticLineRootProjection_fibers _ Q_T hQT_hom hQT_surj) γ Fγ hFγ_proj]
      let w1 : C(unitInterval, Circle) := ContinuousMap.const unitInterval (1 : Circle)
      have hw1_wind : (circleLoopWinding w1 rfl : ZMod 2) = 0 := by
        have h0 := circleLoopWinding_eq_lift w1 rfl (ContinuousMap.const unitInterval (0 : ℝ))
          (fun _ => by simp [w1])
        have : circleLoopWinding w1 rfl = 0 := by
          apply Int.cast_injective (α := ℝ); rw [h0]; simp
        simp [this]
      have hiff := closedPositiveDirectionLift_iff_winding L χ ((0 : ℝ) * per.1) γ
        ⟨fun s => (s.1 : ℂ) * per.1, by fun_prop⟩ (funext fun _ => rfl) (by simp) per
        (by simp) w1 rfl
      rw [hw1_wind] at hiff
      have hclose_iff : Fγ 1 = Fγ 0 ↔ HasClosedPositiveDirectionLift L χ γ w1 := by
        constructor
        · intro heq
          refine ⟨⟨fun s => (Fγ s).1, continuous_subtype_val.comp Fγ.continuous⟩,
            funext hFγ_proj, congrArg Subtype.val heq,
            fun s => ⟨1, zero_lt_one, (Fγ s).2⟩⟩
        · rintro ⟨g, hg_base, hg_closed, hg_pos⟩
          have hr_pos (s : unitInterval) : 0 < (Q_T (g s)).re := by
            obtain ⟨r, hr, hpos⟩ := hg_pos s
            have : Q_T (g s) = (r : ℂ) := hpos
            rw [this]; simpa using hr
          have hnorm_cont : Continuous (fun s => (Real.sqrt (Q_T (g s)).re : ℂ)⁻¹) :=
            (Complex.continuous_ofReal.comp
              (Real.continuous_sqrt.comp (Complex.continuous_re.comp (hQT_cont.comp g.continuous)))).inv₀
                (fun s => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr_pos s)).ne')
          have hg'_one (s : unitInterval) :
              Q_T (complexLineScale _ (((Real.sqrt (Q_T (g s)).re : ℂ)⁻¹), g s)) = 1 := by
            change Q_T ⟨(g s).1, ((Real.sqrt (Q_T (g s)).re : ℂ)⁻¹) • (g s).2⟩ = 1
            rw [hQT_hom]
            obtain ⟨r, hr, hpos⟩ := hg_pos s
            have hq : Q_T (g s) = (r : ℂ) := hpos
            rw [hq, Complex.ofReal_re, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
            exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
          let g' : C(unitInterval, QuadraticLineRoots (analyticMultiplierBundleCore L χ).Fiber Q_T) :=
            ⟨fun s => ⟨complexLineScale _ (((Real.sqrt (Q_T (g s)).re : ℂ)⁻¹), g s), hg'_one s⟩,
              ((complexLineScale_continuous _).comp (hnorm_cont.prodMk g.continuous)).subtype_mk hg'_one⟩
          have hg'_proj : quadraticLineRootProjection _ Q_T ∘ g' = quadraticLineRootProjection _ Q_T ∘ Fγ := by
            funext s
            exact (congrFun hg_base s).trans (hFγ_proj s).symm
          rcases doubleCover_lifts_eq_or_deck hcovT
            (quadraticLineRootProjection_fibers _ Q_T hQT_hom hQT_surj) hg'_proj 0 with h | h
          · rw [← h 1, ← h 0]
            apply Subtype.ext
            change complexLineScale _ (_, g 1) = complexLineScale _ (_, g 0)
            rw [hg_closed]
          · apply (quadraticLineRootDeck _ Q_T hQT_hom).injective
            rw [← h 1, ← h 0]
            apply Subtype.ext
            change complexLineScale _ (_, g 1) = complexLineScale _ (_, g 0)
            rw [hg_closed]
      by_cases hEq : Fγ 1 = Fγ 0
      · rw [hEq, doubleCoverFiberDiff_self]
        exact (hiff.mp (hclose_iff.mp hEq))
      · have hne : χ per ≠ 0 := fun h0 => hEq (hclose_iff.mpr (hiff.mpr h0.symm))
        rw [show doubleCoverFiberDiff (Fγ 1) (Fγ 0) = 1 by
          unfold doubleCoverFiberDiff; split_ifs; rfl]
        exact ((zmod_two_cases (χ per)).resolve_left hne).symm
    have hsum : a = (torusSingularH1Equiv L a).1 • torusH1Generator L 0 +
        (torusSingularH1Equiv L a).2 • torusH1Generator L 1 := hgen.symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h01 0, h01 1]
  have hH1 : geometricSingularH1Map f c =
      geometricHomeomorphSingularH1Equiv φ.toHomeomorph
        (geometricSingularH1Map (openSubsetContinuousInclusion U) c) := by
    have h := ConcreteCategory.congr_hom
      (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp
        (TopCat.ofHom (openSubsetContinuousInclusion U))
        (TopCat.ofHom (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)))) c
    exact h
  unfold genusOneSpinQuadratic openGenusOneSpinQuadratic openGenusOneSpinCharacter
    actualSpinQuadratic torusHomologySpinQuadratic
  dsimp only
  rw [← hnat, hT_eq, hH1]
  have hz : (geometricHomeomorphSingularH1Equiv φ.toHomeomorph
      (geometricSingularH1Map (openSubsetContinuousInclusion U) c) = 0) ↔
      (geometricSingularH1Map (openSubsetContinuousInclusion U) c = 0) :=
    (geometricHomeomorphSingularH1Equiv φ.toHomeomorph).map_eq_zero_iff
  dsimp only [L, φ, χ] at hz ⊢
  rw [hz]

/-- **Lemma 8.2(5) (Curve-Level for ARBITRARY Non-Extending Biholomorphisms Between Arbitrary
Open Subsets of Compact Genus-1 Surfaces)**: for ANY biholomorphism `F₀ : U₁ ≃ₘ^ω U₂` between
arbitrary open subsets of compact genus-1 Riemann surfaces (NO extension to `Y₁ → Y₂` assumed!)
and EVERY regular `C¹` embedded closed curve `u` in `U₁`,
`q_{F₀^* S}([u]) = q_S((F₀)_* [u])`. -/
theorem paper_lemma_8_2_part_5_open_genus_one_curves {Y₁ : Type}
    [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁]
    [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (U₁ : TopologicalSpace.Opens Y₁) (U₂ : TopologicalSpace.Opens Y)
    (F₀ : U₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U₂)
    (E : U₂ → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U₂))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U₁)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    openGenusOneSpinQuadratic hY₁ U₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ'
      (geometricCircleHomologyClass u) =
    openGenusOneSpinQuadratic hY U₂ E μ hμ
      (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph (geometricCircleHomologyClass u)) := by
  intro hμ'
  obtain ⟨smooth', regular', hcurve⟩ :=
    paper_lemma_8_2_part_5_general_surface_curve F₀ E μ hμ u smooth regular
  rw [paper_definition_8_1_part_4_open_genus_one hY₁ U₁ _ _ hμ' u embedded smooth regular,
    hcurve, geometricHomeomorphSingularH1Equiv_apply, geometricCircleHomologyClass_map]
  exact (paper_definition_8_1_part_4_open_genus_one hY U₂ E μ hμ
    ((⟨F₀, F₀.continuous⟩ : C(U₁, U₂)).comp u)
    (F₀.toHomeomorph.isEmbedding.comp embedded) smooth' regular').symm

/-- Compatibility: on any punctured compact genus-1 surface `Y \ {y₀}`,
`openGenusOneSpinQuadratic` agrees identically with `puncturedGenusOneSpinQuadratic` on ALL of
`H₁(Y \ {y₀}; ℤ/2)`. -/
theorem openGenusOneSpinQuadratic_eq_punctured (hY : IsCompactGenusOne Y) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 (puncturedOpen y₀)) :
    openGenusOneSpinQuadratic hY (puncturedOpen y₀) E μ hμ c =
      puncturedGenusOneSpinQuadratic hY y₀ E μ hμ c := by
  obtain ⟨L, φ, χ, hsq, hres⟩ := paper_lemma_8_2_part_1_data hY.choose_spec.some y₀ E μ hμ
  rw [puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E μ hμ _ _ hsq hres c,
    paper_lemma_8_2_part_3_open_genus_one hY (puncturedOpen y₀) _ _ hsq c]
  exact (paper_lemma_8_2_part_4_open_genus_one hY (puncturedOpen y₀) _ E _ μ
    (openSubsetSpinSquare_isSurfaceSpinSquare (puncturedOpen y₀) _ _ hsq) hμ hres c).symm

/-- Compatibility: on a compact genus-1 surface `Y`, `surfaceCurveSpinValue` equals
`genusOneSpinQuadratic hY E μ hμ (geometricCircleHomologyClass u)` for every regular `C¹`
embedded closed curve `u`. -/
theorem surfaceCurveSpinValue_eq_genusOneSpinQuadratic (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    surfaceCurveSpinValue E μ hμ u smooth regular =
      genusOneSpinQuadratic hY E μ hμ (geometricCircleHomologyClass u) := by
  let uTop : C(OrientationCircle, (⊤ : TopologicalSpace.Opens Y)) :=
    ⟨fun s => ⟨u s, trivial⟩, u.continuous.subtype_mk _⟩
  have hTop_emb : IsEmbedding uTop := by
    refine ⟨Topology.IsInducing.of_comp uTop.continuous continuous_subtype_val embedded.isInducing,
      fun a b h => embedded.injective (congrArg Subtype.val h)⟩
  have hTop_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uTop (t : OrientationCircle)) := by
    intro t
    refine contMDiffAt_iff.mpr ⟨(uTop.continuous.comp QuotientAddGroup.continuous_mk).continuousAt, ?_⟩
    exact (contMDiffAt_iff.mp (smooth t)).2
  have h1 := paper_lemma_8_2_part_3_general_surface_curve (⊤ : TopologicalSpace.Opens Y)
    E μ hμ uTop hTop_sm regular
  have h2 := paper_definition_8_1_part_4_open_genus_one hY (⊤ : TopologicalSpace.Opens Y)
    (OpenSubsetSpinFiber ⊤ E) (openSubsetSpinSquare ⊤ E μ)
    (openSubsetSpinSquare_isSurfaceSpinSquare ⊤ E μ hμ) uTop hTop_emb hTop_sm regular
  have h3 := paper_lemma_8_2_part_3_open_genus_one hY (⊤ : TopologicalSpace.Opens Y) E μ hμ
    (geometricCircleHomologyClass uTop)
  rw [geometricCircleHomologyClass_map] at h3
  have huEq : (openSubsetContinuousInclusion (⊤ : TopologicalSpace.Opens Y)).comp uTop = u := by
    ext s; rfl
  rw [huEq] at h3
  exact (h1.trans h2.symm).trans h3.symm

end OpenGenusOneSpin

end TwoAxisHelicoid.Paper
