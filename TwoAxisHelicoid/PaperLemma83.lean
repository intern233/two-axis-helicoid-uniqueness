import TwoAxisHelicoid.PaperInducedSpinExistence
import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicStructure
import TwoAxisHelicoid.PaperHolomorphicMapCotangentPullback
import TwoAxisHelicoid.PaperInducedSpinBiholomorphicNaturality
import TwoAxisHelicoid.PaperMinimalSpinorHolomorphic
import TwoAxisHelicoid.PaperSpinorGaussHeight
import TwoAxisHelicoid.PaperMeromorphicCotangentSpinIsomorphism

/-!
# Complete Definition 8.1(6) and Lemma 8.3(1)–(4) on Any Riemann Surface

This module builds directly on the canonical existence of the induced spin bundle
`InducedSpinFiber X hX` (`TwoAxisHelicoid.PaperInducedSpinExistence`) and the unique holomorphic
structure (`TwoAxisHelicoid.PaperSurfaceSpinHolomorphicStructure`) to prove:

* **Definition 8.1(6)** (`paper_definition_8_1_part_6_unique`): uniqueness up to smooth
  spin isomorphism of `𝓢_X` for any conformal immersion `X : Y → ℝ³`.
* **Lemma 8.3(1)** (`paper_lemma_8_3_part_1`): `𝓢_{X|_{Y'}} ≅ 𝓢_X|_{Y'}` for any open
  subset `Y' ⊂ Y` of any Riemann surface `Y`.
* **Lemma 8.3(2)** (`paper_lemma_8_3_part_2`): `𝓢_{X ∘ F₀} ≅ F₀^* 𝓢_X` for any
  biholomorphism `F₀ : Y₁ → Y`.
* **Lemma 8.3(3)** (`paper_lemma_8_3_part_3`): for any minimal conformal immersion
  `X : Y → ℝ³` with nonconstant `x₃ ∘ X`, in the canonical holomorphic atlas of `𝓢_X`,
  there is a nonzero holomorphic section `ς` with `μ(ς) = g dh / 4`.
* **Lemma 8.3(4)** (`paper_lemma_8_3_part_4_general`, `paper_lemma_8_3_part_4_induced`):
  meromorphic-square uniqueness for arbitrary smooth spin structures (with no pre-assumed
  holomorphic atlas) and its specialization to `𝓢_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 4000000

section Helpers

/-- Tagged identity wrapper used to keep multiple `ChartedSpace` instances on the same
underlying total space distinct during typeclass synthesis. -/
private def AtlasTag (α : Type*) (_tag : Nat) : Type _ := α

private theorem contMDiff_comp_charted
    {𝕜 E H E' H' E'' H'' M N P : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    [tM : TopologicalSpace M] [tN : TopologicalSpace N] [tP : TopologicalSpace P]
    (cM : ChartedSpace H M) (cN : ChartedSpace H' N) (cP : ChartedSpace H'' P)
    {g : N → P} {f : M → N} {n : ℕ∞ω}
    (hg : @ContMDiff 𝕜 _ E' _ _ H' _ I' N tN cN E'' _ _ H'' _ I'' P tP cP n g)
    (hf : @ContMDiff 𝕜 _ E _ _ H _ I M tM cM E' _ _ H' _ I' N tN cN n f) :
    @ContMDiff 𝕜 _ E _ _ H _ I M tM cM E'' _ _ H'' _ I'' P tP cP n (g ∘ f) := by
  let _ : TopologicalSpace (AtlasTag M 1) := tM
  let _ : TopologicalSpace (AtlasTag N 2) := tN
  let _ : TopologicalSpace (AtlasTag P 3) := tP
  let _ : ChartedSpace H (AtlasTag M 1) := cM
  let _ : ChartedSpace H' (AtlasTag N 2) := cN
  let _ : ChartedSpace H'' (AtlasTag P 3) := cP
  have hg' : ContMDiff I' I'' n (g : AtlasTag N 2 → AtlasTag P 3) := hg
  have hf' : ContMDiff I I' n (f : AtlasTag M 1 → AtlasTag N 2) := hf
  exact hg'.comp hf'

/-- Extract the fiberwise cotangent-valued quadratic map from a total-space spin square. -/
def spinSquareFiber {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {E : Y → Type*} (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (b : Y) (v : E b) : SurfaceCanonicalFiber b :=
  (show ℂ →L[ℂ] ℂ from (μ ⟨b, v⟩).2)

private theorem spinSquareFiber_total_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {E : Y → Type*} (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hbase : ∀ v, (μ v).1 = v.1) :
    (fun v : Bundle.TotalSpace ℂ E =>
      (⟨v.1, spinSquareFiber μ v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) = μ := by
  funext v
  cases h : μ v with
  | mk b η =>
    have hb : b = v.1 := by simpa only [h] using hbase v
    subst b
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change (show ℂ →L[ℂ] ℂ from (μ ⟨v.1, v.2⟩).2) = η
    have hv : (⟨v.1, v.2⟩ : Bundle.TotalSpace ℂ E) = v := rfl
    rw [hv, h]

end Helpers

section Def81Part6

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Definition 8.1(6) (Uniqueness)**: any smooth spin structure `(F, ν)` on `Y` to which
`∂X` lifts via global smooth sections is smoothly isomorphic as a spin structure to the
canonical induced spin structure `(InducedSpinFiber X hX, inducedSpinSquare X hX)`. -/
theorem paper_definition_8_1_part_6_unique
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X)
    (F : Y → Type*)
    [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
    [∀ b, Module ℝ (F b)] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y := Y))
    (hν : IsSurfaceSpinSquare F ν)
    (T : Fin 2 → ∀ b, F b)
    (hT : ∀ i, ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b => (⟨b, T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hlift : ∀ b, cotangentPairForm F (spinSquareFiber ν) b (fun i => T i b) =
      surfacePartialX X b) :
    SurfaceSpinIsomorphic (InducedSpinFiber X hX) F (inducedSpinSquare X hX) ν := by
  have hsq := inducedSpinSquare_isSurfaceSpinSquare X hX
  have hμsurj (b : Y) : Function.Surjective (inducedSpinSquareFiber X hX b) := by
    intro η
    obtain ⟨v, hv⟩ := hsq.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hsq.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  obtain ⟨K, hK, hKs, hKsi⟩ :=
    cotangent_spin_lift_smooth_isomorphism
      (InducedSpinFiber X hX) F (inducedSpinSquareFiber X hX) (spinSquareFiber ν)
      hsq.2.1 hμsurj hν.2.1
      (inducedSpinSection X hX) T
      (inducedSpinSection_smooth X hX) hT
      (fun b => by
        rw [inducedSpinSection_lifts_partialX X hX b]
        exact conformalSurfacePartialX_ne_zero X hX b)
      (fun b => by rw [inducedSpinSection_lifts_partialX X hX b, hlift b])
  refine ⟨K, fun b => ?_, fun v => ?_, hKs, hKsi⟩
  · obtain ⟨k, hk, _, _⟩ := hK b
    exact ⟨k, hk⟩
  · obtain ⟨k, hk, _, hμk⟩ := hK v.1
    cases v with
    | mk b w =>
      rw [hk w]
      have hnorm := congrFun (spinSquareFiber_total_eq ν hν.1) ⟨b, k w⟩
      rw [← hnorm]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (hμk w))

end Def81Part6

section Lemma83Part1

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Holomorphic inclusion map of an open subset `U ⊂ Y`. -/
def openSubsetHolomorphicInclusion (U : TopologicalSpace.Opens Y) :
    ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) U Y ω :=
  ⟨Subtype.val, contMDiff_subtype_val (U := U)⟩

/-- Real-smooth inclusion map of an open subset `U ⊂ Y`. -/
def openSubsetRealInclusion (U : TopologicalSpace.Opens Y) :
    ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) U Y ∞ :=
  ⟨Subtype.val, (complex_contMDiff_real (openSubsetHolomorphicInclusion U).contMDiff).of_le le_top⟩

/-- Restriction of a smooth complex line bundle `E` over `Y` to an open subset `U ⊂ Y`. -/
abbrev OpenSubsetSpinFiber (U : TopologicalSpace.Opens Y) (E : Y → Type*) :=
  (openSubsetRealInclusion U) *ᵖ E

private theorem openSubset_chart_target_subset (U : TopologicalSpace.Opens Y) (u : U) :
    (chartAt ℂ u).target ⊆ (chartAt ℂ u.1).target :=
  fun _ hz => hz.1

private theorem openSubset_chart_symm_val (U : TopologicalSpace.Opens Y) (u : U)
    {z : ℂ} (hz : z ∈ (chartAt ℂ u).target) :
    ((chartAt ℂ u).symm z : Y) = (chartAt ℂ u.1).symm z :=
  ((chartAt ℂ u.1).subtypeRestr_symm_eqOn ⟨u⟩ hz).symm

theorem mfderiv_openSubset_val (U : TopologicalSpace.Opens Y) (u : U) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u = ContinuousLinearMap.id ℂ ℂ := by
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u :=
    (openSubsetHolomorphicInclusion U).contMDiff.mdifferentiable (by simp) u
  have ht : chartAt ℂ u u ∈ (chartAt ℂ u).target :=
    (chartAt ℂ u).map_source (mem_chart_source ℂ u)
  have heq : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) u (Subtype.val : U → Y) =ᶠ[𝓝 (chartAt ℂ u u)] id := by
    filter_upwards [(chartAt ℂ u).open_target.mem_nhds ht] with z hz
    change chartAt ℂ u.1 ((chartAt ℂ u).symm z : Y) = z
    rw [openSubset_chart_symm_val U u hz,
      (chartAt ℂ u.1).right_inv (openSubset_chart_target_subset U u hz)]
  simp only [mfderiv, hmd, ↓reduceIte, mfld_simps, fderivWithin_univ]
  change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) u (Subtype.val : U → Y)) (chartAt ℂ u u) =
    ContinuousLinearMap.id ℂ ℂ
  rw [heq.fderiv_eq, fderiv_id]

theorem conformalSurfaceImmersion_restrict_open (U : TopologicalSpace.Opens Y)
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X) :
    IsConformalSurfaceImmersion (X ∘ (Subtype.val : U → Y)) := by
  have hchart (u : U) (z : ℂ) (hz : z ∈ (chartAt ℂ u).target) :
      z ∈ (chartAt ℂ u.1).target ∧
      ((X ∘ (Subtype.val : U → Y)) ∘ (chartAt ℂ u).symm) =ᶠ[𝓝 z] (X ∘ (chartAt ℂ u.1).symm) := by
    refine ⟨openSubset_chart_target_subset U u hz, ?_⟩
    filter_upwards [(chartAt ℂ u).open_target.mem_nhds hz] with w hw
    change X ((chartAt ℂ u).symm w : Y) = X ((chartAt ℂ u.1).symm w)
    rw [openSubset_chart_symm_val U u hw]
  refine ⟨fun u z hz => ?_, fun u z hz => ?_⟩
  · obtain ⟨hzt, hev⟩ := hchart u z hz
    have hr := hX.1 u.1 z hzt
    refine ⟨hr.1.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq]
    exact hr.2
  · obtain ⟨hzt, hev⟩ := hchart u z hz
    have hc := hX.2 u.1 z hzt
    have hfj (j : Fin 3) :
        fderiv ℝ (fun w => ((X ∘ (Subtype.val : U → Y)) ∘ (chartAt ℂ u).symm) w j) z =
        fderiv ℝ (fun w => (X ∘ (chartAt ℂ u.1).symm) w j) z := by
      have hevj : (fun w => ((X ∘ (Subtype.val : U → Y)) ∘ (chartAt ℂ u).symm) w j) =ᶠ[𝓝 z]
          (fun w => (X ∘ (chartAt ℂ u.1).symm) w j) :=
        hev.mono fun w hw => congrFun hw j
      exact hevj.fderiv_eq
    unfold ConformalCoordinateDerivatives at hc ⊢
    simp only [hfj]
    exact hc

/-- The restricted quadratic map `μ|_{U} : E|_{U} → K_U` of a spin structure `(E, μ)` on `Y`. -/
def openSubsetSpinSquareFiber (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (u : U) (v : OpenSubsetSpinFiber U E u) : SurfaceCanonicalFiber u :=
  (spinSquareFiber μ u.1 v).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u)

def openSubsetSpinSquare (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (v : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E)) : SurfaceCotangentTotal (Y := U) :=
  ⟨v.1, openSubsetSpinSquareFiber U E μ v.1 v.2⟩

instance openSubsetSpin_addCommGroup (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    [∀ b, AddCommGroup (E b)] (u : U) :
    AddCommGroup (OpenSubsetSpinFiber U E u) :=
  inferInstanceAs (AddCommGroup (E u.1))

instance openSubsetSpin_module_real (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] (u : U) :
    Module ℝ (OpenSubsetSpinFiber U E u) :=
  inferInstanceAs (Module ℝ (E u.1))

instance openSubsetSpin_isScalarTower_real (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] (u : U) :
    IsScalarTower ℝ ℂ (OpenSubsetSpinFiber U E u) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (E u.1))

theorem openSubsetSpinSquare_isSurfaceSpinSquare (U : TopologicalSpace.Opens Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) :
    IsSurfaceSpinSquare (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ) := by
  let ι := openSubsetHolomorphicInclusion U
  let ιR := openSubsetRealInclusion U
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro u a v
    let w : E u.1 := v
    change (spinSquareFiber μ u.1 (a • w)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u) =
      a ^ 2 • ((spinSquareFiber μ u.1 w).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u))
    have hh : spinSquareFiber μ u.1 (a • w) = a ^ 2 • spinSquareFiber μ u.1 w := hμ.2.1 u.1 a w
    rw [hh, ContinuousLinearMap.smul_comp]
  · rintro ⟨u, η⟩
    have hid := mfderiv_openSubset_val U u
    obtain ⟨w, hw⟩ := hμ.2.2.1 ⟨u.1, η⟩
    have hproj : w.1 = u.1 := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
    cases w with
    | mk b v =>
      dsimp only at hproj
      subst b
      let v' : OpenSubsetSpinFiber U E u := v
      refine ⟨⟨u, v'⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
      change (spinSquareFiber μ u.1 v).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u) = η
      have hv : spinSquareFiber μ u.1 v = η :=
        congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hw
      rw [hv, hid]
      exact ContinuousLinearMap.comp_id η
  · have hpull_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (fun v : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
          (⟨v.1.1, v.2⟩ : Bundle.TotalSpace ℂ E)) := by
      intro v
      have hc := (Bundle.contMDiffAt_totalSpace.mp
        (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
          (id : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) → _) v)).2
      exact Bundle.contMDiffAt_totalSpace.mpr
        ⟨ιR.contMDiff.contMDiffAt.comp v (Bundle.contMDiffAt_proj _), hc⟩
    have hlift_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
        (fun v : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
          (⟨v.1, spinSquareFiber μ v.1.1 v.2⟩ : HolomorphicMapPulledBackCotangent ι)) := by
      intro v
      have hμv := (hμ.2.2.2.comp hpull_sm).contMDiffAt (x := v)
      have h2 := (Bundle.contMDiffAt_totalSpace.mp hμv).2
      refine Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, ?_⟩
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      let xw : E (ι x.1) := x.2
      let vw : E (ι v.1) := v.2
      have hbase_v : (μ ⟨ι v.1, vw⟩).1 = ι v.1 := hμ.1 ⟨ι v.1, vw⟩
      have hnorm_x : (⟨ι x.1, spinSquareFiber μ (ι x.1) xw⟩ : SurfaceCotangentTotal (Y := Y)) =
          μ ⟨ι x.1, xw⟩ := congrFun (spinSquareFiber_total_eq μ hμ.1) ⟨ι x.1, xw⟩
      change (trivializationAt (ℂ →L[ℂ] ℂ) (fun z : Y => SurfaceCanonicalFiber z) (ι v.1)
          ⟨ι x.1, spinSquareFiber μ (ι x.1) xw⟩).2 =
        (trivializationAt (ℂ →L[ℂ] ℂ) (fun z : Y => SurfaceCanonicalFiber z) (μ ⟨ι v.1, vw⟩).1
          (μ ⟨ι x.1, xw⟩)).2
      rw [hbase_v, hnorm_x]
    have hcot_hol := holomorphicMapCotangentPullback_holomorphic ι
    have hcot_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
        (holomorphicMapCotangentPullback ι) := by
      intro v
      obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (hcot_hol v)
      exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le le_top⟩
    exact hcot_sm.comp hlift_sm

/-- **Lemma 8.3(1)**: for any conformal immersion `X : Y → ℝ³` of any Riemann surface `Y`
and any open subset `U ⊂ Y`, the induced spin structure of `X|_U` is smoothly isomorphic
as a spin structure to the restriction `𝓢_X|_U`. -/
theorem paper_lemma_8_3_part_1 (U : TopologicalSpace.Opens Y)
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X) :
    SurfaceSpinIsomorphic
      (InducedSpinFiber (X ∘ (Subtype.val : U → Y)) (conformalSurfaceImmersion_restrict_open U hX))
      (OpenSubsetSpinFiber U (InducedSpinFiber X hX))
      (inducedSpinSquare (X ∘ (Subtype.val : U → Y)) (conformalSurfaceImmersion_restrict_open U hX))
      (openSubsetSpinSquare U (InducedSpinFiber X hX) (inducedSpinSquare X hX)) := by
  let hXU := conformalSurfaceImmersion_restrict_open U hX
  let ι := openSubsetHolomorphicInclusion U
  let ιR := openSubsetRealInclusion U
  have hsqU := openSubsetSpinSquare_isSurfaceSpinSquare U (InducedSpinFiber X hX)
    (inducedSpinSquare X hX) (inducedSpinSquare_isSurfaceSpinSquare X hX)
  let T : Fin 2 → ∀ u : U, OpenSubsetSpinFiber U (InducedSpinFiber X hX) u :=
    fun i u => inducedSpinSection X hX i u.1
  have hT (i : Fin 2) : ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun u : U => (⟨u, T i u⟩ : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U (InducedSpinFiber X hX)))) := by
    intro u
    have h := (Bundle.contMDiffAt_totalSpace.mp
      (((inducedSpinSection_smooth X hX i).comp ιR.contMDiff).contMDiffAt (x := u))).2
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, h⟩
  have hlift (u : U) :
      cotangentPairForm (OpenSubsetSpinFiber U (InducedSpinFiber X hX))
        (spinSquareFiber (openSubsetSpinSquare U (InducedSpinFiber X hX) (inducedSpinSquare X hX)))
        u (fun i => T i u) = surfacePartialX (X ∘ (Subtype.val : U → Y)) u := by
    funext j
    have ha : cotangentPairForm (OpenSubsetSpinFiber U (InducedSpinFiber X hX))
        (openSubsetSpinSquareFiber U (InducedSpinFiber X hX) (inducedSpinSquare X hX))
        u (fun i => T i u) j =
      (cotangentPairForm (InducedSpinFiber X hX) (inducedSpinSquareFiber X hX) u.1
        (fun i => inducedSpinSection X hX i u.1) j).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) u) := by
      fin_cases j <;> rfl
    change cotangentPairForm (OpenSubsetSpinFiber U (InducedSpinFiber X hX))
        (openSubsetSpinSquareFiber U (InducedSpinFiber X hX) (inducedSpinSquare X hX))
        u (fun i => T i u) j = _
    rw [ha, inducedSpinSection_lifts_partialX X hX u.1]
    exact (surfacePartialX_holomorphic_pullback (Subtype.val : U → Y) X u
      (ι.contMDiff.mdifferentiable (by simp) u)
      (conformalSurfaceMap_mdifferentiable hX u.1) j).symm
  exact paper_definition_8_1_part_6_unique hXU
    (OpenSubsetSpinFiber U (InducedSpinFiber X hX))
    (openSubsetSpinSquare U (InducedSpinFiber X hX) (inducedSpinSquare X hX))
    hsqU T hT hlift

end Lemma83Part1

section Lemma83Part2

variable {Y₁ Y : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem conformalSurfaceImmersion_comp_biholomorphic
    (φ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X) :
    IsConformalSurfaceImmersion (X ∘ φ) := by
  have hlocal (q : Y₁) (z : ℂ) (hz : z ∈ (chartAt ℂ q).target) :
      let p := φ ((chartAt ℂ q).symm z)
      let ψ := (chartAt ℂ p) ∘ φ ∘ (chartAt ℂ q).symm
      ((X ∘ φ) ∘ (chartAt ℂ q).symm) =ᶠ[𝓝 z] ((X ∘ (chartAt ℂ p).symm) ∘ ψ) ∧
      ContDiffAt ℂ ω ψ z ∧
      deriv ψ z ≠ 0 ∧
      ψ z ∈ (chartAt ℂ p).target := by
    let c₁ := chartAt ℂ q
    let y₁ := c₁.symm z
    let p := φ y₁
    let c := chartAt ℂ p
    let ψ : ℂ → ℂ := c ∘ φ ∘ c₁.symm
    let ψ_inv : ℂ → ℂ := c₁ ∘ φ.symm ∘ c.symm
    have hy₁ : y₁ ∈ c₁.source := c₁.map_target hz
    have hp : p ∈ c.source := mem_chart_source ℂ p
    have hpt : c p ∈ c.target := c.map_source hp
    have hc₁s : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c₁.symm z :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := q) z hz).contMDiffAt
        (c₁.open_target.mem_nhds hz)
    have hφs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ y₁ := φ.contMDiff.contMDiffAt
    have hcs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c p :=
      (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := p) p hp).contMDiffAt
        (c.open_source.mem_nhds hp)
    have hψ_cd : ContDiffAt ℂ ω ψ z :=
      (hcs.comp z (hφs.comp z hc₁s)).contDiffAt
    have hcs_inv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c.symm (c p) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := p) (c p) hpt).contMDiffAt
        (c.open_target.mem_nhds hpt)
    have hφ_inv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm p := φ.symm.contMDiff.contMDiffAt
    have hc₁_inv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c₁ y₁ :=
      (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := q) y₁ hy₁).contMDiffAt
        (c₁.open_source.mem_nhds hy₁)
    have hψinv_cd : ContDiffAt ℂ ω ψ_inv (c p) := by
      have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (φ.symm ∘ c.symm) (c p) := by
        have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm (c.symm (c p)) := by rwa [c.left_inv hp]
        exact h'.comp (c p) hcs_inv
      have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c₁ (φ.symm (c.symm (c p))) := by
        rw [c.left_inv hp]
        change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c₁ (φ.symm (φ y₁))
        rw [φ.symm_apply_apply]
        exact hc₁_inv
      exact (h2.comp (c p) h1).contDiffAt
    have hev_eq : ((X ∘ φ) ∘ c₁.symm) =ᶠ[𝓝 z] ((X ∘ c.symm) ∘ ψ) := by
      have hcont : ContinuousAt (fun w => φ (c₁.symm w)) z := (hφs.comp z hc₁s).continuousAt
      filter_upwards [hcont.eventually (c.open_source.mem_nhds hp)] with w hw
      change X (φ (c₁.symm w)) = X (c.symm (c (φ (c₁.symm w))))
      rw [c.left_inv hw]
    have hcomp_id : (ψ_inv ∘ ψ) =ᶠ[𝓝 z] id := by
      have hcont : ContinuousAt (fun w => φ (c₁.symm w)) z := (hφs.comp z hc₁s).continuousAt
      filter_upwards [c₁.open_target.mem_nhds hz,
        hcont.eventually (c.open_source.mem_nhds hp)] with w hw hw2
      change c₁ (φ.symm (c.symm (c (φ (c₁.symm w))))) = w
      rw [c.left_inv hw2, φ.symm_apply_apply, c₁.right_inv hw]
    have hderiv_ne : deriv ψ z ≠ 0 := by
      have hd1 : DifferentiableAt ℂ ψ z := hψ_cd.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℂ ψ_inv (ψ z) := hψinv_cd.differentiableAt (by simp)
      have hch := deriv_comp z hd2 hd1
      have h1 : deriv (ψ_inv ∘ ψ) z = 1 := by
        rw [hcomp_id.deriv_eq, deriv_id]
      rw [h1] at hch
      intro h0
      rw [h0, mul_zero] at hch
      exact one_ne_zero hch
    exact ⟨hev_eq, hψ_cd, hderiv_ne, hpt⟩
  refine ⟨fun q z hz => ?_, fun q z hz => ?_⟩
  · obtain ⟨hev, hψ_cd, hderiv_ne, hpt⟩ := hlocal q z hz
    let p := φ ((chartAt ℂ q).symm z)
    let ψ := (chartAt ℂ p) ∘ φ ∘ (chartAt ℂ q).symm
    have hXr := hX.1 p (ψ z) hpt
    have hψ_real : ContDiffAt ℝ ∞ ψ z := (hψ_cd.restrict_scalars ℝ).of_le le_top
    have hsm : ContDiffAt ℝ ∞ ((X ∘ φ) ∘ (chartAt ℂ q).symm) z :=
      (hXr.1.comp z hψ_real).congr_of_eventuallyEq hev
    refine ⟨hsm, ?_⟩
    rw [hev.fderiv_eq, fderiv_comp z (hXr.1.differentiableAt (by simp))
      (hψ_real.differentiableAt (by simp))]
    have hψ_fderiv : ∀ v : ℂ, fderiv ℝ ψ z v = deriv ψ z * v := by
      intro v
      have hd : HasDerivAt ψ (deriv ψ z) z := (hψ_cd.differentiableAt (by simp)).hasDerivAt
      rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
      change v * deriv ψ z = deriv ψ z * v
      exact mul_comm v (deriv ψ z)
    have hinj_ψ : Function.Injective (fderiv ℝ ψ z) := by
      intro v₁ v₂ h
      have h' : deriv ψ z * v₁ = deriv ψ z * v₂ := by rwa [hψ_fderiv, hψ_fderiv] at h
      exact mul_left_cancel₀ hderiv_ne h'
    exact hXr.2.comp hinj_ψ
  · obtain ⟨hev, hψ_cd, _, hpt⟩ := hlocal q z hz
    let p := φ ((chartAt ℂ q).symm z)
    let ψ := (chartAt ℂ p) ∘ φ ∘ (chartAt ℂ q).symm
    have hXc := hX.2 p (ψ z) hpt
    have hXr := hX.1 p (ψ z) hpt
    let a : ℂ := deriv ψ z
    have hψ_fderiv : ∀ v : ℂ, fderiv ℝ ψ z v = a * v := by
      intro v
      have hd : HasDerivAt ψ a z := (hψ_cd.differentiableAt (by simp)).hasDerivAt
      rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
      change v * a = a * v
      exact mul_comm v a
    have hdj (j : Fin 3) (v : ℂ) :
        fderiv ℝ (fun w => X (φ ((chartAt ℂ q).symm w)) j) z v =
        fderiv ℝ (fun w => X ((chartAt ℂ p).symm w) j) (ψ z) (a * v) := by
      have hevj : (fun w => X (φ ((chartAt ℂ q).symm w)) j) =ᶠ[𝓝 z]
          ((fun w => X ((chartAt ℂ p).symm w) j) ∘ ψ) :=
        hev.mono fun w hw => congrFun hw j
      have h1 : DifferentiableAt ℝ (fun w => X ((chartAt ℂ p).symm w) j) (ψ z) :=
        ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt).comp (ψ z)
          (hXr.1.differentiableAt (by simp))
      have h2 : DifferentiableAt ℝ ψ z :=
        ((hψ_cd.restrict_scalars ℝ).differentiableAt (by simp))
      rw [hevj.fderiv_eq, fderiv_comp z h1 h2, ContinuousLinearMap.comp_apply, hψ_fderiv]
    have hlin (j : Fin 3) :
        fderiv ℝ (fun w => X (φ ((chartAt ℂ q).symm w)) j) z 1 =
          a.re * fderiv ℝ (fun w => X ((chartAt ℂ p).symm w) j) (ψ z) 1 +
          a.im * fderiv ℝ (fun w => X ((chartAt ℂ p).symm w) j) (ψ z) I ∧
        fderiv ℝ (fun w => X (φ ((chartAt ℂ q).symm w)) j) z I =
          -a.im * fderiv ℝ (fun w => X ((chartAt ℂ p).symm w) j) (ψ z) 1 +
          a.re * fderiv ℝ (fun w => X ((chartAt ℂ p).symm w) j) (ψ z) I := by
      have ha1 : a * (1 : ℂ) = a.re • (1 : ℂ) + a.im • I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      have haI : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      constructor
      · rw [hdj j 1, ha1, map_add, map_smul, map_smul]; simp [smul_eq_mul]
      · rw [hdj j I, haI, map_add, map_smul, map_smul]; simp [smul_eq_mul]
    unfold ConformalCoordinateDerivatives at hXc ⊢
    rcases hXc with ⟨heq, horth⟩
    norm_num [Fin.sum_univ_succ] at heq horth ⊢
    have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    constructor
    · linear_combination (a.re ^ 2 - a.im ^ 2) * heq + 4 * a.re * a.im * horth
    · linear_combination (-a.re * a.im) * heq + (a.re ^ 2 - a.im ^ 2) * horth

/-- Total-space quadratic map of the biholomorphic pullback `φ^* (E, μ)`. -/
def biholomorphicSpinPullbackSquareTotal
    (φ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (E : Y → Type*)
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E)) :
    SurfaceCotangentTotal (Y := Y₁) :=
  ⟨v.1, biholomorphicSpinPullbackSquare φ E (spinSquareFiber μ) v.1 v.2⟩

/-- **Lemma 8.3(2)**: for any conformal immersion `X : Y → ℝ³` and any biholomorphism
`φ : Y₁ → Y`, the canonical induced spin structure `𝓢_{X ∘ φ}` is smoothly isomorphic as a
spin structure to the pullback `φ^* 𝓢_X`. -/
theorem paper_lemma_8_3_part_2
    (φ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X) :
    SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber φ (InducedSpinFiber X hX))
      (InducedSpinFiber (X ∘ φ) (conformalSurfaceImmersion_comp_biholomorphic φ hX))
      (biholomorphicSpinPullbackSquareTotal φ (InducedSpinFiber X hX) (inducedSpinSquare X hX))
      (inducedSpinSquare (X ∘ φ) (conformalSurfaceImmersion_comp_biholomorphic φ hX)) := by
  let hXφ := conformalSurfaceImmersion_comp_biholomorphic φ hX
  have hsq := inducedSpinSquare_isSurfaceSpinSquare X hX
  have hsqφ := inducedSpinSquare_isSurfaceSpinSquare (X ∘ φ) hXφ
  have hμsurj (b : Y) : Function.Surjective (inducedSpinSquareFiber X hX b) := by
    intro η
    obtain ⟨v, hv⟩ := hsq.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hsq.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  obtain ⟨K, hK, hKs, hKsi⟩ :=
    induced_spin_biholomorphic_naturality φ
      (InducedSpinFiber X hX) (InducedSpinFiber (X ∘ φ) hXφ)
      X (fun z => conformalSurfaceMap_mdifferentiable hX z)
      (inducedSpinSquareFiber X hX) (inducedSpinSquareFiber (X ∘ φ) hXφ)
      hsq.2.1 hμsurj hsqφ.2.1
      (inducedSpinSection X hX) (inducedSpinSection (X ∘ φ) hXφ)
      (inducedSpinSection_smooth X hX) (inducedSpinSection_smooth (X ∘ φ) hXφ)
      (fun z => conformalSurfacePartialX_ne_zero X hX z)
      (inducedSpinSection_lifts_partialX X hX)
      (inducedSpinSection_lifts_partialX (X ∘ φ) hXφ)
  refine ⟨K, fun y => ?_, fun v => ?_, hKs, hKsi⟩
  · obtain ⟨k, hk, _, _⟩ := hK y
    exact ⟨k, hk⟩
  · obtain ⟨k, hk, _, hμk⟩ := hK v.1
    cases v with
    | mk y w =>
      rw [hk w]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (hμk w))

end Lemma83Part2

section Lemma83Part3And4

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y]

/-- Every holomorphic section of a holomorphic line bundle is a `MeromorphicNFBundleSection`. -/
theorem holomorphic_section_meromorphicNF
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (S : ∀ b, E b)
    (hS : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E))) :
    MeromorphicNFBundleSection E S := by
  intro p q z hz hbase
  let c := chartAt ℂ p
  let e := trivializationAt ℂ E q
  have hcs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := p) z hz).contMDiffAt
      (c.open_target.mem_nhds hz)
  have hSc : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun w => (⟨c.symm w, S (c.symm w)⟩ : Bundle.TotalSpace ℂ E)) z :=
    (hS (c.symm z)).comp z hcs
  have he : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω e
      (⟨c.symm z, S (c.symm z)⟩ : Bundle.TotalSpace ℂ E) :=
    (e.contMDiffOn (IB := 𝓘(ℂ)) (n := ω)).contMDiffAt
      (e.open_source.mem_nhds (e.mem_source.mpr hbase))
  have ha : AnalyticAt ℂ (bundleSectionLocalCoefficient E S p q) z :=
    ((he.comp z hSc).snd).contDiffAt.analyticAt
  exact ha.meromorphicNFAt

theorem contMDiffBetweenBundleAtlases_toReal
    (E F : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [∀ b, TopologicalSpace (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    (fbE : FiberBundle ℂ E) (fbF : FiberBundle ℂ F)
    (f : Bundle.TotalSpace ℂ E → Bundle.TotalSpace ℂ F)
    (hf : ContMDiffBetweenBundleAtlases E F 𝓘(ℂ) fbE fbF ω f) :
    ContMDiffBetweenBundleAtlases E F 𝓘(ℝ,ℂ) fbE fbF ∞ f := by
  let _ := @FiberBundle.chartedSpace Y ℂ E _ _ _ ℂ _ _ _ fbE
  let _ := @FiberBundle.chartedSpace Y ℂ F _ _ _ ℂ _ _ _ fbF
  intro x
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (hf x)
  exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le le_top⟩

theorem contMDiffBetweenBundleAtlases_comp
    (E₁ E₂ E₃ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [∀ b, TopologicalSpace (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [∀ b, TopologicalSpace (E₃ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₃)]
    (fb₁ : FiberBundle ℂ E₁) (fb₂ : FiberBundle ℂ E₂) (fb₃ : FiberBundle ℂ E₃)
    {g : Bundle.TotalSpace ℂ E₂ → Bundle.TotalSpace ℂ E₃}
    {f : Bundle.TotalSpace ℂ E₁ → Bundle.TotalSpace ℂ E₂}
    (hg : ContMDiffBetweenBundleAtlases E₂ E₃ 𝓘(ℝ,ℂ) fb₂ fb₃ ∞ g)
    (hf : ContMDiffBetweenBundleAtlases E₁ E₂ 𝓘(ℝ,ℂ) fb₁ fb₂ ∞ f) :
    ContMDiffBetweenBundleAtlases E₁ E₃ 𝓘(ℝ,ℂ) fb₁ fb₃ ∞ (g ∘ f) :=
  contMDiff_comp_charted
    (@FiberBundle.chartedSpace Y ℂ E₁ _ _ _ ℂ _ _ _ fb₁)
    (@FiberBundle.chartedSpace Y ℂ E₂ _ _ _ ℂ _ _ _ fb₂)
    (@FiberBundle.chartedSpace Y ℂ E₃ _ _ _ ℂ _ _ _ fb₃)
    hg hf

/-- **Lemma 8.3(3)**: for any connected Riemann surface `Y` and any minimal conformal
immersion `X : Y → ℝ³` with nonconstant height `x₃ ∘ X`, endowing the canonical induced
spin structure `𝓢_X` with its unique holomorphic bundle atlas from Definition 8.1(3) makes
`ς := inducedSpinSection X hX 1` a nonzero global holomorphic section whose quadratic
differential `μ(ς)` equals `g dh / 4` at every point in every chart. -/
theorem paper_lemma_8_3_part_3
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)
    (hmin : IsMinimalSurfaceMap X)
    (hnc : ¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a) :
    ∃ fb : FiberBundle ℂ (InducedSpinFiber X hX),
      ∃ vb : (letI := fb; VectorBundle ℂ ℂ (InducedSpinFiber X hX)),
      ∃ _ha : (letI := fb; letI := vb; ContMDiffVectorBundle ω ℂ (InducedSpinFiber X hX) 𝓘(ℂ)),
        (letI := fb; ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
          (inducedSpinSquare X hX)) ∧
        ContMDiffBetweenBundleAtlases (InducedSpinFiber X hX) (InducedSpinFiber X hX) 𝓘(ℝ,ℂ)
          (inducedSpinBundleCore X hX).fiberBundle fb ∞ id ∧
        ContMDiffBetweenBundleAtlases (InducedSpinFiber X hX) (InducedSpinFiber X hX) 𝓘(ℝ,ℂ)
          fb (inducedSpinBundleCore X hX).fiberBundle ∞ id ∧
        (letI := fb; ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
          (fun b => (⟨b, inducedSpinSection X hX 1 b⟩ :
            Bundle.TotalSpace ℂ (InducedSpinFiber X hX)))) ∧
        inducedSpinSection X hX 1 ≠ 0 ∧
        (∀ b : Y, inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b) =
          (-1 / 2 : ℂ) • (surfacePartialX X b 0 + I • surfacePartialX X b 1)) ∧
        (∀ (q b : Y), b ∈ (chartAt ℂ q).source →
          let p := immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b)
          p 2 ≠ 0 →
          (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
            ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) =
            nullGauss p * p 2 / 4) := by
  have hsq := inducedSpinSquare_isSurfaceSpinSquare X hX
  have hScont : ∀ i, Continuous (fun b => (⟨b, inducedSpinSection X hX i b⟩ :
      Bundle.TotalSpace ℂ (InducedSpinFiber X hX))) :=
    fun i => (inducedSpinSection_smooth X hX i).continuous
  obtain ⟨fb, vb, ha, hhol, hsm1, hsm2, -, -⟩ :=
    paper_definition_8_1_part_3 (InducedSpinFiber X hX) (inducedSpinSquare X hX) hsq
  have hsurj (b : Y) : Function.Surjective (inducedSpinSquareFiber X hX b) := by
    intro η
    obtain ⟨v, hv⟩ := hsq.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hsq.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  have hmin_res : (letI := fb; ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun b => (⟨b, inducedSpinSection X hX 1 b⟩ :
        Bundle.TotalSpace ℂ (InducedSpinFiber X hX)))) ∧ inducedSpinSection X hX 1 ≠ 0 := by
    let _ := fb
    let _ := vb
    let _ := ha
    have hres := minimal_conformal_spinor_holomorphic (InducedSpinFiber X hX) X hX hmin hnc
      (inducedSpinSquareFiber X hX) hhol hsq.2.1 hsurj
      (inducedSpinSection X hX) hScont (inducedSpinSection_lifts_partialX X hX)
    exact ⟨hres.1 1, hres.2⟩
  refine ⟨fb, vb, ha, hhol, hsm1, hsm2, hmin_res.1, hmin_res.2, ?_, ?_⟩
  · intro b
    have hcomp := (cotangentPairForm_square_components (InducedSpinFiber X hX)
      (inducedSpinSquareFiber X hX) b (fun i => inducedSpinSection X hX i b)).2
    rw [inducedSpinSection_lifts_partialX X hX b] at hcomp
    exact hcomp
  · intro q b hb p hp2
    have hnull : ComplexNull p :=
      immersionComplexCoefficient_null (hX.2 q (chartAt ℂ q b) ((chartAt ℂ q).map_source hb))
    exact cotangent_spin_second_gauss_height (InducedSpinFiber X hX)
      (inducedSpinSquareFiber X hX) b (fun i => inducedSpinSection X hX i b)
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) p hnull hp2
      (fun j => by
        rw [inducedSpinSection_lifts_partialX X hX b]
        exact conformalSurfacePartialX_chart_coefficient hX q b hb j)

/-- **Lemma 8.3(4) (First sentence, general smooth spin structures)**:
on any connected Hausdorff Riemann surface `Y`, let `(E, μ)` and `(F, ν)` be arbitrary
smooth spin structures (with NO pre-assumed holomorphic bundle atlases). If they admit
nonzero meromorphic sections `S` and `T` (with respect to their canonical holomorphic
structures from Definition 8.1(3)) satisfying `μ(S) = ν(T)`, then `(E, μ)` and `(F, ν)`
are smoothly isomorphic as spin structures in their original smooth bundle atlases. -/
theorem paper_lemma_8_3_part_4_general [T2Space Y]
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE : FiberBundle ℂ E]
    [vbE : VectorBundle ℂ ℂ E] [∀ b, Module ℝ (E b)]
    [vrE : VectorBundle ℝ ℂ E] [hsE : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (F : Y → Type*)
    [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [fbF : FiberBundle ℂ F]
    [vbF : VectorBundle ℂ ℂ F] [∀ b, Module ℝ (F b)]
    [vrF : VectorBundle ℝ ℂ F] [hsF : ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) (hν : IsSurfaceSpinSquare F ν)
    (fbE' : FiberBundle ℂ E) (vbE' : letI := fbE'; VectorBundle ℂ ℂ E)
    (haE' : letI := fbE'; letI := vbE'; ContMDiffVectorBundle ω ℂ E 𝓘(ℂ))
    (hcritE : letI := fbE'; ∀ (S : ∀ y, E y) (q : Y),
      (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) y) →
      (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b, S b⟩) q))
    (fbF' : FiberBundle ℂ F) (vbF' : letI := fbF'; VectorBundle ℂ ℂ F)
    (haF' : letI := fbF'; letI := vbF'; ContMDiffVectorBundle ω ℂ F 𝓘(ℂ))
    (hcritF : letI := fbF'; ∀ (T : ∀ y, F y) (q : Y),
      (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, T b⟩ : Bundle.TotalSpace ℂ F)) y) →
      (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, T b⟩ : Bundle.TotalSpace ℂ F)) q ↔
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => ν ⟨b, T b⟩) q))
    (S : ∀ b, E b) (T : ∀ b, F b)
    (hS : letI := fbE'; letI := vbE'; letI := haE'; MeromorphicNFBundleSection E S)
    (hT : letI := fbF'; letI := vbF'; letI := haF'; MeromorphicNFBundleSection F T)
    (hne : S ≠ 0)
    (hsquare : ∀ b, μ ⟨b, S b⟩ = ν ⟨b, T b⟩) :
    @SurfaceSpinIsomorphic Y _ _ E _ _ _ _ fbE F _ _ _ _ fbF μ ν := by
  obtain ⟨fbE0, vbE0, haE0, hholE0, hE_orig_to_0, hE_0_to_orig, -, huniqE⟩ :=
    @paper_definition_8_1_part_3 Y _ _ _ E _ _ _ _ _ fbE vbE vrE hsE μ hμ
  obtain ⟨fbF0, vbF0, haF0, hholF0, hF_orig_to_0, hF_0_to_orig, -, huniqF⟩ :=
    @paper_definition_8_1_part_3 Y _ _ _ F _ _ _ _ _ fbF vbF vrF hsF ν hν
  obtain ⟨hE_0_to_p, hE_p_to_0⟩ := huniqE fbE' vbE' haE' hcritE
  obtain ⟨hF_0_to_p, hF_p_to_0⟩ := huniqF fbF' vbF' haF' hcritF
  have hE_orig_to_p : ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fbE fbE' ∞ id :=
    contMDiffBetweenBundleAtlases_comp E E E fbE fbE0 fbE'
      (contMDiffBetweenBundleAtlases_toReal E E fbE0 fbE' id hE_0_to_p) hE_orig_to_0
  have hE_p_to_orig : ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fbE' fbE ∞ id :=
    contMDiffBetweenBundleAtlases_comp E E E fbE' fbE0 fbE
      hE_0_to_orig (contMDiffBetweenBundleAtlases_toReal E E fbE' fbE0 id hE_p_to_0)
  have hF_orig_to_p : ContMDiffBetweenBundleAtlases F F 𝓘(ℝ,ℂ) fbF fbF' ∞ id :=
    contMDiffBetweenBundleAtlases_comp F F F fbF fbF0 fbF'
      (contMDiffBetweenBundleAtlases_toReal F F fbF0 fbF' id hF_0_to_p) hF_orig_to_0
  have hF_p_to_orig : ContMDiffBetweenBundleAtlases F F 𝓘(ℝ,ℂ) fbF' fbF ∞ id :=
    contMDiffBetweenBundleAtlases_comp F F F fbF' fbF0 fbF
      hF_0_to_orig (contMDiffBetweenBundleAtlases_toReal F F fbF' fbF0 id hF_p_to_0)
  have hμnorm := spinSquareFiber_total_eq μ hμ.1
  have hνnorm := spinSquareFiber_total_eq ν hν.1
  have hholE' : letI := fbE'; ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ E =>
        (⟨v.1, spinSquareFiber μ v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) := by
    rw [hμnorm]
    exact contMDiff_comp_charted
      (@FiberBundle.chartedSpace Y ℂ E _ _ _ ℂ _ _ _ fbE')
      (@FiberBundle.chartedSpace Y ℂ E _ _ _ ℂ _ _ _ fbE0)
      (inferInstance : ChartedSpace (ModelProd ℂ (ℂ →L[ℂ] ℂ)) (SurfaceCotangentTotal (Y := Y)))
      hholE0 hE_p_to_0
  have hholF' : letI := fbF'; ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ F =>
        (⟨v.1, spinSquareFiber ν v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) := by
    rw [hνnorm]
    exact contMDiff_comp_charted
      (@FiberBundle.chartedSpace Y ℂ F _ _ _ ℂ _ _ _ fbF')
      (@FiberBundle.chartedSpace Y ℂ F _ _ _ ℂ _ _ _ fbF0)
      (inferInstance : ChartedSpace (ModelProd ℂ (ℂ →L[ℂ] ℂ)) (SurfaceCotangentTotal (Y := Y)))
      hholF0 hF_p_to_0
  have hμsurj (b : Y) : Function.Surjective (spinSquareFiber μ b) := by
    intro η
    obtain ⟨v, hv⟩ := hμ.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hμ.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  have hνsurj (b : Y) : Function.Surjective (spinSquareFiber ν b) := by
    intro η
    obtain ⟨v, hv⟩ := hν.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hν.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  have hsq_fiber (b : Y) : spinSquareFiber μ b (S b) = spinSquareFiber ν b (T b) :=
    congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) (hsquare b)
  obtain ⟨G, hG, hμG, hG_hol, hGi_hol, -, -⟩ :=
    @meromorphic_cotangent_spin_isomorphism Y _ _ _ _ _
      E F _ _ _ _ fbE' vbE' haE'
      _ _ _ _ fbF' vbF' haF'
      (spinSquareFiber μ) (spinSquareFiber ν)
      hholE' hholF' hμ.2.1 hν.2.1 hμsurj hνsurj S T hS hT hne hsq_fiber
  have hG_sm_p : ContMDiffBetweenBundleAtlases E F 𝓘(ℝ,ℂ) fbE' fbF' ∞ G :=
    contMDiffBetweenBundleAtlases_toReal E F fbE' fbF' G hG_hol
  have hGi_sm_p : ContMDiffBetweenBundleAtlases F E 𝓘(ℝ,ℂ) fbF' fbE' ∞ G.symm :=
    contMDiffBetweenBundleAtlases_toReal F E fbF' fbE' G.symm hGi_hol
  have hG_sm : ContMDiffBetweenBundleAtlases E F 𝓘(ℝ,ℂ) fbE fbF ∞ G :=
    contMDiffBetweenBundleAtlases_comp E F F fbE fbF' fbF hF_p_to_orig
      (contMDiffBetweenBundleAtlases_comp E E F fbE fbE' fbF' hG_sm_p hE_orig_to_p)
  have hGi_sm : ContMDiffBetweenBundleAtlases F E 𝓘(ℝ,ℂ) fbF fbE ∞ G.symm :=
    contMDiffBetweenBundleAtlases_comp F E E fbF fbE' fbE hE_p_to_orig
      (contMDiffBetweenBundleAtlases_comp F F E fbF fbF' fbE' hGi_sm_p hF_orig_to_p)
  refine ⟨G, hG, fun v => ?_, hG_sm, hGi_sm⟩
  have hv := hμG v
  have hGnorm := (congrFun hνnorm (G v)).symm
  have hEnorm := (congrFun hμnorm v).symm
  rw [hGnorm, hEnorm]
  exact hv

/-- **Lemma 8.3(4) (Second sentence)**: for a minimal conformal immersion `X : Y → ℝ³` with
nonconstant height `x₃ ∘ X`, any smooth spin structure `(E, μ)` on `Y` admitting a nonzero
meromorphic section `S` (in its canonical holomorphic atlas) whose square `μ(S)` equals
`g dh / 4` (i.e. `μ_X(ς₂)`) is smoothly isomorphic to the induced spin structure `𝓢_X`. -/
theorem paper_lemma_8_3_part_4_induced [T2Space Y]
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)
    (hmin : IsMinimalSurfaceMap X)
    (hnc : ¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE : FiberBundle ℂ E]
    [vbE : VectorBundle ℂ ℂ E] [∀ b, Module ℝ (E b)]
    [vrE : VectorBundle ℝ ℂ E] [hsE : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (fbE' : FiberBundle ℂ E) (vbE' : letI := fbE'; VectorBundle ℂ ℂ E)
    (haE' : letI := fbE'; letI := vbE'; ContMDiffVectorBundle ω ℂ E 𝓘(ℂ))
    (hcritE : letI := fbE'; ∀ (S : ∀ y, E y) (q : Y),
      (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) y) →
      (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b, S b⟩) q))
    (S : ∀ b, E b)
    (hS : letI := fbE'; letI := vbE'; letI := haE'; MeromorphicNFBundleSection E S)
    (hne : S ≠ 0)
    (hsquare : ∀ b, μ ⟨b, S b⟩ =
      inducedSpinSquare X hX ⟨b, inducedSpinSection X hX 1 b⟩) :
    @SurfaceSpinIsomorphic Y _ _ E _ _ _ _ fbE (InducedSpinFiber X hX) _ _ _ _
      (inducedSpinBundleCore X hX).fiberBundle μ (inducedSpinSquare X hX) := by
  have hsqX := inducedSpinSquare_isSurfaceSpinSquare X hX
  have hScont : ∀ i, Continuous (fun b => (⟨b, inducedSpinSection X hX i b⟩ :
      Bundle.TotalSpace ℂ (InducedSpinFiber X hX))) :=
    fun i => (inducedSpinSection_smooth X hX i).continuous
  obtain ⟨fbX, vbX, haX, hholX, -, -, hcritX, -⟩ :=
    paper_definition_8_1_part_3 (InducedSpinFiber X hX) (inducedSpinSquare X hX) hsqX
  have hsurjX (b : Y) : Function.Surjective (inducedSpinSquareFiber X hX b) := by
    intro η
    obtain ⟨v, hv⟩ := hsqX.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hsqX.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  have hT_hol : letI := fbX; letI := vbX; letI := haX;
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun b => (⟨b, inducedSpinSection X hX 1 b⟩ :
          Bundle.TotalSpace ℂ (InducedSpinFiber X hX))) := by
    let _ := fbX
    let _ := vbX
    let _ := haX
    exact (minimal_conformal_spinor_holomorphic (InducedSpinFiber X hX) X hX hmin hnc
      (inducedSpinSquareFiber X hX) hholX hsqX.2.1 hsurjX
      (inducedSpinSection X hX) hScont (inducedSpinSection_lifts_partialX X hX)).1 1
  have hT_mero : letI := fbX; letI := vbX; letI := haX;
      MeromorphicNFBundleSection (InducedSpinFiber X hX) (inducedSpinSection X hX 1) := by
    let _ := fbX
    let _ := vbX
    let _ := haX
    exact holomorphic_section_meromorphicNF (InducedSpinFiber X hX)
      (inducedSpinSection X hX 1) hT_hol
  exact @paper_lemma_8_3_part_4_general Y _ _ _ _ _
    E _ _ _ _ fbE vbE _ vrE hsE
    (InducedSpinFiber X hX) _ _ _ _ (inducedSpinBundleCore X hX).fiberBundle
      (inducedSpinBundleCore X hX).vectorBundle _
      (inducedSpin_vectorBundle_real X hX) (inducedSpin_contMDiffVectorBundle_real X hX)
    μ (inducedSpinSquare X hX)
    hμ hsqX fbE' vbE' haE' hcritE fbX vbX haX hcritX
    S (inducedSpinSection X hX 1) hS hT_mero hne hsquare

end Lemma83Part3And4

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_6_unique
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_1
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_2
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_3
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_4_general
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_4_induced
