import TwoAxisHelicoid.PaperGenusOneSpin
import TwoAxisHelicoid.PaperInducedSpinSimilarity
import TwoAxisHelicoid.PaperFaithfulNormalForm
import TwoAxisHelicoid.PaperGeometricIntegerSpin
import TwoAxisHelicoid.PaperIntegerSpinMeromorphic
import TwoAxisHelicoid.PaperGeometricUnitNormal
import TwoAxisHelicoid.CompactPunctureHomeomorphism
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Proposition 8.7 (`prop:cap-parity`): Evenness of the Capped Induced Spin Structure

This module proves **Proposition 8.7 (`prop:cap-parity`)** of the final manuscript
(`reference/main_sysv2.tex`, line 2280) literally:

For **every** `M ∈ 𝓒` (`InClassC M`), **every** continuous unit normal field `N` of `M`,
**every** complex structure `S` of `(M, N)` (`IsComplexStructureOf M N S`), **every**
compact genus-1 Riemann surface `M̄` (`IsCompactGenusOne M̄`) with a point `E : M̄` and a
biholomorphism `j : (M, S) ≃ₘ^ω M̄ \ {E}`, and **every** smooth spin structure `(F̄, μ̄)` on
`M̄` whose restriction to `M̄ \ {E}` pulls back along `j` to a spin structure smoothly
isomorphic to the induced spin structure `𝓢_{ι_M}` of the inclusion `ι_M : M → ℝ³`,
the intrinsic normalized Gauss-sum Arf invariant of `(F̄, μ̄)` is **even**:
`genusOneSpinArf hM̄ F̄ μ̄ hμ̄ = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Matrix
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

private theorem cross3_bilinear_det (a b : ℝ) (u v : E3) :
    cross3 (a • u + b • v) ((-b) • u + a • v) = (a ^ 2 + b ^ 2) • cross3 u v := by
  have h0 (x : E3) : cross3 x x = 0 := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [cross3]
  have hasym (x y : E3) : cross3 x y = -cross3 y x := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [cross3, cross_apply] <;> ring
  have hadd_l (x y z : E3) : cross3 (x + y) z = cross3 x z + cross3 y z := by
    rw [hasym (x + y) z, cross3_add_right, neg_add, ← hasym x z, ← hasym y z]
  rw [hadd_l, cross3_add_right, cross3_add_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
    h0 u, h0 v, hasym v u]
  simp only [smul_zero, zero_add, add_zero, smul_neg, neg_smul, neg_neg, smul_smul, ← add_smul]
  congr 1
  ring

private theorem cross3_triple_right (a b : E3) :
    cross3 a (cross3 b a) = ‖a‖ ^ 2 • b - ⟪a, b⟫ • a := by
  have hasym (x y : E3) : cross3 x y = -cross3 y x := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [cross3, cross_apply] <;> ring
  rw [hasym a (cross3 b a), cross3_cross_left, real_inner_comm b a, real_inner_self_eq_norm_sq,
    neg_sub]

section PuncturedBiholomorphismExtension

/-- Every biholomorphism between punctured period tori extends across `0` to a biholomorphism
of the compact period tori fixing `0` (via Riemann's removable singularity theorem). -/
theorem punctured_torus_biholomorphism_extends (L₀ L₁ : PeriodPair)
    (f : (puncturedPeriodTorusOpen L₀) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L₁)) :
    ∃ Φ : PeriodTorus L₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₁,
      Φ 0 = 0 ∧ ∀ q : puncturedPeriodTorusOpen L₀, Φ q.1 = (f q).1 := by
  have hContMDiff (A B : PeriodPair)
      (g : (puncturedPeriodTorusOpen A) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen B)) :
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (compactPunctureExtension (X := PeriodTorus A) (Y := PeriodTorus B)
        (p := (0 : PeriodTorus A)) (q := (0 : PeriodTorus B)) g.toHomeomorph) := by
    let gH : {x : PeriodTorus A // x ≠ 0} ≃ₜ {y : PeriodTorus B // y ≠ 0} := g.toHomeomorph
    let H : PeriodTorus A ≃ₜ PeriodTorus B := compactPunctureExtension gH
    have hAway (q : PeriodTorus A) (hq : q ≠ 0) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H q := by
      let U := puncturedPeriodTorusOpen A
      have hqU : q ∈ U := hq
      let qU : U := ⟨q, hqU⟩
      let c := chartAt ℂ q
      let cB := chartAt ℂ (H q)
      have hq' : qU ∈ (chartAt ℂ qU).source := mem_chart_source ℂ _
      have hgAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
          ((Subtype.val : puncturedPeriodTorusOpen B → PeriodTorus B) ∘ g) qU :=
        ((contMDiff_subtype_val (U := puncturedPeriodTorusOpen B)).contMDiffAt).comp
          qU g.contMDiff.contMDiffAt
      have hg_iff := contMDiffAt_iff.mp hgAt
      refine contMDiffAt_iff.mpr ⟨H.continuous.continuousAt, ?_⟩
      have hsub_t : (chartAt ℂ qU).target ∈ 𝓝 (c q) := by
        have ht : chartAt ℂ qU qU ∈ (chartAt ℂ qU).target :=
          (chartAt ℂ qU).map_source hq'
        exact (chartAt ℂ qU).open_target.mem_nhds ht
      have hHq : H q = (g qU).1 := compactPunctureExtension_apply gH ⟨q, hq⟩
      have hev : (cB ∘ H ∘ c.symm) =ᶠ[𝓝 (c q)]
          (chartAt ℂ ((Subtype.val : puncturedPeriodTorusOpen B → PeriodTorus B) (g qU)) ∘
            ((Subtype.val : puncturedPeriodTorusOpen B → PeriodTorus B) ∘ g) ∘
            (chartAt ℂ qU).symm) := by
        filter_upwards [hsub_t] with w hw
        have hval : ((chartAt ℂ qU).symm w : PeriodTorus A) = c.symm w :=
          ((c.subtypeRestr_symm_eqOn ⟨qU⟩) hw).symm
        change cB (H (c.symm w)) =
          chartAt ℂ (g qU).1 (g ((chartAt ℂ qU).symm w)).1
        rw [← hval]
        have hpt := compactPunctureExtension_apply gH ⟨((chartAt ℂ qU).symm w).1, ((chartAt ℂ qU).symm w).2⟩
        change cB (compactPunctureExtension gH ((chartAt ℂ qU).symm w).1) = _
        rw [hpt]
        dsimp only [cB]
        rw [hHq]
        rfl
      have hcd := hg_iff.2
      simp only [mfld_simps, contDiffWithinAt_univ] at hcd ⊢
      exact hcd.congr_of_eventuallyEq hev
    intro q
    by_cases hq : q = 0
    · subst hq
      let cA := chartAt ℂ (0 : PeriodTorus A)
      let cB := chartAt ℂ (0 : PeriodTorus B)
      have h0A : (0 : PeriodTorus A) ∈ cA.source := mem_chart_source ℂ 0
      have h0t : cA 0 ∈ cA.target := cA.map_source h0A
      have hH0 : H 0 = 0 := compactPunctureExtension_at_end gH
      have h0B : (0 : PeriodTorus B) ∈ cB.source := mem_chart_source ℂ 0
      let u : ℂ → ℂ := cB ∘ H ∘ cA.symm
      have hu_cont : ContinuousAt u (cA 0) := by
        have h1 : ContinuousAt cA.symm (cA 0) := cA.continuousOn_symm.continuousAt (cA.open_target.mem_nhds h0t)
        have h2 : ContinuousAt H (cA.symm (cA 0)) := H.continuous.continuousAt
        have h12 : ContinuousAt (H ∘ cA.symm) (cA 0) := h2.comp h1
        have h3 : ContinuousAt cB ((H ∘ cA.symm) (cA 0)) := by
          change ContinuousAt cB (H (cA.symm (cA 0)))
          rw [cA.left_inv h0A, hH0]
          exact cB.continuousOn.continuousAt (cB.open_source.mem_nhds h0B)
        exact ContinuousAt.comp (g := cB) (f := H ∘ cA.symm) h3 h12
      have hpre_open : {w : ℂ | w ∈ cA.target ∧ H (cA.symm w) ∈ cB.source} ∈ 𝓝 (cA 0) := by
        have h1 : cA.target ∈ 𝓝 (cA 0) := cA.open_target.mem_nhds h0t
        have h2 : ContinuousAt (fun w => H (cA.symm w)) (cA 0) :=
          H.continuous.continuousAt.comp (cA.continuousOn_symm.continuousAt h1)
        have h3 : (fun w => H (cA.symm w)) ⁻¹' cB.source ∈ 𝓝 (cA 0) := by
          apply h2.preimage_mem_nhds
          rw [cA.left_inv h0A, hH0]
          exact cB.open_source.mem_nhds h0B
        exact Filter.inter_mem h1 h3
      have hu_diff : ∀ᶠ w in 𝓝[≠] (cA 0), DifferentiableAt ℂ u w := by
        filter_upwards [nhdsWithin_le_nhds hpre_open, self_mem_nhdsWithin] with w ⟨hwA, hwB⟩ hwne
        have hne0 : cA.symm w ≠ 0 := by
          intro hzero
          apply hwne
          have := congrArg cA hzero
          rw [cA.right_inv hwA] at this
          exact this
        have hcA_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω cA.symm w :=
          (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := (0 : PeriodTorus A)) w hwA).contMDiffAt
            (cA.open_target.mem_nhds hwA)
        have hH_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H (cA.symm w) := hAway (cA.symm w) hne0
        have hcB_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω cB (H (cA.symm w)) :=
          (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := (0 : PeriodTorus B)) _ hwB).contMDiffAt
            (cB.open_source.mem_nhds hwB)
        exact (hcB_md.comp w (hH_md.comp w hcA_md)).contDiffAt.differentiableAt (by simp)
      have hu_an : AnalyticAt ℂ u (cA 0) :=
        Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hu_diff hu_cont
      refine contMDiffAt_iff.mpr ⟨H.continuous.continuousAt, ?_⟩
      simp only [mfld_simps, contDiffWithinAt_univ]
      change ContDiffAt ℂ ω (chartAt ℂ (H 0) ∘ H ∘ cA.symm) (cA 0)
      rw [hH0]
      exact hu_an.contDiffAt
    · exact hAway q hq
  let fH : {x : PeriodTorus L₀ // x ≠ 0} ≃ₜ {y : PeriodTorus L₁ // y ≠ 0} := f.toHomeomorph
  let fsH : {x : PeriodTorus L₁ // x ≠ 0} ≃ₜ {y : PeriodTorus L₀ // y ≠ 0} := f.symm.toHomeomorph
  let H : PeriodTorus L₀ ≃ₜ PeriodTorus L₁ := compactPunctureExtension fH
  have hHsymm : H.symm = compactPunctureExtension fsH := by
    ext q
    apply H.injective
    rw [H.apply_symm_apply]
    symm
    by_cases hq : q = 0
    · subst hq
      change compactPunctureExtension fH (compactPunctureExtension fsH 0) = 0
      rw [compactPunctureExtension_at_end fsH, compactPunctureExtension_at_end fH]
    · have h1 := compactPunctureExtension_apply fsH ⟨q, hq⟩
      change compactPunctureExtension fH (compactPunctureExtension fsH q) = q
      rw [h1]
      have h2 := compactPunctureExtension_apply fH (fsH ⟨q, hq⟩)
      rw [h2]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨q, hq⟩)
  refine ⟨biholomorphOfHomeomorph H (hContMDiff L₀ L₁ f) ?_,
    compactPunctureExtension_at_end fH,
    fun q => compactPunctureExtension_apply fH ⟨q.1, q.2⟩⟩
  rw [hHsymm]
  exact hContMDiff L₁ L₀ f.symm

end PuncturedBiholomorphismExtension

section InducedComplexStructureBiholomorphism

/-- The inclusion `ι_M : M → ℝ³` of an embedded minimal surface `M` equipped with the complex
structure of `(M, N)` is a smooth conformal immersion (`IsConformalSurfaceImmersion`). -/
theorem isConformalSurfaceImmersion_of_isComplexStructureOf {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (hNc : ContinuousOn N M) (hNu : ∀ x ∈ M, ‖N x‖ = 1) :
    letI := S
    IsConformalSurfaceImmersion (fun x : M => WithLp.ofLp (x : E3)) := by
  let _ := S
  let _ := hS.1
  refine ⟨fun q => (paper_induced_atlas_harmonic hM hS hNc hNu (chartAt ℂ q) (chart_mem_atlas ℂ q)).1,
    fun q z hz => ?_⟩
  obtain ⟨D, hD, _, horth, hlen, _, _, _⟩ := hS.2 (chartAt ℂ q) (chart_mem_atlas ℂ q) z hz
  have hdC : HasFDerivAt ((fun x : M => WithLp.ofLp (x : E3)) ∘ (chartAt ℂ q).symm)
      (surfaceCartesianEquiv.toContinuousLinearMap.comp D) z :=
    surfaceCartesianEquiv.hasFDerivAt.comp z hD
  have hfj (j : Fin 3) (v : ℂ) :
      fderiv ℝ (fun w => ((fun x : M => WithLp.ofLp (x : E3)) ∘ (chartAt ℂ q).symm) w j) z v = (D v) j := by
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).comp z hdC
    change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) ∘
      ((fun x : M => WithLp.ofLp (x : E3)) ∘ (chartAt ℂ q).symm)) z v = (D v) j
    rw [hp.fderiv]
    rfl
  unfold ConformalCoordinateDerivatives
  simp only [hfj]
  have hsq : ‖D 1‖ ^ 2 = ‖D I‖ ^ 2 := by rw [hlen]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simp only [star_trivial, dotProduct, Fin.sum_univ_three] at hsq horth ⊢
  constructor
  · exact hsq
  · linarith

/-- Any smooth real-linear map `D : ℂ →L[ℝ] E3` satisfying the positive conformal conditions
with a unit normal `n` is injective, with an explicit left inverse `P : E3 →L[ℝ] ℂ`. -/
private theorem conformal_realLinear_leftInverse {D : ℂ →L[ℝ] E3}
    (hD1 : D 1 ≠ 0) (horth : ⟪D 1, D I⟫ = 0) (hlen : ‖D 1‖ = ‖D I‖) :
    ∃ P : E3 →L[ℝ] ℂ, P.comp D = ContinuousLinearMap.id ℝ ℂ := by
  let c : ℝ := (‖D 1‖ ^ 2)⁻¹
  have hnorm_pos : ‖D 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hD1)
  let hL1 : E3 →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp ((c : ℝ) • innerSL ℝ (D 1)))
  let hL2 : E3 →L[ℝ] ℂ :=
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) I).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp ((c : ℝ) • innerSL ℝ (D I)))
  refine ⟨hL1 + hL2, ?_⟩
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp [Complex.real_smul]
  have hDz : D z = z.re • D 1 + z.im • D I := by
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
  have hi1 : ⟪D 1, D z⟫ = z.re * ‖D 1‖ ^ 2 := by
    rw [hDz, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hiI : ⟪D I, D z⟫ = z.im * ‖D 1‖ ^ 2 := by
    have horth' : ⟪D I, D 1⟫ = 0 := (real_inner_comm (D 1) (D I)).trans horth
    rw [hDz, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      horth', mul_zero, zero_add, real_inner_self_eq_norm_sq, ← hlen]
  have happly : ((hL1 + hL2).comp D) z =
      (((c * ⟪D 1, D z⟫ : ℝ) : ℂ) + (((c * ⟪D I, D z⟫ : ℝ) : ℂ) * I)) := by
    change Complex.ofRealCLM ((c • innerSL ℝ (D 1)) (D z)) +
      (Complex.ofRealCLM ((c • innerSL ℝ (D I)) (D z))) • I = _
    simp only [Complex.ofRealCLM_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [happly, ContinuousLinearMap.id_apply, hi1, hiI]
  have hc1 : c * (z.re * ‖D 1‖ ^ 2) = z.re := by
    dsimp only [c]; field_simp [hnorm_pos]
  have hcI : c * (z.im * ‖D 1‖ ^ 2) = z.im := by
    dsimp only [c]; field_simp [hnorm_pos]
  rw [hc1, hcI]
  exact Complex.re_add_im z

/-- Any homeomorphism `Φ : Y ≃ₜ M` from a Riemann surface `Y` onto an embedded minimal surface
`(M, N, S)` whose chart maps are smooth positive conformal immersions for `N` is a
biholomorphism `Y ≃ₘ^ω (M, S)`. -/
theorem conformal_orientation_homeomorph_biholomorphic
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (hNc : ContinuousOn N M) (hNu : ∀ x ∈ M, ‖N x‖ = 1)
    (Φ : Y ≃ₜ M)
    (hconf : ∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
      ∃ D : ℂ →L[ℝ] E3,
        HasFDerivAt (fun w => (Φ ((chartAt ℂ y).symm w) : E3)) D z ∧
        D 1 ≠ 0 ∧ ⟪D 1, D I⟫ = 0 ∧ ‖D 1‖ = ‖D I‖ ∧
        ∃ c : ℝ, 0 < c ∧ cross3 (D 1) (D I) = c • N (Φ ((chartAt ℂ y).symm z))) :
    letI := S
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ.symm := by
  let _ := S
  let _ := hS.1
  have hΦ_hol_and_nz : ∀ y₀ : Y,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω Φ y₀ ∧
      deriv (chartAt ℂ (Φ y₀) ∘ Φ ∘ (chartAt ℂ y₀).symm) (chartAt ℂ y₀ y₀) ≠ 0 := by
    intro y₀
    let c₁ := chartAt ℂ y₀
    let c₂ := chartAt ℂ (Φ y₀)
    let z₁ := c₁ y₀
    let u : ℂ → ℂ := c₂ ∘ Φ ∘ c₁.symm
    let U : Set ℂ := c₁.target ∩ (Φ ∘ c₁.symm) ⁻¹' c₂.source
    have hU_open : IsOpen U := by
      have hcont : ContinuousOn (Φ ∘ c₁.symm) c₁.target :=
        Φ.continuous.continuousOn.comp c₁.continuousOn_symm (mapsTo_univ _ _)
      exact isOpen_iff_mem_nhds.mpr fun w hw => by
        have h1 : c₁.target ∈ 𝓝 w := c₁.open_target.mem_nhds hw.1
        have h2 : ContinuousAt (Φ ∘ c₁.symm) w := (hcont w hw.1).continuousAt h1
        exact Filter.inter_mem h1 (h2.preimage_mem_nhds (c₂.open_source.mem_nhds hw.2))
    have hz₁U : z₁ ∈ U := by
      refine ⟨c₁.map_source (mem_chart_source ℂ y₀), ?_⟩
      change Φ (c₁.symm (c₁ y₀)) ∈ c₂.source
      rw [c₁.left_inv (mem_chart_source ℂ y₀)]
      exact mem_chart_source ℂ (Φ y₀)
    have hu_diff_on : ∀ w ∈ U, DifferentiableAt ℂ u w ∧
        (w = z₁ → deriv u w ≠ 0) := by
      intro w ⟨hw1, hw2_raw⟩
      have hw2 : Φ (c₁.symm w) ∈ c₂.source := hw2_raw
      let p : ℂ := u w
      have hp : p ∈ c₂.target := c₂.map_source hw2
      obtain ⟨D₁, hD₁, hD₁ne, hD₁o, hD₁l, hD₁pos⟩ := hconf y₀ w hw1
      obtain ⟨D₂, hD₂, hD₂ne, hD₂o, hD₂l, hD₂pos⟩ := hS.2 c₂ (chart_mem_atlas ℂ (Φ y₀)) p hp
      obtain ⟨P, hPD₂⟩ := conformal_realLinear_leftInverse hD₂ne hD₂o hD₂l
      have hF₂_cd : ContDiffAt ℝ ∞ (fun t => (c₂.symm t : E3)) p := by
        have hreg := (paper_induced_atlas_harmonic hM hS hNc hNu c₂ (chart_mem_atlas ℂ (Φ y₀))).1 p hp
        exact coordinateToEuclidean.contDiff.contDiffAt.comp p hreg.1
      have hF₂_strict : HasStrictFDerivAt (fun t => (c₂.symm t : E3)) D₂ p := by
        have hs := hF₂_cd.hasStrictFDerivAt (by simp)
        rw [hD₂.fderiv] at hs
        exact hs
      have hg_strict : HasStrictFDerivAt (P ∘ fun t => (c₂.symm t : E3))
          (ContinuousLinearEquiv.refl ℝ ℂ).toContinuousLinearMap p := by
        have hc := P.hasStrictFDerivAt.comp p hF₂_strict
        rwa [hPD₂] at hc
      let g := P ∘ fun t => (c₂.symm t : E3)
      let g_inv := hg_strict.localInverse g (ContinuousLinearEquiv.refl ℝ ℂ) p
      have hginv_strict : HasStrictFDerivAt g_inv
          (ContinuousLinearEquiv.refl ℝ ℂ).symm.toContinuousLinearMap (g p) :=
        hg_strict.to_localInverse
      have hu_cont : ContinuousAt u w := by
        have h1 : ContinuousAt c₁.symm w := c₁.continuousOn_symm.continuousAt (c₁.open_target.mem_nhds hw1)
        have h2 : ContinuousAt Φ (c₁.symm w) := Φ.continuous.continuousAt
        have h12 : ContinuousAt (Φ ∘ c₁.symm) w := h2.comp h1
        have h3 : ContinuousAt c₂ ((Φ ∘ c₁.symm) w) := c₂.continuousOn.continuousAt (c₂.open_source.mem_nhds hw2)
        exact ContinuousAt.comp (g := c₂) (f := Φ ∘ c₁.symm) h3 h12
      have hF₂_u : (fun t => (c₂.symm (u t) : E3)) =ᶠ[𝓝 w] (fun t => (Φ (c₁.symm t) : E3)) := by
        filter_upwards [hU_open.mem_nhds ⟨hw1, hw2⟩] with t ht
        have ht2 : Φ (c₁.symm t) ∈ c₂.source := ht.2
        change (c₂.symm (c₂ (Φ (c₁.symm t))) : E3) = (Φ (c₁.symm t) : E3)
        rw [c₂.left_inv ht2]
      have hu_eq : u =ᶠ[𝓝 w] g_inv ∘ (P ∘ fun t => (Φ (c₁.symm t) : E3)) := by
        have h1 := hu_cont.eventually hg_strict.eventually_left_inverse
        filter_upwards [h1, hF₂_u] with t ht1 ht2
        change u t = g_inv (P (Φ (c₁.symm t) : E3))
        rw [← ht2]
        exact ht1.symm
      have hu_fderiv : HasFDerivAt u (P.comp D₁) w := by
        have hc1 : HasFDerivAt (P ∘ fun t => (Φ (c₁.symm t) : E3)) (P.comp D₁) w :=
          P.hasFDerivAt.comp w hD₁
        have hp_eq : g p = P (Φ (c₁.symm w) : E3) := by
          change P (c₂.symm (c₂ (Φ (c₁.symm w))) : E3) = P (Φ (c₁.symm w) : E3)
          rw [c₂.left_inv hw2]
        have hc2 : HasFDerivAt (g_inv ∘ (P ∘ fun t => (Φ (c₁.symm t) : E3)))
            ((ContinuousLinearEquiv.refl ℝ ℂ).symm.toContinuousLinearMap.comp (P.comp D₁)) w := by
          have hgi := hginv_strict.hasFDerivAt
          rw [hp_eq] at hgi
          exact hgi.comp w hc1
        exact hc2.congr_of_eventuallyEq hu_eq
      have hD₂A : D₂.comp (P.comp D₁) = D₁ := by
        have hc : HasFDerivAt ((fun t => (c₂.symm t : E3)) ∘ u) (D₂.comp (P.comp D₁)) w :=
          hD₂.comp w hu_fderiv
        have hc' : HasFDerivAt (fun t => (Φ (c₁.symm t) : E3)) (D₂.comp (P.comp D₁)) w :=
          hc.congr_of_eventuallyEq hF₂_u.symm
        exact hc'.unique hD₁
      let A : ℂ →L[ℝ] ℂ := P.comp D₁
      have hNpt : N (c₂.symm p) = N (Φ (c₁.symm w)) := by
        change N (c₂.symm (c₂ (Φ (c₁.symm w)))) = N (Φ (c₁.symm w))
        rw [c₂.left_inv hw2]
      have hN1 : ‖N (Φ (c₁.symm w))‖ = 1 := hNu _ (Φ (c₁.symm w)).2
      have hD₂_inj : Function.Injective D₂ := by
        intro a b hab
        have := congrArg P hab
        have ha := congrArg (fun f : ℂ →L[ℝ] ℂ => f a) hPD₂
        have hb := congrArg (fun f : ℂ →L[ℝ] ℂ => f b) hPD₂
        exact ha.symm.trans (this.trans hb)
      have hA_I (v : ℂ) : A (I * v) = I * A v := by
        apply hD₂_inj
        have h1 : D₂ (A (I * v)) = D₁ (I * v) := congrArg (fun f : ℂ →L[ℝ] E3 => f (I * v)) hD₂A
        have h2 : D₂ (A v) = D₁ v := congrArg (fun f : ℂ →L[ℝ] E3 => f v) hD₂A
        rw [h1, ← oriented_conformal_tangent_complex D₁ hN1 hD₁o hD₁l hD₁pos v, ← h2]
        have hD₂pos' : ∃ c : ℝ, 0 < c ∧ cross3 (D₂ 1) (D₂ I) = c • N (Φ (c₁.symm w)) := by
          rwa [← hNpt]
        exact oriented_conformal_tangent_complex D₂ hN1 hD₂o hD₂l hD₂pos' (A v)
      have hA_eq (v : ℂ) : A v = v * A 1 := by
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp [Complex.real_smul]
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
        have hI1 : A I = I * A 1 := by simpa only [mul_one] using hA_I 1
        rw [hI1]
        apply Complex.ext
        · simp [Complex.real_smul]; ring
        · simp [Complex.real_smul]
      have hu_hasDeriv : HasDerivAt u (A 1) w := by
        let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (A 1)
        have hLR_pt (x : ℂ) : L x = (P.comp D₁) x := by
          change x • A 1 = A x
          rw [smul_eq_mul, hA_eq x]
        have hf : HasFDerivAt u L w := by
          rw [hasFDerivAt_iff_isLittleO] at hu_fderiv ⊢
          simpa only [hLR_pt] using hu_fderiv
        have hL1 : L 1 = A 1 := by
          change (1 : ℂ) • A 1 = A 1
          exact one_smul ℂ (A 1)
        have hd := hf.hasDerivAt
        rwa [hL1] at hd
      refine ⟨hu_hasDeriv.differentiableAt, fun _ => ?_⟩
      rw [hu_hasDeriv.deriv]
      intro hzero
      apply hD₁ne
      have h1 := congrArg (fun f : ℂ →L[ℝ] E3 => f 1) hD₂A
      change D₂ (A 1) = D₁ 1 at h1
      rw [hzero, map_zero] at h1
      exact h1.symm
    have hu_diff_U : DifferentiableOn ℂ u U :=
      fun w hw => (hu_diff_on w hw).1.differentiableWithinAt
    have hu_an : AnalyticAt ℂ u z₁ := hu_diff_U.analyticAt (hU_open.mem_nhds hz₁U)
    refine ⟨contMDiffAt_iff.mpr ⟨Φ.continuous.continuousAt, ?_⟩, (hu_diff_on z₁ hz₁U).2 rfl⟩
    simp only [mfld_simps, contDiffWithinAt_univ]
    exact hu_an.contDiffAt
  refine ⟨fun y => (hΦ_hol_and_nz y).1, fun x₀ => ?_⟩
  let y₀ := Φ.symm x₀
  have hΦy₀ : Φ y₀ = x₀ := Φ.apply_symm_apply x₀
  let c₁ := chartAt ℂ y₀
  let c₂ := chartAt ℂ x₀
  let u : ℂ → ℂ := c₂ ∘ Φ ∘ c₁.symm
  let v : ℂ → ℂ := c₁ ∘ Φ.symm ∘ c₂.symm
  have hu_cd : ContDiffAt ℂ ω u (c₁ y₀) := by
    have h1 := (contMDiffAt_iff.mp (hΦ_hol_and_nz y₀).1).2
    simp only [mfld_simps, contDiffWithinAt_univ, hΦy₀] at h1
    exact h1
  have hu_an : AnalyticAt ℂ u (c₁ y₀) := hu_cd.analyticAt
  have hu_nz : deriv u (c₁ y₀) ≠ 0 := by
    have h := (hΦ_hol_and_nz y₀).2
    rwa [hΦy₀] at h
  have huv0 : u (c₁ y₀) = c₂ x₀ := by
    change c₂ (Φ (c₁.symm (c₁ y₀))) = c₂ x₀
    rw [c₁.left_inv (mem_chart_source ℂ y₀), hΦy₀]
  let inv := hu_an.hasStrictDerivAt.localInverse u (deriv u (c₁ y₀)) (c₁ y₀) hu_nz
  have hinv_an : AnalyticAt ℂ inv (c₂ x₀) := huv0 ▸ hu_an.analyticAt_localInverse hu_nz
  have hv0 : v (c₂ x₀) = c₁ y₀ := by
    change c₁ (Φ.symm (c₂.symm (c₂ x₀))) = c₁ y₀
    rw [c₂.left_inv (mem_chart_source ℂ x₀)]
  have hv_cont : ContinuousAt v (c₂ x₀) := by
    have h1 := c₂.continuousOn_symm.continuousAt (c₂.open_target.mem_nhds (c₂.map_source (mem_chart_source ℂ x₀)))
    have h2 := Φ.symm.continuous.continuousAt (x := c₂.symm (c₂ x₀))
    have h12 : ContinuousAt (Φ.symm ∘ c₂.symm) (c₂ x₀) := h2.comp h1
    have h3 : ContinuousAt c₁ ((Φ.symm ∘ c₂.symm) (c₂ x₀)) := by
      change ContinuousAt c₁ (Φ.symm (c₂.symm (c₂ x₀)))
      rw [c₂.left_inv (mem_chart_source ℂ x₀)]
      exact c₁.continuousOn.continuousAt (c₁.open_source.mem_nhds (mem_chart_source ℂ y₀))
    exact ContinuousAt.comp (g := c₁) (f := Φ.symm ∘ c₂.symm) h3 h12
  have hv_mem : (Φ.symm ∘ c₂.symm) ⁻¹' c₁.source ∈ 𝓝 (c₂ x₀) := by
    have h1 := c₂.continuousOn_symm.continuousAt (c₂.open_target.mem_nhds (c₂.map_source (mem_chart_source ℂ x₀)))
    have h12 : ContinuousAt (Φ.symm ∘ c₂.symm) (c₂ x₀) := Φ.symm.continuous.continuousAt.comp h1
    apply h12.preimage_mem_nhds
    change c₁.source ∈ 𝓝 (Φ.symm (c₂.symm (c₂ x₀)))
    rw [c₂.left_inv (mem_chart_source ℂ x₀)]
    exact c₁.open_source.mem_nhds (mem_chart_source ℂ y₀)
  have hv_eq : v =ᶠ[𝓝 (c₂ x₀)] inv := by
    have hv_tend : Tendsto v (𝓝 (c₂ x₀)) (𝓝 (c₁ y₀)) := by
      have h := hv_cont.tendsto
      rwa [hv0] at h
    have hleft := hv_tend.eventually (hu_an.hasStrictDerivAt.eventually_left_inverse hu_nz)
    filter_upwards [hleft, c₂.open_target.mem_nhds (c₂.map_source (mem_chart_source ℂ x₀)), hv_mem] with t ht1 ht2 ht3
    have ht3' : Φ.symm (c₂.symm t) ∈ c₁.source := ht3
    have hut : u (v t) = t := by
      change c₂ (Φ (c₁.symm (c₁ (Φ.symm (c₂.symm t))))) = t
      rw [c₁.left_inv ht3', Φ.apply_symm_apply, c₂.right_inv ht2]
    change v t = inv t
    conv_rhs => rw [← hut]
    exact ht1.symm
  have hv_an : AnalyticAt ℂ v (c₂ x₀) := hinv_an.congr hv_eq.symm
  refine contMDiffAt_iff.mpr ⟨Φ.symm.continuous.continuousAt, ?_⟩
  simp only [mfld_simps, contDiffWithinAt_univ]
  exact hv_an.contDiffAt

end InducedComplexStructureBiholomorphism

section ModelSpinAndSimilarityBiholomorphism

/-- The `x₁`-axis half-turn `R_x(π)(x₀, x₁, x₂) = (x₀, -x₁, -x₂)` as a linear isometry of `E3`. -/
private def rxHalfTurn : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x => coordinateToEuclidean ![x 0, -x 1, -x 2]
    invFun := fun x => coordinateToEuclidean ![x 0, -x 1, -x 2]
    left_inv := fun x => by
      apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean]
    right_inv := fun x => by
      apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean]
    map_add' := fun x y => by
      apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean] <;> ring
    map_smul' := fun r x => by
      apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean]
    norm_map' := fun x => by
      have hsq : ‖coordinateToEuclidean ![x 0, -x 1, -x 2]‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_three]
        change (x 0) ^ 2 + (-x 1) ^ 2 + (-x 2) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private theorem rxHalfTurn_cross (u v : E3) :
    cross3 (rxHalfTurn u) (rxHalfTurn v) = rxHalfTurn (cross3 u v) := by
  apply PiLp.ext; intro j; fin_cases j <;>
    simp [cross3, cross_apply, rxHalfTurn, coordinateToEuclidean] <;> ring

private theorem det_neg_isometry (R : E3 ≃ₗᵢ[ℝ] E3) :
    paperRotationDeterminant (R.trans (LinearIsometryEquiv.neg ℝ)) = -paperRotationDeterminant R := by
  unfold paperRotationDeterminant
  have hmat : LinearMap.toMatrix'
      (paperRotationCoordinates (R.trans (LinearIsometryEquiv.neg ℝ))).toLinearEquiv.toLinearMap =
      -LinearMap.toMatrix' (paperRotationCoordinates R).toLinearEquiv.toLinearMap := by
    ext i j
    simp [LinearMap.toMatrix'_apply, paperRotationCoordinates, paperCartesianCoordinates]
  rw [hmat, Matrix.det_neg, Fintype.card_fin]
  ring

private theorem linearIsometry_cross_det (DV : E3 ≃ₗᵢ[ℝ] E3) (u v : E3) :
    cross3 (DV u) (DV v) = (paperRotationDeterminant DV) • DV (cross3 u v) := by
  rcases paperRotationDeterminant_eq_one_or_neg_one DV with hpos | hneg
  · rw [hpos, one_smul]
    exact paperProperRotation_cross DV hpos u v
  · rw [hneg, neg_one_smul]
    let R : E3 ≃ₗᵢ[ℝ] E3 := DV.trans (LinearIsometryEquiv.neg ℝ)
    have hR : paperRotationDeterminant R = 1 := by
      rw [det_neg_isometry, hneg]; ring
    have hcr := paperProperRotation_cross R hR u v
    have hRu : R u = -DV u := rfl
    have hRv : R v = -DV v := rfl
    have hRc : R (cross3 u v) = -DV (cross3 u v) := rfl
    rw [hRu, hRv, hRc] at hcr
    have hneg_cross : cross3 (-DV u) (-DV v) = cross3 (DV u) (DV v) := by
      have h1 := cross3_smul_left (-1) (DV u) (-DV v)
      have h2 := cross3_smul_right (-1) (DV u) (DV v)
      rw [neg_one_smul] at h1 h2
      rw [h1, h2, smul_smul]
      norm_num
    rwa [hneg_cross] at hcr

/-- Complex conjugation preserves the rhombic period lattice `certifiedPeriodPair.lattice`. -/
private theorem certifiedPeriodPair_conj_mem {v : ℂ} (hv : v ∈ certifiedPeriodPair.lattice) :
    conj v ∈ certifiedPeriodPair.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hv
  apply PeriodPair.mem_lattice.mpr
  refine ⟨m + n, -n, ?_⟩
  simp only [certifiedPeriodPair, rhombicPeriodPair, map_add, map_mul, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, map_one, map_ofNat, Int.cast_add, Int.cast_neg]
  ring

/-- Complex conjugation descends to an involutive homeomorphism of `PuncturedPeriodTorus certifiedPeriodPair`. -/
private def puncturedCertifiedConj :
    PuncturedPeriodTorus certifiedPeriodPair ≃ₜ PuncturedPeriodTorus certifiedPeriodPair := by
  let L := certifiedPeriodPair
  have hcompat : ∀ z w : ℂ, periodTorusProjection L z = periodTorusProjection L w →
      periodTorusProjection L (conj z) = periodTorusProjection L (conj w) := by
    intro z w hzw
    have hdiff : w - z ∈ L.lattice := (periodTorusProjection_eq_iff L z w).mp hzw
    apply (periodTorusProjection_eq_iff L (conj z) (conj w)).mpr
    simpa only [map_sub] using certifiedPeriodPair_conj_mem hdiff
  let fT : PeriodTorus L → PeriodTorus L :=
    Quotient.lift (fun z => periodTorusProjection L (conj z)) fun z w h =>
      hcompat z w (Quotient.sound h)
  have hfT_cont : Continuous fT :=
    Continuous.quotient_lift ((periodTorusProjection_contMDiff L).continuous.comp Complex.continuous_conj) _
  have hfT_inv : Function.Involutive fT := fun q => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    change periodTorusProjection L (conj (conj z)) = periodTorusProjection L z
    rw [Complex.conj_conj]
  have hfT_zero (q : PeriodTorus L) : fT q = 0 ↔ q = 0 := by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    change periodTorusProjection L (conj z) = 0 ↔ periodTorusProjection L z = 0
    rw [periodTorusProjection_eq_zero, periodTorusProjection_eq_zero]
    exact ⟨fun h => by simpa only [Complex.conj_conj] using certifiedPeriodPair_conj_mem h,
      certifiedPeriodPair_conj_mem⟩
  exact
    { toFun := fun q => ⟨fT q.1, fun h => q.2 ((hfT_zero q.1).mp h)⟩
      invFun := fun q => ⟨fT q.1, fun h => q.2 ((hfT_zero q.1).mp h)⟩
      left_inv := fun q => Subtype.ext (hfT_inv q.1)
      right_inv := fun q => Subtype.ext (hfT_inv q.1)
      continuous_toFun := (hfT_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hfT_cont.comp continuous_subtype_val).subtype_mk _ }

private theorem paperX0_conj (q : PuncturedPeriodTorus certifiedPeriodPair) :
    paperX0 (puncturedCertifiedConj q) = rxHalfTurn (paperX0 q) := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep q.1
  have hzL : z ∉ certifiedPeriodPair.lattice := fun h =>
    q.2 (hz.symm.trans ((periodTorusProjection_eq_zero certifiedPeriodPair z).mpr h))
  have hczL : conj z ∉ certifiedPeriodPair.lattice := fun h =>
    hzL (by simpa only [Complex.conj_conj] using certifiedPeriodPair_conj_mem h)
  have hq : q = torusPoint z hzL := Subtype.ext hz.symm
  have hcq : puncturedCertifiedConj q = torusPoint (conj z) hczL := by
    apply Subtype.ext
    change (puncturedCertifiedConj q).1 = periodTorusProjection certifiedPeriodPair (conj z)
    rw [hq]
    rfl
  obtain ⟨_, _, _, _, _, _, hcover, _⟩ := theorem_1_5_part_1
  rw [hcq, hq]
  have h1 := hcover z hzL
  have h2 := hcover (conj z) hczL
  change paperX0 ⟨periodTorusProjection certifiedPeriodPair (conj z), _⟩ =
    rxHalfTurn (paperX0 ⟨periodTorusProjection certifiedPeriodPair z, _⟩)
  rw [h1, h2]
  have hrx (v : E3) : rxHalfTurn v = coordinateToEuclidean ![v 0, -v 1, -v 2] := rfl
  rw [hrx]
  have href := (scaled_model_reflections 1 hzL).1
  simpa only [scaledModelGlobal, one_smul] using href

/-- Every surface `M ∈ 𝓒` equipped with any unit normal `N` and its induced complex structure `S`
admits a biholomorphism `Ψ : 𝕋_{t₀} \ {0} ≃ₘ^ω (M, S)` such that `Ψ(q) = c • V (paperX0 q)` for
some positive scale `c > 0` and Euclidean isometry `V : E3 ≃ᵢ E3`. -/
theorem classC_biholomorphic_to_model {M : Set E3} (hM : InClassC M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (hNc : ContinuousOn N M) (hNu : ∀ x ∈ M, ‖N x‖ = 1) :
    letI := S
    letI := hS.1
    ∃ (c : ℝ) (_ : 0 < c) (V : E3 ≃ᵢ E3)
      (Ψ : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ M),
      ∀ q, (Ψ q : E3) = c • V (paperX0 q) := by
  let _ := S
  let _ := hS.1
  -- Obtain similarity `M = (fun x => c • W x) '' paperM0`
  have hsim : IsSimilar paperM0 M := classC_similar theorem_1_5_part_1.1 hM
  obtain ⟨c, W, hc, hMeq⟩ := hsim
  let A := W.toRealAffineIsometryEquiv
  let DV : E3 ≃ₗᵢ[ℝ] E3 := A.linearIsometryEquiv
  have hW_aff (x : E3) : W x = DV x + W 0 := by
    have h1 := A.map_vadd (0 : E3) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
    exact h1
  let B : E3 ≃ₜ E3 := W.toHomeomorph.trans (Homeomorph.smulOfNeZero c hc.ne')
  have hB_apply (x : E3) : B x = c • W x := rfl
  have hB_fderiv (x : E3) : HasFDerivAt (fun y : E3 => c • W y) (c • DV.toContinuousLinearMap) x := by
    have h1 : (fun y : E3 => c • W y) = fun y => c • DV y + c • W 0 := by
      funext y; rw [hW_aff, smul_add]
    rw [h1]
    exact ((DV.toContinuousLinearMap.hasFDerivAt).const_smul c).add_const (c • W 0)
  -- Obtain the faithful normal form for `paperM0`
  have hM0_scale : ((fun x : E3 => (1 : ℝ) • x) '' paperM0) = paperM0 := by
    ext x; simp
  have hmark := scaled_model_complex_marking_for 1 one_ne_zero
  rw [hM0_scale] at hmark
  obtain ⟨N₀, S₀, hN₀c, hN₀u, hS₀, X₀, hX₀, hX₀_hol, hX₀_ihol, _, _, _⟩ := hmark
  have hX₀_val (q : PuncturedPeriodTorus certifiedPeriodPair) : (X₀ q : E3) = paperX0 q := by
    simpa only [one_smul] using hX₀ q
  -- Positive conformal data of `paperX0` in every chart of `puncturedPeriodTorusOpen certifiedPeriodPair`
  have hX₀_conf : ∀ (q : puncturedPeriodTorusOpen certifiedPeriodPair) (z : ℂ),
      z ∈ (chartAt ℂ q).target →
      ∃ D₀ : ℂ →L[ℝ] E3,
        HasFDerivAt (fun w => paperX0 ((chartAt ℂ q).symm w)) D₀ z ∧
        D₀ 1 ≠ 0 ∧ ⟪D₀ 1, D₀ I⟫ = 0 ∧ ‖D₀ 1‖ = ‖D₀ I‖ ∧
        ∃ r : ℝ, 0 < r ∧ cross3 (D₀ 1) (D₀ I) = r • N₀ (paperX0 ((chartAt ℂ q).symm z)) := by
    let _ := S₀
    let _ := hS₀.1
    intro q z hz
    let cT := chartAt ℂ q
    let y₀ := cT.symm z
    let p₀ := X₀ y₀
    let cM := chartAt ℂ p₀
    have hy₀ : y₀ ∈ cT.source := cT.map_target hz
    have hp₀ : p₀ ∈ cM.source := mem_chart_source ℂ p₀
    let ψ : ℂ → ℂ := cM ∘ X₀ ∘ cT.symm
    have hψ_hol : ContDiffAt ℂ ω ψ z := by
      have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := q) z hz).contMDiffAt
        (cT.open_target.mem_nhds hz)
      have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω X₀ y₀ := hX₀_hol.contMDiffAt
      have h3 := (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := p₀) p₀ hp₀).contMDiffAt
        (cM.open_source.mem_nhds hp₀)
      exact (h3.comp z (h2.comp z h1)).contDiffAt
    have hψ_nz : deriv ψ z ≠ 0 := by
      let ψi : ℂ → ℂ := cT ∘ X₀.symm ∘ cM.symm
      have hψi_hol : ContDiffAt ℂ ω ψi (cM p₀) := by
        have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := p₀) (cM p₀)
          (cM.map_source hp₀)).contMDiffAt (cM.open_target.mem_nhds (cM.map_source hp₀))
        have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω X₀.symm (cM.symm (cM p₀)) := by
          rw [cM.left_inv hp₀]; exact hX₀_ihol.contMDiffAt
        have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω cT (X₀.symm (cM.symm (cM p₀))) := by
          rw [cM.left_inv hp₀]
          have hsym : X₀.symm p₀ = y₀ := X₀.symm_apply_apply (y₀ : PuncturedPeriodTorus certifiedPeriodPair)
          rw [hsym]
          exact (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := q) y₀ hy₀).contMDiffAt
            (cT.open_source.mem_nhds hy₀)
        exact (h3.comp (cM p₀) (h2.comp (cM p₀) h1)).contDiffAt
      have hcomp : ψi ∘ ψ =ᶠ[𝓝 z] id := by
        have hcont : ContinuousAt (fun w => X₀ (cT.symm w)) z :=
          X₀.continuous.continuousAt.comp (cT.continuousOn_symm.continuousAt (cT.open_target.mem_nhds hz))
        filter_upwards [cT.open_target.mem_nhds hz, hcont.eventually (cM.open_source.mem_nhds hp₀)] with w hw1 hw2
        change cT (X₀.symm (cM.symm (cM (X₀ (cT.symm w))))) = w
        have hsym : X₀.symm (X₀ (cT.symm w)) = cT.symm w :=
          X₀.symm_apply_apply (cT.symm w : PuncturedPeriodTorus certifiedPeriodPair)
        rw [cM.left_inv hw2, hsym, cT.right_inv hw1]
      have hd := hcomp.deriv_eq
      rw [deriv_comp z (hψi_hol.differentiableAt (by simp)) (hψ_hol.differentiableAt (by simp)),
        deriv_id z] at hd
      intro h0
      rw [h0, mul_zero] at hd
      exact zero_ne_one hd
    obtain ⟨D_M, hD_M, hDM1, hDMo, hDMl, r, hr, hDMcr⟩ :=
      hS₀.2 cM (chart_mem_atlas ℂ p₀) (cM p₀) (cM.map_source hp₀)
    let a : ℂ := deriv ψ z
    have hψ_fderiv : HasFDerivAt ψ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) z := by
      have hs := (hψ_hol.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      exact hs
    have hev : (fun w => paperX0 (cT.symm w)) =ᶠ[𝓝 z] ((fun t => (cM.symm t : E3)) ∘ ψ) := by
      have hcont : ContinuousAt (fun w => X₀ (cT.symm w)) z :=
        X₀.continuous.continuousAt.comp (cT.continuousOn_symm.continuousAt (cT.open_target.mem_nhds hz))
      filter_upwards [hcont.eventually (cM.open_source.mem_nhds hp₀)] with w hw
      change paperX0 (cT.symm w) = (cM.symm (cM (X₀ (cT.symm w))) : E3)
      rw [cM.left_inv hw]
      exact (hX₀_val (cT.symm w)).symm
    let D₀ : ℂ →L[ℝ] E3 := D_M.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ)
    have hD₀ : HasFDerivAt (fun w => paperX0 (cT.symm w)) D₀ z :=
      (hD_M.comp z hψ_fderiv).congr_of_eventuallyEq hev
    have hD₀_apply (v : ℂ) : D₀ v = D_M (v * a) := rfl
    have hD₀1 : D₀ 1 = a.re • D_M 1 + a.im • D_M I := by
      rw [hD₀_apply, one_mul, paper_real_linear_complex_expansion D_M a]
    have hD₀I : D₀ I = (-a.im) • D_M 1 + a.re • D_M I := by
      rw [hD₀_apply, paper_real_linear_complex_expansion D_M (I * a)]
      simp only [Complex.I_mul_re, Complex.I_mul_im]
    have ha_sq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψ_nz)
    have hDMo' : ⟪D_M I, D_M 1⟫ = 0 := (real_inner_comm (D_M 1) (D_M I)).trans hDMo
    have hnorm1 : ‖D₀ 1‖ ^ 2 = ‖a‖ ^ 2 * ‖D_M 1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hD₀1, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hDMo, hDMo',
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hDMl]
      linear_combination ‖D_M 1‖ ^ 2 * ha_sq
    have hnormI : ‖D₀ I‖ ^ 2 = ‖a‖ ^ 2 * ‖D_M 1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hD₀I, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hDMo, hDMo',
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hDMl]
      linear_combination ‖D_M 1‖ ^ 2 * ha_sq
    refine ⟨D₀, hD₀, ?_, ?_, ?_, ‖a‖ ^ 2 * r, mul_pos ha_pos hr, ?_⟩
    · intro h0
      have : ‖D₀ 1‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [hnorm1] at this
      exact mul_ne_zero ha_pos.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hDM1)) this
    · rw [hD₀1, hD₀I, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hDMo, hDMo',
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hDMl]
      ring
    · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm1.trans hnormI.symm)
    · have hcross_eq : cross3 (D₀ 1) (D₀ I) = (a.re ^ 2 + a.im ^ 2) • cross3 (D_M 1) (D_M I) := by
        rw [hD₀1, hD₀I]
        exact cross3_bilinear_det a.re a.im (D_M 1) (D_M I)
      rw [hcross_eq, ha_sq, hDMcr, smul_smul]
      congr 1
      rw [cM.left_inv hp₀]
      exact congrArg N₀ (hX₀_val y₀)
  -- Define transported unit normal `N₁` on `M`
  let ε : ℝ := paperRotationDeterminant DV
  have hε_sq : ε ^ 2 = 1 := by
    dsimp only [ε]
    rcases paperRotationDeterminant_eq_one_or_neg_one DV with h | h <;> rw [h] <;> norm_num
  have hε_abs : |ε| = 1 := by
    dsimp only [ε]
    rcases paperRotationDeterminant_eq_one_or_neg_one DV with h | h <;> rw [h] <;> norm_num
  let N₁ : E3 → E3 := fun y => ε • DV (N₀ (B.symm y))
  have hN₁_geom : IsGeometricUnitNormalField M N₁ := by
    have hM0_pre : MapsTo B.symm M paperM0 := by
      rintro y hy
      rw [hMeq] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      change B.symm (B x) ∈ paperM0
      rwa [B.symm_apply_apply]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hN₀c.comp B.symm.continuous.continuousOn hM0_pre
      exact ((DV.continuous.const_smul ε).comp_continuousOn h1)
    · intro y hy
      change ‖ε • DV (N₀ (B.symm y))‖ = 1
      rw [norm_smul, Real.norm_eq_abs, hε_abs, one_mul, DV.norm_map, hN₀u _ (hM0_pre hy)]
    · intro X z D hDX hXin v
      have hBsymm_eq (y : E3) : B.symm y = W.symm (c⁻¹ • y) := rfl
      have hBsymm_fderiv (y : E3) :
          HasFDerivAt B.symm (c⁻¹ • DV.symm.toContinuousLinearMap) y := by
        have h1 : ∀ y : E3, B.symm y = c⁻¹ • DV.symm y + W.symm 0 := by
          intro y
          have hW0 : W.symm (c⁻¹ • y) = DV.symm (c⁻¹ • y) + W.symm 0 := by
            have hA := W.symm.toRealAffineIsometryEquiv.map_vadd (0 : E3) (c⁻¹ • y)
            rw [vadd_eq_add, add_zero, vadd_eq_add] at hA
            have hlin : W.symm.toRealAffineIsometryEquiv.linearIsometryEquiv = DV.symm := by
              refine LinearIsometryEquiv.ext fun u => ?_
              apply DV.injective
              have h2 := A.map_vadd (W.symm 0) (W.symm.toRealAffineIsometryEquiv.linearIsometryEquiv u)
              have h3 := W.symm.toRealAffineIsometryEquiv.map_vadd (0 : E3) u
              rw [vadd_eq_add, add_zero, vadd_eq_add] at h3
              change W.symm u = W.symm.toRealAffineIsometryEquiv.linearIsometryEquiv u + W.symm 0 at h3
              rw [vadd_eq_add, vadd_eq_add] at h2
              have h4 : W (W.symm u) = u := W.apply_symm_apply u
              have h5 : W (W.symm 0) = 0 := W.apply_symm_apply 0
              change W (W.symm.toRealAffineIsometryEquiv.linearIsometryEquiv u + W.symm 0) =
                DV (W.symm.toRealAffineIsometryEquiv.linearIsometryEquiv u) + W (W.symm 0) at h2
              rw [← h3, h4, h5, add_zero] at h2
              rw [← h2, DV.apply_symm_apply]
            rwa [hlin] at hA
          rw [hBsymm_eq, hW0, map_smul]
        have hf : (B.symm : E3 → E3) = fun y => c⁻¹ • DV.symm y + W.symm 0 := funext h1
        rw [hf]
        exact ((DV.symm.toContinuousLinearMap.hasFDerivAt).const_smul c⁻¹).add_const (W.symm 0)
      have hcomp := (hBsymm_fderiv (X z)).comp z hDX
      have hgn0 := geometricUnitNormal_of_induced theorem_1_5_part_1.1.1 hS₀ hN₀c hN₀u
      have hperp := hgn0.perpendicular (B.symm ∘ X) z _ hcomp
        (hXin.mono fun w hw => hM0_pre hw) v
      change ⟪c⁻¹ • DV.symm (D v), N₀ (B.symm (X z))⟫ = 0 at hperp
      rw [real_inner_smul_left] at hperp
      have h0 : ⟪DV.symm (D v), N₀ (B.symm (X z))⟫ = 0 :=
        (mul_eq_zero.mp hperp).resolve_left (inv_ne_zero hc.ne')
      change ⟪D v, ε • DV (N₀ (B.symm (X z)))⟫ = 0
      rw [real_inner_smul_right]
      have hinner : ⟪D v, DV (N₀ (B.symm (X z)))⟫ = ⟪DV.symm (D v), N₀ (B.symm (X z))⟫ := by
        simpa only [DV.apply_symm_apply] using
          DV.inner_map_map (DV.symm (D v)) (N₀ (B.symm (X z)))
      rw [hinner, h0, mul_zero]
  -- Compare `N₁` with `N` on `M`
  rcases geometric_unit_normal_global_sign hM.1 hS hNc hNu hN₁_geom with hNpos | hNneg
  · -- Case 1: `N₁ = N` on `M`, so `q ↦ c • W (paperX0 q)` is already positively oriented!
    let Φ₁ : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₜ M :=
      X₀.trans ((B.image paperM0).trans (Homeomorph.setCongr hMeq.symm))
    have hΦ₁_val (q : puncturedPeriodTorusOpen certifiedPeriodPair) :
        (Φ₁ q : E3) = c • W (paperX0 q) := by
      change B (X₀ q : E3) = c • W (paperX0 q)
      rw [hX₀_val q]
      rfl
    have hΦ₁_conf : ∀ (q : puncturedPeriodTorusOpen certifiedPeriodPair) (z : ℂ),
        z ∈ (chartAt ℂ q).target →
        ∃ D : ℂ →L[ℝ] E3,
          HasFDerivAt (fun w => (Φ₁ ((chartAt ℂ q).symm w) : E3)) D z ∧
          D 1 ≠ 0 ∧ ⟪D 1, D I⟫ = 0 ∧ ‖D 1‖ = ‖D I‖ ∧
          ∃ r : ℝ, 0 < r ∧ cross3 (D 1) (D I) = r • N (Φ₁ ((chartAt ℂ q).symm z)) := by
      intro q z hz
      obtain ⟨D₀, hD₀, hD₀ne, hD₀o, hD₀l, r, hr, hD₀cr⟩ := hX₀_conf q z hz
      let D : ℂ →L[ℝ] E3 := (c • DV.toContinuousLinearMap).comp D₀
      have hD : HasFDerivAt (fun w => (Φ₁ ((chartAt ℂ q).symm w) : E3)) D z := by
        have hf : (fun w => (Φ₁ ((chartAt ℂ q).symm w) : E3)) =
            (fun y => c • W y) ∘ (fun w => paperX0 ((chartAt ℂ q).symm w)) := by
          funext w; exact hΦ₁_val _
        rw [hf]
        exact (hB_fderiv _).comp z hD₀
      refine ⟨D, hD, ?_, ?_, ?_, c ^ 2 * r, mul_pos (sq_pos_of_ne_zero hc.ne') hr, ?_⟩
      · intro h0
        apply hD₀ne
        apply DV.injective
        rw [map_zero]
        exact (smul_eq_zero.mp h0).resolve_left hc.ne'
      · change ⟪c • DV (D₀ 1), c • DV (D₀ I)⟫ = 0
        rw [real_inner_smul_left, real_inner_smul_right, DV.inner_map_map, hD₀o, mul_zero, mul_zero]
      · change ‖c • DV (D₀ 1)‖ = ‖c • DV (D₀ I)‖
        rw [norm_smul, norm_smul, DV.norm_map, DV.norm_map, hD₀l]
      · change cross3 (c • DV (D₀ 1)) (c • DV (D₀ I)) = (c ^ 2 * r) • N (Φ₁ ((chartAt ℂ q).symm z))
        rw [cross3_smul_left, cross3_smul_right, linearIsometry_cross_det, hD₀cr,
          map_smul, smul_smul, smul_smul, smul_smul]
        rw [← hNpos _ (Φ₁ ((chartAt ℂ q).symm z)).2]
        have hBsymm : B.symm (Φ₁ ((chartAt ℂ q).symm z) : E3) = paperX0 ((chartAt ℂ q).symm z) := by
          rw [hΦ₁_val]; exact B.symm_apply_apply _
        dsimp only [N₁, ε]
        rw [hBsymm, smul_smul]
        congr 1
        ring
    obtain ⟨hhol, hihol⟩ := conformal_orientation_homeomorph_biholomorphic hM.1 hS hNc hNu Φ₁ hΦ₁_conf
    exact ⟨c, hc, W, biholomorphOfHomeomorph Φ₁ hhol hihol, hΦ₁_val⟩
  · -- Case 2: `N₁ = -N` on `M`; compose with `rxHalfTurn` (`paperX0 ∘ conj = rxHalfTurn ∘ paperX0`)!
    let V : E3 ≃ᵢ E3 := rxHalfTurn.toIsometryEquiv.trans W
    let Φ₁ : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₜ M :=
      X₀.trans ((B.image paperM0).trans (Homeomorph.setCongr hMeq.symm))
    let Φ₂ : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₜ M :=
      puncturedCertifiedConj.trans Φ₁
    have hΦ₂_val (q : puncturedPeriodTorusOpen certifiedPeriodPair) :
        (Φ₂ q : E3) = c • V (paperX0 q) := by
      change B (X₀ (puncturedCertifiedConj q) : E3) = c • W (rxHalfTurn (paperX0 q))
      rw [hX₀_val]
      exact congrArg B (paperX0_conj (q : PuncturedPeriodTorus certifiedPeriodPair))
    -- Prove `rxHalfTurn (N₀ (paperX0 q)) = - N₀ (rxHalfTurn (paperX0 q))` from `paperX0 ∘ conj = rxHalfTurn ∘ paperX0`
    have hN₀_rx (q : puncturedPeriodTorusOpen certifiedPeriodPair) :
        rxHalfTurn (N₀ (paperX0 q)) = -N₀ (rxHalfTurn (paperX0 q)) := by
      obtain ⟨z, hz⟩ := Quotient.exists_rep q.1
      have hzL : z ∉ certifiedPeriodPair.lattice := fun h =>
        q.2 (hz.symm.trans ((periodTorusProjection_eq_zero certifiedPeriodPair z).mpr h))
      have hczL : conj z ∉ certifiedPeriodPair.lattice := fun h =>
        hzL (by simpa only [Complex.conj_conj] using certifiedPeriodPair_conj_mem h)
      have hq : q = torusPoint z hzL := Subtype.ext hz.symm
      have hcq : puncturedCertifiedConj q = torusPoint (conj z) hczL := by
        apply Subtype.ext
        change (puncturedCertifiedConj q).1 = periodTorusProjection certifiedPeriodPair (conj z)
        rw [hq]; rfl
      -- Differentiate `scaledModelGlobal 1 (conj w) = rxHalfTurn (scaledModelGlobal 1 w)`
      have hcov (w : ℂ) (hw : w ∉ certifiedPeriodPair.lattice) :
          (X₀ (torusPoint w hw) : E3) = scaledModelGlobal 1 w := by
        obtain ⟨_, _, _, _, _, _, hcover, _⟩ := theorem_1_5_part_1
        rw [hX₀_val]
        change paperX0 ⟨periodTorusProjection certifiedPeriodPair w, _⟩ = scaledModelGlobal 1 w
        rw [hcover w hw]
        simp [scaledModelGlobal]
      have hcr1 := paper_biholomorphic_cover_tangent theorem_1_5_part_1.1.1 hS₀ hN₀c hN₀u
        X₀ hX₀_hol hX₀_ihol (scaledModelGlobal 1) hcov
      have hdiff_z : DifferentiableAt ℝ (scaledModelGlobal 1) z := by
        obtain ⟨_, _, _, _, han, _, _, _⟩ := theorem_1_5_part_1
        have h1 := (han z hzL).differentiableAt
        have h2 : scaledModelGlobal 1 = coordinateToEuclidean ∘ X0global := by
          funext w; simp [scaledModelGlobal]
        rw [h2]
        exact coordinateToEuclidean.differentiableAt.comp z h1
      have hdiff_cz : DifferentiableAt ℝ (scaledModelGlobal 1) (conj z) := by
        obtain ⟨_, _, _, _, han, _, _, _⟩ := theorem_1_5_part_1
        have h1 := (han (conj z) hczL).differentiableAt
        have h2 : scaledModelGlobal 1 = coordinateToEuclidean ∘ X0global := by
          funext w; simp [scaledModelGlobal]
        rw [h2]
        exact coordinateToEuclidean.differentiableAt.comp (conj z) h1
      have hOpenL : IsOpen (certifiedPeriodPair.lattice : Set ℂ)ᶜ :=
        certifiedPeriodPair.isClosed_lattice.isOpen_compl
      have href_ev : (scaledModelGlobal 1 ∘ conjCLE) =ᶠ[𝓝 z]
          (rxHalfTurn.toContinuousLinearMap ∘ scaledModelGlobal 1) := by
        filter_upwards [hOpenL.mem_nhds hzL] with w hw
        exact (scaled_model_reflections 1 hw).1
      have hfderiv_eq : (fderiv ℝ (scaledModelGlobal 1) (conj z)).comp conjCLE.toContinuousLinearMap =
          rxHalfTurn.toContinuousLinearMap.comp (fderiv ℝ (scaledModelGlobal 1) z) := by
        have hL := hdiff_cz.hasFDerivAt.comp z conjCLE.hasFDerivAt
        have hR := rxHalfTurn.toContinuousLinearMap.hasFDerivAt.comp z hdiff_z.hasFDerivAt
        exact hL.unique (hR.congr_of_eventuallyEq href_ev)
      have hu_eq : fderiv ℝ (scaledModelGlobal 1) (conj z) 1 =
          rxHalfTurn (fderiv ℝ (scaledModelGlobal 1) z 1) := by
        have h := congrArg (fun f : ℂ →L[ℝ] E3 => f 1) hfderiv_eq
        change fderiv ℝ (scaledModelGlobal 1) (conj z) (conjCLE 1) =
          rxHalfTurn (fderiv ℝ (scaledModelGlobal 1) z 1) at h
        have h1 : conjCLE 1 = (1 : ℂ) := by simp
        rwa [h1] at h
      have hv_eq : -fderiv ℝ (scaledModelGlobal 1) (conj z) I =
          rxHalfTurn (fderiv ℝ (scaledModelGlobal 1) z I) := by
        have h := congrArg (fun f : ℂ →L[ℝ] E3 => f I) hfderiv_eq
        change fderiv ℝ (scaledModelGlobal 1) (conj z) (conjCLE I) =
          rxHalfTurn (fderiv ℝ (scaledModelGlobal 1) z I) at h
        have hI : conjCLE I = -I := Complex.conj_I
        rwa [hI, map_neg] at h
      -- From `hcr1` at `z` and `conj z`, `cross3 (N₀ (X z)) (∂_x X) = ∂_y X` and `∂_x X ≠ 0`
      have h1z := hcr1 z hzL 1
      have h1cz := hcr1 (conj z) hczL 1
      rw [mul_one] at h1z h1cz
      have hIz := hcr1 z hzL I
      have hIcz := hcr1 (conj z) hczL I
      rw [Complex.I_mul_I] at hIz hIcz
      have hnz : fderiv ℝ (scaledModelGlobal 1) z 1 ≠ 0 := by
        obtain ⟨_, _, _, _, _, hinj, _, _⟩ := theorem_1_5_part_1
        have h2 : scaledModelGlobal 1 = coordinateToEuclidean ∘ X0global := by
          funext w; simp [scaledModelGlobal]
        rw [h2]
        have hc := coordinateToEuclidean.hasFDerivAt.comp z
          ((theorem_1_5_part_1.2.2.2.2.1 z hzL).differentiableAt.hasFDerivAt)
        rw [hc.fderiv]
        intro h0
        have h0' : fderiv ℝ X0global z 1 = 0 := congrArg WithLp.ofLp h0
        exact one_ne_zero (hinj z hzL (h0'.trans (map_zero _).symm))
      -- Compute `cross3 (∂_x X(z)) (∂_y X(z)) = ‖∂_x X(z)‖² • N₀ (X z)`
      have hcross_formula (w : ℂ) (hw : w ∉ certifiedPeriodPair.lattice) :
          cross3 (fderiv ℝ (scaledModelGlobal 1) w 1) (fderiv ℝ (scaledModelGlobal 1) w I) =
            ‖fderiv ℝ (scaledModelGlobal 1) w 1‖ ^ 2 • N₀ (scaledModelGlobal 1 w) := by
        have hN_perp : ⟪fderiv ℝ (scaledModelGlobal 1) w 1, N₀ (scaledModelGlobal 1 w)⟫ = 0 := by
          have hgn := geometricUnitNormal_of_induced theorem_1_5_part_1.1.1 hS₀ hN₀c hN₀u
          have hdiff_w : DifferentiableAt ℝ (scaledModelGlobal 1) w := by
            have h2 : scaledModelGlobal 1 = coordinateToEuclidean ∘ X0global := by
              funext t; simp [scaledModelGlobal]
            rw [h2]
            exact coordinateToEuclidean.differentiableAt.comp w
              ((theorem_1_5_part_1.2.2.2.2.1 w hw).differentiableAt)
          refine hgn.perpendicular (scaledModelGlobal 1) w _ hdiff_w.hasFDerivAt ?_ 1
          filter_upwards [hOpenL.mem_nhds hw] with t ht
          rw [← hcov t ht]
          exact (X₀ (torusPoint t ht)).2
        have hcrw : cross3 (N₀ (scaledModelGlobal 1 w)) (fderiv ℝ (scaledModelGlobal 1) w 1) =
            fderiv ℝ (scaledModelGlobal 1) w I := by
          simpa only [mul_one] using hcr1 w hw 1
        rw [← hcrw, cross3_triple_right, hN_perp, zero_smul, sub_zero]
      have hcr_z := hcross_formula z hzL
      have hcr_cz := hcross_formula (conj z) hczL
      have hnorm_eq : ‖fderiv ℝ (scaledModelGlobal 1) (conj z) 1‖ =
          ‖fderiv ℝ (scaledModelGlobal 1) z 1‖ := by
        rw [hu_eq, rxHalfTurn.norm_map]
      have hcross_rel : rxHalfTurn (cross3 (fderiv ℝ (scaledModelGlobal 1) z 1)
            (fderiv ℝ (scaledModelGlobal 1) z I)) =
          -cross3 (fderiv ℝ (scaledModelGlobal 1) (conj z) 1)
            (fderiv ℝ (scaledModelGlobal 1) (conj z) I) := by
        rw [← rxHalfTurn_cross, ← hu_eq, ← hv_eq]
        simpa only [neg_one_smul] using cross3_smul_right (-1)
          (fderiv ℝ (scaledModelGlobal 1) (conj z) 1) (fderiv ℝ (scaledModelGlobal 1) (conj z) I)
      rw [hcr_z, hcr_cz, hnorm_eq, map_smul, ← smul_neg] at hcross_rel
      have hpos_sq : ‖fderiv ℝ (scaledModelGlobal 1) z 1‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz)
      have hN_eq : rxHalfTurn (N₀ (scaledModelGlobal 1 z)) = -N₀ (scaledModelGlobal 1 (conj z)) :=
        smul_right_injective E3 hpos_sq hcross_rel
      have hsc_z : scaledModelGlobal 1 z = paperX0 q := by
        rw [hq, ← hcov z hzL, hX₀_val]
      have hsc_cz : scaledModelGlobal 1 (conj z) = rxHalfTurn (paperX0 q) := by
        rw [← paperX0_conj (q : PuncturedPeriodTorus certifiedPeriodPair), hcq, ← hcov (conj z) hczL, hX₀_val]
      rwa [hsc_z, hsc_cz] at hN_eq
    have hΦ₂_conf : ∀ (q : puncturedPeriodTorusOpen certifiedPeriodPair) (z : ℂ),
        z ∈ (chartAt ℂ q).target →
        ∃ D : ℂ →L[ℝ] E3,
          HasFDerivAt (fun w => (Φ₂ ((chartAt ℂ q).symm w) : E3)) D z ∧
          D 1 ≠ 0 ∧ ⟪D 1, D I⟫ = 0 ∧ ‖D 1‖ = ‖D I‖ ∧
          ∃ r : ℝ, 0 < r ∧ cross3 (D 1) (D I) = r • N (Φ₂ ((chartAt ℂ q).symm z)) := by
      intro q z hz
      obtain ⟨D₀, hD₀, hD₀ne, hD₀o, hD₀l, r, hr, hD₀cr⟩ := hX₀_conf q z hz
      let D : ℂ →L[ℝ] E3 := (c • DV.toContinuousLinearMap).comp (rxHalfTurn.toContinuousLinearMap.comp D₀)
      have hD : HasFDerivAt (fun w => (Φ₂ ((chartAt ℂ q).symm w) : E3)) D z := by
        have hf : (fun w => (Φ₂ ((chartAt ℂ q).symm w) : E3)) =
            (fun y => c • W y) ∘ (rxHalfTurn.toContinuousLinearMap ∘ fun w => paperX0 ((chartAt ℂ q).symm w)) := by
          funext w; exact hΦ₂_val _
        rw [hf]
        exact (hB_fderiv _).comp z (rxHalfTurn.toContinuousLinearMap.hasFDerivAt.comp z hD₀)
      refine ⟨D, hD, ?_, ?_, ?_, c ^ 2 * r, mul_pos (sq_pos_of_ne_zero hc.ne') hr, ?_⟩
      · intro h0
        apply hD₀ne
        apply rxHalfTurn.injective
        apply DV.injective
        rw [map_zero, map_zero]
        exact (smul_eq_zero.mp h0).resolve_left hc.ne'
      · change ⟪c • DV (rxHalfTurn (D₀ 1)), c • DV (rxHalfTurn (D₀ I))⟫ = 0
        rw [real_inner_smul_left, real_inner_smul_right, DV.inner_map_map, rxHalfTurn.inner_map_map,
          hD₀o, mul_zero, mul_zero]
      · change ‖c • DV (rxHalfTurn (D₀ 1))‖ = ‖c • DV (rxHalfTurn (D₀ I))‖
        rw [norm_smul, norm_smul, DV.norm_map, DV.norm_map, rxHalfTurn.norm_map, rxHalfTurn.norm_map, hD₀l]
      · change cross3 (c • DV (rxHalfTurn (D₀ 1))) (c • DV (rxHalfTurn (D₀ I))) =
          (c ^ 2 * r) • N (Φ₂ ((chartAt ℂ q).symm z))
        rw [cross3_smul_left, cross3_smul_right, linearIsometry_cross_det, rxHalfTurn_cross,
          hD₀cr, map_smul, map_smul, hN₀_rx, map_neg, smul_neg, smul_neg, smul_neg]
        have hN_eq : N (Φ₂ ((chartAt ℂ q).symm z)) = -N₁ (Φ₂ ((chartAt ℂ q).symm z)) := by
          rw [hNneg _ (Φ₂ ((chartAt ℂ q).symm z)).2, neg_neg]
        rw [hN_eq]
        have hBsymm : B.symm (Φ₂ ((chartAt ℂ q).symm z) : E3) =
            rxHalfTurn (paperX0 ((chartAt ℂ q).symm z)) := by
          rw [hΦ₂_val]
          exact B.symm_apply_apply _
        dsimp only [N₁, ε]
        rw [hBsymm, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 2
        ring
    obtain ⟨hhol, hihol⟩ := conformal_orientation_homeomorph_biholomorphic hM.1 hS hNc hNu Φ₂ hΦ₂_conf
    exact ⟨c, hc, V, biholomorphOfHomeomorph Φ₂ hhol hihol, hΦ₂_val⟩

/-- On the punctured certified torus `𝕋_{t₀} \ {0}`, the model map `q ↦ WithLp.ofLp (paperX0 q)` is
a conformal immersion whose canonical induced spin structure is smoothly isomorphic to the
restriction of the odd-integer (`m = 1`, Arf-even) multiplier spin structure `𝓢₁`. -/
theorem model_paperX0_inducedSpin_isomorphic_multiplier :
    let X₀_map : (puncturedPeriodTorusOpen certifiedPeriodPair) → Fin 3 → ℝ :=
      fun q => WithLp.ofLp (paperX0 q)
    ∃ hX₀_conf : IsConformalSurfaceImmersion X₀_map,
      SurfaceSpinIsomorphic
        (InducedSpinFiber X₀_map hX₀_conf)
        (OpenSubsetSpinFiber (puncturedPeriodTorusOpen certifiedPeriodPair)
          (analyticMultiplierBundleCore certifiedPeriodPair
            (latticeSpinParity certifiedPeriodPair 1)).Fiber)
        (inducedSpinSquare X₀_map hX₀_conf)
        (openSubsetSpinSquare (puncturedPeriodTorusOpen certifiedPeriodPair)
          (analyticMultiplierBundleCore certifiedPeriodPair
            (latticeSpinParity certifiedPeriodPair 1)).Fiber
          (multiplierSpinCotangentMap certifiedPeriodPair
            (latticeSpinParity certifiedPeriodPair 1))) := by
  intro X₀_map
  have hM0_scale : ((fun x : E3 => (1 : ℝ) • x) '' paperM0) = paperM0 := by ext x; simp
  have hmark := scaled_model_complex_marking_for 1 one_ne_zero
  rw [hM0_scale] at hmark
  obtain ⟨N₀, S₀, hN₀c, hN₀u, hS₀, X₀, hX₀, hX₀_hol, hX₀_ihol, _, hG, _⟩ := hmark
  let _ := S₀
  let _ := hS₀.1
  have hX₀_val (q : PuncturedPeriodTorus certifiedPeriodPair) : (X₀ q : E3) = paperX0 q := by
    simpa only [one_smul] using hX₀ q
  let hX₀_bihol : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ paperM0 :=
    biholomorphOfHomeomorph X₀ hX₀_hol hX₀_ihol
  have hιM0 : IsConformalSurfaceImmersion (fun x : paperM0 => WithLp.ofLp (x : E3)) :=
    isConformalSurfaceImmersion_of_isComplexStructureOf theorem_1_5_part_1.1.1 hS₀ hN₀c hN₀u
  have hX₀_eq : (fun x : paperM0 => WithLp.ofLp (x : E3)) ∘ hX₀_bihol = X₀_map := by
    funext q
    change WithLp.ofLp (X₀ q : E3) = WithLp.ofLp (paperX0 q)
    rw [hX₀_val q]
  have hX₀_conf : IsConformalSurfaceImmersion X₀_map := by
    rw [← hX₀_eq]
    exact conformalSurfaceImmersion_comp_biholomorphic hX₀_bihol hιM0
  refine ⟨hX₀_conf, ?_⟩
  -- Invoke `paper_geometric_integer_spin_exists` with `m = 1` on `paperM0`
  let ht0 := certifiedClosedParameters.height_pos
  let ha0 := certifiedClosedParameters.abscissa_mem
  have hcover : ∀ z (hz : z ∉ certifiedPeriodPair.lattice),
      WithLp.ofLp (X₀ (torusPoint z hz) : E3) = X0global z := by
    intro z hz
    rw [hX₀_val (torusPoint z hz)]
    have h1 := theorem_1_5_part_1.2.2.2.2.2.2.1 z hz
    change WithLp.ofLp (paperX0 ⟨periodTorusProjection certifiedPeriodPair z, _⟩) = X0global z
    rw [h1]
    rfl
  have hneg : ∀ z ∉ certifiedPeriodPair.lattice,
      X0global (-z) = ![-X0global z 0, X0global z 1, -X0global z 2] := fun z hz =>
    (X0global_three_reflections hz).2.2
  have hconj : ∀ z ∉ certifiedPeriodPair.lattice,
      X0global (conj z) = ![X0global z 0, -X0global z 1, -X0global z 2] := fun z hz =>
    (X0global_three_reflections hz).1
  have hheight : ∀ z ∉ certifiedPeriodPair.lattice, ∀ v : ℂ,
      paperHeightDifferentialAmbient (N₀ (coordinateToEuclidean (X0global z)))
        (fderiv ℝ (coordinateToEuclidean ∘ X0global) z v) =
      I * ((1 : ℝ) : ℂ) * (certifiedPeriodPair.weierstrassP z -
        (((Real.pi / t0 : ℝ) : ℂ) - thetaZeta t0 1)) * v := by
    intro z hz v
    let X₀_sc : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ ((fun x : E3 => (1 : ℝ) • x) '' paperM0) :=
      X₀.trans (Homeomorph.setCongr hM0_scale.symm)
    have hN₀c_sc : ContinuousOn N₀ ((fun x : E3 => (1 : ℝ) • x) '' paperM0) := by rwa [hM0_scale]
    have hN₀u_sc : ∀ x ∈ ((fun x : E3 => (1 : ℝ) • x) '' paperM0), ‖N₀ x‖ = 1 := by rwa [hM0_scale]
    have hX₀_sc : ∀ q, (X₀_sc q : E3) = (1 : ℝ) • paperX0 q := fun q => by
      change (X₀ q : E3) = (1 : ℝ) • paperX0 q
      rw [hX₀_val q, one_smul]
    have hG_sc : ∀ z (hz : z ∉ certifiedPeriodPair.lattice),
        (z + a0 ∉ certifiedPeriodPair.lattice → stereoGauss (N₀ (X₀_sc (torusPoint z hz) : E3)) = g1 z) ∧
        (z + a0 ∈ certifiedPeriodPair.lattice → N₀ (X₀_sc (torusPoint z hz) : E3) = e3) := hG
    have h1 := marked_model_height_pullback (κ := 1) one_ne_zero N₀ X₀_sc hN₀c_sc hN₀u_sc hX₀_sc hG_sc z hz v
    have h2 : (X₀_sc (torusPoint z hz) : E3) = coordinateToEuclidean (X0global z) := by
      change (X₀ (torusPoint z hz) : E3) = coordinateToEuclidean (X0global z)
      rw [hX₀_val (torusPoint z hz)]
      exact theorem_1_5_part_1.2.2.2.2.2.2.1 z hz
    have h3 : (fun w => (1 : ℝ) • coordinateToEuclidean (X0global w)) =
        coordinateToEuclidean ∘ X0global := by
      funext w; simp
    rw [h2, h3] at h1
    simpa only [dh0, Complex.ofReal_one, one_mul, mul_one] using h1
  have hroot : certifiedPeriodPair.weierstrassP (a0 : ℂ) =
      ((Real.pi / t0 : ℝ) : ℂ) - thetaZeta t0 1 := model_vertical_root_literal
  have hgauss : ∀ z ∉ gaussLogPoleSet certifiedPeriodPair a0,
      stereoGauss (N₀ (coordinateToEuclidean (X0global z))) = thetaGauss t0 a0 1 z := by
    intro z hz
    have h1 := (not_mem_gaussLogPoleSet certifiedPeriodPair a0 z).mp hz
    have h2 := (hG z h1.1).1 h1.2.2
    have h3 : (X₀ (torusPoint z h1.1) : E3) = coordinateToEuclidean (X0global z) := by
      rw [hX₀_val (torusPoint z h1.1)]
      exact theorem_1_5_part_1.2.2.2.2.2.2.1 z h1.1
    rw [h3] at h2
    exact h2
  obtain ⟨C, _, _, hlift_plane⟩ :=
    paper_geometric_integer_spin_exists theorem_1_5_part_1.1.1 hS₀ hN₀c hN₀u
      ht0 ha0 one_ne_zero 1 X₀ hX₀_hol hX₀_ihol X0global
      hcover hneg hconj hheight hroot hgauss
  -- Apply `paper_definition_8_1_part_6_unique` to the smooth global spinor pair `paperPuncturedSpinorPair`
  let L := certifiedPeriodPair
  let χ := latticeSpinParity L 1
  have hsq_mult : IsSurfaceSpinSquare
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber
        (multiplierSpinCotangentMap L χ)) :=
    openSubsetSpinSquare_isSurfaceSpinSquare (puncturedPeriodTorusOpen L)
      (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ)
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ)
  let T : Fin 2 → ∀ q : puncturedPeriodTorusOpen L,
      OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber q :=
    paperPuncturedSpinorPair ht0 a0 1 C
  have hT_sm (i : Fin 2) : ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun q : puncturedPeriodTorusOpen L =>
        (⟨q, T i q⟩ : Bundle.TotalSpace ℂ
          (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber))) :=
    paperPuncturedSpinorPair_smooth ht0 a0 1 C i
  refine paper_definition_8_1_part_6_unique hX₀_conf
    (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
    (openSubsetSpinSquare (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ))
    hsq_mult T hT_sm (fun q => ?_)
  obtain ⟨z, hz⟩ := Quotient.exists_rep q.1
  have hzL : z ∉ L.lattice := fun h =>
    q.2 (hz.symm.trans ((periodTorusProjection_eq_zero L z).mpr h))
  let q0 : puncturedPeriodTorusOpen L :=
    ⟨periodTorusProjection L z, fun h => hzL ((periodTorusProjection_eq_zero L z).mp h)⟩
  have hq : q = q0 := Subtype.ext hz.symm
  rw [hq]
  funext j
  have hOpenL : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  let π_open : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) → puncturedPeriodTorusOpen L :=
    fun w => ⟨periodTorusProjection L w.1, fun h => w.2 ((periodTorusProjection_eq_zero L w.1).mp h)⟩
  have hπ_hol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π_open := by
    have hcomp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
        (fun w : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) => (π_open w).1) :=
      (periodTorusProjection_contMDiff L).comp (contMDiff_subtype_val (U := ⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩))
    intro w
    rw [contMDiffAt_iff]
    refine ⟨(hcomp.continuous.subtype_mk (fun y => (π_open y).2)).continuousAt, ?_⟩
    exact (contMDiffAt_iff.mp (hcomp w)).2
  let w0 : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) := ⟨z, hzL⟩
  have hπ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π_open w0 := hπ_hol.mdifferentiable (by simp) w0
  have hval_π : (Subtype.val : puncturedPeriodTorusOpen L → PeriodTorus L) ∘ π_open =
      periodTorusProjection L ∘ (Subtype.val : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) → ℂ) := rfl
  have hmf_proj : mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z = ContinuousLinearMap.id ℂ ℂ := by
    let e := chartAt ℂ (periodTorusProjection L z)
    have hmd := (periodTorusProjection_contMDiff L).mdifferentiable (by simp) z
    have hcont : ContinuousAt (fun w => e (periodTorusProjection L w) - w) z :=
      ((e.continuousAt (mem_chart_source ℂ _)).comp (periodTorusProjection_contMDiff L).continuous.continuousAt).sub
        continuous_id.continuousAt
    have hmem : ∀ᶠ w in 𝓝 z, e (periodTorusProjection L w) - w ∈ L.lattice := by
      filter_upwards [((periodTorusProjection_contMDiff L).continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source ℂ _)))] with w hw
      have hw' : periodTorusProjection L w ∈ e.source := hw
      have hL : e.symm (e (periodTorusProjection L w)) = periodTorusProjection L w := e.left_inv hw'
      rw [periodTorus_chart_symm_eq_projection L (periodTorusProjection L z)] at hL
      exact (periodTorusProjection_eq_iff L w _).mp hL.symm
    have hconst : ∀ᶠ w in 𝓝 z,
        e (periodTorusProjection L w) - w = e (periodTorusProjection L z) - z := by
      have hz_mem : e (periodTorusProjection L z) - z ∈ L.lattice := hmem.self_of_nhds
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
        (isOpen_discrete ({⟨e (periodTorusProjection L z) - z, hz_mem⟩} : Set L.lattice))
      have hU_mem : e (periodTorusProjection L z) - z ∈ U := by
        have : (⟨e (periodTorusProjection L z) - z, hz_mem⟩ : L.lattice) ∈ Subtype.val ⁻¹' U := by
          rw [hU_eq]; rfl
        exact this
      filter_upwards [hmem, hcont.eventually (hU_open.mem_nhds hU_mem)] with w hwm hwU
      have hpt : (⟨e (periodTorusProjection L w) - w, hwm⟩ : L.lattice) ∈ Subtype.val ⁻¹' U := hwU
      rw [hU_eq] at hpt
      exact congrArg Subtype.val hpt
    let c₀ : ℂ := e (periodTorusProjection L z) - z
    have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z (periodTorusProjection L) =ᶠ[𝓝 z] (fun w => w + c₀) := by
      filter_upwards [hconst] with w hw
      change e (periodTorusProjection L w) = w + c₀
      dsimp only [c₀]
      linear_combination hw
    simp only [mfderiv, hmd, ↓reduceIte, mfld_simps, fderivWithin_univ]
    change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z (periodTorusProjection L)) z =
      ContinuousLinearMap.id ℂ ℂ
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fun w : ℂ => w + c₀) (ContinuousLinearMap.id ℂ ℂ) z :=
      (hasFDerivAt_id z).add_const c₀
    exact hd.fderiv
  have hmf_π : mfderiv 𝓘(ℂ) 𝓘(ℂ) π_open w0 = ContinuousLinearMap.id ℂ ℂ := by
    have h1 := mfderiv_comp w0
      ((contMDiff_subtype_val (U := puncturedPeriodTorusOpen L) (n := ω)).mdifferentiable (by simp) (π_open w0))
      hπ_md
    have h2 := mfderiv_comp w0
      ((periodTorusProjection_contMDiff L).mdifferentiable (by simp) z)
      ((contMDiff_subtype_val (U := ⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩) (n := ω)).mdifferentiable (by simp) w0)
    rw [hval_π] at h1
    apply ContinuousLinearMap.ext
    intro (u : ℂ)
    have heq := congrArg (fun f : ℂ →L[ℂ] ℂ => f u) (h1.symm.trans h2)
    change (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : puncturedPeriodTorusOpen L → PeriodTorus L) q0)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) π_open w0) u) =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) → ℂ) w0) u) at heq
    rw [mfderiv_openSubset_val (puncturedPeriodTorusOpen L) q0,
      mfderiv_openSubset_val ⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ w0, hmf_proj] at heq
    exact heq
  apply ContinuousLinearMap.ext
  intro (v : ℂ)
  have hpull := surfacePartialX_holomorphic_pullback π_open X₀_map w0 hπ_md
    (conformalSurfaceMap_mdifferentiable hX₀_conf q0) j
  have hXcomp : (X₀_map ∘ π_open) = X0global ∘ (Subtype.val : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) → ℂ) := by
    funext w
    change WithLp.ofLp (paperX0 (torusPoint w.1 w.2)) = X0global w.1
    rw [← hX₀_val (torusPoint w.1 w.2)]
    exact hcover w.1 w.2
  have hpull_eq : surfacePartialX (X₀_map ∘ π_open) w0 j v = surfacePartialX X0global z j v := by
    rw [hXcomp]
    have h1 := surfacePartialX_holomorphic_pullback
      (Subtype.val : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) → ℂ) X0global w0
      ((contMDiff_subtype_val (U := ⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩) (n := ω)).mdifferentiable (by simp) w0)
      (by
        have hd := (theorem_1_5_part_1.2.2.2.2.1 z hzL).differentiableAt
        exact (mdifferentiableAt_iff _ _).mpr ⟨hd.continuousAt, by simpa [mfld_simps] using hd.differentiableWithinAt⟩) j
    have h1v := congrArg (fun f : ℂ →L[ℂ] ℂ => f v) h1
    change surfacePartialX (X0global ∘ Subtype.val) w0 j v =
      surfacePartialX X0global z j
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : (⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ : TopologicalSpace.Opens ℂ) → ℂ) w0) v) at h1v
    rw [mfderiv_openSubset_val ⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩ w0] at h1v
    exact h1v
  have hL : puncturedCotangentPairForm L (PuncturedMultiplierFiber L χ)
      (puncturedMultiplierCotangentMap L χ) q0 (fun i => T i q0) j v =
      paperPartialX X0global z v j := by
    have h0 := hlift_plane z hzL v j
    change puncturedCotangentPairForm L (PuncturedMultiplierFiber L χ)
        (puncturedMultiplierCotangentMap L χ) q0 (fun i => T i q0) j
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z) v) = paperPartialX X0global z v j at h0
    rw [hmf_proj] at h0
    exact h0
  have hR : surfacePartialX X₀_map q0 j v = paperPartialX X0global z v j := by
    have hp := congrArg (fun f : ℂ →L[ℂ] ℂ => f v) hpull
    change surfacePartialX (X₀_map ∘ π_open) w0 j v =
      surfacePartialX X₀_map q0 j ((mfderiv 𝓘(ℂ) 𝓘(ℂ) π_open w0) v) at hp
    rw [hpull_eq, surfacePartialX_plane, hmf_π] at hp
    exact hp.symm
  have hsq_eq (w : OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber q0) :
      spinSquareFiber (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
        (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ))
        q0 w =
      (show ℂ →L[ℂ] ℂ from (puncturedMultiplierCotangentMap L χ ⟨q0, w⟩).1.2) := by
    apply ContinuousLinearMap.ext; intro t
    change (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ ⟨q0.1, w⟩).2)
      ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : puncturedPeriodTorusOpen L → PeriodTorus L) q0) t) =
      (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ ⟨q0.1, w⟩).2) t
    rw [mfderiv_openSubset_val (puncturedPeriodTorusOpen L) q0]
    rfl
  have hpair_eq :
      cotangentPairForm (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
        (spinSquareFiber (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
          (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ)))
        q0 (fun i => T i q0) j v =
      puncturedCotangentPairForm L (PuncturedMultiplierFiber L χ)
        (puncturedMultiplierCotangentMap L χ) q0 (fun i => T i q0) j v := by
    fin_cases j <;> simp only [cotangentPairForm, puncturedCotangentPairForm, hsq_eq] <;> rfl
  exact hpair_eq.trans (hL.trans hR.symm)

end ModelSpinAndSimilarityBiholomorphism

section Proposition87

/-- **Proposition 8.7 (`prop:cap-parity`)**:
Let `M ∈ 𝓒`, let `N` be a continuous unit normal field of `M`, equip `M` with the complex
structure `S` of `(M, N)`, and let `M̄` be any compact genus-1 Riemann surface with a point
`E : M̄` and a biholomorphism `j : (M, S) ≃ₘ^ω M̄ \ {E}`. Let `ι_M : M → ℝ³` be the inclusion
and let `(F̄, μ̄)` be any smooth spin structure on `M̄` whose restriction to `M̄ \ {E}` pulls
back along `j` to a spin structure smoothly isomorphic to `𝓢_{ι_M}`. Then `(F̄, μ̄)` is **even**:
`genusOneSpinArf hM̄ F̄ μ̄ hμ̄ = 1`. -/
theorem paper_proposition_8_7
    {M : Set E3} (hM : InClassC M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (hNc : ContinuousOn N M) (hNu : ∀ x ∈ M, ‖N x‖ = 1)
    {Mbar : Type} [TopologicalSpace Mbar] [T2Space Mbar] [CompactSpace Mbar]
    [ChartedSpace ℂ Mbar] [IsManifold 𝓘(ℂ) ω Mbar]
    (hMbar : IsCompactGenusOne Mbar) (E : Mbar)
    (j : letI := S; letI := hS.1; M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen E))
    (Fbar : Mbar → Type*)
    [∀ b, TopologicalSpace (Fbar b)] [∀ b, AddCommGroup (Fbar b)] [∀ b, Module ℂ (Fbar b)]
    [∀ b, Module ℝ (Fbar b)] [∀ b, IsScalarTower ℝ ℂ (Fbar b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ Fbar)] [FiberBundle ℂ Fbar] [VectorBundle ℂ ℂ Fbar]
    [VectorBundle ℝ ℂ Fbar] [ContMDiffVectorBundle ∞ ℂ Fbar 𝓘(ℝ,ℂ)]
    (μbar : Bundle.TotalSpace ℂ Fbar → SurfaceCotangentTotal (Y := Mbar))
    (hμbar : IsSurfaceSpinSquare Fbar μbar)
    (hExt :
      letI := S
      letI := hS.1
      let hι := isConformalSurfaceImmersion_of_isComplexStructureOf hM.1 hS hNc hNu
      SurfaceSpinIsomorphic
        (BiholomorphicSpinPullbackFiber j (OpenSubsetSpinFiber (puncturedOpen E) Fbar))
        (InducedSpinFiber (fun x : M => WithLp.ofLp (x : E3)) hι)
        (surfaceSpinPullbackTotal j (OpenSubsetSpinFiber (puncturedOpen E) Fbar)
          (openSubsetSpinSquare (puncturedOpen E) Fbar μbar))
        (inducedSpinSquare (fun x : M => WithLp.ofLp (x : E3)) hι)) :
    genusOneSpinArf hMbar Fbar μbar hμbar = 1 := by
  let _ := S
  let _ := hS.1
  let hι := isConformalSurfaceImmersion_of_isComplexStructureOf hM.1 hS hNc hNu
  -- Step 1: Biholomorphically identify `(M, S)` with `𝕋_{t₀} \ {0}` via a similarity of `paperX0`
  obtain ⟨c, hc, V, Ψ, hΨ_eq⟩ := classC_biholomorphic_to_model hM hS hNc hNu
  -- Step 2: Uniformize `M̄` sending `E ↦ 0` and extend `j ∘ Ψ` across `0` to `Φ : 𝕋_{t₀} ≃ₘ^ω M̄`
  obtain ⟨_, ⟨mark⟩⟩ := id hMbar
  obtain ⟨L₁, φH, hφE, hφhol, hφihol⟩ :=
    compact_uniformization_mark_point (compact_genus_one_uniformization mark) E
  let φ : Mbar ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₁ := biholomorphOfHomeomorph φH hφhol hφihol
  let φ₀ : (puncturedOpen E) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L₁) :=
    puncturedBiholomorph φ E hφE
  let f : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (puncturedPeriodTorusOpen L₁) := Ψ.trans (j.trans φ₀)
  obtain ⟨Φ₁, hΦ₁0, hΦ₁_eq⟩ := punctured_torus_biholomorphism_extends certifiedPeriodPair L₁ f
  let Φ : PeriodTorus certifiedPeriodPair ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Mbar := Φ₁.trans φ.symm
  let Φ₀ : (puncturedPeriodTorusOpen certifiedPeriodPair) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen E) :=
    Ψ.trans j
  have hΦ_comm : ∀ q : puncturedPeriodTorusOpen certifiedPeriodPair, (Φ₀ q).1 = Φ q.1 := by
    intro q
    change (j (Ψ q)).1 = φ.symm (Φ₁ q.1)
    rw [hΦ₁_eq q]
    change (j (Ψ q)).1 = φ.symm (φ (j (Ψ q)).1)
    exact (φ.symm_apply_apply _).symm
  -- Step 3: Compare `Φ^* (F̄, μ̄)` with the `m = 1` multiplier spin structure on `𝕋_{t₀} \ {0}`
  let L := certifiedPeriodPair
  let χ := latticeSpinParity L 1
  have hstep1 := openSubset_pullback_commute (puncturedPeriodTorusOpen L) (puncturedOpen E)
    Φ Φ₀ hΦ_comm Fbar μbar hμbar
  have hstep2 := surfaceSpinIsomorphic_symm _ _
    (surfaceSpinIsomorphic_pullback_comp Ψ j (OpenSubsetSpinFiber (puncturedOpen E) Fbar)
      (openSubsetSpinSquare (puncturedOpen E) Fbar μbar))
  have hstep3 := surfaceSpinIsomorphic_pullback Ψ
    (BiholomorphicSpinPullbackFiber j (OpenSubsetSpinFiber (puncturedOpen E) Fbar))
    (InducedSpinFiber (fun x : M => WithLp.ofLp (x : E3)) hι) hExt
  have hstep4 : SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber Ψ (InducedSpinFiber (fun x : M => WithLp.ofLp (x : E3)) hι))
      (InducedSpinFiber ((fun x : M => WithLp.ofLp (x : E3)) ∘ Ψ)
        (conformalSurfaceImmersion_comp_biholomorphic Ψ hι))
      (surfaceSpinPullbackTotal Ψ (InducedSpinFiber (fun x : M => WithLp.ofLp (x : E3)) hι)
        (inducedSpinSquare (fun x : M => WithLp.ofLp (x : E3)) hι))
      (inducedSpinSquare ((fun x : M => WithLp.ofLp (x : E3)) ∘ Ψ)
        (conformalSurfaceImmersion_comp_biholomorphic Ψ hι)) :=
    paper_lemma_8_3_part_2 Ψ hι
  obtain ⟨hX₀_conf, hstep6⟩ := model_paperX0_inducedSpin_isomorphic_multiplier
  obtain ⟨hsim_conf, hstep5_raw⟩ := inducedSpin_similarity_invariant hX₀_conf hc V
  have hfun_eq : ((fun x : M => WithLp.ofLp (x : E3)) ∘ Ψ) =
      (fun q : puncturedPeriodTorusOpen L => WithLp.ofLp (c • V (coordinateToEuclidean (WithLp.ofLp (paperX0 q))))) := by
    funext q
    change WithLp.ofLp (Ψ q : E3) = WithLp.ofLp (c • V (paperX0 q))
    rw [hΨ_eq q]
  have hstep5 : SurfaceSpinIsomorphic
      (InducedSpinFiber ((fun x : M => WithLp.ofLp (x : E3)) ∘ Ψ)
        (conformalSurfaceImmersion_comp_biholomorphic Ψ hι))
      (InducedSpinFiber (fun q : puncturedPeriodTorusOpen L => WithLp.ofLp (paperX0 q)) hX₀_conf)
      (inducedSpinSquare ((fun x : M => WithLp.ofLp (x : E3)) ∘ Ψ)
        (conformalSurfaceImmersion_comp_biholomorphic Ψ hι))
      (inducedSpinSquare (fun q : puncturedPeriodTorusOpen L => WithLp.ofLp (paperX0 q)) hX₀_conf) := by
    revert hstep5_raw hsim_conf
    rw [← hfun_eq]
    intro _ hraw
    exact hraw
  have hres_iso : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (BiholomorphicSpinPullbackFiber Φ Fbar))
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L) (BiholomorphicSpinPullbackFiber Φ Fbar)
        (surfaceSpinPullbackTotal Φ Fbar μbar))
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber
        (multiplierSpinCotangentMap L χ)) :=
    surfaceSpinIsomorphic_trans _ _ _ hstep1
      (surfaceSpinIsomorphic_trans _ _ _ hstep2
        (surfaceSpinIsomorphic_trans _ _ _ hstep3
          (surfaceSpinIsomorphic_trans _ _ _ hstep4
            (surfaceSpinIsomorphic_trans _ _ _ hstep5 hstep6))))
  -- Step 4: By Lemma 8.2(1) uniqueness on `𝕋_{t₀}`, `Φ^* F̄ ≅ 𝓢₁` on all of `𝕋_{t₀}`
  have hμ_pull := paper_definition_8_1_part_2 Φ Fbar μbar hμbar
  have hμ_mult := multiplierSpinCotangentMap_isSurfaceSpinSquare L χ
  have hfull_iso : SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber Φ Fbar)
      (analyticMultiplierBundleCore L χ).Fiber
      (surfaceSpinPullbackTotal Φ Fbar μbar)
      (multiplierSpinCotangentMap L χ) :=
    paper_lemma_8_2_part_1_unique (Homeomorph.refl (PeriodTorus L)) 0
      (BiholomorphicSpinPullbackFiber Φ Fbar)
      (analyticMultiplierBundleCore L χ).Fiber
      (surfaceSpinPullbackTotal Φ Fbar μbar)
      (multiplierSpinCotangentMap L χ)
      hμ_pull hμ_mult hres_iso
  -- Step 5: Compute the intrinsic Arf invariant via Lemma 8.2(5), 8.2(4), and `m = 1` oddness
  have hT₀ : IsCompactGenusOne (PeriodTorus L) := ⟨L, ⟨Homeomorph.refl _⟩⟩
  have hnat := (paper_lemma_8_2_part_5_genus_one hT₀ hMbar Φ Fbar μbar hμbar).2
  have hiso_arf := (paper_lemma_8_2_part_4_genus_one hT₀ _ _ _ _ hμ_pull hμ_mult hfull_iso).2
  rw [← hnat, hiso_arf, genusOneSpinArf_torus_eq L hT₀ _ _ hμ_mult]
  have hq_eq : actualSpinQuadratic L (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ) hμ_mult.2.2.2.continuous hμ_mult.1 hμ_mult.2.1 hμ_mult.2.2.1 =
      torusHomologySpinQuadratic L χ :=
    actualSpinQuadratic_model_independent L (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ) hμ_mult.2.2.2.continuous hμ_mult.1 hμ_mult.2.1 hμ_mult.2.2.1
      χ (Homeomorph.refl _) (fun _ => rfl)
  have harf_eq : actualSpinArf L (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ) hμ_mult.2.2.2.continuous hμ_mult.1 hμ_mult.2.1 hμ_mult.2.2.1 =
      torusHomologySpinArf L χ := by
    unfold actualSpinArf torusHomologySpinArf
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [congrFun hq_eq a]
  rw [harf_eq]
  have hint := integer_spin_intrinsic_arf certifiedClosedParameters.height_pos 1
  have hnot_even : ¬ Even (1 : ℤ) := by decide
  simpa only [L, χ, certifiedPeriodPair, hnot_even, ↓reduceIte] using hint

end Proposition87

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_torus_biholomorphism_extends
#print axioms TwoAxisHelicoid.Paper.isConformalSurfaceImmersion_of_isComplexStructureOf
#print axioms TwoAxisHelicoid.Paper.conformal_orientation_homeomorph_biholomorphic
#print axioms TwoAxisHelicoid.Paper.classC_biholomorphic_to_model
#print axioms TwoAxisHelicoid.Paper.model_paperX0_inducedSpin_isomorphic_multiplier
#print axioms TwoAxisHelicoid.Paper.paper_proposition_8_7
