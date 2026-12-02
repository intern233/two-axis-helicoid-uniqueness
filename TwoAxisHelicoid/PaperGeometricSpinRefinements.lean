import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.PaperOpenPlaneSpin
import TwoAxisHelicoid.PaperTorusSpinMeromorphicParity
import TwoAxisHelicoid.PaperGenusOneSpin
import TwoAxisHelicoid.PaperMeromorphicLocalFrames
import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicStructure
import TwoAxisHelicoid.PaperMultiplierHolomorphicSquare
import TwoAxisHelicoid.JacobiSmallRootBounds
import TwoAxisHelicoid.SmallVerticalBounds

/-!
# Geometric, Spin, and Small-Parameter Faithfulness Refinements (Zero `TraceData`)

This lightweight module (zero `TraceData` imports) closes the statement-level and interface
refinements identified during the adversarial referee audit of Sections 1, 4, 8, and 10:

1. **No compact boundaryless minimal surfaces in `ℝ³`** (`no_compact_boundaryless_minimal_surface`,
   Proposition `4.6` proof step, `main_sysv2.tex:1198`): proved directly from the second-derivative
   test on `‖X p‖²` and `coordinateMeanCurvature = 0` for ANY compact smooth 2-manifold without
   boundary (no orientability, connectedness, or isothermal-chart assumption).
2. **Exact similarity distance-scaling identity** (`infDist_similarity_eq`, Remark `1.4`,
   `main_sysv2.tex:289`): `infDist (c • U x) ((fun y => c • U y) '' H) = c * infDist x H`.
3. **Homology-level Lemma `8.2(3)` and `8.2(4)` on arbitrary open planar domains `U : Opens ℂ`**
   (`paper_lemma_8_2_part_3_open_plane`, `paper_lemma_8_2_part_4_open_plane`): nested restriction
   `V ≤ U : Opens ℂ` and spin-isomorphism invariance on all of `geometricSingularH1 U`.
4. **Abstract Definition `8.1(3)` interface for Lemma `8.4`** (`paper_lemma_8_4_genus_one`):
   takes an arbitrary smooth spin structure `(E, μ, hμ)` on `PeriodTorus L` equipped with any
   holomorphic bundle atlas satisfying the Definition `8.1(3)` local-section square criterion, and
   proves directly for any `MeromorphicNFBundleSection E S` that `S² = dz ⇒ genusOneSpinArf = -1`
   and `S² = (℘ - c) dz ⇒ genusOneSpinArf = 1` (in particular for `L = rhombicPeriodPair t ht`
   and `c = e(t)`).
5. **Complete Lemma `10.5(2)` bundle** (`paper_lemma_10_5_part_2_full`): bundles
   `smallVerticalUpper t ∈ Ioo (1/2 : ℝ) 1`, `jacobiRealE (-q^2) (q/2) < -q`, and
   `(thetaG t (smallVerticalUpper t)).re < 0` for all `0 < t ≤ 1/4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Bundle Matrix CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace

/-! ### Part 1: No Compact Boundaryless Minimal Surfaces in `ℝ³` (Proposition 4.6) -/

private theorem deriv_deriv_nonpos_of_isLocalMax {γ : ℝ → ℝ}
    (hmax : IsLocalMax γ 0) (hc2 : ContDiffAt ℝ 2 γ 0) :
    deriv (deriv γ) 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv γ) 0 := lt_of_not_ge hnot
  have hd1 : deriv γ 0 = 0 := hmax.deriv_eq_zero
  have hc1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 γ t :=
    (hc2.eventually (by norm_num)).mono fun t ht => ht.of_le (by norm_num)
  have hd2_has : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := by
    have hderiv_c1 : ContDiffAt ℝ 1 (deriv γ) 0 := by
      have hfd := hc2.fderiv_right (m := 1) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hfd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => fderiv_apply_one_eq_deriv)
    exact (hderiv_c1.differentiableAt one_ne_zero).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd2_has
  have hpos_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (deriv γ) 0 t :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hpos_slope
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      γ t ≤ γ 0 ∧ ContDiffAt ℝ 1 γ t ∧ (t ≠ 0 → 0 < slope (deriv γ) 0 t) :=
    hmax.and (hc1.and hpos_slope)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hdiff_on : ∀ t ∈ Icc (0 : ℝ) (δ / 2), HasDerivAt γ (deriv γ t) t := fun t ht => by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    exact ((hball hdist).2.1.differentiableAt one_ne_zero).hasDerivAt
  have hcont_on : ContinuousOn γ (Icc 0 (δ / 2)) :=
    fun t ht => (hdiff_on t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope γ (deriv γ) hδ2 hcont_on
    (fun t ht => hdiff_on t ⟨ht.1.le, ht.2.le⟩)
  have hξ_dist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_mem.1]; linarith [hξ_mem.2]
  have hξ_sl : 0 < slope (deriv γ) 0 ξ := (hball hξ_dist).2.2 hξ_mem.1.ne'
  rw [slope_def_field, hd1, sub_zero, sub_zero] at hξ_sl
  have hξ_pos : 0 < deriv γ ξ := (div_pos_iff_of_pos_right hξ_mem.1).mp hξ_sl
  have hgt : 0 < (γ (δ / 2) - γ 0) / (δ / 2 - 0) := hξ_eq ▸ hξ_pos
  have hγ_gt : γ 0 < γ (δ / 2) := by
    have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < δ / 2 - 0)).mp hgt
    linarith
  have hγ_le : γ (δ / 2) ≤ γ 0 :=
    (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith)).1
  linarith

private theorem radial_sq_second_deriv_formula {F : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (hF : ContDiffAt ℝ 2 F z₀) (w : ℂ) :
    let γ : ℝ → ℝ := fun t => F (z₀ + t • w) ⬝ᵥ F (z₀ + t • w)
    deriv γ 0 = 2 * (F z₀ ⬝ᵥ fderiv ℝ F z₀ w) ∧
    deriv (deriv γ) 0 = 2 * (fderiv ℝ F z₀ w ⬝ᵥ fderiv ℝ F z₀ w +
      F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![w, w]) := by
  intro γ
  let L : ℝ → ℂ := fun t => z₀ + t • w
  have hL_cd : ContDiff ℝ 2 L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL0 : L 0 = z₀ := by simp [L]
  have hL_deriv (t : ℝ) : HasDerivAt L w t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const w |>.const_add z₀
  have hF_evL : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 F (L t) :=
    (hL_cd.continuous.tendsto 0).eventually (by rw [hL0]; exact hF.eventually (by norm_num))
  have hFL_hasDeriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (F ∘ L) (fderiv ℝ F (L t) w) t :=
    hF_evL.mono fun t ht => (ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hL_deriv t)
  have hγ_hasDeriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt γ (2 * (F (L t) ⬝ᵥ fderiv ℝ F (L t) w)) t := by
    refine hFL_hasDeriv.mono fun t ht => ?_
    have hcomp (j : Fin 3) : HasDerivAt (fun s => F (L s) j * F (L s) j)
        (fderiv ℝ F (L t) w j * F (L t) j + F (L t) j * fderiv ℝ F (L t) w j) t := by
      have hj : HasDerivAt (fun s => F (L s) j) (fderiv ℝ F (L t) w j) t :=
        (ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t ht
      exact hj.mul hj
    have hsum := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    change HasDerivAt (fun s => F (L s) 0 * F (L s) 0 + F (L s) 1 * F (L s) 1 + F (L s) 2 * F (L s) 2) _ t at hsum
    have hfn : (fun s => F (L s) 0 * F (L s) 0 + F (L s) 1 * F (L s) 1 + F (L s) 2 * F (L s) 2) = γ := by
      funext s; simp only [γ, L, dotProduct, Fin.sum_univ_three]
    have hval : (fderiv ℝ F (L t) w 0 * F (L t) 0 + F (L t) 0 * fderiv ℝ F (L t) w 0) +
        (fderiv ℝ F (L t) w 1 * F (L t) 1 + F (L t) 1 * fderiv ℝ F (L t) w 1) +
        (fderiv ℝ F (L t) w 2 * F (L t) 2 + F (L t) 2 * fderiv ℝ F (L t) w 2) =
        2 * (F (L t) ⬝ᵥ fderiv ℝ F (L t) w) := by
      simp only [dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, hval] at hsum
    exact hsum
  have hd1 : deriv γ 0 = 2 * (F z₀ ⬝ᵥ fderiv ℝ F z₀ w) := by
    have h0 := hγ_hasDeriv.self_of_nhds
    rw [hL0] at h0
    exact h0.deriv
  have hd_eq : deriv γ =ᶠ[𝓝 (0 : ℝ)] fun t => 2 * (F (L t) ⬝ᵥ fderiv ℝ F (L t) w) :=
    hγ_hasDeriv.mono fun t ht => ht.deriv
  have hfd_hasDeriv : HasDerivAt (fun t => fderiv ℝ F (L t) w) (iteratedFDeriv ℝ 2 F z₀ ![w, w]) 0 := by
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ F) z₀ := hF.fderiv_right (m := 1) (by norm_num)
    have hfd_fderiv : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z₀) (L 0) := by
      rw [hL0]; exact (hfd_c1.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_fd := hfd_fderiv.comp_hasDerivAt 0 (hL_deriv 0)
    have hev_w := (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) w).hasFDerivAt.comp_hasDerivAt 0 hcomp_fd
    have h2eq : fderiv ℝ (fderiv ℝ F) z₀ w w = iteratedFDeriv ℝ 2 F z₀ ![w, w] := by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change HasDerivAt (fun t => fderiv ℝ F (L t) w) (fderiv ℝ (fderiv ℝ F) z₀ w w) 0 at hev_w
    rwa [h2eq] at hev_w
  have hFL0 : HasDerivAt (F ∘ L) (fderiv ℝ F z₀ w) 0 := by
    have h0 := hFL_hasDeriv.self_of_nhds
    rwa [hL0] at h0
  have hdot_deriv : HasDerivAt (fun t => F (L t) ⬝ᵥ fderiv ℝ F (L t) w)
      (fderiv ℝ F z₀ w ⬝ᵥ fderiv ℝ F z₀ w + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![w, w]) 0 := by
    have hcomp (j : Fin 3) : HasDerivAt (fun t => F (L t) j * fderiv ℝ F (L t) w j)
        (fderiv ℝ F z₀ w j * fderiv ℝ F z₀ w j + F z₀ j * iteratedFDeriv ℝ 2 F z₀ ![w, w] j) 0 := by
      have h1 : HasDerivAt (fun t => F (L t) j) (fderiv ℝ F z₀ w j) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hFL0
      have h2 : HasDerivAt (fun t => fderiv ℝ F (L t) w j) (iteratedFDeriv ℝ 2 F z₀ ![w, w] j) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hfd_hasDeriv
      have h3 := h1.mul h2
      change HasDerivAt (fun t => F (L t) j * fderiv ℝ F (L t) w j) _ 0 at h3
      simpa only [hL0] using h3
    have hsum := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    change HasDerivAt (fun t => F (L t) 0 * fderiv ℝ F (L t) w 0 + F (L t) 1 * fderiv ℝ F (L t) w 1 +
      F (L t) 2 * fderiv ℝ F (L t) w 2) _ 0 at hsum
    have hfn : (fun t => F (L t) 0 * fderiv ℝ F (L t) w 0 + F (L t) 1 * fderiv ℝ F (L t) w 1 +
        F (L t) 2 * fderiv ℝ F (L t) w 2) = fun t => F (L t) ⬝ᵥ fderiv ℝ F (L t) w := by
      funext t; simp only [dotProduct, Fin.sum_univ_three]
    have hval : (fderiv ℝ F z₀ w 0 * fderiv ℝ F z₀ w 0 + F z₀ 0 * iteratedFDeriv ℝ 2 F z₀ ![w, w] 0) +
        (fderiv ℝ F z₀ w 1 * fderiv ℝ F z₀ w 1 + F z₀ 1 * iteratedFDeriv ℝ 2 F z₀ ![w, w] 1) +
        (fderiv ℝ F z₀ w 2 * fderiv ℝ F z₀ w 2 + F z₀ 2 * iteratedFDeriv ℝ 2 F z₀ ![w, w] 2) =
        fderiv ℝ F z₀ w ⬝ᵥ fderiv ℝ F z₀ w + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![w, w] := by
      simp only [dotProduct, Fin.sum_univ_three]; ring
    rw [hfn, hval] at hsum
    exact hsum
  have hd2 : deriv (deriv γ) 0 =
      2 * (fderiv ℝ F z₀ w ⬝ᵥ fderiv ℝ F z₀ w + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![w, w]) := by
    rw [hd_eq.deriv_eq]
    exact (hdot_deriv.const_mul 2).deriv
  exact ⟨hd1, hd2⟩

private theorem cross_left_triple (x y z : Fin 3 → ℝ) :
    x ⨯₃ (y ⨯₃ z) = (x ⬝ᵥ z) • y - (x ⬝ᵥ y) • z := by
  ext j; fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem normal_projection_of_orthogonal_to_frame (v a b : Fin 3 → ℝ)
    (ha : v ⬝ᵥ a = 0) (hb : v ⬝ᵥ b = 0) :
    let c := a ⨯₃ b
    ((c ⬝ᵥ c) • v) = (v ⬝ᵥ c) • c := by
  intro c
  have h1 : v ⨯₃ c = 0 := by
    rw [cross_left_triple, hb, ha, zero_smul, zero_smul, sub_self]
  have h2 : c ⨯₃ (v ⨯₃ c) = 0 := by rw [h1, map_zero]
  rw [cross_left_triple, dotProduct_comm c v] at h2
  exact sub_eq_zero.mp h2

private theorem dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem dotProduct_self_eq_zero {v : Fin 3 → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext j
  have h0 : v 0 * v 0 = 0 := by linarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h1 : v 1 * v 1 = 0 := by linarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h2 : v 2 * v 2 = 0 := by linarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  fin_cases j
  · exact mul_self_eq_zero.mp h0
  · exact mul_self_eq_zero.mp h1
  · exact mul_self_eq_zero.mp h2

/-- **Nonexistence of compact boundaryless minimal surfaces in `ℝ³`** (`main_sysv2.tex:1198`,
Proposition `4.6` proof): NO nonempty compact smooth 2-manifold without boundary admits a `C²`
immersion into `ℝ³` with vanishing mean curvature (`coordinateMeanCurvature = 0`).
No orientability, connectedness, or embeddedness assumption is needed. -/
theorem no_compact_boundaryless_minimal_surface {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 2 M]
    (X : M → Fin 3 → ℝ)
    (smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) 2 X)
    (immersion : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) X p))
    (minimal : ∀ p, coordinateMeanCurvature (X ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0) :
    False := by
  let r : M → ℝ := fun p => X p ⬝ᵥ X p
  have hr_cont : Continuous r := by
    have hXc : Continuous X := smooth.continuous
    unfold r
    simp only [dotProduct, Fin.sum_univ_three]
    have h0 : Continuous fun p => X p 0 := (continuous_apply 0).comp hXc
    have h1 : Continuous fun p => X p 1 := (continuous_apply 1).comp hXc
    have h2 : Continuous fun p => X p 2 := (continuous_apply 2).comp hXc
    fun_prop
  obtain ⟨p₀, -, hmax_glob⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hr_cont.continuousOn
  let e := chartAt ℂ p₀
  let F : ℂ → Fin 3 → ℝ := X ∘ e.symm
  let z₀ : ℂ := e p₀
  have hp₀_src : p₀ ∈ e.source := mem_chart_source ℂ p₀
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp₀_src
  have hF_cd : ContDiffAt ℝ 2 F z₀ := by
    have h1 := smooth p₀
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 2) p₀) hz₀_tgt
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) 2 F z₀ := by
      have : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) 2 X (e.symm z₀) := by
        simpa only [z₀, e.left_inv hp₀_src] using h1
      exact this.comp z₀ h2
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hF_inj : Injective (fderiv ℝ F z₀) := by
    have himm := immersion p₀
    have hsym := (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 2) p₀) hz₀_tgt).mdifferentiableAt two_ne_zero
    have hXmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) X (e.symm z₀) := by
      simpa only [z₀, e.left_inv hp₀_src] using (smooth p₀).mdifferentiableAt two_ne_zero
    have hchain := mfderiv_comp z₀ hXmd hsym
    have hsym_inj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z₀) := by
      have he_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm z₀) := by
        have h0 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p₀ :=
          (contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 2) p₀) hp₀_src).mdifferentiableAt two_ne_zero
        simpa only [z₀, e.left_inv hp₀_src] using h0
      have hcomp2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ e.symm) z₀ =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm z₀)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z₀) :=
        mfderiv_comp z₀ he_md hsym
      have hcomp_inj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ e.symm) z₀) := by
        have hev : (e ∘ e.symm) =ᶠ[𝓝 z₀] id :=
          Filter.eventually_of_mem (e.open_target.mem_nhds hz₀_tgt) fun w hw => e.right_inv hw
        rw [hev.mfderiv_eq, mfderiv_id]
        exact (tangentSpaceCast 𝓘(ℝ, ℂ) (id z₀) ((e ∘ e.symm) z₀)).injective
      rw [hcomp2] at hcomp_inj
      intro u v huv
      exact hcomp_inj (by simp only [ContinuousLinearMap.comp_apply, huv])
    have himm' : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) X (e.symm z₀)) := by
      have hinv : e.symm z₀ = p₀ := e.left_inv hp₀_src
      rw [hinv]
      exact himm
    have hmf_inj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) F z₀) := by
      change Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) (X ∘ e.symm) z₀)
      rw [hchain]
      exact himm'.comp hsym_inj
    intro u v huv
    have h1 : (NormedSpace.fromTangentSpace z₀).symm u = (NormedSpace.fromTangentSpace z₀).symm v :=
      hmf_inj (by
        rw [mfderiv_eq_fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, huv])
    exact (NormedSpace.fromTangentSpace z₀).symm.injective h1
  have hmax_F (w : ℂ) : IsLocalMax (fun t : ℝ => F (z₀ + t • w) ⬝ᵥ F (z₀ + t • w)) 0 := by
    have hLcont : Continuous (fun t : ℝ => z₀ + t • w) := continuous_const.add (continuous_id.smul continuous_const)
    have hmem_z0 : ∀ᶠ y : ℂ in 𝓝 (z₀ + (0 : ℝ) • w), y ∈ e.target := by
      rw [zero_smul, add_zero]
      exact e.open_target.mem_nhds hz₀_tgt
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + t • w ∈ e.target :=
      (hLcont.tendsto 0).eventually hmem_z0
    exact hmem.mono fun t _ => by
      change r (e.symm (z₀ + t • w)) ≤ r (e.symm (z₀ + (0 : ℝ) • w))
      simp only [zero_smul, add_zero, z₀, e.left_inv hp₀_src]
      exact hmax_glob (mem_univ _)
  have hγ_cd (w : ℂ) : ContDiffAt ℝ 2 (fun t : ℝ => F (z₀ + t • w) ⬝ᵥ F (z₀ + t • w)) 0 := by
    have hFL : ContDiffAt ℝ 2 (fun t : ℝ => F (z₀ + t • w)) 0 := by
      have hL : ContDiff ℝ 2 (fun t : ℝ => z₀ + t • w) := contDiff_const.add (contDiff_id.smul contDiff_const)
      have hF_at : ContDiffAt ℝ 2 F (z₀ + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hF_cd
      exact ContDiffAt.comp (g := F) (f := fun t : ℝ => z₀ + t • w) 0 hF_at hL.contDiffAt
    simp only [dotProduct, Fin.sum_univ_three]
    have h0 : ContDiffAt ℝ 2 (fun t : ℝ => F (z₀ + t • w) 0) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hFL
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ => F (z₀ + t • w) 1) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hFL
    have h2 : ContDiffAt ℝ 2 (fun t : ℝ => F (z₀ + t • w) 2) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hFL
    exact ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
  have hd1_zero (w : ℂ) : F z₀ ⬝ᵥ fderiv ℝ F z₀ w = 0 := by
    have h1 := (radial_sq_second_deriv_formula hF_cd w).1
    have h2 := (hmax_F w).deriv_eq_zero
    linarith
  have hd2_nonpos (w : ℂ) :
      fderiv ℝ F z₀ w ⬝ᵥ fderiv ℝ F z₀ w + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![w, w] ≤ 0 := by
    have h1 := (radial_sq_second_deriv_formula hF_cd w).2
    have h2 := deriv_deriv_nonpos_of_isLocalMax (hmax_F w) (hγ_cd w)
    linarith
  let A : Fin 3 → ℝ := fderiv ℝ F z₀ 1
  let B : Fin 3 → ℝ := fderiv ℝ F z₀ I
  let E : ℝ := A ⬝ᵥ A
  let K : ℝ := A ⬝ᵥ B
  let G : ℝ := B ⬝ᵥ B
  have hA_ne : A ≠ 0 := fun h0 => one_ne_zero (hF_inj (h0.trans (map_zero _).symm))
  have hE_pos : 0 < E :=
    lt_of_le_of_ne (dotProduct_self_nonneg A) fun h0 => hA_ne (dotProduct_self_eq_zero h0.symm)
  have hcross_eq : (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) = E * G - K ^ 2 := by
    simpa only [E, K, G, pow_two, dotProduct_comm B A] using cross_dot_cross A B A B
  have hdet_pos : 0 < E * G - K ^ 2 := by
    rw [← hcross_eq]
    refine lt_of_le_of_ne (dotProduct_self_nonneg (A ⨯₃ B)) fun h0 => ?_
    have hv_zero : ((-K) • A + E • B) ⬝ᵥ ((-K) • A + E • B) = 0 := by
      have hdet0 : E * G - K ^ 2 = 0 := by rw [← hcross_eq, ← h0]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm B A]
      change (-K) * ((-K) * E + E * K) + E * ((-K) * K + E * G) = 0
      nlinarith
    have hlin0 : (-K) • A + E • B = 0 := dotProduct_self_eq_zero hv_zero
    have harg0 : (-K) • (1 : ℂ) + E • I = 0 := hF_inj (by
      rw [map_add, map_smul, map_smul, map_zero]; exact hlin0)
    have him := congrArg Complex.im harg0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, mul_zero, add_zero, mul_one] at him
    linarith
  let N : Fin 3 → ℝ := unitCrossNormal A B
  have hH_zero : G * (iteratedFDeriv ℝ 2 F z₀ ![1, 1] ⬝ᵥ N) -
      2 * K * (iteratedFDeriv ℝ 2 F z₀ ![1, I] ⬝ᵥ N) +
      E * (iteratedFDeriv ℝ 2 F z₀ ![I, I] ⬝ᵥ N) = 0 := by
    have hmin := minimal p₀
    unfold coordinateMeanCurvature at hmin
    exact (div_eq_zero_iff.mp hmin).resolve_right (by linarith)
  have hF_normal : F z₀ = (F z₀ ⬝ᵥ N) • N := by
    have hproj := normal_projection_of_orthogonal_to_frame (F z₀) A B (hd1_zero 1) (hd1_zero I)
    have hcc_pos : 0 < (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) := hcross_eq ▸ hdet_pos
    have hsq_pos : 0 < Real.sqrt ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) := Real.sqrt_pos.mpr hcc_pos
    ext j
    have hj := congrFun hproj j
    simp only [N, unitCrossNormal, Pi.smul_apply, smul_eq_mul, dotProduct_smul] at hj ⊢
    have hsq : Real.sqrt ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) ^ 2 = (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) :=
      Real.sq_sqrt hcc_pos.le
    field_simp [hsq_pos.ne']
    rw [hsq, mul_comm]
    exact hj
  have htrace_F : G * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, 1]) -
      2 * K * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, I]) +
      E * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![I, I]) = 0 := by
    rw [hF_normal]
    simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm N]
    calc G * ((F z₀ ⬝ᵥ N) * (iteratedFDeriv ℝ 2 F z₀ ![1, 1] ⬝ᵥ N)) -
          2 * K * ((F z₀ ⬝ᵥ N) * (iteratedFDeriv ℝ 2 F z₀ ![1, I] ⬝ᵥ N)) +
          E * ((F z₀ ⬝ᵥ N) * (iteratedFDeriv ℝ 2 F z₀ ![I, I] ⬝ᵥ N))
        = (F z₀ ⬝ᵥ N) * (G * (iteratedFDeriv ℝ 2 F z₀ ![1, 1] ⬝ᵥ N) -
          2 * K * (iteratedFDeriv ℝ 2 F z₀ ![1, I] ⬝ᵥ N) +
          E * (iteratedFDeriv ℝ 2 F z₀ ![I, I] ⬝ᵥ N)) := by ring
      _ = 0 := by rw [hH_zero, mul_zero]
  have h1 := hd2_nonpos 1
  let w₂ : ℂ := (-K) • (1 : ℂ) + E • I
  have h2 := hd2_nonpos w₂
  have hsym : iteratedFDeriv ℝ 2 F z₀ ![I, 1] = iteratedFDeriv ℝ 2 F z₀ ![1, I] := by
    have := hF_cd.isSymmSndFDerivAt (by norm_num)
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using this.eq I 1
  have hD2_w₂ : iteratedFDeriv ℝ 2 F z₀ ![w₂, w₂] =
      K ^ 2 • iteratedFDeriv ℝ 2 F z₀ ![1, 1] -
      (2 * E * K) • iteratedFDeriv ℝ 2 F z₀ ![1, I] +
      E ^ 2 • iteratedFDeriv ℝ 2 F z₀ ![I, I] := by
    have hsplit (u v : ℂ) : iteratedFDeriv ℝ 2 F z₀ ![u, v] = fderiv ℝ (fderiv ℝ F) z₀ u v := by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsplit w₂ w₂, hsplit 1 1, hsplit 1 I, hsplit I I]
    have hsym' : fderiv ℝ (fderiv ℝ F) z₀ I 1 = fderiv ℝ (fderiv ℝ F) z₀ 1 I := by
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hsym
    simp only [w₂, map_add, map_smul, _root_.add_apply, _root_.smul_apply, hsym']
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfw₂ : fderiv ℝ F z₀ w₂ = (-K) • A + E • B := by
    simp only [w₂, map_add, map_smul, A, B]
  have hfw₂_sq : fderiv ℝ F z₀ w₂ ⬝ᵥ fderiv ℝ F z₀ w₂ = E * (E * G - K ^ 2) := by
    rw [hfw₂]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm B A]
    change (-K) * ((-K) * E + E * K) + E * ((-K) * K + E * G) = E * (E * G - K ^ 2)
    ring
  have hcomb : (E * G - K ^ 2) * (A ⬝ᵥ A + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, 1]) +
      (fderiv ℝ F z₀ w₂ ⬝ᵥ fderiv ℝ F z₀ w₂ + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![w₂, w₂]) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdet_pos.le h1) h2
  rw [hfw₂_sq, hD2_w₂] at hcomb
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hcomb
  have hcalc : (E * G - K ^ 2) * (E + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, 1]) +
      (E * (E * G - K ^ 2) + (K ^ 2 * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, 1]) -
        2 * E * K * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, I]) +
        E ^ 2 * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![I, I]))) =
      2 * E * (E * G - K ^ 2) +
      E * (G * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, 1]) -
        2 * K * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, I]) +
        E * (F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![I, I])) := by ring
  change (E * G - K ^ 2) * (E + F z₀ ⬝ᵥ iteratedFDeriv ℝ 2 F z₀ ![1, 1]) + _ ≤ 0 at hcomb
  rw [hcalc, htrace_F, mul_zero, add_zero] at hcomb
  have hpos_final : 0 < 2 * E * (E * G - K ^ 2) := by positivity
  linarith

/-! ### Part 2: Similarity Distance Scaling (Remark 1.4, `main_sysv2.tex:289`) -/

/-- Exact distance scaling under any Euclidean similarity `Θ(y) = c • U(y)` (`c > 0`):
`infDist (c • U x) (Θ '' H) = c * infDist x H` (for any `H : Set E3`, including empty `H`). -/
theorem infDist_similarity_eq {c : ℝ} (hc : 0 < c) (U : E3 ≃ᵢ E3) (x : E3) (H : Set E3) :
    infDist (c • U x) ((fun y => c • U y) '' H) = c * infDist x H := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hne' : ((fun y => c • U y) '' H).Nonempty := hne.image _
    have hdist (y : E3) : dist (c • U x) (c • U y) = c * dist x y := by
      rw [dist_smul₀, Real.norm_of_nonneg hc.le, U.dist_eq]
    rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
    have hbdd1 : BddBelow (range fun z : (fun y => c • U y) '' H => dist (c • U x) z.1) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
    have hbdd2 : BddBelow (range fun y : H => dist x y.1) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
    have : Nonempty H := hne.to_subtype
    have : Nonempty ((fun y => c • U y) '' H) := hne'.to_subtype
    apply le_antisymm
    · rw [Real.mul_iInf_of_nonneg hc.le]
      refine le_ciInf fun y => ?_
      exact (ciInf_le hbdd1 ⟨c • U y.1, mem_image_of_mem _ y.2⟩).trans_eq (hdist y.1)
    · refine le_ciInf fun z => ?_
      obtain ⟨y, hy, hyz⟩ := z.2
      rw [← hyz, hdist y]
      exact mul_le_mul_of_nonneg_left (ciInf_le hbdd2 ⟨y, hy⟩) hc.le

/-! ### Part 3: Homology-Level Lemma 8.2(3) and 8.2(4) on Open Planar Domains (`U : Opens ℂ`) -/

private theorem openPlaneFlatSquare_continuous' (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) :
    Continuous (openPlaneFlatSquare U E μ) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  let u₀ := v₀.1
  let k₀ := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := U)) u₀
  have hμ_triv : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => (k₀ (μ v)).2 1) v₀ := by
    have h := ((FiberBundle.continuousAt_totalSpace (ℂ →L[ℂ] ℂ) _).mp
      (hμ.2.2.2.continuous.continuousAt (x := v₀))).2
    have hb : (μ v₀).1 = u₀ := hμ.1 v₀
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.continuousAt).comp
      (by simpa only [k₀, hb] using h)
  have hsrc : ∀ᶠ v : Bundle.TotalSpace ℂ E in 𝓝 v₀, v.1 ∈ (chartAt ℂ u₀).source :=
    (FiberBundle.continuous_proj ℂ E).continuousAt
      ((chartAt ℂ u₀).open_source.mem_nhds (mem_chart_source ℂ u₀))
  refine hμ_triv.congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with v hv
  have hμv : μ v = ⟨v.1, (μ v).2⟩ := Bundle.TotalSpace.ext (hμ.1 v) (heq_of_eq rfl)
  rw [hμv]
  have ht1 : (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) u₀ ⟨v.1, (1 : ℂ)⟩).2 = 1 := by
    change (tangentBundleCore 𝓘(ℂ) U).coordChange (achart ℂ v.1) (achart ℂ u₀) v.1 1 = 1
    simp only [tangentBundleCore, achart_def, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    have hev : ((chartAt ℂ u₀) ∘ (chartAt ℂ v.1).symm) =ᶠ[𝓝 (chartAt ℂ v.1 v.1)] id := by
      have htg := (chartAt ℂ v.1).open_target.mem_nhds ((chartAt ℂ v.1).map_source (mem_chart_source ℂ v.1))
      filter_upwards [htg] with w hw
      change ((chartAt ℂ v.1).symm w).1 = w
      exact (chartAt ℂ v.1).right_inv hw
    rw [hev.fderiv_eq, fderiv_id]; rfl
  have hpair := cotangent_tangent_triv_apply hv (μ v).2 (1 : ℂ)
  rw [ht1] at hpair
  exact hpair.symm

private theorem openPlaneFlatSquare_hom' (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (u : U) (a : ℂ) (v : E u) :
    openPlaneFlatSquare U E μ ⟨u, a • v⟩ = a ^ 2 * openPlaneFlatSquare U E μ ⟨u, v⟩ := by
  unfold openPlaneFlatSquare; rw [hμ.2.1 u a v]; rfl

private theorem openPlaneFlatSquare_surj' (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (u : U) :
    Function.Surjective (fun v : E u => openPlaneFlatSquare U E μ ⟨u, v⟩) := by
  intro c
  obtain ⟨w, hw⟩ := hμ.2.2.1 ⟨u, c • ContinuousLinearMap.id ℂ ℂ⟩
  have hb : w.1 = u := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
  cases w with
  | mk b v =>
    dsimp only at hb; subst b
    refine ⟨v, ?_⟩
    have hfib := congrArg (fun p : SurfaceCotangentTotal (Y := U) => (show ℂ →L[ℂ] ℂ from p.2)) hw
    exact (congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hfib).trans (by simp)

private theorem mfderiv_openSubset_val' {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (U : TopologicalSpace.Opens X) (x : U) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → X) x = ContinuousLinearMap.id ℂ ℂ := by
  have hsrc : (chartAt ℂ x).target ∈ 𝓝 (chartAt ℂ x x) :=
    (chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
  have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x (Subtype.val : U → X) =ᶠ[𝓝 (chartAt ℂ x x)] id := by
    filter_upwards [hsrc] with w hw
    change chartAt ℂ x.1 (((chartAt ℂ x).symm w).1) = w
    exact (chartAt ℂ x).right_inv hw
  have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x (Subtype.val : U → X))
      (ContinuousLinearMap.id ℂ ℂ) (range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) x x) :=
    ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt
  exact HasMFDerivAt.mfderiv
    (⟨continuous_subtype_val.continuousAt, hfd⟩ :
      HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → X) x (ContinuousLinearMap.id ℂ ℂ))

/-- **Lemma 8.2(3) (Nested Open Planar Domains `V ≤ U : Opens ℂ`)**: restriction of a smooth spin
structure from `U` to any open subset `V ≤ U` commutes with `openPlaneSpinQuadratic` on ALL of
`geometricSingularH1 V`. -/
theorem paper_lemma_8_2_part_3_open_plane {V U : TopologicalSpace.Opens ℂ} (hVU : V ≤ U)
    (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c : geometricSingularH1 V) :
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
          change ((chartAt ℂ x).symm w).1 = w
          exact (chartAt ℂ x).right_inv hw)
        (by
          intro y
          refine contMDiffAt_iff.mpr ⟨by fun_prop, ?_⟩
          have hsrc : (chartAt ℂ y).target ∈ 𝓝 (chartAt ℂ y y) :=
            (chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
          refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
          filter_upwards [hsrc] with w hw
          change (((chartAt ℂ y).symm w).1.1 : ℂ) = w
          exact (chartAt ℂ y).right_inv hw)
    let EV := BiholomorphicSpinPullbackFiber eV (OpenSubsetSpinFiber V_in_U E)
    let μV := surfaceSpinPullbackTotal eV (OpenSubsetSpinFiber V_in_U E)
      (openSubsetSpinSquare V_in_U E μ)
    let hμV := paper_definition_8_1_part_2 eV (OpenSubsetSpinFiber V_in_U E)
      (openSubsetSpinSquare V_in_U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare V_in_U E μ hμ)
    openPlaneSpinQuadratic U E μ hμ (geometricSingularH1Map incl c) =
      openPlaneSpinQuadratic V EV μV hμV c := by
  intro incl V_in_U eV EV μV hμV
  have hQ_eq (v : Bundle.TotalSpace ℂ EV) :
      openPlaneFlatSquare U E μ ⟨incl v.1, v.2⟩ = openPlaneFlatSquare V EV μV v := by
    have hmf_eV : mfderiv 𝓘(ℂ) 𝓘(ℂ) eV v.1 = ContinuousLinearMap.id ℂ ℂ := by
      have hsrc : (chartAt ℂ v.1).target ∈ 𝓝 (chartAt ℂ v.1 v.1) :=
        (chartAt ℂ v.1).open_target.mem_nhds ((chartAt ℂ v.1).map_source (mem_chart_source ℂ v.1))
      have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) v.1 eV =ᶠ[𝓝 (chartAt ℂ v.1 v.1)] id := by
        filter_upwards [hsrc] with w hw
        change ((chartAt ℂ v.1).symm w).1 = w
        exact (chartAt ℂ v.1).right_inv hw
      have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) v.1 eV)
          (ContinuousLinearMap.id ℂ ℂ) (range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) v.1 v.1) :=
        ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt
      exact HasMFDerivAt.mfderiv
        (⟨eV.continuous.continuousAt, hfd⟩ : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) eV v.1 (ContinuousLinearMap.id ℂ ℂ))
    unfold openPlaneFlatSquare μV surfaceSpinPullbackTotal openSubsetSpinSquare openSubsetSpinSquareFiber
    change (show ℂ →L[ℂ] ℂ from (μ ⟨incl v.1, v.2⟩).2) 1 =
      ((show ℂ →L[ℂ] ℂ from (μ ⟨incl v.1, v.2⟩).2).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : V_in_U → U) (eV v.1))).comp
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) eV v.1) (1 : ℂ)
    rw [mfderiv_openSubset_val' V_in_U (eV v.1), hmf_eV]
    rfl
  let Φ : C(QuadraticLineRoots EV (openPlaneFlatSquare V EV μV),
      QuadraticLineRoots E (openPlaneFlatSquare U E μ)) :=
    ⟨fun r => ⟨⟨incl r.1.1, r.1.2⟩, (hQ_eq r.1).trans r.2⟩, by
      have hc : Continuous (fun v : Bundle.TotalSpace ℂ EV => (⟨incl v.1, v.2⟩ : Bundle.TotalSpace ℂ E)) := by
        have h1 := Pullback.continuous_lift ℂ (OpenSubsetSpinFiber V_in_U E)
          (⟨eV, eV.continuous⟩ : C(V, V_in_U))
        have h2 := Pullback.continuous_lift ℂ E (openSubsetContinuousInclusion V_in_U)
        exact h2.comp h1
      exact (hc.comp continuous_subtype_val).subtype_mk _⟩
  exact doubleCoverMonodromyH1_natural
    (quadraticLineRootProjection EV (openPlaneFlatSquare V EV μV))
    (quadraticLineRootProjection_isCoveringMap EV _
      (openPlaneFlatSquare_continuous' V EV μV hμV)
      (openPlaneFlatSquare_hom' V EV μV hμV)
      (openPlaneFlatSquare_surj' V EV μV hμV))
    (quadraticLineRootProjection_surjective EV _ (openPlaneFlatSquare_surj' V EV μV hμV))
    (quadraticLineRootDeck_free EV _ (openPlaneFlatSquare_hom' V EV μV hμV))
    (quadraticLineRootProjection_fibers EV _
      (openPlaneFlatSquare_hom' V EV μV hμV)
      (openPlaneFlatSquare_surj' V EV μV hμV))
    (quadraticLineRootProjection E (openPlaneFlatSquare U E μ))
    (quadraticLineRootProjection_isCoveringMap E _
      (openPlaneFlatSquare_continuous' U E μ hμ)
      (openPlaneFlatSquare_hom' U E μ hμ)
      (openPlaneFlatSquare_surj' U E μ hμ))
    (quadraticLineRootProjection_surjective E _ (openPlaneFlatSquare_surj' U E μ hμ))
    (quadraticLineRootDeck_free E _ (openPlaneFlatSquare_hom' U E μ hμ))
    (quadraticLineRootProjection_fibers E _
      (openPlaneFlatSquare_hom' U E μ hμ)
      (openPlaneFlatSquare_surj' U E μ hμ))
    incl Φ (fun _ => rfl)
    (fun r hEq => quadraticLineRootDeck_free EV _ (openPlaneFlatSquare_hom' V EV μV hμV) r
      (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq
        ((Bundle.TotalSpace.mk_injective (incl r.1.1)) (congrArg Subtype.val hEq)))))) c

/-- **Lemma 8.2(4) (EVERY Open Planar Domain `U : Opens ℂ`)**: smoothly spin-isomorphic structures
on `U` have identical `openPlaneSpinQuadratic` on ALL of `geometricSingularH1 U`. -/
theorem paper_lemma_8_2_part_4_open_plane (U : TopologicalSpace.Opens ℂ) (E₁ E₂ : U → Type*)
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
    openPlaneSpinQuadratic U E₁ μ₁ hμ₁ c = openPlaneSpinQuadratic U E₂ μ₂ hμ₂ c := by
  obtain ⟨G, hGlin, hGμ, -, -⟩ := hiso
  have hGbase (v : Bundle.TotalSpace ℂ E₁) : (G v).1 = v.1 := by
    obtain ⟨f, hf⟩ := hGlin v.1
    exact congrArg Bundle.TotalSpace.proj (hf v.2)
  have hQeq (v : Bundle.TotalSpace ℂ E₁) :
      openPlaneFlatSquare U E₂ μ₂ (G v) = openPlaneFlatSquare U E₁ μ₁ v := by
    unfold openPlaneFlatSquare
    rw [hGμ v]
  let Φ : C(QuadraticLineRoots E₁ (openPlaneFlatSquare U E₁ μ₁),
      QuadraticLineRoots E₂ (openPlaneFlatSquare U E₂ μ₂)) :=
    ⟨fun r => ⟨G r.1, (hQeq r.1).trans r.2⟩,
      (G.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hnat := doubleCoverMonodromyH1_natural
    (quadraticLineRootProjection E₁ (openPlaneFlatSquare U E₁ μ₁))
    (quadraticLineRootProjection_isCoveringMap E₁ _
      (openPlaneFlatSquare_continuous' U E₁ μ₁ hμ₁)
      (openPlaneFlatSquare_hom' U E₁ μ₁ hμ₁)
      (openPlaneFlatSquare_surj' U E₁ μ₁ hμ₁))
    (quadraticLineRootProjection_surjective E₁ _ (openPlaneFlatSquare_surj' U E₁ μ₁ hμ₁))
    (quadraticLineRootDeck_free E₁ _ (openPlaneFlatSquare_hom' U E₁ μ₁ hμ₁))
    (quadraticLineRootProjection_fibers E₁ _
      (openPlaneFlatSquare_hom' U E₁ μ₁ hμ₁)
      (openPlaneFlatSquare_surj' U E₁ μ₁ hμ₁))
    (quadraticLineRootProjection E₂ (openPlaneFlatSquare U E₂ μ₂))
    (quadraticLineRootProjection_isCoveringMap E₂ _
      (openPlaneFlatSquare_continuous' U E₂ μ₂ hμ₂)
      (openPlaneFlatSquare_hom' U E₂ μ₂ hμ₂)
      (openPlaneFlatSquare_surj' U E₂ μ₂ hμ₂))
    (quadraticLineRootProjection_surjective E₂ _ (openPlaneFlatSquare_surj' U E₂ μ₂ hμ₂))
    (quadraticLineRootDeck_free E₂ _ (openPlaneFlatSquare_hom' U E₂ μ₂ hμ₂))
    (quadraticLineRootProjection_fibers E₂ _
      (openPlaneFlatSquare_hom' U E₂ μ₂ hμ₂)
      (openPlaneFlatSquare_surj' U E₂ μ₂ hμ₂))
    (ContinuousMap.id U) Φ (fun r => hGbase r.1)
    (fun r hEq => quadraticLineRootDeck_free E₁ _ (openPlaneFlatSquare_hom' U E₁ μ₁ hμ₁) r
      (Subtype.ext (G.injective (congrArg Subtype.val hEq)))) c
  have hid : geometricSingularH1Map (ContinuousMap.id U) c = c := by
    have h := ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_id (TopCat.of U)
    exact congrArg (fun f : geometricSingularH1 U ⟶ geometricSingularH1 U => f c) h
  rw [hid] at hnat
  exact hnat.symm

/-! ### Part 4: Abstract Definition 8.1(3) Interface for Lemma 8.4 (`genusOneSpinArf`) -/

private theorem meromorphicNFBundleSection_to_actualSpinMeromorphic (L : PeriodPair)
    (E : PeriodTorus L → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [fb : FiberBundle ℂ E] [vb : VectorBundle ℂ ℂ E] [ha : ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ_cont : Continuous μ)
    (hbase : ∀ v : Bundle.TotalSpace ℂ E, (μ v).1 = v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b, a • v⟩).2) = a ^ 2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b, v⟩).2))
    (hsurj : Function.Surjective μ)
    (criterion : ∀ (S : ∀ y, E y) (q : PeriodTorus L),
      (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) y) →
      (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
       ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b, S b⟩) q))
    (S : ∀ b, E b) (hS : MeromorphicNFBundleSection E S) :
    ActualSpinMeromorphicSection L E μ hμ_cont hbase hhom hsurj S := by
  let χ := actualSpinCharacter L E μ hμ_cont hbase hhom hsurj
  let G := actualSpinModel L E μ hμ_cont hbase hhom hsurj
  have hG := actualSpinModel_linear L E μ hμ_cont hbase hhom hsurj
  have hμG := actualSpinModel_square L E μ hμ_cont hbase hhom hsurj
  intro q
  obtain ⟨R, f, hf_nf, hRep⟩ := meromorphic_bundle_section_local_representation E S hS q
  let e := (analyticMultiplierBundleCore L χ).localTriv q
  let : MemTrivializationAtlas e := ⟨⟨q, rfl⟩⟩
  let U : ∀ y, E y := fun y => (spinModelFiberEquiv L χ E G hG y) (e.symm y 1)
  have hGU (y : PeriodTorus L) : G ⟨y, e.symm y 1⟩ = ⟨y, U y⟩ :=
    spinModelFiberEquiv_total L χ E G hG y (e.symm y 1)
  have hU_cont : ∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, U b⟩ : Bundle.TotalSpace ℂ E)) y := by
    have hq_base : q ∈ e.baseSet := mem_chart_source ℂ q
    filter_upwards [e.open_baseSet.mem_nhds hq_base] with y hy
    have h1 : ContinuousAt (fun b => (⟨b, e.symm b 1⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)) y := by
      have hpair : ContinuousAt (fun b : PeriodTorus L => (b, (1 : ℂ))) y :=
        continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp
        (g := fun z : PeriodTorus L × ℂ => (⟨z.1, e.symm z.1 z.2⟩ : (analyticMultiplierBundleCore L χ).TotalSpace))
        (f := fun b : PeriodTorus L => (b, (1 : ℂ)))
        (e.continuousOn_symm.continuousAt
          (e.open_target.mem_nhds (e.mem_target.mpr hy : (y, (1 : ℂ)) ∈ e.target))) hpair
    exact (G.continuous.continuousAt.comp h1).congr (Filter.Eventually.of_forall fun b => hGU b)
  have hU_hol : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun b => (⟨b, U b⟩ : Bundle.TotalSpace ℂ E)) q := by
    refine (criterion U q hU_cont).mpr ?_
    have hq_base : q ∈ e.baseSet := mem_chart_source ℂ q
    have hs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun b => (⟨b, e.symm b 1⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)) q := by
      have hh := (e.contMDiffOn_symm (IB := 𝓘(ℂ)) (n := ω)).contMDiffAt
        (e.open_target.mem_nhds (e.mem_target.mpr hq_base : (q, (1 : ℂ)) ∈ e.target))
      refine (hh.comp q (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hq_base] with b hb
      exact e.mk_symm hb 1
    have hsq := (multiplierSpinCotangentMap_analytic L χ).contMDiffAt.comp q hs
    exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => by
      change μ ⟨b, U b⟩ = multiplierSpinCotangentMap L χ ⟨b, e.symm b 1⟩
      rw [← hGU b, hμG])
  have hUq_ne : U q ≠ 0 := by
    intro h0
    have h1 := spinLocalUnitFrame_nonzero L χ E G hG q q (mem_chart_source ℂ q)
    rw [hGU q, h0] at h1
    exact h1 rfl
  let cq := chartAt ℂ q
  let tr := trivializationAt ℂ E q
  have hq_src : q ∈ cq.source := mem_chart_source ℂ q
  have hq_tgt : cq q ∈ cq.target := cq.map_source hq_src
  have hq_tr : q ∈ tr.baseSet := mem_baseSet_trivializationAt ℂ E q
  have hR_hol : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun b => (⟨b, R b⟩ : Bundle.TotalSpace ℂ E)) q := hRep.self_of_nhds.1
  let r_fn : ℂ → ℂ := bundleSectionLocalCoefficient E R q q
  let u_fn : ℂ → ℂ := bundleSectionLocalCoefficient E U q q
  have hinv_hol := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q) hq_tgt
  have hr_an : AnalyticAt ℂ r_fn (cq q) := by
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (tr ⟨y, R y⟩).2) q :=
      (((tr.contMDiffOn (IB := 𝓘(ℂ)) (n := ω)).contMDiffAt
        (tr.open_source.mem_nhds (tr.mem_source.mpr hq_tr))).comp q hR_hol).snd
    have h1' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (tr ⟨y, R y⟩).2) (cq.symm (cq q)) := by
      rwa [cq.left_inv hq_src]
    exact (h1'.comp (cq q) hinv_hol).contDiffAt.analyticAt
  have hu_an : AnalyticAt ℂ u_fn (cq q) := by
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (tr ⟨y, U y⟩).2) q :=
      (((tr.contMDiffOn (IB := 𝓘(ℂ)) (n := ω)).contMDiffAt
        (tr.open_source.mem_nhds (tr.mem_source.mpr hq_tr))).comp q hU_hol).snd
    have h1' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (tr ⟨y, U y⟩).2) (cq.symm (cq q)) := by
      rwa [cq.left_inv hq_src]
    exact (h1'.comp (cq q) hinv_hol).contDiffAt.analyticAt
  have hu_ne : u_fn (cq q) ≠ 0 := fun h0 =>
    hUq_ne ((bundleSectionLocalCoefficient_zero_iff E U q q q hq_src hq_tr).mp h0)
  have hα_an : AnalyticAt ℂ (fun z => r_fn z / u_fn z) (cq q) := hr_an.div hu_an hu_ne
  have htend : Tendsto cq.symm (𝓝 (cq q)) (𝓝 q) := by
    simpa only [cq.left_inv hq_src] using (cq.symm.continuousAt hq_tgt).tendsto
  have hcoeff_eq : spinMeromorphicLocalCoefficient L χ E G S q =ᶠ[𝓝 (cq q)]
      fun z => f z * (r_fn z / u_fn z) := by
    filter_upwards [htend.eventually hRep, htend.eventually (tr.open_baseSet.mem_nhds hq_tr),
      htend.eventually (e.open_baseSet.mem_nhds (mem_chart_source ℂ q)),
      cq.open_target.mem_nhds hq_tgt,
      hu_an.continuousAt.eventually_ne hu_ne] with z hRz htr_z he_z hz_tgt huz_ne
    let y := cq.symm z
    have hcy : cq y = z := cq.right_inv hz_tgt
    have hRU : R y = (r_fn z / u_fn z) • U y := by
      let A := tr.continuousLinearEquivAt ℂ y htr_z
      apply A.injective
      rw [map_smul]
      change r_fn z = (r_fn z / u_fn z) * u_fn z
      exact (div_mul_cancel₀ _ huz_ne).symm
    have hSU : S y = (f z * (r_fn z / u_fn z)) • U y := by
      rw [hRz.2.2, hcy, hRU, smul_smul]
    change (e (G.symm ⟨y, S y⟩)).2 = f z * (r_fn z / u_fn z)
    rw [hSU]
    have hGsym_smul : G.symm ⟨y, (f z * (r_fn z / u_fn z)) • U y⟩ =
        ⟨y, (f z * (r_fn z / u_fn z)) • e.symm y 1⟩ := by
      apply G.injective
      rw [G.apply_symm_apply]
      obtain ⟨lin, hlin⟩ := hG y
      rw [hlin, map_smul]
      have hlin1 : ⟨y, lin (e.symm y 1)⟩ = (⟨y, U y⟩ : Bundle.TotalSpace ℂ E) :=
        (hlin (e.symm y 1)).symm.trans (hGU y)
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg ((f z * (r_fn z / u_fn z)) • ·)
        (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hlin1).2).symm))
    rw [hGsym_smul]
    have hlin_e := (e.linear ℂ he_z).map_smul (f z * (r_fn z / u_fn z)) (e.symm y 1)
    change (e ⟨y, (f z * (r_fn z / u_fn z)) • e.symm y 1⟩).2 = f z * (r_fn z / u_fn z)
    rw [show (e ⟨y, (f z * (r_fn z / u_fn z)) • e.symm y 1⟩).2 =
      (f z * (r_fn z / u_fn z)) • (e ⟨y, e.symm y 1⟩).2 from hlin_e]
    have he1 : (e ⟨y, e.symm y 1⟩).2 = 1 :=
      (e.continuousLinearEquivAt ℂ y he_z).apply_symm_apply 1
    rw [he1, smul_eq_mul, mul_one]
  exact (hf_nf.meromorphicAt.mul hα_an.meromorphicAt).congr (hcoeff_eq.symm.filter_mono nhdsWithin_le_nhds)

/-- Definition `8.1(3)` canonical holomorphic vector bundle atlas on a spin line `(E, μ)`,
characterized by the paper's local-section square holomorphy criterion. -/
structure SpinHolomorphicAtlas {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)) where
  fb : FiberBundle ℂ E
  vb : letI := fb; VectorBundle ℂ ℂ E
  ha : letI := fb; letI := vb; ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)
  criterion : letI := fb; ∀ (S : ∀ y, E y) (q : Y),
    (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) y) →
    (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
     ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b, S b⟩) q)

/-- Meromorphic section of `E` in the Definition `8.1(3)` holomorphic atlas `H`. -/
def SpinHolomorphicAtlas.IsMeromorphicSection {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    {μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)}
    (H : SpinHolomorphicAtlas E μ) (S : ∀ b, E b) : Prop :=
  letI := H.fb
  letI := H.vb
  MeromorphicNFBundleSection E S

/-- Every smooth spin structure `(E, μ, hμ)` admits a `SpinHolomorphicAtlas E μ` (from
`paper_definition_8_1_part_3`). -/
theorem spinHolomorphicAtlas_exists {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)) (hμ : IsSurfaceSpinSquare E μ) :
    Nonempty (SpinHolomorphicAtlas E μ) := by
  obtain ⟨fb, vb, ha, -, -, -, criterion, -⟩ := paper_definition_8_1_part_3 E μ hμ
  exact ⟨⟨fb, vb, ha, criterion⟩⟩

/-- **Lemma 8.4 (Abstract `IsSurfaceSpinSquare` + Canonical `8.1(3)` Holomorphic Atlas Interface)**:
for any period torus `PeriodTorus L` (in particular `rhombicPeriodPair t ht`), any smooth spin
structure `(E, μ, hμ)` equipped with its canonical Definition `8.1(3)` holomorphic bundle atlas
`H : SpinHolomorphicAtlas E μ`, and any meromorphic section `S` (`H.IsMeromorphicSection S`):
1. If `μ(S) = dz` away from `L.lattice`, then `genusOneSpinArf = -1` (odd).
2. If `μ(S) = (℘_L - c) dz` away from `L.lattice` (in particular `c = e(t)`), then
   `genusOneSpinArf = 1` (even). -/
theorem paper_lemma_8_4_genus_one (L : PeriodPair)
    (E : PeriodTorus L → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [fbE : FiberBundle ℂ E] [vbE : VectorBundle ℂ ℂ E] [vrE : VectorBundle ℝ ℂ E]
    [hsE : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ)]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : IsSurfaceSpinSquare E μ)
    (H : SpinHolomorphicAtlas E μ) :
    let hL : IsCompactGenusOne (PeriodTorus L) := ⟨L, ⟨Homeomorph.refl _⟩⟩
    (∀ (S : ∀ b, E b), H.IsMeromorphicSection S →
      (∀ z ∉ L.lattice, μ ⟨periodTorusProjection L z, S (periodTorusProjection L z)⟩ =
        ⟨periodTorusProjection L z, ContinuousLinearMap.id ℂ ℂ⟩) →
      genusOneSpinArf hL E μ hμ = -1) ∧
    (∀ (c : ℂ) (S : ∀ b, E b), H.IsMeromorphicSection S →
      (∀ z ∉ L.lattice, μ ⟨periodTorusProjection L z, S (periodTorusProjection L z)⟩ =
        ⟨periodTorusProjection L z, (L.weierstrassP z - c) • ContinuousLinearMap.id ℂ ℂ⟩) →
      genusOneSpinArf hL E μ hμ = 1) := by
  intro hL
  have hχeq : @actualSpinCharacter L E _ _ _ _ fbE vbE μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 =
      @actualSpinCharacter L E _ _ _ _ H.fb H.vb μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 :=
    spinModel_character_unique L E _
      (@actualSpinModel L E _ _ _ _ fbE vbE μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1) μ
      (@actualSpinModel_square L E _ _ _ _ fbE vbE μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1) _
      (@actualSpinModel L E _ _ _ _ H.fb H.vb μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1)
      (@actualSpinModel_square L E _ _ _ _ H.fb H.vb μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1)
  have harf_eq : @actualSpinArf L E _ _ _ _ fbE vbE μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 =
      @actualSpinArf L E _ _ _ _ H.fb H.vb μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 := by
    simp only [actualSpinArf_eq_model, hχeq]
  constructor
  · intro S hS hsq
    rw [genusOneSpinArf_torus_eq L hL E μ hμ, harf_eq]
    exact @actualSpin_meromorphic_dz_odd L E _ _ _ _ H.fb H.vb μ
      hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 S
      (@meromorphicNFBundleSection_to_actualSpinMeromorphic L E _ _ _ _ H.fb H.vb H.ha μ
        hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 H.criterion S hS) hsq
  · intro c S hS hsq
    rw [genusOneSpinArf_torus_eq L hL E μ hμ, harf_eq]
    exact @actualSpin_meromorphic_wp_even L E _ _ _ _ H.fb H.vb μ
      hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 c S
      (@meromorphicNFBundleSection_to_actualSpinMeromorphic L E _ _ _ _ H.fb H.vb H.ha μ
        hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1 H.criterion S hS) hsq

/-! ### Part 5: Complete Lemma 10.5(2) Bundle -/

/-- **Complete Lemma 10.5(2) (`lem:root-upper(2)`)**: for `0 < t ≤ 1/4`, bundles all three
conclusions: `1/2 + (t/π) log 2 ∈ (1/2, 1)`, `f_Q(q/2) < -q < 0`, and
`G(t, 1/2 + (t/π) log 2) < 0`. -/
theorem paper_lemma_10_5_part_2_full {t : ℝ} (ht : 0 < t) (htu : t ≤ 1 / 4) :
    smallVerticalUpper t ∈ Ioo (1 / 2 : ℝ) 1 ∧
    jacobiRealE (-(leftNome t) ^ 2) (leftNome t / 2) < -(leftNome t) ∧
    (thetaG t (smallVerticalUpper t)).re < 0 := by
  have hmem := smallVerticalUpper_mem_unit ht htu
  refine ⟨⟨?_, hmem.2⟩,
    jacobiRealE_half_q_lt_neg_q (leftNome_pos t) (leftNome_lt_one_hundredth ht htu).le,
    thetaG_re_smallVerticalUpper_neg ht htu⟩
  unfold smallVerticalUpper
  have hpos : 0 < t / Real.pi * Real.log 2 :=
    mul_pos (div_pos ht Real.pi_pos) (Real.log_pos (by norm_num))
  linarith

end TwoAxisHelicoid.Paper
