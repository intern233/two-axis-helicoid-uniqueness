import TwoAxisHelicoid.RegularMinimalDistanceMaximum
import TwoAxisHelicoid.MinimalQuadraticSlabBarrier
import TwoAxisHelicoid.ThinSlabBallComponents
import TwoAxisHelicoid.TubeFalseBranchTwinCount

/-!
# Generic transverse radii for fixed centers on regular minimal surfaces (Node B8c)

For any fixed center `c ∈ ℝ³` and any regular minimal surface `Y : M → ℝ³`, the squared distance
function `f(w) = ‖X(w) - c‖²` in local conformal harmonic coordinates satisfies `Δ f = 4 λ² > 0`.
Hence at every point at least one diagonal second partial (`∂_1² f` or `∂_I² f`) is nonzero, so
locally the critical locus `{∇ f = 0}` embeds into a single `C¹` curve along which `df = 0`.
By 1D Sard (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), the set of critical
squared radii has Lebesgue measure zero, and therefore:

* `minimal_surface_critical_sq_radii_null`: `volume` of critical squared distances to `c` is `0`.
* `minimal_surface_dense_regular_radii`: for any fixed center `c`, radii `r > 0` for which
  `sphere c r` is transverse to `Y` are dense in `(0, ∞)` (and exist in every nonempty `(a, b)`).
* `thin_slab_transverse_subball_closed_disk_generic`: given a closed minimal disk `V` and fixed
  center `c`, every open radius interval `(r₁, r₂)` with `frontier V` outside `closedBall c r₂`
  contains a radius `r` cutting out compact closed topological disks on every subball component.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology MeasureTheory Laplacian InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On a regular harmonic immersion, the squared distance to any fixed center `c` has strictly
positive Laplacian, so at least one diagonal second partial is nonzero. -/
theorem harmonic_immersion_sqDist_diag_ne_zero {Z : ℂ → Fin 3 → ℝ} {w₀ : ℂ}
    (hH : HarmonicAt Z w₀) (hInj : Function.Injective (fderiv ℝ Z w₀)) (c : Fin 3 → ℝ) :
    let f : ℂ → ℝ := fun w => (Z w - c) ⬝ᵥ (Z w - c)
    AnalyticAt ℝ f w₀ ∧
      (planePartial 1 (planePartial 1 f) w₀ ≠ 0 ∨ planePartial I (planePartial I f) w₀ ≠ 0) := by
  intro f
  let Zc : ℂ → Fin 3 → ℝ := fun w => Z w - c
  have hHc : HarmonicAt Zc w₀ := hH.sub (harmonicAt_const c)
  have hA : AnalyticAt ℝ Zc w₀ := analyticAt_pi_iff.mpr fun j =>
    _root_.HarmonicAt.analyticAt (hHc.comp_CLM (ContinuousLinearMap.proj j))
  have hfA : AnalyticAt ℝ f w₀ :=
    (spatialDotBilinear.analyticAt_bilinear (Zc w₀, Zc w₀)).comp₂ hA hA
  refine ⟨hfA, ?_⟩
  have hlap : (Δ f) w₀ =
      2 * (planePartial 1 Zc w₀ ⬝ᵥ planePartial 1 Zc w₀ +
           planePartial I Zc w₀ ⬝ᵥ planePartial I Zc w₀) := by
    have h1 := spatial_laplacian_dot hA hA
    have hzero : (Δ Zc) w₀ = 0 := hHc.2.self_of_nhds
    change (Δ (fun w => Zc w ⬝ᵥ Zc w)) w₀ = _
    rw [h1, hzero, dotProduct_zero, zero_dotProduct]
    ring
  have hZ1 : planePartial 1 Zc w₀ ≠ 0 := by
    have hZdiff : DifferentiableAt ℝ Z w₀ :=
      (analyticAt_pi_iff.mpr fun j =>
        _root_.HarmonicAt.analyticAt (hH.comp_CLM (ContinuousLinearMap.proj j))).differentiableAt
    have hd : fderiv ℝ Zc w₀ = fderiv ℝ Z w₀ :=
      (hZdiff.hasFDerivAt.sub_const c).fderiv
    change fderiv ℝ Zc w₀ 1 ≠ 0
    rw [hd]
    intro h0
    exact one_ne_zero (hInj (h0.trans (map_zero _).symm))
  have hpos1 : 0 < planePartial 1 Zc w₀ ⬝ᵥ planePartial 1 Zc w₀ := by
    have hne : ∃ j : Fin 3, planePartial 1 Zc w₀ j ≠ 0 := by
      by_contra h
      push Not at h
      exact hZ1 (funext h)
    obtain ⟨j, hj⟩ := hne
    rw [dotProduct]
    refine lt_of_lt_of_le (mul_self_pos.mpr hj) ?_
    exact Finset.single_le_sum (fun i _ => mul_self_nonneg (planePartial 1 Zc w₀ i)) (Finset.mem_univ j)
  have hnnI : 0 ≤ planePartial I Zc w₀ ⬝ᵥ planePartial I Zc w₀ := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (planePartial I Zc w₀ i)
  have hpos : 0 < (Δ f) w₀ := by rw [hlap]; linarith
  rw [laplacian_plane_partials hfA] at hpos
  by_contra hboth
  push Not at hboth
  linarith

/-- Helper: given a real-linear map `L : ℂ →L[ℝ] ℂ` with nonzero Jacobian, construct the
corresponding `ℂ ≃L[ℝ] ℂ`. -/
private noncomputable def complexCLEOfJacobian {L : ℂ →L[ℝ] ℂ}
    (hJ : planeRealJacobian L ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨tube_twin_injective_of_jacobian hJ,
     LinearMap.injective_iff_surjective.mp (tube_twin_injective_of_jacobian hJ)⟩).toContinuousLinearEquiv

private theorem complexCLEOfJacobian_coe {L : ℂ →L[ℝ] ℂ} (hJ : planeRealJacobian L ≠ 0) :
    (complexCLEOfJacobian hJ : ℂ →L[ℝ] ℂ) = L := by
  ext z
  rfl

/-- Local Sard lemma: if `f : ℂ → ℝ` is real-analytic at `w₀` and has a nonzero diagonal second
partial at `w₀`, then there is a neighborhood `W ∈ 𝓝 w₀` whose critical values have Lebesgue
measure zero. -/
theorem analytic_critical_values_null_local {f : ℂ → ℝ} {w₀ : ℂ}
    (hfA : AnalyticAt ℝ f w₀)
    (hnd : planePartial 1 (planePartial 1 f) w₀ ≠ 0 ∨
      planePartial I (planePartial I f) w₀ ≠ 0) :
    ∃ W ∈ 𝓝 w₀, volume (f '' (W ∩ {w | fderiv ℝ f w = 0})) = 0 := by
  -- Abstract helper: if `Φ : ℂ → ℂ` is analytic at `w₀`, `det DΦ(w₀) ≠ 0`, and along an affine
  -- real line `ℓ : ℝ → ℂ` every critical point `w` satisfies `Φ w = ℓ (proj w)`, then `f` sends
  -- critical points near `w₀` into a measure-zero set.
  have core : ∀ (Φ : ℂ → ℂ) (ℓ : ℝ →L[ℝ] ℂ) (proj : ℂ → ℝ),
      AnalyticAt ℝ Φ w₀ → planeRealJacobian (fderiv ℝ Φ w₀) ≠ 0 →
      (∀ w, fderiv ℝ f w = 0 → Φ w = ℓ (proj w)) →
      ∃ W ∈ 𝓝 w₀, volume (f '' (W ∩ {w | fderiv ℝ f w = 0})) = 0 := by
    intro Φ ℓ proj hΦA hJ0 hline
    have hΦC1 : ContDiffAt ℝ 1 Φ w₀ := hΦA.contDiffAt.of_le (by exact le_top)
    have hstrict0 : HasStrictFDerivAt Φ (complexCLEOfJacobian hJ0 : ℂ →L[ℝ] ℂ) w₀ := by
      rw [complexCLEOfJacobian_coe]
      exact hΦC1.hasStrictFDerivAt one_ne_zero
    let eΦ := hstrict0.toOpenPartialHomeomorph Φ
    have hw0_src : w₀ ∈ eΦ.source := hstrict0.mem_toOpenPartialHomeomorph_source
    have hJac_cont : ContinuousAt (fun w => planeRealJacobian (fderiv ℝ Φ w)) w₀ := by
      have hfd_cont : ContinuousAt (fderiv ℝ Φ) w₀ := hΦC1.continuousAt_fderiv one_ne_zero
      unfold planeRealJacobian
      have h1 : ContinuousAt (fun w => fderiv ℝ Φ w 1) w₀ :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp hfd_cont
      have hI : ContinuousAt (fun w => fderiv ℝ Φ w I) w₀ :=
        (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).continuous.continuousAt.comp hfd_cont
      exact ((Complex.continuous_re.continuousAt.comp h1).mul
          (Complex.continuous_im.continuousAt.comp hI)).sub
        ((Complex.continuous_im.continuousAt.comp h1).mul
          (Complex.continuous_re.continuousAt.comp hI))
    have hW_mem : {w | w ∈ eΦ.source ∧ DifferentiableAt ℝ f w ∧
        DifferentiableAt ℝ Φ w ∧ planeRealJacobian (fderiv ℝ Φ w) ≠ 0} ∈ 𝓝 w₀ := by
      refine Filter.inter_mem (eΦ.open_source.mem_nhds hw0_src) ?_
      refine Filter.inter_mem (hfA.eventually_analyticAt.mono fun _ h => h.differentiableAt) ?_
      refine Filter.inter_mem (hΦA.eventually_analyticAt.mono fun _ h => h.differentiableAt) ?_
      exact hJac_cont.eventually_ne hJ0
    refine ⟨_, hW_mem, ?_⟩
    set W := {w | w ∈ eΦ.source ∧ DifferentiableAt ℝ f w ∧
      DifferentiableAt ℝ Φ w ∧ planeRealJacobian (fderiv ℝ Φ w) ≠ 0}
    let γ : ℝ → ℂ := fun t => eΦ.symm (ℓ t)
    let h : ℝ → ℝ := f ∘ γ
    let S : Set ℝ := {t : ℝ | ∃ w ∈ W, fderiv ℝ f w = 0 ∧ proj w = t}
    have hsub : f '' (W ∩ {w | fderiv ℝ f w = 0}) ⊆ h '' S := by
      rintro _ ⟨w, ⟨hwW, hcrit⟩, rfl⟩
      refine ⟨proj w, ⟨w, hwW, hcrit, rfl⟩, ?_⟩
      change f (eΦ.symm (ℓ (proj w))) = f w
      rw [← hline w hcrit]
      have hΦeq : Φ w = eΦ w := rfl
      rw [hΦeq, eΦ.left_inv hwW.1]
    refine measure_mono_null hsub ?_
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro t ht
      obtain ⟨w, hwW, hcrit, rfl⟩ := ht
      have hΦeq : Φ w = eΦ w := rfl
      have hlinew : ℓ (proj w) = eΦ w := (hline w hcrit).symm.trans hΦeq
      have hesymm_cont : ContinuousAt eΦ.symm (Φ w) :=
        eΦ.symm.continuousAt (hΦeq ▸ eΦ.map_source hwW.1)
      have hesymm_right : ∀ᶠ y in 𝓝 (Φ w), Φ (eΦ.symm y) = y := by
        filter_upwards [eΦ.open_target.mem_nhds (hΦeq ▸ eΦ.map_source hwW.1)] with y hy
        exact eΦ.right_inv hy
      have hinv : HasFDerivAt eΦ.symm (complexCLEOfJacobian hwW.2.2.2).symm.toContinuousLinearMap (Φ w) := by
        have hfw : HasFDerivAt Φ (complexCLEOfJacobian hwW.2.2.2 : ℂ →L[ℝ] ℂ) (eΦ.symm (Φ w)) := by
          rw [hΦeq, eΦ.left_inv hwW.1, complexCLEOfJacobian_coe]
          exact hwW.2.2.1.hasFDerivAt
        exact HasFDerivAt.of_local_left_inverse hesymm_cont hfw hesymm_right
      have hγ : HasFDerivAt γ ((complexCLEOfJacobian hwW.2.2.2).symm.toContinuousLinearMap.comp ℓ) (proj w) := by
        have h1 : HasFDerivAt eΦ.symm (complexCLEOfJacobian hwW.2.2.2).symm.toContinuousLinearMap (ℓ (proj w)) := by
          rwa [← hline w hcrit]
        exact h1.comp (proj w) ℓ.hasFDerivAt
      have hγval : γ (proj w) = w := by
        change eΦ.symm (ℓ (proj w)) = w
        rw [hlinew, eΦ.left_inv hwW.1]
      have hf_at : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) (γ (proj w)) := by
        rw [hγval, ← hcrit]
        exact hwW.2.1.hasFDerivAt
      have hcomp := hf_at.comp (proj w) hγ
      simpa only [ContinuousLinearMap.zero_comp] using hcomp.hasFDerivWithinAt (s := S)
    · intro _ _
      simp
  rcases hnd with h1 | h2
  · let g₁ : ℂ → ℝ := planePartial 1 f
    have hg₁A : AnalyticAt ℝ g₁ w₀ := planePartial_analyticAt hfA 1
    let Φ : ℂ → ℂ := fun w => Complex.ofRealCLM (g₁ w) + Complex.imCLM w • I
    have hΦA : AnalyticAt ℝ Φ w₀ :=
      (Complex.ofRealCLM.analyticAt (g₁ w₀) |>.comp hg₁A).add
        ((ContinuousLinearMap.smulRight Complex.imCLM I).analyticAt w₀)
    have hL : HasFDerivAt Φ
        (Complex.ofRealCLM.comp (fderiv ℝ g₁ w₀) + ContinuousLinearMap.smulRight Complex.imCLM I) w₀ :=
      (Complex.ofRealCLM.hasFDerivAt.comp w₀ hg₁A.differentiableAt.hasFDerivAt).add
        (ContinuousLinearMap.smulRight Complex.imCLM I).hasFDerivAt
    have hJ : planeRealJacobian (fderiv ℝ Φ w₀) ≠ 0 := by
      rw [hL.fderiv]
      unfold planeRealJacobian
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply,
        Complex.one_im, Complex.I_im, zero_smul, one_smul, add_zero, zero_add, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, mul_one, zero_mul,
        sub_zero]
      exact h1
    refine core Φ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) I) Complex.im
      hΦA hJ ?_
    intro w hcrit
    have hg0 : g₁ w = 0 := by
      change fderiv ℝ f w 1 = 0
      rw [hcrit]
      rfl
    simp [Φ, hg0]
  · let g₂ : ℂ → ℝ := planePartial I f
    have hg₂A : AnalyticAt ℝ g₂ w₀ := planePartial_analyticAt hfA I
    let Φ : ℂ → ℂ := fun w => Complex.ofRealCLM (Complex.reCLM w) + g₂ w • I
    have hΦA : AnalyticAt ℝ Φ w₀ :=
      ((Complex.ofRealCLM.comp Complex.reCLM).analyticAt w₀).add
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) I).analyticAt (g₂ w₀) |>.comp hg₂A)
    have hL : HasFDerivAt Φ
        (Complex.ofRealCLM.comp Complex.reCLM +
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) I).comp (fderiv ℝ g₂ w₀)) w₀ :=
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.add
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) I).hasFDerivAt.comp w₀
          hg₂A.differentiableAt.hasFDerivAt)
    have hJ : planeRealJacobian (fderiv ℝ Φ w₀) ≠ 0 := by
      rw [hL.fderiv]
      unfold planeRealJacobian
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.one_re, Complex.I_re, Complex.ofReal_zero, Complex.ofReal_one,
        zero_add, Complex.add_re, Complex.add_im, Complex.one_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, one_mul]
      exact h2
    refine core Φ Complex.ofRealCLM Complex.re hΦA hJ ?_
    intro w hcrit
    have hg0 : g₂ w = 0 := by
      change fderiv ℝ f w I = 0
      rw [hcrit]
      rfl
    simp [Φ, hg0]

/-- Critical squared distances to a fixed center `c` on a second-countable regular minimal surface
have Lebesgue measure zero in `ℝ`. -/
theorem minimal_surface_critical_sq_radii_null {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (c : SurfaceEuclideanSpace) :
    let X := coordinateToEuclidean ∘ Y
    let Crit := {q : M | ∀ p : M, q ∈ (chartAt ℂ p).source → ∀ v : ℂ,
      ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v),
        c - X q⟫ = 0}
    volume ((fun q => dist (X q) c ^ 2) '' Crit) = 0 := by
  intro X Crit
  let cCoord : Fin 3 → ℝ := WithLp.ofLp c
  have hcEq : ∀ y : Fin 3 → ℝ, dist (coordinateToEuclidean y) c ^ 2 = (y - cCoord) ⬝ᵥ (y - cCoord) := by
    intro y
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have hsub : coordinateToEuclidean y - c = coordinateToEuclidean (y - cCoord) := by
      ext i
      rfl
    rw [hsub]
    change ∑ i : Fin 3, (y i - cCoord i) * (y i - cCoord i) = _
    simp [dotProduct, Pi.sub_apply]
  have localNull : ∀ q₀ : M, ∃ U ∈ 𝓝 q₀, volume ((fun q => dist (X q) c ^ 2) '' (U ∩ Crit)) = 0 := by
    intro q₀
    let e := chartAt ℂ q₀
    have hq0_src : q₀ ∈ e.source := mem_chart_source ℂ q₀
    have hq0_tgt : e q₀ ∈ e.target := e.map_source hq0_src
    have hreg := regular q₀ (e q₀) hq0_tgt
    have hmin_ev : ∀ᶠ w in 𝓝 (e q₀), coordinateMeanCurvature (Y ∘ e.symm) w = 0 := by
      filter_upwards [e.open_target.mem_nhds hq0_tgt] with w hw
      exact minimal_surface_chart_meanCurvature_zero regular minimal (regular q₀) hw
    obtain ⟨k, hkz, _, hk_symm, hmetric, hHarm, _⟩ :=
      regular_minimal_chart_actual_complex_data (hreg.1.of_le (by norm_num)) hreg.2 hmin_ev
    obtain ⟨a, ha_pos, hfactor⟩ := hmetric.self_of_nhds
    have hInjZ : Function.Injective (fderiv ℝ ((Y ∘ e.symm) ∘ k.symm) (k (e q₀))) :=
      (conformal_immersion_of_metric_factor _ ha_pos hfactor).2.2
    let Z : ℂ → Fin 3 → ℝ := (Y ∘ e.symm) ∘ k.symm
    let f : ℂ → ℝ := fun w => (Z w - cCoord) ⬝ᵥ (Z w - cCoord)
    obtain ⟨hfA, hnd⟩ := harmonic_immersion_sqDist_diag_ne_zero hHarm hInjZ cCoord
    obtain ⟨W, hW_nhds, hW_null⟩ := analytic_critical_values_null_local hfA hnd
    have hk_ev_diff : ∀ᶠ w in 𝓝 (k (e q₀)), DifferentiableAt ℝ k.symm w :=
      (hk_symm.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
    let W' := W ∩ k.target ∩ k.symm ⁻¹' e.target ∩ {w | DifferentiableAt ℝ k.symm w}
    have hW'_nhds : W' ∈ 𝓝 (k (e q₀)) := by
      refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hW_nhds
        (k.open_target.mem_nhds (k.map_source hkz))) ?_) hk_ev_diff
      have hcont : ContinuousAt k.symm (k (e q₀)) := k.symm.continuousAt (k.map_source hkz)
      refine hcont.preimage_mem_nhds ?_
      rw [k.left_inv hkz]
      exact e.open_target.mem_nhds hq0_tgt
    let U := e.source ∩ e ⁻¹' (k.source ∩ k ⁻¹' W')
    have hU_nhds : U ∈ 𝓝 q₀ := by
      refine Filter.inter_mem (e.open_source.mem_nhds hq0_src) ?_
      have hec : ContinuousAt e q₀ := e.continuousAt hq0_src
      refine hec.preimage_mem_nhds (Filter.inter_mem (k.open_source.mem_nhds hkz) ?_)
      exact (k.continuousAt hkz).preimage_mem_nhds hW'_nhds
    refine ⟨U, hU_nhds, measure_mono_null ?_ hW_null⟩
    rintro _ ⟨q, ⟨hqU, hqCrit⟩, rfl⟩
    let w := k (e q)
    have hwW' : w ∈ W' := hqU.2.2
    have hkeq : k.symm w = e q := k.left_inv hqU.2.1
    have hZq : Z w = Y q := by
      change Y (e.symm (k.symm w)) = Y q
      rw [hkeq, e.left_inv hqU.1]
    refine ⟨w, ⟨hwW'.1.1.1, ?_⟩, ?_⟩
    · ext v
      have hreg_q := regular q₀ (e q) (e.map_source hqU.1)
      have hdYe : HasFDerivAt (Y ∘ e.symm) (fderiv ℝ (Y ∘ e.symm) (e q)) (e q) :=
        (hreg_q.1.differentiableAt (by simp)).hasFDerivAt
      have hdZ : HasFDerivAt Z ((fderiv ℝ (Y ∘ e.symm) (e q)).comp (fderiv ℝ k.symm w)) w := by
        have h1 : HasFDerivAt (Y ∘ e.symm) (fderiv ℝ (Y ∘ e.symm) (e q)) (k.symm w) := by
          rwa [hkeq]
        exact h1.comp w hwW'.2.hasFDerivAt
      have hdZc : HasFDerivAt (fun z => Z z - cCoord)
          ((fderiv ℝ (Y ∘ e.symm) (e q)).comp (fderiv ℝ k.symm w)) w := hdZ.sub_const cCoord
      have hdf : HasFDerivAt f _ w := spatialDotBilinear.hasFDerivAt_of_bilinear hdZc hdZc
      change (fderiv ℝ f w) v = 0
      rw [hdf.fderiv]
      change (Z w - cCoord) ⬝ᵥ (fderiv ℝ (Y ∘ e.symm) (e q) (fderiv ℝ k.symm w v)) +
        (fderiv ℝ (Y ∘ e.symm) (e q) (fderiv ℝ k.symm w v)) ⬝ᵥ (Z w - cCoord) = 0
      rw [dotProduct_comm (Z w - cCoord), hZq]
      have horth := hqCrit q₀ hqU.1 (fderiv ℝ k.symm w v)
      have hdot : (fderiv ℝ (Y ∘ e.symm) (e q) (fderiv ℝ k.symm w v)) ⬝ᵥ (Y q - cCoord) =
          -⟪coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) (fderiv ℝ k.symm w v)),
            c - X q⟫ := by
        have hsub : c - X q = -coordinateToEuclidean (Y q - cCoord) := by
          ext i
          change c.ofLp i - Y q i = -(Y q i - c.ofLp i)
          ring
        rw [hsub, inner_neg_right, neg_neg]
        change _ = ∑ i : Fin 3, (Y q i - cCoord i) *
          fderiv ℝ (Y ∘ e.symm) (e q) (fderiv ℝ k.symm w v) i
        simp [dotProduct, Pi.sub_apply, mul_comm]
      rw [hdot, horth]
      ring
    · change (Z w - cCoord) ⬝ᵥ (Z w - cCoord) = dist (coordinateToEuclidean (Y q)) c ^ 2
      rw [hZq, hcEq]
  choose U hU_nhds hU_null using localNull
  obtain ⟨P, hP_cnt, hP_cov⟩ := TopologicalSpace.countable_cover_nhds hU_nhds
  have hsub : (fun q => dist (X q) c ^ 2) '' Crit ⊆
      ⋃ p ∈ P, (fun q => dist (X q) c ^ 2) '' (U p ∩ Crit) := by
    rintro _ ⟨q, hqCrit, rfl⟩
    obtain ⟨p, hpP, hqp⟩ := mem_iUnion₂.mp (show q ∈ ⋃ p ∈ P, U p from hP_cov.symm ▸ mem_univ q)
    exact mem_iUnion₂.mpr ⟨p, hpP, q, ⟨hqp, hqCrit⟩, rfl⟩
  exact measure_mono_null hsub (measure_biUnion_null_iff hP_cnt |>.mpr fun p _ => hU_null p)

/-- **Generic transverse radii for any fixed center `c`:** on a second-countable regular minimal
surface, every nonempty positive interval `(a, b)` contains a radius `r` for which `sphere c r`
intersects the surface transversely. -/
theorem minimal_surface_exists_regular_radius {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (c : SurfaceEuclideanSpace) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ q : M, dist (coordinateToEuclidean (Y q)) c = r →
      ∃ p : M, q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v),
          c - coordinateToEuclidean (Y q)⟫ ≠ 0 := by
  let X := coordinateToEuclidean ∘ Y
  let Crit := {q : M | ∀ p : M, q ∈ (chartAt ℂ p).source → ∀ v : ℂ,
    ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v),
      c - X q⟫ = 0}
  have hnull := minimal_surface_critical_sq_radii_null regular minimal c
  have hsq_lt : a ^ 2 < b ^ 2 := by nlinarith
  have hpos : 0 < volume (Ioo (a ^ 2) (b ^ 2)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hsq_lt)
  have hnot_sub : ¬ (Ioo (a ^ 2) (b ^ 2) ⊆ (fun q => dist (X q) c ^ 2) '' Crit) :=
    fun h => hpos.ne' (measure_mono_null h hnull)
  rw [not_subset] at hnot_sub
  obtain ⟨s, hsIoo, hsNot⟩ := hnot_sub
  have hs_pos : 0 < s := lt_of_le_of_lt (sq_nonneg a) hsIoo.1
  let r := Real.sqrt s
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hrIoo : r ∈ Ioo a b := by
    constructor
    · nlinarith [hsIoo.1]
    · nlinarith [hsIoo.2]
  refine ⟨r, hrIoo, fun q hqr => ?_⟩
  by_contra hcrit
  push Not at hcrit
  apply hsNot
  refine ⟨q, hcrit, ?_⟩
  change dist (coordinateToEuclidean (Y q)) c ^ 2 = s
  rw [hqr, hr_sq]

/-- Density formulation of `minimal_surface_exists_regular_radius`: for any fixed center `c`, the
transverse radii are dense in `Ioi (0 : ℝ)`. -/
theorem minimal_surface_dense_regular_radii {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (c : SurfaceEuclideanSpace) :
    ∀ r₀ > 0, ∀ ε > 0, ∃ r ∈ Ioo (max 0 (r₀ - ε)) (r₀ + ε),
      ∀ q : M, dist (coordinateToEuclidean (Y q)) c = r →
        ∃ p : M, q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v),
            c - coordinateToEuclidean (Y q)⟫ ≠ 0 := by
  intro r₀ hr₀ ε hε
  exact minimal_surface_exists_regular_radius regular minimal c (le_max_left 0 _)
    (max_lt (by linarith) (by linarith))

/-- **Generic transverse subball closed disks (Node B8 + B8c combined):** given a closed minimal
disk `V`, fixed center `c`, and any open radius interval `(r₁, r₂)` with `frontier V` outside
`closedBall c r₂`, there exists a radius `r ∈ (r₁, r₂)` such that every connected component of
`V ∩ X ⁻¹' ball c r` is a compact closed topological disk with boundary on `sphere c r`. -/
theorem thin_slab_transverse_subball_closed_disk_generic {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    (c : SurfaceEuclideanSpace) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (away : ∀ q ∈ frontier V, r₂ < dist (coordinateToEuclidean (Y q)) c) :
    ∃ r ∈ Ioo r₁ r₂,
      (∀ q : M, dist (coordinateToEuclidean (Y q)) c = r →
        ∃ b : M, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
            c - coordinateToEuclidean (Y q)⟫ ≠ 0) ∧
      ∀ p ∈ V, coordinateToEuclidean (Y p) ∈ ball c r →
        let U := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c r) p
        IsOpen U ∧ p ∈ U ∧ closure U ⊆ V ∧ IsCompact (closure U) ∧
          MapsTo (coordinateToEuclidean ∘ Y) U (ball c r) ∧
          (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere c r) ∧
          ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure U,
            ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ U := by
  obtain ⟨r, hrIoo, htrans⟩ :=
    minimal_surface_exists_regular_radius regular minimal c hr₁.le hr₁₂
  refine ⟨r, hrIoo, htrans, fun p hpV hpBall => ?_⟩
  exact minimal_disk_transverse_ball_component_closed_disk contY regular minimal openV H hH
    (hr₁.trans hrIoo.1) (fun q hq => hrIoo.2.trans (away q hq)) (fun q _ hq => htrans q hq) hpV hpBall

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_immersion_sqDist_diag_ne_zero
#print axioms TwoAxisHelicoid.analytic_critical_values_null_local
#print axioms TwoAxisHelicoid.minimal_surface_critical_sq_radii_null
#print axioms TwoAxisHelicoid.minimal_surface_exists_regular_radius
#print axioms TwoAxisHelicoid.minimal_surface_dense_regular_radii
#print axioms TwoAxisHelicoid.thin_slab_transverse_subball_closed_disk_generic
