import TwoAxisHelicoid.PaperEndMultiGraphs
import TwoAxisHelicoid.PaperCurvatureEscape

/-!
# Colding–Minicozzi IV Half-Space Multigraph Alignment & Thin-Slab Barrier

This lightweight module (zero `TraceData` imports) establishes the quantitative half-space
tilt-barrier and automatic two-sided horizontal-slab trapping for CM II multivalued graphs
(`AlmostFlatMultigraph`) — the geometric core of Colding–Minicozzi IV (Annals of Math. 160, 2004,
Proposition 1.1 / half-space alignment step toward `OneSidedEmbeddedMinimalDiskEstimate`):

1. **`almostFlatMultigraph_oscillation`**: sharp `Ω`-independent oscillation bound on the height
   function `u` of any `AlmostFlatMultigraph` over `almostFlatLogRegion ρ₁ ρ₂ α N`:
   `|u w₂ - u w₁| ≤ ε * max (exp w₁.re) (exp w₂.re) * (1 + |w₂.im - w₁.im|) ≤ ε * ρ₂ * (1 + 2πN)`.
2. **`almostFlatMultigraph_halfspace_tilt_bound`**: if an `N`-valued (`N ≥ 1`) `AlmostFlatMultigraph`
   lies in the half-space `{q | 0 ≤ n₀ ⬝ᵥ X q + h₀}` (`n₀ ⬝ᵥ n₀ = 1`), then the tilt sine
   `sin φ = √(1 - (T⁻¹ e₃ ⬝ᵥ n₀)²)` between the multigraph plane and `n₀^⊥` satisfies
   `√(1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀)²) ≤ (|u w₀| + h₀) / ρ₂ + ε * (1 + 2πN)`.
3. **`almostFlatMultigraph_halfspace_slab_trap`**: under the same half-space hypothesis, the entire
   multigraph is automatically trapped inside an explicit two-sided horizontal slab perpendicular
   to `n₀`.
4. **`minimal_ball_disk_one_sided_multigraph_alignment`** & **`paper_one_sided_end_multigraph_alignment`**:
   composing `minimal_ball_disk_multigraph` (proved CM II Theorem 0.4 on actual embedded minimal
   disks) with the half-space barrier yields, for every target tilt tolerance `δ > 0` and sheet
   count `N ≥ 1`, universal CM II constants forcing every half-space blow-up multigraph on an
   embedded minimal disk (or far end of any raw `PaperSurface`) to align within `δ + h₀ / (Ω lo r₀)`
   of the half-space plane `n₀^⊥` and lie in a controlled two-sided slab.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Sharp Oscillation Bounds on Almost-Flat Multigraphs -/

private theorem partial_re_bound {u : ℂ → ℝ} {w : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgrad : fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re)) :
    |fderiv ℝ u w 1| ≤ ε * Real.exp w.re := by
  have hsq : fderiv ℝ u w 1 ^ 2 ≤ (ε * Real.exp w.re) ^ 2 := by
    have h1 : fderiv ℝ u w 1 ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) :=
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) hgrad
    have hexp : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [mul_pow, ← hexp]; exact h1
  exact abs_le_of_sq_le_sq hsq (mul_nonneg hε (Real.exp_pos _).le)

private theorem partial_im_bound {u : ℂ → ℝ} {w : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgrad : fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re)) :
    |fderiv ℝ u w I| ≤ ε * Real.exp w.re := by
  have hsq : fderiv ℝ u w I ^ 2 ≤ (ε * Real.exp w.re) ^ 2 := by
    have h1 : fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) :=
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) hgrad
    have hexp : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [mul_pow, ← hexp]; exact h1
  exact abs_le_of_sq_le_sq hsq (mul_nonneg hε (Real.exp_pos _).le)

/-- Sharp radial oscillation bound (no `log(ρ₂ / ρ₁)` factor) along any fixed ray `θ = const`. -/
theorem almostFlatMultigraph_radial_oscillation {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {t₁ t₂ θ : ℝ} (ht : t₁ ≤ t₂)
    (hw₁ : (⟨t₁, θ⟩ : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hw₂ : (⟨t₂, θ⟩ : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    |u ⟨t₂, θ⟩ - u ⟨t₁, θ⟩| ≤ ε * (Real.exp t₂ - Real.exp t₁) := by
  let γ : ℝ → ℂ := fun t => (t : ℂ) + (θ : ℂ) * I
  have hγ_eq (t : ℝ) : γ t = ⟨t, θ⟩ := by
    apply Complex.ext <;> simp [γ]
  have hγ_deriv (t : ℝ) : HasDerivAt γ (1 : ℂ) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((θ : ℂ) * I)
  have hmem (t : ℝ) (h : t ∈ Icc t₁ t₂) : γ t ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    rw [hγ_eq]
    exact ⟨lt_of_lt_of_le hw₁.1 h.1, lt_of_le_of_lt h.2 hw₂.2.1, hw₁.2.2.1, hw₁.2.2.2⟩
  have hdu (t : ℝ) (h : t ∈ Icc t₁ t₂) :
      HasDerivAt (fun s => u (γ s)) (fderiv ℝ u (γ t) 1) t := by
    have hsm := (graph.smooth (γ t) (hmem t h)).differentiableAt (by simp)
    exact hsm.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hhi : u (γ t₂) - ε * Real.exp t₂ ≤ u (γ t₁) - ε * Real.exp t₁ := by
    let g : ℝ → ℝ := fun t => u (γ t) - ε * Real.exp t
    have hanti : AntitoneOn g (Icc t₁ t₂) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
      · exact fun t h => ((hdu t h).continuousAt.sub
          (continuous_const.mul Real.continuous_exp).continuousAt).continuousWithinAt
      · intro t ht'
        have h : t ∈ Icc t₁ t₂ := interior_subset ht'
        exact ((hdu t h).sub ((Real.hasDerivAt_exp t).const_mul ε)).differentiableAt.differentiableWithinAt
      · intro t ht'
        have h : t ∈ Icc t₁ t₂ := interior_subset ht'
        have hd : HasDerivAt g (fderiv ℝ u (γ t) 1 - ε * Real.exp t) t :=
          (hdu t h).sub ((Real.hasDerivAt_exp t).const_mul ε)
        rw [hd.deriv]
        have hb := partial_re_bound hε (graph.gradient (γ t) (hmem t h))
        rw [show (γ t).re = t by simp [γ]] at hb
        linarith [(abs_le.mp hb).2]
    exact hanti ⟨le_refl t₁, ht⟩ ⟨ht, le_refl t₂⟩ ht
  have hlo : u (γ t₁) + ε * Real.exp t₁ ≤ u (γ t₂) + ε * Real.exp t₂ := by
    let g : ℝ → ℝ := fun t => u (γ t) + ε * Real.exp t
    have hmono : MonotoneOn g (Icc t₁ t₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
      · exact fun t h => ((hdu t h).continuousAt.add
          (continuous_const.mul Real.continuous_exp).continuousAt).continuousWithinAt
      · intro t ht'
        have h : t ∈ Icc t₁ t₂ := interior_subset ht'
        exact ((hdu t h).add ((Real.hasDerivAt_exp t).const_mul ε)).differentiableAt.differentiableWithinAt
      · intro t ht'
        have h : t ∈ Icc t₁ t₂ := interior_subset ht'
        have hd : HasDerivAt g (fderiv ℝ u (γ t) 1 + ε * Real.exp t) t :=
          (hdu t h).add ((Real.hasDerivAt_exp t).const_mul ε)
        rw [hd.deriv]
        have hb := partial_re_bound hε (graph.gradient (γ t) (hmem t h))
        rw [show (γ t).re = t by simp [γ]] at hb
        linarith [(abs_le.mp hb).1]
    exact hmono ⟨le_refl t₁, ht⟩ ⟨ht, le_refl t₂⟩ ht
  rw [hγ_eq, hγ_eq] at hhi hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Angular oscillation bound along any fixed circle `r = exp t`. -/
theorem almostFlatMultigraph_angular_oscillation {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {t θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (hw₁ : (⟨t, θ₁⟩ : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hw₂ : (⟨t, θ₂⟩ : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    |u ⟨t, θ₂⟩ - u ⟨t, θ₁⟩| ≤ ε * Real.exp t * (θ₂ - θ₁) := by
  let γ : ℝ → ℂ := fun s => (t : ℂ) + (s : ℂ) * I
  have hγ_eq (s : ℝ) : γ s = ⟨t, s⟩ := by
    apply Complex.ext <;> simp [γ]
  have hγ_deriv (s : ℝ) : HasDerivAt γ I s := by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * I) (1 * I) s :=
      (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
    simpa only [one_mul] using h1.const_add (t : ℂ)
  have hmem (s : ℝ) (h : s ∈ Icc θ₁ θ₂) : γ s ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    rw [hγ_eq]
    exact ⟨hw₁.1, hw₁.2.1, lt_of_lt_of_le hw₁.2.2.1 h.1, lt_of_le_of_lt h.2 hw₂.2.2.2⟩
  have hdu (s : ℝ) (h : s ∈ Icc θ₁ θ₂) :
      HasDerivAt (fun r => u (γ r)) (fderiv ℝ u (γ s) I) s := by
    have hsm := (graph.smooth (γ s) (hmem s h)).differentiableAt (by simp)
    exact hsm.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  let M : ℝ := ε * Real.exp t
  have hhi : u (γ θ₂) - M * θ₂ ≤ u (γ θ₁) - M * θ₁ := by
    let g : ℝ → ℝ := fun s => u (γ s) - M * s
    have hanti : AntitoneOn g (Icc θ₁ θ₂) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc θ₁ θ₂)
      · exact fun s h => ((hdu s h).continuousAt.sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · intro s hs'
        have h : s ∈ Icc θ₁ θ₂ := interior_subset hs'
        exact ((hdu s h).sub ((hasDerivAt_id s).const_mul M)).differentiableAt.differentiableWithinAt
      · intro s hs'
        have h : s ∈ Icc θ₁ θ₂ := interior_subset hs'
        have hd : HasDerivAt g (fderiv ℝ u (γ s) I - M * 1) s :=
          (hdu s h).sub ((hasDerivAt_id s).const_mul M)
        rw [hd.deriv, mul_one]
        have hb := partial_im_bound hε (graph.gradient (γ s) (hmem s h))
        rw [show (γ s).re = t by simp [γ]] at hb
        linarith [(abs_le.mp hb).2]
    exact hanti ⟨le_refl θ₁, hθ⟩ ⟨hθ, le_refl θ₂⟩ hθ
  have hlo : u (γ θ₁) + M * θ₁ ≤ u (γ θ₂) + M * θ₂ := by
    let g : ℝ → ℝ := fun s => u (γ s) + M * s
    have hmono : MonotoneOn g (Icc θ₁ θ₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc θ₁ θ₂)
      · exact fun s h => ((hdu s h).continuousAt.add
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · intro s hs'
        have h : s ∈ Icc θ₁ θ₂ := interior_subset hs'
        exact ((hdu s h).add ((hasDerivAt_id s).const_mul M)).differentiableAt.differentiableWithinAt
      · intro s hs'
        have h : s ∈ Icc θ₁ θ₂ := interior_subset hs'
        have hd : HasDerivAt g (fderiv ℝ u (γ s) I + M * 1) s :=
          (hdu s h).add ((hasDerivAt_id s).const_mul M)
        rw [hd.deriv, mul_one]
        have hb := partial_im_bound hε (graph.gradient (γ s) (hmem s h))
        rw [show (γ s).re = t by simp [γ]] at hb
        linarith [(abs_le.mp hb).1]
    exact hmono ⟨le_refl θ₁, hθ⟩ ⟨hθ, le_refl θ₂⟩ hθ
  rw [hγ_eq, hγ_eq] at hhi hlo
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Combined `Ω`-independent oscillation bound on `almostFlatLogRegion ρ₁ ρ₂ α N`**:
for any two points `w₁, w₂` in the log-polar domain,
`|u w₂ - u w₁| ≤ ε * ρ₂ * (1 + 2 * Real.pi * N)`. -/
theorem almostFlatMultigraph_oscillation {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (hρ₂ : 0 < ρ₂) (hε : 0 ≤ ε)
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hw₂ : w₂ ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    |u w₂ - u w₁| ≤ ε * ρ₂ * (1 + 2 * Real.pi * N) := by
  let wmid : ℂ := ⟨w₂.re, w₁.im⟩
  have hwmid : wmid ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
    ⟨hw₂.1, hw₂.2.1, hw₁.2.2.1, hw₁.2.2.2⟩
  have hre_lt : Real.exp w₂.re < ρ₂ := by
    have := Real.exp_lt_exp.mpr hw₂.2.1
    rwa [Real.exp_log hρ₂] at this
  have hre1_lt : Real.exp w₁.re < ρ₂ := by
    have := Real.exp_lt_exp.mpr hw₁.2.1
    rwa [Real.exp_log hρ₂] at this
  have hrad : |u wmid - u w₁| ≤ ε * ρ₂ := by
    rcases le_total w₁.re w₂.re with hle | hle
    · have h1 := almostFlatMultigraph_radial_oscillation hε graph hle
        (by simpa using hw₁) hwmid
      have hpos : 0 < Real.exp w₁.re := Real.exp_pos _
      calc |u wmid - u w₁| ≤ ε * (Real.exp w₂.re - Real.exp w₁.re) := h1
        _ ≤ ε * ρ₂ := mul_le_mul_of_nonneg_left (by linarith) hε
    · have h1 := almostFlatMultigraph_radial_oscillation hε graph hle
        hwmid (by simpa using hw₁)
      rw [abs_sub_comm] at h1
      have hpos : 0 < Real.exp w₂.re := Real.exp_pos _
      calc |u wmid - u w₁| ≤ ε * (Real.exp w₁.re - Real.exp w₂.re) := h1
        _ ≤ ε * ρ₂ := mul_le_mul_of_nonneg_left (by linarith) hε
  have hang : |u w₂ - u wmid| ≤ ε * ρ₂ * (2 * Real.pi * N) := by
    have hdiff : |w₂.im - w₁.im| ≤ 2 * Real.pi * N := by
      rw [abs_le]
      exact ⟨by linarith [hw₁.2.2.1, hw₁.2.2.2, hw₂.2.2.1, hw₂.2.2.2],
             by linarith [hw₁.2.2.1, hw₁.2.2.2, hw₂.2.2.1, hw₂.2.2.2]⟩
    rcases le_total w₁.im w₂.im with hle | hle
    · have h1 := almostFlatMultigraph_angular_oscillation hε graph hle
        hwmid (by simpa using hw₂)
      have hd : w₂.im - w₁.im ≤ 2 * Real.pi * N := by linarith [hw₁.2.2.1, hw₂.2.2.2]
      calc |u w₂ - u wmid| ≤ ε * Real.exp w₂.re * (w₂.im - w₁.im) := h1
        _ ≤ ε * ρ₂ * (2 * Real.pi * N) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hre_lt.le hε) hd (by linarith)
              (mul_nonneg hε hρ₂.le)
    · have h1 := almostFlatMultigraph_angular_oscillation hε graph hle
        (by simpa using hw₂) hwmid
      rw [abs_sub_comm] at h1
      have hd : w₁.im - w₂.im ≤ 2 * Real.pi * N := by linarith [hw₂.2.2.1, hw₁.2.2.2]
      calc |u w₂ - u wmid| ≤ ε * Real.exp w₂.re * (w₁.im - w₂.im) := h1
        _ ≤ ε * ρ₂ * (2 * Real.pi * N) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hre_lt.le hε) hd (by linarith)
              (mul_nonneg hε hρ₂.le)
  have htri : |u w₂ - u w₁| ≤ |u w₂ - u wmid| + |u wmid - u w₁| := by
    have : u w₂ - u w₁ = (u w₂ - u wmid) + (u wmid - u w₁) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-! ### Part 2: Half-Space Tilt Barrier & Automatic Two-Sided Slab Trap -/

private theorem exists_worst_angle_in_open_interval (a b α : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, α < θ ∧ θ < α + 2 * Real.pi * N ∧
      a * Real.cos θ + b * Real.sin θ ≤ -Real.sqrt (a ^ 2 + b ^ 2) + η := by
  set R := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  by_cases hR0 : R = 0
  · have hsum0 : a ^ 2 + b ^ 2 = 0 := by
      have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      rw [hR0] at hsq; linarith
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine ⟨α + Real.pi, by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, hNpos], ?_⟩
    simp [ha, hb, hR0, hη.le]
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
    let z : ℂ := ⟨-a / R, -b / R⟩
    have hz_norm : ‖z‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      change (-a / R) * (-a / R) + (-b / R) * (-b / R) = 1 ^ 2
      field_simp [hR_pos.ne']
      linarith
    let θ₁ : ℝ := z.arg
    have hcos1 : Real.cos θ₁ = -a / R := by
      have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
      simpa [θ₁, hz_norm, z] using h
    have hsin1 : Real.sin θ₁ = -b / R := by
      have h := Complex.sin_arg z
      simpa [θ₁, hz_norm, z] using h
    have hval1 : a * Real.cos θ₁ + b * Real.sin θ₁ = -R := by
      rw [hcos1, hsin1]
      have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hR_pos.ne']
      linarith
    -- Shift θ₁ by an integer multiple of 2π into [α, α + 2π)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor ((α - θ₁) / (2 * Real.pi)) + 1
    let θ₀ : ℝ := θ₁ + (k : ℝ) * (2 * Real.pi)
    have hθ₀_gt : α < θ₀ := by
      have hlt := Int.lt_floor_add_one ((α - θ₁) / (2 * Real.pi))
      have hk_eq : (k : ℝ) = ↑(Int.floor ((α - θ₁) / (2 * Real.pi))) + 1 := by push_cast [k]; rfl
      rw [← hk_eq] at hlt
      have hmul := (div_lt_iff₀ h2pi_pos).mp hlt
      dsimp only [θ₀]; linarith
    have hθ₀_le : θ₀ ≤ α + 2 * Real.pi := by
      have hle := Int.floor_le ((α - θ₁) / (2 * Real.pi))
      have hk_eq : (k : ℝ) = ↑(Int.floor ((α - θ₁) / (2 * Real.pi))) + 1 := by push_cast [k]; rfl
      have hmul := (le_div_iff₀ h2pi_pos).mp hle
      dsimp only [θ₀]; rw [hk_eq]; nlinarith
    have hval0 : a * Real.cos θ₀ + b * Real.sin θ₀ = -R := by
      have hc : Real.cos θ₀ = Real.cos θ₁ := by
        dsimp only [θ₀]; exact Real.cos_add_int_mul_two_pi θ₁ k
      have hs : Real.sin θ₀ = Real.sin θ₁ := by
        dsimp only [θ₀]; exact Real.sin_add_int_mul_two_pi θ₁ k
      rw [hc, hs, hval1]
    have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
    -- Perturb θ₀ slightly inward from the right endpoint α + 2π ≤ α + 2πN
    have hcont : ContinuousAt (fun θ : ℝ => a * Real.cos θ + b * Real.sin θ) θ₀ :=
      (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin) |>.continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
    let t : ℝ := min ((θ₀ - α) / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
    refine ⟨θ₀ - t, ?_, ?_, ?_⟩
    · have : t ≤ (θ₀ - α) / 2 := min_le_left _ _
      linarith
    · have : θ₀ ≤ α + 2 * Real.pi * N := by nlinarith [Real.pi_pos, hNpos]
      linarith
    · have hdist : dist (θ₀ - t) θ₀ < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
        exact (min_le_right _ _).trans_lt (by linarith)
      have hball := hδ hdist
      rw [Real.dist_eq, hval0] at hball
      linarith [(abs_lt.mp hball).2]

/-- **Colding–Minicozzi IV Half-Space Multigraph Alignment Theorem**:
if an `N`-valued (`N ≥ 1`) `AlmostFlatMultigraph` over `ρ₁ < r < ρ₂` lies in the half-space
`{q | 0 ≤ n₀ ⬝ᵥ X q + h₀}` (`n₀ ⬝ᵥ n₀ = 1`) and has an anchor point `w₀`, then the tilt sine
`sin φ = √(1 - (T⁻¹ e₃ ⬝ᵥ n₀)²)` between the multigraph axis and the half-space normal `n₀`
is controlled explicitly by `(|u w₀| + h₀) / ρ₂ + ε * (1 + 2πN)`. -/
theorem almostFlatMultigraph_halfspace_tilt_bound {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hN : 1 ≤ N) (hε : 0 ≤ ε)
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {n₀ : Fin 3 → ℝ} (hn₀ : n₀ ⬝ᵥ n₀ = 1) {h₀ : ℝ}
    (halfspace : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, 0 ≤ n₀ ⬝ᵥ X (Ψ w) + h₀)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    Real.sqrt (1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2) ≤
      (|u w₀| + h₀) / ρ₂ + ε * (1 + 2 * Real.pi * N) := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ
  let eT : Fin 3 → ℝ := T n₀
  have heT_unit : eT 0 ^ 2 + eT 1 ^ 2 + eT 2 ^ 2 = 1 := by
    have h1 : eT ⬝ᵥ eT = 1 := (graph.orthogonal n₀ n₀).trans hn₀
    simp only [dotProduct, Fin.sum_univ_three] at h1
    nlinarith
  have heT2_eq : T.symm ![0, 0, 1] ⬝ᵥ n₀ = eT 2 := by
    have h1 := graph.orthogonal (T.symm ![0, 0, 1]) n₀
    rw [T.apply_symm_apply] at h1
    rw [← h1]
    simp [dotProduct, Fin.sum_univ_three, eT]
  have hsin_eq : 1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2 = eT 0 ^ 2 + eT 1 ^ 2 := by
    rw [heT2_eq]; linarith
  have heT2_abs : |eT 2| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    nlinarith [sq_nonneg (eT 0), sq_nonneg (eT 1)]
  rw [hsin_eq]
  set S : ℝ := Real.sqrt (eT 0 ^ 2 + eT 1 ^ 2)
  set Ubound : ℝ := |u w₀| + ε * ρ₂ * (1 + 2 * Real.pi * N)
  have hU_nonneg : 0 ≤ Ubound := add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hε hρ₂.le) (by positivity))
  -- Show S * ρ₂ ≤ Ubound + h₀ by testing near the outer boundary r → ρ₂⁻ at the worst angle
  have hprod : S * ρ₂ ≤ Ubound + h₀ := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let r : ℝ := max ((ρ₁ + ρ₂) / 2) (ρ₂ - δ / (2 * (S + 1)))
    have hr_gt : ρ₁ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_lt : r < ρ₂ := by
      have h1 : (ρ₁ + ρ₂) / 2 < ρ₂ := by linarith
      have h2 : ρ₂ - δ / (2 * (S + 1)) < ρ₂ := by
        have : 0 < δ / (2 * (S + 1)) := div_pos hδ (by positivity)
        linarith
      exact max_lt h1 h2
    have hr_pos : 0 < r := hρ₁.trans hr_gt
    obtain ⟨θ, hθ_lo, hθ_hi, hθ_min⟩ :=
      exists_worst_angle_in_open_interval (eT 0) (eT 1) α hN (div_pos hδ (by positivity : 0 < 2 * ρ₂))
    let w : ℂ := ⟨Real.log r, θ⟩
    have hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
      ⟨Real.log_lt_log hρ₁ hr_gt, Real.log_lt_log hr_pos hr_lt, hθ_lo, hθ_hi⟩
    have hhs := halfspace w hw
    have hdot_eq : n₀ ⬝ᵥ X (Ψ w) =
        r * (eT 0 * Real.cos θ + eT 1 * Real.sin θ) + eT 2 * u w := by
      have h1 := (graph.orthogonal n₀ (X (Ψ w))).symm
      rw [graph.graph w hw] at h1
      rw [h1]
      change eT ⬝ᵥ ![ (Complex.exp w).re, (Complex.exp w).im, u w ] = _
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.exp_re, Complex.exp_im,
        w, Real.exp_log hr_pos]
      ring
    have hu_bound : |u w| ≤ Ubound := by
      have hosc := almostFlatMultigraph_oscillation hρ₂ hε graph hw₀ hw
      have htri : |u w| ≤ |u w - u w₀| + |u w₀| := by
        simpa only [sub_add_cancel] using abs_add_le (u w - u w₀) (u w₀)
      linarith
    have heT2_u : eT 2 * u w ≤ Ubound := by
      calc eT 2 * u w ≤ |eT 2 * u w| := le_abs_self _
        _ = |eT 2| * |u w| := abs_mul _ _
        _ ≤ 1 * Ubound := mul_le_mul heT2_abs hu_bound (abs_nonneg _) zero_le_one
        _ = Ubound := one_mul _
    have hmain : r * (eT 0 * Real.cos θ + eT 1 * Real.sin θ) ≤ -r * S + δ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hθ_min hr_pos.le
      have h2 : r * (δ / (2 * ρ₂)) ≤ δ / 2 := by
        have hdiv : r / ρ₂ ≤ 1 := (div_le_one hρ₂).mpr hr_lt.le
        calc r * (δ / (2 * ρ₂)) = (r / ρ₂) * (δ / 2) := by ring
          _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = δ / 2 := one_mul _
      linarith
    have hdiff_r : S * (ρ₂ - r) ≤ δ / 2 := by
      have hsub : ρ₂ - r ≤ δ / (2 * (S + 1)) := by
        have : ρ₂ - δ / (2 * (S + 1)) ≤ r := le_max_right _ _
        linarith
      have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
      have hratio : S / (S + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc S * (ρ₂ - r) ≤ S * (δ / (2 * (S + 1))) := mul_le_mul_of_nonneg_left hsub hS_nn
        _ = (S / (S + 1)) * (δ / 2) := by field_simp [show S + 1 ≠ 0 by positivity]
        _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = δ / 2 := one_mul _
    rw [hdot_eq] at hhs
    linarith
  have hdiv : S ≤ (Ubound + h₀) / ρ₂ := (le_div_iff₀ hρ₂).mpr hprod
  have heq_rhs : (Ubound + h₀) / ρ₂ = (|u w₀| + h₀) / ρ₂ + ε * (1 + 2 * Real.pi * N) := by
    dsimp only [Ubound]
    field_simp [hρ₂.ne']
    ring
  rwa [heq_rhs] at hdiv

/-- **Automatic two-sided horizontal slab containment**: every point of a half-space
`AlmostFlatMultigraph` lies inside an explicit two-sided slab perpendicular to `n₀`. -/
theorem almostFlatMultigraph_halfspace_slab_trap {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hN : 1 ≤ N) (hε : 0 ≤ ε)
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {n₀ : Fin 3 → ℝ} (hn₀ : n₀ ⬝ᵥ n₀ = 1) {h₀ : ℝ}
    (halfspace : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, 0 ≤ n₀ ⬝ᵥ X (Ψ w) + h₀)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
      -h₀ ≤ n₀ ⬝ᵥ X (Ψ w) ∧
      n₀ ⬝ᵥ X (Ψ w) ≤
        Real.exp w.re * ((|u w₀| + h₀) / ρ₂ + ε * (1 + 2 * Real.pi * N)) +
          |u w₀| + ε * ρ₂ * (1 + 2 * Real.pi * N) := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ
  have htilt := almostFlatMultigraph_halfspace_tilt_bound hρ₁ hρ hN hε graph hn₀ halfspace hw₀
  let eT : Fin 3 → ℝ := T n₀
  have heT_unit : eT 0 ^ 2 + eT 1 ^ 2 + eT 2 ^ 2 = 1 := by
    have h1 : eT ⬝ᵥ eT = 1 := (graph.orthogonal n₀ n₀).trans hn₀
    simp only [dotProduct, Fin.sum_univ_three] at h1
    nlinarith
  have heT2_eq : T.symm ![0, 0, 1] ⬝ᵥ n₀ = eT 2 := by
    have h1 := graph.orthogonal (T.symm ![0, 0, 1]) n₀
    rw [T.apply_symm_apply] at h1
    rw [← h1]
    simp [dotProduct, Fin.sum_univ_three, eT]
  have hsin_eq : 1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2 = eT 0 ^ 2 + eT 1 ^ 2 := by
    rw [heT2_eq]; linarith
  rw [hsin_eq] at htilt
  have heT2_abs : |eT 2| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    nlinarith [sq_nonneg (eT 0), sq_nonneg (eT 1)]
  intro w hw
  refine ⟨by linarith [halfspace w hw], ?_⟩
  have hdot_eq : n₀ ⬝ᵥ X (Ψ w) =
      Real.exp w.re * (eT 0 * Real.cos w.im + eT 1 * Real.sin w.im) + eT 2 * u w := by
    have h1 := (graph.orthogonal n₀ (X (Ψ w))).symm
    rw [graph.graph w hw] at h1
    rw [h1]
    change eT ⬝ᵥ ![ (Complex.exp w).re, (Complex.exp w).im, u w ] = _
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.exp_re, Complex.exp_im]
    ring
  have hcs : eT 0 * Real.cos w.im + eT 1 * Real.sin w.im ≤ Real.sqrt (eT 0 ^ 2 + eT 1 ^ 2) := by
    have hsq : (eT 0 * Real.cos w.im + eT 1 * Real.sin w.im) ^ 2 ≤ eT 0 ^ 2 + eT 1 ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq w.im
      nlinarith [sq_nonneg (eT 0 * Real.sin w.im - eT 1 * Real.cos w.im)]
    exact Real.le_sqrt_of_sq_le hsq
  have hu_bound : |u w| ≤ |u w₀| + ε * ρ₂ * (1 + 2 * Real.pi * N) := by
    have hosc := almostFlatMultigraph_oscillation hρ₂ hε graph hw₀ hw
    have htri : |u w| ≤ |u w - u w₀| + |u w₀| := by
      simpa only [sub_add_cancel] using abs_add_le (u w - u w₀) (u w₀)
    linarith
  have heT2_u : eT 2 * u w ≤ |u w₀| + ε * ρ₂ * (1 + 2 * Real.pi * N) := by
    calc eT 2 * u w ≤ |eT 2 * u w| := le_abs_self _
      _ = |eT 2| * |u w| := abs_mul _ _
      _ ≤ 1 * (|u w₀| + ε * ρ₂ * (1 + 2 * Real.pi * N)) :=
          mul_le_mul heT2_abs hu_bound (abs_nonneg _) zero_le_one
      _ = |u w₀| + ε * ρ₂ * (1 + 2 * Real.pi * N) := one_mul _
  have h1 := mul_le_mul_of_nonneg_left (hcs.trans htilt) (Real.exp_pos w.re).le
  rw [hdot_eq]
  linarith

/-! ### Part 3: Full CM II + Half-Space Alignment on Embedded Minimal Disks & Raw PaperSurfaces -/

/-- **One-sided CM II multigraph alignment on actual embedded minimal disks**:
for every target tilt tolerance `δ > 0` and sheet count `N ≥ 1`, there exist universal constants
`Ω > 1`, `ε > 0`, `C ≥ 1`, `0 < lo ≤ hi` (`Ω * hi < 1`) such that every curvature blow-up pair
`(p, r₀)` on an embedded minimal disk `V` lying in a half-space `{q ∈ V | 0 ≤ n₀ ⬝ᵥ Y q + h₀}`
(`h₀ ≥ 0`, `Y p = 0`) produces an embedded `N`-valued minimal multigraph whose axis aligns with
`n₀` up to `δ + h₀ / (Ω * lo * r₀)` and whose points are trapped in an explicit two-sided slab. -/
theorem minimal_ball_disk_one_sided_multigraph_alignment {δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hN : 1 ≤ N) :
    ∃ (Ω ε C lo hi : ℝ), 1 < Ω ∧ 0 < ε ∧ 1 ≤ C ∧ 0 < lo ∧ lo ≤ hi ∧ Ω * hi < 1 ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ, ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M)
        (r β : ℝ) (_d : ThinSlabVerticalDisk M Y V r β) (p : M) (r₀ : ℝ),
        p ∈ V → Y p = 0 → 0 < r₀ → 3 * r₀ < 2 * r →
        2 * surfaceCurvatureScale Y p ^ 2 = C ^ 2 / r₀ ^ 2 →
        (∀ q ∈ V, dist (coordinateToEuclidean (Y q)) 0 ≤ r₀ →
          surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y p) →
        ∀ (n₀ : Fin 3 → ℝ) (h₀ : ℝ), n₀ ⬝ᵥ n₀ = 1 → 0 ≤ h₀ →
          (∀ q ∈ V, 0 ≤ n₀ ⬝ᵥ Y q + h₀) →
          ∃ (ρ : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
            (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
            0 < ρ ∧ ρ < r₀ / Ω ∧ ρ ∈ Icc (lo * r₀) (hi * r₀) ∧
            AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u ρ (Ω * ρ) α N ε ∧
            InjOn Ψ (almostFlatLogRegion ρ (Ω * ρ) α N) ∧
            MapsTo Ψ (almostFlatLogRegion ρ (Ω * ρ) α N) V ∧
            Real.sqrt (1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2) ≤ δ + h₀ / (Ω * lo * r₀) ∧
            ∀ w ∈ almostFlatLogRegion ρ (Ω * ρ) α N,
              -h₀ ≤ n₀ ⬝ᵥ Y (Ψ w) ∧
              n₀ ⬝ᵥ Y (Ψ w) ≤
                Real.exp w.re * (δ + h₀ / (Ω * lo * r₀)) + 4 * ρ + (δ / 2) * (Ω * ρ) := by
  let Ω : ℝ := max 2 (8 / δ)
  have hΩ_gt1 : 1 < Ω := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hΩ_pos : 0 < Ω := zero_lt_one.trans hΩ_gt1
  have h4Ω : 4 / Ω ≤ δ / 2 := by
    rw [div_le_div_iff₀ hΩ_pos two_pos]
    have : 8 / δ ≤ Ω := le_max_right _ _
    have := (div_le_iff₀ hδ).mp this
    linarith
  let ε : ℝ := δ / (2 * (1 + 2 * Real.pi * N))
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hε_prod : ε * (1 + 2 * Real.pi * N) = δ / 2 := by
    dsimp only [ε]
    have hne : (1 + 2 * Real.pi * N) ≠ 0 := by positivity
    field_simp [hne]
  obtain ⟨C, lo, hi, hC1, hlo_pos, hlo_hi, hΩhi, hgraphs⟩ :=
    minimal_ball_disk_multigraph hΩ_gt1 hε_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  refine ⟨Ω, ε, C, lo, hi, hΩ_gt1, hε_pos, hC1, hlo_pos, hlo_hi, hΩhi, ?_⟩
  intro M _ _ _ _ Y V r β d p r₀ hp hYp hr₀ hmargin hval hctrl n₀ h₀ hn₀ hh₀ hhalf
  obtain ⟨ρ, T, Ψ, u, α, hρ_pos, hρ_lt, hρ_mem, hgraph, hinj, hmaps, w₀, hw₀, hu₀⟩ :=
    hgraphs M Y V r β d p r₀ hp hYp hr₀ hmargin hval hctrl
  have hρ_lt_Ωρ : ρ < Ω * ρ := by nlinarith
  have hhalf_log : ∀ w ∈ almostFlatLogRegion ρ (Ω * ρ) α N, 0 ≤ n₀ ⬝ᵥ Y (Ψ w) + h₀ :=
    fun w hw => hhalf (Ψ w) (hmaps hw)
  have htilt0 := almostFlatMultigraph_halfspace_tilt_bound hρ_pos hρ_lt_Ωρ hN hε_pos.le
    hgraph hn₀ hhalf_log hw₀
  have hslab0 := almostFlatMultigraph_halfspace_slab_trap hρ_pos hρ_lt_Ωρ hN hε_pos.le
    hgraph hn₀ hhalf_log hw₀
  have hterm : (|u w₀| + h₀) / (Ω * ρ) + ε * (1 + 2 * Real.pi * N) ≤
      δ + h₀ / (Ω * lo * r₀) := by
    have h1 : |u w₀| / (Ω * ρ) ≤ 4 / Ω := by
      rw [div_le_div_iff₀ (mul_pos hΩ_pos hρ_pos) hΩ_pos]
      nlinarith
    have h2 : h₀ / (Ω * ρ) ≤ h₀ / (Ω * lo * r₀) := by
      apply div_le_div_of_nonneg_left hh₀ (mul_pos (mul_pos hΩ_pos hlo_pos) hr₀)
      have hlo_le : lo * r₀ ≤ ρ := hρ_mem.1
      nlinarith
    have hsplit : (|u w₀| + h₀) / (Ω * ρ) = |u w₀| / (Ω * ρ) + h₀ / (Ω * ρ) :=
      add_div _ _ _
    rw [hsplit, hε_prod]
    linarith
  refine ⟨ρ, T, Ψ, u, α, hρ_pos, hρ_lt, hρ_mem, hgraph, hinj, hmaps, htilt0.trans hterm, ?_⟩
  intro w hw
  obtain ⟨hlo_w, hhi_w⟩ := hslab0 w hw
  refine ⟨hlo_w, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hterm (Real.exp_pos w.re).le
  have h2 : ε * (Ω * ρ) * (1 + 2 * Real.pi * N) = (δ / 2) * (Ω * ρ) := by
    calc ε * (Ω * ρ) * (1 + 2 * Real.pi * N) = (ε * (1 + 2 * Real.pi * N)) * (Ω * ρ) := by ring
      _ = (δ / 2) * (Ω * ρ) := by rw [hε_prod]
  rw [h2] at hhi_w
  linarith

/-- **One-sided multigraph alignment on the far end of every raw `PaperSurface`**:
whenever a far curvature blow-up pair `(p, r₀)` on `s : PaperSurface` lies in a half-space
`{q | 0 ≤ n₀ ⬝ᵥ (s.position q - s.position p) + h₀}` on its centered ball disk, the CM II
multigraph aligns with `n₀^⊥` up to `δ + h₀ / (Ω * lo * r₀)` and sits in an explicit two-sided slab. -/
theorem paper_one_sided_end_multigraph_alignment {δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hN : 1 ≤ N) :
    ∃ (Ω ε C lo hi : ℝ), 1 < Ω ∧ 0 < ε ∧ 1 ≤ C ∧ 0 < lo ∧ lo ≤ hi ∧ Ω * hi < 1 ∧
      ∀ s : PaperSurface, ∃ B : ℝ, 0 < B ∧
        ∀ (p : s.carrier) (r₀ : ℝ), 0 < r₀ →
          B + 5 * r₀ ≤ ‖coordinateToEuclidean (s.position p)‖ →
          2 * surfaceCurvatureScale s.position p ^ 2 = C ^ 2 / r₀ ^ 2 →
          (∀ q : s.carrier,
            dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) ≤ r₀ →
            surfaceCurvatureScale s.position q ≤ 2 * surfaceCurvatureScale s.position p) →
          ∀ (n₀ : Fin 3 → ℝ) (h₀ : ℝ), n₀ ⬝ᵥ n₀ = 1 → 0 ≤ h₀ →
            (∀ q : s.carrier,
              dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) < 5 * r₀ →
              0 ≤ n₀ ⬝ᵥ (s.position q - s.position p) + h₀) →
            ∃ (ρ : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
              (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
              0 < ρ ∧ ρ < r₀ / Ω ∧ ρ ∈ Icc (lo * r₀) (hi * r₀) ∧
              AlmostFlatMultigraph (fun q => s.position q - s.position p)
                (surfaceCurvatureScale s.position) T Ψ u ρ (Ω * ρ) α N ε ∧
              InjOn Ψ (almostFlatLogRegion ρ (Ω * ρ) α N) ∧
              Real.sqrt (1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2) ≤ δ + h₀ / (Ω * lo * r₀) ∧
              ∀ w ∈ almostFlatLogRegion ρ (Ω * ρ) α N,
                -h₀ ≤ n₀ ⬝ᵥ (s.position (Ψ w) - s.position p) ∧
                n₀ ⬝ᵥ (s.position (Ψ w) - s.position p) ≤
                  Real.exp w.re * (δ + h₀ / (Ω * lo * r₀)) + 4 * ρ + (δ / 2) * (Ω * ρ) := by
  obtain ⟨Ω, ε, C, lo, hi, hΩ, hε, hC, hlo, hlo_hi, hΩhi, halign⟩ :=
    minimal_ball_disk_one_sided_multigraph_alignment hδ hN
  refine ⟨Ω, ε, C, lo, hi, hΩ, hε, hC, hlo, hlo_hi, hΩhi, ?_⟩
  intro s
  obtain ⟨B, hB, hdisks⟩ := paper_centered_end_disks s
  refine ⟨B, hB, ?_⟩
  intro p r₀ hr₀ hfar hval hctrl n₀ h₀ hn₀ hh₀ hhalf
  obtain ⟨R, hRbounds, hpV, hdisk, _⟩ := hdisks r₀ hr₀ p hfar
  let V := connectedComponentIn
    ((coordinateToEuclidean ∘ s.position) ⁻¹'
      ball (coordinateToEuclidean (s.position p)) R) p
  let Y := fun q : s.carrier => s.position q - s.position p
  have hcurv (q : s.carrier) : surfaceCurvatureScale Y q = surfaceCurvatureScale s.position q :=
    surfaceCurvatureScale_sub s.regular_charts s.minimal p q
  have hV_half : ∀ q ∈ V, 0 ≤ n₀ ⬝ᵥ Y q + h₀ := by
    intro q hq
    have hq_pre : q ∈ (coordinateToEuclidean ∘ s.position) ⁻¹'
        ball (coordinateToEuclidean (s.position p)) R :=
      connectedComponentIn_subset _ _ hq
    have hq_ball : dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) < R :=
      mem_ball.mp hq_pre
    exact hhalf q (hq_ball.trans hRbounds.2)
  obtain ⟨ρ, T, Ψ, u, α, hρ, hρ_lt, hρ_mem, hgraph, hinj, _, htilt, hslab⟩ :=
    halign s.carrier Y V (R / 2) 2 hdisk p r₀ hpV (sub_self _) hr₀ (by linarith [hRbounds.1])
      (by rwa [hcurv]) (fun q _ hnear => by
        rw [hcurv, hcurv]
        apply hctrl q
        simpa only [Y, map_sub, dist_zero_right, dist_eq_norm, sub_zero] using hnear)
      n₀ h₀ hn₀ hh₀ hV_half
  refine ⟨ρ, T, Ψ, u, α, hρ, hρ_lt, hρ_mem, ?_, hinj, htilt, hslab⟩
  refine ⟨hgraph.orthogonal, hgraph.continuous, hgraph.graph, hgraph.smooth, hgraph.minimal,
    hgraph.gradient, fun w hw => by have hb := hgraph.curvature w hw; rwa [hcurv] at hb⟩

end TwoAxisHelicoid.Paper
