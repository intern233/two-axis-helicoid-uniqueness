import TwoAxisHelicoid.MinimalGraphHessianCurvature
import TwoAxisHelicoid.AlmostFlatSubsectorStrip

/-!
# Thin-slab curvature estimate, Wave 0.2: plane tilt, scale bound and outer slope (Lemmas 4.2 & 4.3)

Unconditional geometric lemmas supplied by the two-sided thin slab `{|X q 2| ≤ h}`:

* `thin_slab_outer_slope` (cm4 Lemma 4.3): a smooth minimal graph `u` over `D_{ρ/2}(x')` with
  `|∇u|² ≤ 1/4` and `|u - c₃| ≤ h` (`0 < h ≤ ρ`) satisfies
  `|∂_d u(x')| ≤ 830 * √(h / ρ)` for every unit direction `d`.
* `thin_slab_multigraph_plane_tilt` (cm4 Lemma 4.2(a)): an `N`-valued `AlmostFlatMultigraph`
  (`N ≥ 3`, `0 ≤ ε`) lying in `{|X q 2| ≤ h}` satisfies, at every radius `ρ' ∈ (s, ρ_o)`,
  `sin φ = √(v₀² + v₁²) ≤ h / ρ' + π * ε / 2` where `v = T ![0, 0, 1]` is the slab normal in
  the graph's frame.
* `thin_slab_multigraph_scale_bound` (cm4 Lemma 4.2(b)): if moreover the `N` sheets at radius
  `ρ ∈ (s, ρ_o)` are strictly monotone with consecutive separation at least `c_sep` and
  `√(v₀² + v₁²) ≤ 21 / 100`, then `(N - 1) * c_sep ≤ 3 * h`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-- **cm4 Lemma 4.3 (outer slope from a two-sided slab).**
A smooth minimal graph `u` on `ball x' (ρ / 2)` with `|∇u|² ≤ 1/4` and `|u - c₃| ≤ h`
(`0 < h ≤ ρ`) satisfies `|∂_d u(x')| ≤ 830 * √(h / ρ)` for every `‖d‖ ≤ 1`. -/
theorem thin_slab_outer_slope {u : ℂ → ℝ} {x' : ℂ} {ρ h c₃ : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hhρ : h ≤ ρ)
    (smooth : ∀ y ∈ ball x' (ρ / 2), ContDiffAt ℝ ∞ u y)
    (minimal : ∀ y ∈ ball x' (ρ / 2), MinimalGraphEquation u y)
    (gradient : ∀ y ∈ ball x' (ρ / 2), fderiv ℝ u y 1 ^ 2 + fderiv ℝ u y I ^ 2 ≤ 1 / 4)
    (slab : ∀ y ∈ ball x' (ρ / 2), |u y - c₃| ≤ h)
    {d : ℂ} (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ u x' d| ≤ 830 * Real.sqrt (h / ρ) := by
  set H : ℝ := 86016 / ρ with hH_def
  have hH_pos : 0 < H := by rw [hH_def]; positivity
  set t : ℝ := Real.sqrt (2 * h * ρ / 86016) with ht_def
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 2 * h * ρ / 86016 := Real.sq_sqrt (by positivity)
  have ht_lt : t < ρ / 4 := by
    refine (sq_lt_sq₀ ht_pos.le (by positivity)).mp ?_
    rw [ht_sq]
    have h1 : 2 * h * ρ / 86016 ≤ 2 * ρ * ρ / 86016 := by nlinarith
    have h2 : 2 * ρ * ρ / 86016 < (ρ / 4) ^ 2 := by nlinarith [sq_pos_of_pos hρ]
    linarith
  have hseg : ∀ s ∈ Icc (0 : ℝ) t, x' + s • d ∈ ball x' (ρ / 4) := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    have : s * ‖d‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hd hs.1
    linarith [hs.2]
  have hseg_half : ∀ s ∈ Icc (0 : ℝ) t, x' + s • d ∈ ball x' (ρ / 2) := fun s hs =>
    ball_subset_ball (by linarith) (hseg s hs)
  have hball_sub : ∀ s ∈ Icc (0 : ℝ) t, ball (x' + s • d) (ρ / 4) ⊆ ball x' (ρ / 2) := by
    intro s hs y hy
    rw [mem_ball] at hy ⊢
    have h1 := hseg s hs
    rw [mem_ball] at h1
    have htri := dist_triangle y (x' + s • d) x'
    linarith
  let f : ℂ → ℝ := fun y => u y - c₃
  have hfd_f (y : ℂ) : fderiv ℝ f y = fderiv ℝ u y := by
    change fderiv ℝ (fun z => u z - c₃) y = _
    exact fderiv_sub_const c₃
  have hf_smooth : ∀ y ∈ ball x' (ρ / 2), ContDiffAt ℝ 2 f y := fun y hy =>
    ((smooth y hy).of_le (by norm_num)).sub contDiffAt_const
  have hf_second : ∀ s ∈ Icc (0 : ℝ) t,
      |fderiv ℝ (fun y => fderiv ℝ f y d) (x' + s • d) d| ≤ H := by
    intro s hs
    have heq : (fun y => fderiv ℝ f y d) = (fun y => fderiv ℝ u y d) := by
      funext y; rw [hfd_f]
    rw [heq]
    have heinz := minimal_graph_second_derivative_heinz (by linarith : 0 < ρ / 4)
      (fun y hy => smooth y (hball_sub s hs hy))
      (fun y hy => minimal y (hball_sub s hs hy))
      (gradient _ (hseg_half s hs)) hd
    have hnum : 7 * (3072 / (ρ / 4)) = H := by rw [hH_def]; ring
    rwa [hnum] at heinz
  have hinterp := planar_directional_derivative_interpolation hf_smooth ht_pos hseg_half
    (fun s hs => slab _ (hseg_half s hs)) hf_second
  rw [hfd_f] at hinterp
  -- Evaluate `2 * h / t + H * t = 2 * √(172032 * h / ρ) ≤ 830 * √(h / ρ)`.
  have hval : 2 * h / t + H * t = 2 * Real.sqrt (172032 * (h / ρ)) := by
    have h2 : H * t = 2 * h / t := by
      rw [eq_div_iff ht_pos.ne', mul_assoc, ← sq, ht_sq, hH_def]
      field_simp [hρ.ne']
    rw [← h2, ← two_mul]
    congr 1
    have hsq_eq : (H * t) ^ 2 = 172032 * (h / ρ) := by
      rw [mul_pow, ht_sq, hH_def]
      field_simp [hρ.ne']
      ring
    rw [← hsq_eq, Real.sqrt_sq (mul_nonneg hH_pos.le ht_pos.le)]
  have hconst : 2 * Real.sqrt (172032 * (h / ρ)) ≤ 830 * Real.sqrt (h / ρ) := by
    rw [Real.sqrt_mul (by positivity)]
    have hc : 2 * Real.sqrt 172032 ≤ 830 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (h / ρ))
    linarith
  linarith

private theorem orthogonal_third_coord_eq_dot {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (ortho : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (x : Fin 3 → ℝ) :
    x 2 = T ![0, 0, 1] ⬝ᵥ T x := by
  rw [ortho]
  simp [dotProduct, Fin.sum_univ_three]

private theorem orthogonal_unit_third {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (ortho : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) :
    (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
  have h := ortho ![0, 0, 1] ![0, 0, 1]
  simp [dotProduct, Fin.sum_univ_three] at h
  linarith

/-- **cm4 Lemma 4.2(a): plane tilt bound for a multivalued graph in a thin slab.**
For an `N`-valued `AlmostFlatMultigraph` (`N ≥ 3`) lying in the horizontal slab `{|X q 2| ≤ h}`,
writing `v = T ![0, 0, 1]` for the slab normal in the graph frame, at every radius `ρ' ∈ (s, ρ_o)`
we have `√(v 0 ^ 2 + v 1 ^ 2) ≤ h / ρ' + π * ε / 2`. -/
theorem thin_slab_multigraph_plane_tilt {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {s ρ_o α ε h ρ' : ℝ} {N : ℕ}
    (mg : AlmostFlatMultigraph X κ T Ψ u s ρ_o α N ε)
    (hN : 3 ≤ N) (hs : 0 < s) (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hρ's : s < ρ') (hρ'o : ρ' < ρ_o)
    (slab : ∀ w ∈ almostFlatLogRegion s ρ_o α N, |X (Ψ w) 2| ≤ h) :
    Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ h / ρ' + Real.pi * ε / 2 := by
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set sinφ : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2) with hsin_def
  have hρ'_pos : 0 < ρ' := hs.trans hρ's
  have hunit := orthogonal_unit_third mg.orthogonal
  have hv2_abs : |v 2| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  by_cases hzero : v 0 ^ 2 + v 1 ^ 2 = 0
  · rw [hsin_def, hzero, Real.sqrt_zero]
    positivity
  have hsin_pos : 0 < sinφ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hzero))
  -- Choose `θ₁ ∈ (α, α + 2π]` aligned with `(v 0, v 1)`.
  let z_v : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z_v‖ = sinφ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z_v, sinφ, sq]
  have hz_ne : z_v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    exact hsin_pos.ne hz_norm
  let θ₀ : ℝ := Complex.arg z_v
  let k : ℤ := ⌊(α - θ₀) / (2 * Real.pi)⌋ + 1
  let θ₁ : ℝ := θ₀ + (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ₁_gt : α < θ₁ := by
    have hlt : (α - θ₀) / (2 * Real.pi) < (k : ℝ) := by
      dsimp [k]
      exact_mod_cast Int.lt_floor_add_one ((α - θ₀) / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi).mp hlt
    dsimp [θ₁]
    linarith
  have hθ₁_le : θ₁ ≤ α + 2 * Real.pi := by
    have hle : (⌊(α - θ₀) / (2 * Real.pi)⌋ : ℝ) ≤ (α - θ₀) / (2 * Real.pi) :=
      Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    dsimp [θ₁, k]
    push_cast
    linarith
  have hθ₂_lt : θ₁ + Real.pi < α + 2 * Real.pi * (N : ℝ) := by
    have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  -- Alignment: `v 0 * cos θ₁ + v 1 * sin θ₁ = sinφ`.
  have halign : v 0 * Real.cos θ₁ + v 1 * Real.sin θ₁ = sinφ := by
    have hcos : Real.cos θ₁ = Real.cos θ₀ := by
      dsimp [θ₁]
      simpa [mul_comm] using Real.cos_add_int_mul_two_pi θ₀ k
    have hsin : Real.sin θ₁ = Real.sin θ₀ := by
      dsimp [θ₁]
      simpa [mul_comm] using Real.sin_add_int_mul_two_pi θ₀ k
    rw [hcos, hsin]
    have hcos0 : Real.cos θ₀ = v 0 / sinφ := by
      rw [← hz_norm]
      simpa [θ₀, z_v] using Complex.cos_arg hz_ne
    have hsin0 : Real.sin θ₀ = v 1 / sinφ := by
      rw [← hz_norm]
      simpa [θ₀, z_v] using Complex.sin_arg z_v
    rw [hcos0, hsin0]
    have hsq : v 0 ^ 2 + v 1 ^ 2 = sinφ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    field_simp [hsin_pos.ne']
    linarith
  let t₀ : ℝ := Real.log ρ'
  have ht₀_gt : Real.log s < t₀ := Real.log_lt_log hs hρ's
  have ht₀_lt : t₀ < Real.log ρ_o := Real.log_lt_log hρ'_pos hρ'o
  have hmem : ∀ θ ∈ Icc θ₁ (θ₁ + Real.pi),
      (t₀ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion s ρ_o α N := by
    intro θ hθ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · exact ht₀_gt
    · exact ht₀_lt
    · linarith [hθ.1]
    · linarith [hθ.2]
  -- Height variation along the vertical segment `θ ↦ t₀ + i θ` from `θ₁` to `θ₁ + π`.
  have hderiv : ∀ θ ∈ Icc θ₁ (θ₁ + Real.pi),
      HasDerivAt (fun τ : ℝ => u ((t₀ : ℂ) + (τ : ℂ) * I))
        (fderiv ℝ u ((t₀ : ℂ) + (θ : ℂ) * I) I) θ := by
    intro θ hθ
    have hdu : DifferentiableAt ℝ u ((t₀ : ℂ) + (θ : ℂ) * I) :=
      (mg.smooth _ (hmem θ hθ)).differentiableAt (by simp)
    have hline : HasDerivAt (fun τ : ℝ => (t₀ : ℂ) + (τ : ℂ) * I) I θ := by
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const I).const_add (t₀ : ℂ)
    exact hdu.hasFDerivAt.comp_hasDerivAt θ hline
  have hspeed : ∀ θ ∈ Ico θ₁ (θ₁ + Real.pi),
      ‖fderiv ℝ u ((t₀ : ℂ) + (θ : ℂ) * I) I‖ ≤ ε * ρ' := by
    intro θ hθ
    have hre : ((t₀ : ℂ) + (θ : ℂ) * I).re = t₀ := by simp
    have hexp2 : Real.exp (2 * t₀) = ρ' ^ 2 := by
      rw [show 2 * t₀ = t₀ * 2 by ring, Real.exp_mul, Real.exp_log hρ'_pos]
      norm_num
    have hg' := mg.gradient _ (hmem θ (Ico_subset_Icc_self hθ))
    rw [hre, hexp2] at hg'
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (mul_nonneg hε hρ'_pos.le)
    nlinarith [sq_nonneg (fderiv ℝ u ((t₀ : ℂ) + (θ : ℂ) * I) 1)]
  have hlip := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun θ hθ => (hderiv θ hθ).hasDerivWithinAt) hspeed (θ₁ + Real.pi)
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at hlip
  -- Evaluate `X(Ψ w₁) 2` and `X(Ψ w₂) 2`.
  let w₁ : ℂ := (t₀ : ℂ) + (θ₁ : ℂ) * I
  let w₂ : ℂ := (t₀ : ℂ) + ((θ₁ + Real.pi : ℝ) : ℂ) * I
  have hw₁ : w₁ ∈ almostFlatLogRegion s ρ_o α N := hmem θ₁ ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hw₂ : w₂ ∈ almostFlatLogRegion s ρ_o α N :=
    hmem (θ₁ + Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hval (θ : ℝ) (hw : (t₀ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion s ρ_o α N) :
      X (Ψ ((t₀ : ℂ) + (θ : ℂ) * I)) 2 =
        ρ' * (v 0 * Real.cos θ + v 1 * Real.sin θ) + v 2 * u ((t₀ : ℂ) + (θ : ℂ) * I) := by
    rw [orthogonal_third_coord_eq_dot mg.orthogonal (X (Ψ ((t₀ : ℂ) + (θ : ℂ) * I))), mg.graph _ hw]
    have hre : (Complex.exp ((t₀ : ℂ) + (θ : ℂ) * I)).re = ρ' * Real.cos θ := by
      rw [Complex.exp_re]
      simp [t₀, Real.exp_log hρ'_pos]
    have him : (Complex.exp ((t₀ : ℂ) + (θ : ℂ) * I)).im = ρ' * Real.sin θ := by
      rw [Complex.exp_im]
      simp [t₀, Real.exp_log hρ'_pos]
    simp [logarithmicGraph, dotProduct, Fin.sum_univ_three, hre, him]
    ring
  have hx₁ := hval θ₁ hw₁
  have hx₂ := hval (θ₁ + Real.pi) hw₂
  rw [halign] at hx₁
  have halign2 : v 0 * Real.cos (θ₁ + Real.pi) + v 1 * Real.sin (θ₁ + Real.pi) = -sinφ := by
    rw [Real.cos_add_pi, Real.sin_add_pi]
    linarith [halign]
  rw [halign2] at hx₂
  have hdiff : 2 * ρ' * sinφ =
      (X (Ψ w₁) 2 - X (Ψ w₂) 2) + v 2 * (u w₂ - u w₁) := by
    dsimp [w₁, w₂]
    linarith [hx₁, hx₂]
  have hs₁ := slab w₁ hw₁
  have hs₂ := slab w₂ hw₂
  have hbound : 2 * ρ' * sinφ ≤ 2 * h + ε * ρ' * Real.pi := by
    have h1 : X (Ψ w₁) 2 - X (Ψ w₂) 2 ≤ 2 * h := by
      rw [abs_le] at hs₁ hs₂
      linarith
    have h2 : v 2 * (u w₂ - u w₁) ≤ |v 2| * |u w₂ - u w₁| := by
      calc v 2 * (u w₂ - u w₁) ≤ |v 2 * (u w₂ - u w₁)| := le_abs_self _
        _ = |v 2| * |u w₂ - u w₁| := abs_mul _ _
    have h3 : |v 2| * |u w₂ - u w₁| ≤ 1 * (ε * ρ' * Real.pi) :=
      mul_le_mul hv2_abs hlip (abs_nonneg _) zero_le_one
    linarith
  have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * ρ')).mpr (by linarith : sinφ * (2 * ρ') ≤ 2 * h + ε * ρ' * Real.pi)
  have hrew : (2 * h + ε * ρ' * Real.pi) / (2 * ρ') = h / ρ' + Real.pi * ε / 2 := by
    field_simp [hρ'_pos.ne']
  linarith

/-- **cm4 Lemma 4.2(b): scale bound from sheet separation in a thin slab.**
If `N` stacked sheets of an `AlmostFlatMultigraph` at radius `ρ ∈ (s, ρ_o)` and angle `θ₀`
have total vertical drop `|u(w₀) - u(w_{N-1})| ≥ L` and the plane tilt satisfies
`√(v 0 ^ 2 + v 1 ^ 2) ≤ 21 / 100`, then `L ≤ 3 * h`. -/
theorem thin_slab_multigraph_scale_bound {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {s ρ_o α ε h ρ θ₀ L : ℝ} {N : ℕ}
    (mg : AlmostFlatMultigraph X κ T Ψ u s ρ_o α N ε)
    (hh : 0 ≤ h)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ 21 / 100)
    (hw0 : (Real.log ρ : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion s ρ_o α N)
    (hwk : (Real.log ρ : ℂ) + ((θ₀ + ((N - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈
      almostFlatLogRegion s ρ_o α N)
    (slab : ∀ w ∈ almostFlatLogRegion s ρ_o α N, |X (Ψ w) 2| ≤ h)
    (hdrop : L ≤ |u ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) -
      u ((Real.log ρ : ℂ) + ((θ₀ + ((N - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)|) :
    L ≤ 3 * h := by
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set w₀ : ℂ := (Real.log ρ : ℂ) + (θ₀ : ℂ) * I
  set w₁ : ℂ := (Real.log ρ : ℂ) + ((θ₀ + ((N - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I
  have hunit := orthogonal_unit_third mg.orthogonal
  have hsin_sq : v 0 ^ 2 + v 1 ^ 2 ≤ (21 / 100 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hv2_ge : 7 / 10 ≤ |v 2| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    nlinarith
  have hexp_eq : Complex.exp w₁ = Complex.exp w₀ := by
    dsimp [w₀, w₁]
    rw [Complex.exp_add, Complex.exp_add]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add, show (((N - 1 : ℕ) : ℂ) * (2 * ↑Real.pi) * I) =
      ((N - 1 : ℕ) : ℂ) * (2 * ↑Real.pi * I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hdiff : X (Ψ w₀) 2 - X (Ψ w₁) 2 = v 2 * (u w₀ - u w₁) := by
    rw [orthogonal_third_coord_eq_dot mg.orthogonal (X (Ψ w₀)),
      orthogonal_third_coord_eq_dot mg.orthogonal (X (Ψ w₁)),
      mg.graph w₀ hw0, mg.graph w₁ hwk]
    simp only [logarithmicGraph, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, hexp_eq, hv_def]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hprod : |v 2| * |u w₀ - u w₁| ≤ 2 * h := by
    rw [← abs_mul, ← hdiff]
    have hs0 := slab w₀ hw0
    have hs1 := slab w₁ hwk
    rw [abs_le] at hs0 hs1 ⊢
    constructor <;> linarith
  have h1 : (7 / 10 : ℝ) * L ≤ |v 2| * |u w₀ - u w₁| := by
    have hL : 0 ≤ |u w₀ - u w₁| := abs_nonneg _
    nlinarith [hv2_ge, hdrop]
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_outer_slope
#print axioms TwoAxisHelicoid.thin_slab_multigraph_plane_tilt
#print axioms TwoAxisHelicoid.thin_slab_multigraph_scale_bound
