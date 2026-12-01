import TwoAxisHelicoid.PaperStandardPosition

/-!
# Remark 1.4 (`rem:whw-scope`)

Similarities `Θ(x) = λU(x)` with `Ae₃ = ±e₃` preserve embedded `𝓗e₁` (both readings of
``(the axis)''); an embedded `𝓗e₁` is not a cone with vertex `0`; the set of embedded `𝓗e₁` has
more than one element.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem linPart_apply (U : E3 ≃ᵢ E3) (x : E3) : U x = linPart U x + U 0 := by
  have := U.toRealAffineIsometryEquiv.map_vadd 0 x
  simpa [vadd_eq_add] using this

theorem linPart_symm_e3 (U : E3 ≃ᵢ E3) (hU : linPart U e3 = e3 ∨ linPart U e3 = -e3) :
    linPart U.symm e3 = e3 ∨ linPart U.symm e3 = -e3 := by
  set L := linPart U
  have hs (z : E3) : U.symm z = L.symm (z - U 0) := by
    apply U.injective
    rw [U.apply_symm_apply, linPart_apply U (L.symm (z - U 0))]
    simp [L]
  have h0 : linPart U.symm e3 = L.symm e3 := by
    have := linPart_apply U.symm e3
    rw [hs, hs, zero_sub, map_sub, map_neg] at this
    have h1 : linPart U.symm e3 + -L.symm (U 0) = L.symm e3 + -L.symm (U 0) := by
      rw [← sub_eq_add_neg]; exact this.symm
    exact add_right_cancel h1
  rw [h0]
  rcases hU with e | e
  · left; rw [L.symm_apply_eq]; exact e.symm
  · right; rw [L.symm_apply_eq, map_neg, e, neg_neg]

theorem vertical_image_isometry (U : E3 ≃ᵢ E3) (hU : linPart U e3 = e3 ∨ linPart U e3 = -e3)
    {ℓ : Set E3} (h : IsVerticalLine ℓ) : IsVerticalLine (U '' ℓ) := by
  have hl := line_isometry U h
  rcases hU with e | e
  · rw [e] at hl; exact hl
  · rw [e] at hl
    obtain ⟨-, a, ha⟩ := hl
    refine ⟨e3_ne_zero, a, ?_⟩
    rw [ha, show -e3 = (-1 : ℝ) • e3 by simp, range_line_reparam a e3 (-1) (by norm_num)]

theorem horizontal_image_isometry (U : E3 ≃ᵢ E3) (hU : linPart U e3 = e3 ∨ linPart U e3 = -e3)
    {ℓ : Set E3} (h : IsHorizontalLine ℓ) : IsHorizontalLine (U '' ℓ) := by
  obtain ⟨v, hv, h0⟩ := h
  refine ⟨linPart U v, line_isometry U hv, ?_⟩
  rcases hU with e | e
  · rw [← e, LinearIsometryEquiv.inner_map_map]; exact h0
  · have : e3 = -(linPart U e3) := by rw [e, neg_neg]
    rw [this, inner_neg_right, LinearIsometryEquiv.inner_map_map, h0, neg_zero]

theorem vertical_image_smul {c : ℝ} (hc : 0 < c) {ℓ : Set E3} (h : IsVerticalLine ℓ) :
    IsVerticalLine ((fun x => c • x) '' ℓ) := by
  obtain ⟨-, a, ha⟩ := line_smul hc h
  exact ⟨e3_ne_zero, a, by rw [ha, range_line_reparam a e3 c hc.ne']⟩

theorem horizontal_image_smul {c : ℝ} (hc : 0 < c) {ℓ : Set E3} (h : IsHorizontalLine ℓ) :
    IsHorizontalLine ((fun x => c • x) '' ℓ) := by
  obtain ⟨v, hv, h0⟩ := h
  exact ⟨c • v, line_smul hc hv, by rw [inner_smul_left, h0]; simp⟩

theorem existsUnique_line_image {P : Set E3 → Prop} {M : Set E3} (e : E3 ≃ E3)
    (hP : ∀ ℓ, P ℓ → P (e '' ℓ)) (hP' : ∀ ℓ, P ℓ → P (e.symm '' ℓ))
    (h : ∃! ℓ : Set E3, P ℓ ∧ ℓ ⊆ M) : ∃! ℓ : Set E3, P ℓ ∧ ℓ ⊆ e '' M := by
  obtain ⟨ℓ, ⟨hℓ, hs⟩, hu⟩ := h
  refine ⟨e '' ℓ, ⟨hP ℓ hℓ, image_mono hs⟩, fun ℓ' ⟨h1, h2⟩ => ?_⟩
  have hsub : e.symm '' ℓ' ⊆ M := by
    intro x ⟨y, hy, hyx⟩
    obtain ⟨m, hm, rfl⟩ := h2 hy
    rw [← hyx, Equiv.symm_apply_apply]; exact hm
  rw [← hu _ ⟨hP' _ h1, hsub⟩, image_image]
  simp

theorem smulEquiv_coe {c : ℝ} (hc : 0 < c) :
    ⇑(Homeomorph.smulOfNeZero c hc.ne' : E3 ≃ₜ E3).toEquiv = fun x => c • x := rfl

theorem smulEquiv_symm_coe {c : ℝ} (hc : 0 < c) :
    ⇑(Homeomorph.smulOfNeZero c hc.ne' : E3 ≃ₜ E3).toEquiv.symm = fun x => c⁻¹ • x := rfl

theorem he1_isometry (U : E3 ≃ᵢ E3) (hU : linPart U e3 = e3 ∨ linPart U e3 = -e3) {M : Set E3}
    (h : IsEmbeddedHe1 M) : IsEmbeddedHe1 (U '' M) := by
  obtain ⟨hM, ⟨H, ⟨Z, hHZ⟩, hd⟩, hv, hh⟩ := h
  have hU' := linPart_symm_e3 U hU
  refine ⟨embedded_isometry U hM, ⟨U '' H, ⟨U '' Z, helicoidAxis_isometry U hHZ⟩,
    dist_isometry_image' U hd⟩, ?_, ?_⟩
  · exact existsUnique_line_image U.toEquiv (fun ℓ h => vertical_image_isometry U hU h)
      (fun ℓ h => vertical_image_isometry U.symm hU' h) hv
  · exact existsUnique_line_image U.toEquiv (fun ℓ h => horizontal_image_isometry U hU h)
      (fun ℓ h => horizontal_image_isometry U.symm hU' h) hh

theorem he1_smul {c : ℝ} (hc : 0 < c) {M : Set E3} (h : IsEmbeddedHe1 M) :
    IsEmbeddedHe1 ((fun x => c • x) '' M) := by
  obtain ⟨hM, ⟨H, ⟨Z, hHZ⟩, hd⟩, hv, hh⟩ := h
  have hne : H.Nonempty := by
    obtain ⟨U, p, -, rfl, -⟩ := hHZ
    exact (Set.range_nonempty (helicoidMap p)).image U
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  refine ⟨embedded_smul hc hM, ⟨(fun x => c • x) '' H, ⟨_, helicoidAxis_smul hc hHZ⟩,
    dist_smul_image hc hne hd⟩, ?_, ?_⟩
  · have := existsUnique_line_image (Homeomorph.smulOfNeZero c hc.ne' : E3 ≃ₜ E3).toEquiv
      (P := IsVerticalLine) (M := M)
      (fun ℓ h => by rw [smulEquiv_coe hc]; exact vertical_image_smul hc h)
      (fun ℓ h => by rw [smulEquiv_symm_coe hc]; exact vertical_image_smul hc' h) hv
    rwa [smulEquiv_coe hc] at this
  · have := existsUnique_line_image (Homeomorph.smulOfNeZero c hc.ne' : E3 ≃ₜ E3).toEquiv
      (P := IsHorizontalLine) (M := M)
      (fun ℓ h => by rw [smulEquiv_coe hc]; exact horizontal_image_smul hc h)
      (fun ℓ h => by rw [smulEquiv_symm_coe hc]; exact horizontal_image_smul hc' h) hh
    rwa [smulEquiv_coe hc] at this

theorem he1_axis_isometry (U : E3 ≃ᵢ E3) (hU : linPart U e3 = e3 ∨ linPart U e3 = -e3)
    {M : Set E3} (h : IsEmbeddedHe1AxisReading M) : IsEmbeddedHe1AxisReading (U '' M) := by
  obtain ⟨hM, ⟨H, Z, hHZ, hd, hZ, hZM⟩, hv, hh⟩ := h
  have hU' := linPart_symm_e3 U hU
  refine ⟨embedded_isometry U hM, ⟨U '' H, U '' Z, helicoidAxis_isometry U hHZ,
    dist_isometry_image' U hd, vertical_image_isometry U hU hZ, image_mono hZM⟩, ?_, ?_⟩
  · exact existsUnique_line_image U.toEquiv (fun ℓ h => vertical_image_isometry U hU h)
      (fun ℓ h => vertical_image_isometry U.symm hU' h) hv
  · exact existsUnique_line_image U.toEquiv (fun ℓ h => horizontal_image_isometry U hU h)
      (fun ℓ h => horizontal_image_isometry U.symm hU' h) hh

theorem he1_axis_smul {c : ℝ} (hc : 0 < c) {M : Set E3} (h : IsEmbeddedHe1AxisReading M) :
    IsEmbeddedHe1AxisReading ((fun x => c • x) '' M) := by
  obtain ⟨hM, ⟨H, Z, hHZ, hd, hZ, hZM⟩, hv, hh⟩ := h
  have hne : H.Nonempty := by
    obtain ⟨U, p, -, rfl, -⟩ := hHZ
    exact (Set.range_nonempty (helicoidMap p)).image U
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  refine ⟨embedded_smul hc hM, ⟨_, _, helicoidAxis_smul hc hHZ, dist_smul_image hc hne hd,
    vertical_image_smul hc hZ, image_mono hZM⟩, ?_, ?_⟩
  · have := existsUnique_line_image (Homeomorph.smulOfNeZero c hc.ne' : E3 ≃ₜ E3).toEquiv
      (P := IsVerticalLine) (M := M)
      (fun ℓ h => by rw [smulEquiv_coe hc]; exact vertical_image_smul hc h)
      (fun ℓ h => by rw [smulEquiv_symm_coe hc]; exact vertical_image_smul hc' h) hv
    rwa [smulEquiv_coe hc] at this
  · have := existsUnique_line_image (Homeomorph.smulOfNeZero c hc.ne' : E3 ≃ₜ E3).toEquiv
      (P := IsHorizontalLine) (M := M)
      (fun ℓ h => by rw [smulEquiv_coe hc]; exact horizontal_image_smul hc h)
      (fun ℓ h => by rw [smulEquiv_symm_coe hc]; exact horizontal_image_smul hc' h) hh
    rwa [smulEquiv_coe hc] at this

/-- Remark 1.4 (`rem:whw-scope`): similarities `Θ(x) = λU(x)` with `Ae₃ = ±e₃` preserve embedded `𝓗e₁`,
in both readings. -/
theorem he1_similarity {M : Set E3} {c : ℝ} (hc : 0 < c) (U : E3 ≃ᵢ E3)
    (hU : linPart U e3 = e3 ∨ linPart U e3 = -e3) :
    (IsEmbeddedHe1 M → IsEmbeddedHe1 ((fun x => c • U x) '' M)) ∧
    (IsEmbeddedHe1AxisReading M → IsEmbeddedHe1AxisReading ((fun x => c • U x) '' M)) := by
  have e : (fun x => c • U x) '' M = (fun x => c • x) '' (U '' M) := by rw [image_image]
  rw [e]
  exact ⟨fun h => he1_smul hc (he1_isometry U hU h), fun h => he1_axis_smul hc (he1_axis_isometry U hU h)⟩

/-- Remark 1.4 (`rem:whw-scope`): the set of embedded `𝓗e₁` has more than one element. -/
theorem he1_not_single : ∃ M M' : Set E3, IsEmbeddedHe1 M ∧ IsEmbeddedHe1 M' ∧ M ≠ M' := by
  obtain ⟨⟨M, hM⟩, -⟩ := corollary_1_3
  let v : E3 := coordinateToEuclidean ![1, 0, 0]
  let T := IsometryEquiv.addRight v
  have hT : linPart T e3 = e3 ∨ linPart T e3 = -e3 := by
    left
    have := linPart_apply T e3
    simp only [T, IsometryEquiv.addRight_apply, zero_add] at this
    exact (add_right_cancel this).symm
  refine ⟨M, T '' M, hM, he1_isometry T hT hM, fun hEq => ?_⟩
  obtain ⟨ℓ, ⟨hℓ, hs⟩, hu⟩ := hM.2.2.1
  have hℓT : T '' ℓ = ℓ := hu _ ⟨vertical_image_isometry T hT hℓ, hEq ▸ image_mono hs⟩
  obtain ⟨-, a, rfl⟩ := hℓ
  have hm : T a ∈ range fun t : ℝ => a + t • e3 := hℓT ▸ mem_image_of_mem T ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := hm
  have h0 := congrArg (fun x : E3 => WithLp.ofLp x 0) ht
  simp [T, v, e3] at h0

/-- A surface in standard position is not invariant under the dilation `x ↦ 2x`. -/
theorem standard_not_dilation_invariant {N : Set E3} {p : ℝ} (h : InStandardPosition N p) :
    (fun x : E3 => (2 : ℝ) • x) '' N ≠ N := by
  intro hEq
  obtain ⟨hC, hp, hg, -, -⟩ := h
  have hgE := graphEnd_of_standard hp hg
  have hd := graphEnd_dist' hC.1 hgE
  have hp0 : 0 < |p| := abs_pos.mpr hp
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ |p| / 6 :=
    ⟨min (1 / 4) (|p| / 6), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨R1, hR1⟩ := graphEnd_reverse hgE ε hε
  obtain ⟨R2, hR2⟩ := hd ε hε
  set r : ℝ := max (max R1 (R2 + 1)) 0 + 2 with hr
  have m0 := le_max_left (max R1 (R2 + 1)) 0
  have m1 := le_max_right (max R1 (R2 + 1)) 0
  have m2 := le_max_left R1 (R2 + 1)
  have m3 := le_max_right R1 (R2 + 1)
  have hy : helicoidMap p (r, Real.pi / 2) = coordinateToEuclidean ![0, r, p * (Real.pi / 2)] := by
    simp [helicoidMap, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hyn : r ≤ ‖helicoidMap p (r, Real.pi / 2)‖ := by
    rw [hy]
    have := abs_comp_le ![0, r, p * (Real.pi / 2)] 1
    simp at this
    exact (le_abs_self r).trans this
  obtain ⟨x, hxN, hxy⟩ := hR1 _ ⟨_, rfl⟩ (by linarith)
  have h2x : (2 : ℝ) • x ∈ N := hEq ▸ mem_image_of_mem _ hxN
  have hxn : R2 ≤ ‖(2 : ℝ) • x‖ := by
    have h1 : ‖helicoidMap p (r, Real.pi / 2)‖ ≤ ‖x‖ + dist x (helicoidMap p (r, Real.pi / 2)) := by
      rw [dist_comm, dist_eq_norm]
      calc _ = ‖x + (helicoidMap p (r, Real.pi / 2) - x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_two]
    linarith
  obtain ⟨_, ⟨⟨ρ, θ⟩, rfl⟩, hxz⟩ := (Metric.infDist_lt_iff (Set.range_nonempty (helicoidMap p))).mp
    (hR2 _ h2x hxn)
  have h2y : dist ((2 : ℝ) • x) ((2 : ℝ) • helicoidMap p (r, Real.pi / 2)) < 2 * ε := by
    rw [dist_smul₀, Real.norm_two]; linarith
  have hzy := (dist_triangle_left _ _ ((2 : ℝ) • x)).trans_lt (add_lt_add hxz h2y)
  rw [hy, ← map_smul, helicoidMap, dist_eq_norm, ← map_sub] at hzy
  have c0 := (abs_comp_le _ 0).trans_lt hzy
  have c1 := (abs_comp_le _ 1).trans_lt hzy
  have c2 := (abs_comp_le _ 2).trans_lt hzy
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero] at c0 c1 c2
  have hφ : |θ - Real.pi| ≤ 1 / 2 := by
    have e : p * θ - 2 * (p * (Real.pi / 2)) = p * (θ - Real.pi) := by ring
    rw [e, abs_mul] at c2
    have : |p| * |θ - Real.pi| < |p| * (1 / 2) := by linarith
    exact (lt_of_mul_lt_mul_left this hp0.le).le
  have hcos : 7 / 8 ≤ |Real.cos θ| := by
    have e : Real.cos θ = -Real.cos (θ - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - Real.pi)
    have h2 : (θ - Real.pi) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (θ - Real.pi)]
    rw [e, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hsin := Real.abs_sin_le_one θ
  have hρ : |ρ| * (7 / 8) < 3 * ε := by
    have := mul_le_mul_of_nonneg_left hcos (abs_nonneg ρ)
    rw [abs_mul] at c0
    linarith
  have hρs : |ρ * Real.sin θ| ≤ |ρ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ρ) hsin
  have := (abs_sub_lt_iff.mp c1).2
  have := le_abs_self (ρ * Real.sin θ)
  linarith

/-- Remark 1.4 (`rem:whw-scope`): an embedded `𝓗e₁` is not a cone with vertex `0`: `cM ≠ M` for some
`c > 0`. -/
theorem he1_not_cone {M : Set E3} (hM : IsEmbeddedHe1 M) :
    ∃ c : ℝ, 0 < c ∧ (fun x : E3 => c • x) '' M ≠ M := by
  refine ⟨2, two_pos, fun h2 => ?_⟩
  -- a surface `N` in standard position
  have hC0 : InClassC paperM0 := theorem_1_5_part_1.1
  obtain ⟨hE0, H, Z, ℓ, w, v, hd0⟩ := hC0
  have hdat : IsClassCData paperM0 H Z ℓ := ⟨w, v, hd0⟩
  obtain ⟨U, hZ, hℓ⟩ := exists_standard_isometry ⟨hE0, H, Z, ℓ, w, v, hd0⟩ hdat
  obtain ⟨p, hN, -⟩ := standard_position ⟨hE0, H, Z, ℓ, w, v, hd0⟩ hdat U hZ hℓ
  set N := U '' paperM0
  obtain ⟨σ1, hσ1, h10, h11⟩ := std_opah hN
  have ax := opah_axes σ1 h10 h11
  rw [hσ1] at ax
  -- `M` is similar to `N`
  have aN : ∃ H, IsHelicoid H ∧ DistTendsToZero N H :=
    ⟨helicoidSurface p, ⟨x3Axis, IsometryEquiv.refl E3, p, hN.2.1, (image_id _).symm,
      (image_id _).symm⟩, graphEnd_dist' hN.1.1 (graphEnd_of_standard hN.2.1 hN.2.2.1)⟩
  have oN : ContainsOrthogonalLines N :=
    ⟨x3Axis, x1Axis, e3, _, x3Axis_vertical, x1Axis_line,
      by rw [real_inner_comm, inner_e3]; simp, ax.1, ax.2⟩
  obtain ⟨k, V, hk, hMN⟩ := two_lines_similar_of_asymptotic hN.1.1 oN aN hM.1
    (orthogonal_lines_of_he1 hM.2.2.1.exists hM.2.2.2.exists) hM.2.1
  -- the dilation by `2` about the point `d` preserves `N`
  set L := linPart V
  set d : E3 := L.symm (V 0)
  have hLd : L d = V 0 := L.apply_symm_apply (V 0)
  have hD (y : E3) : V.symm (k⁻¹ • ((2 : ℝ) • (k • V y))) = (2 : ℝ) • y + d := by
    have hk2 : k⁻¹ • ((2 : ℝ) • (k • V y)) = (2 : ℝ) • V y := by
      rw [smul_smul, smul_smul]; congr 1; field_simp
    apply V.injective
    rw [V.apply_symm_apply, hk2, linPart_apply V ((2 : ℝ) • y + d), linPart_apply V y, map_add,
      map_smul, hLd, smul_add, two_smul ℝ (V 0)]
    abel
  have hND : (fun y : E3 => (2 : ℝ) • y + d) '' N = N := by
    have e : (fun z => V.symm (k⁻¹ • z)) '' ((fun x : E3 => (2 : ℝ) • x) '' M) =
        (fun z => V.symm (k⁻¹ • z)) '' M := by rw [h2]
    rw [hMN] at e
    simp only [image_image] at e
    have e2 : (fun y => V.symm (k⁻¹ • (k • V y))) '' N = N := by
      conv_rhs => rw [← image_id N]
      congr 1
      funext y
      rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul, V.symm_apply_apply]
      rfl
    rw [e2] at e
    rw [← e]
    congr 1
    funext y
    exact (hD y).symm
  -- the images of the two axes
  have hDline (S : Set E3) (u : E3) (hS : IsLineWithDirection S u) :
      IsLineWithDirection ((fun y : E3 => (2 : ℝ) • y + d) '' S)
        ((IsometryEquiv.addRight d).toRealAffineIsometryEquiv.linearIsometryEquiv ((2 : ℝ) • u)) := by
    have := line_isometry (IsometryEquiv.addRight d) (line_smul two_pos hS)
    rwa [image_image] at this
  have img (S : Set E3) (hS : S ⊆ N) : (fun y : E3 => (2 : ℝ) • y + d) '' S ⊆ N :=
    hND ▸ image_mono hS
  have hd3 := opah_lines σ1 h10 h11 (hDline _ _ x3Axis_vertical) (hσ1 ▸ img _ ax.1)
  have hd1 := opah_lines σ1 h10 h11 (hDline _ _ x1Axis_line) (hσ1 ▸ img _ ax.2)
  have z3 : (0 : E3) ∈ x3Axis := (mem_x3Axis_iff 0).mpr ⟨by simp, by simp⟩
  have z1 : (0 : E3) ∈ x1Axis := (mem_x1Axis_iff 0).mpr ⟨by simp, by simp⟩
  have m0 : d ∈ (fun y : E3 => (2 : ℝ) • y + d) '' x3Axis := ⟨0, z3, by simp⟩
  have m0' : d ∈ (fun y : E3 => (2 : ℝ) • y + d) '' x1Axis := ⟨0, z1, by simp⟩
  have mz : (2 : ℝ) • e3 + d ∈ (fun y : E3 => (2 : ℝ) • y + d) '' x3Axis := ⟨e3, ⟨1, rfl⟩, rfl⟩
  have mx : (2 : ℝ) • coordinateToEuclidean ![1, 0, 0] + d ∈
      (fun y : E3 => (2 : ℝ) • y + d) '' x1Axis := ⟨_, ⟨1, rfl⟩, rfl⟩
  have d3 : WithLp.ofLp d 0 = 0 ∧ WithLp.ofLp d 1 = 0 := by
    rcases hd3 with e | e
    · rw [e] at m0; exact (mem_x3Axis_iff d).mp m0
    · exfalso
      rw [e] at m0 mz
      rw [mem_x1Axis_iff] at m0 mz
      simp [e3, m0.2] at mz
  have d1 : WithLp.ofLp d 1 = 0 ∧ WithLp.ofLp d 2 = 0 := by
    rcases hd1 with e | e
    · exfalso
      rw [e] at m0' mx
      rw [mem_x3Axis_iff] at m0' mx
      simp [m0'.1] at mx
    · rw [e] at m0'; exact (mem_x1Axis_iff d).mp m0'
  have hd0 : d = 0 := by
    rw [← coord_ofLp d]
    have : WithLp.ofLp d = 0 := by ext j; fin_cases j <;> simp [d3.1, d3.2, d1.2]
    rw [this, map_zero]
  rw [hd0] at hND
  simp only [add_zero] at hND
  exact standard_not_dilation_invariant hN hND

/-- Remark 1.4 (`rem:whw-scope`). -/
theorem remark_whw_scope : RemarkWHWScope :=
  ⟨fun _ _ U hc hU => he1_similarity hc U hU, fun _ hM => he1_not_cone hM, he1_not_single⟩

/-! ### [HW08, Theorem 1.1]: the class of Corollary 1.3, last sentence, is not empty -/

theorem neg_helicoid : (fun x : E3 => -x) '' helicoidSurface (-1) = helicoidSurface 1 := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨r, θ⟩, rfl⟩, rfl⟩
    refine ⟨(-r, θ), ?_⟩
    simp only [helicoidMap]
    rw [← map_neg]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp
  · rintro ⟨⟨r, θ⟩, rfl⟩
    refine ⟨helicoidMap (-1) (-r, θ), ⟨_, rfl⟩, ?_⟩
    simp only [helicoidMap]
    rw [← map_neg]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp

theorem axes_scaled_model {l : ℝ} (hl : l ≠ 0) :
    x3Axis ⊆ (fun x : E3 => l • x) '' paperM0 ∧ x1Axis ⊆ (fun x : E3 => l • x) '' paperM0 := by
  obtain ⟨σ0, hσ0, h00, h01⟩ := model_opah
  have ax := opah_axes σ0 h00 h01
  rw [hσ0] at ax
  constructor
  · rintro _ ⟨s, rfl⟩
    refine ⟨coordinateToEuclidean ![0, 0, s / l], ax.1 ⟨s / l, rfl⟩, ?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp [mul_div_cancel₀ s hl]
  · rintro _ ⟨s, rfl⟩
    refine ⟨coordinateToEuclidean ![s / l, 0, 0], ax.2 ⟨s / l, rfl⟩, ?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp [mul_div_cancel₀ s hl]

theorem classC_scaled_model {l : ℝ} (hl : l ≠ 0) :
    InClassC ((fun x : E3 => l • x) '' paperM0) := by
  have hC0 : InClassC paperM0 := theorem_1_5_part_1.1
  rcases lt_or_gt_of_ne hl with h | h
  · have := classC_similarity (neg_pos.mpr h) (IsometryEquiv.neg E3) hC0
    convert this using 2
    simp
  · have := classC_similarity h (IsometryEquiv.refl E3) hC0
    convert this using 2
    rfl

theorem conformal_scaled_model {l : ℝ} (hl : l ≠ 0) :
    IsConformallyPuncturedTorus ((fun x : E3 => l • x) '' paperM0) := by
  obtain ⟨N, S, hN, hN1, hcs, X, hX, hXs, -⟩ :=
    complexMarking_of_modelMarking (model_marking l hl)
  exact ⟨N, S, certifiedPeriodPair, hN, hN1, hcs, X, hX, hXs⟩

/-- [HW08, Theorem 1.1] in Lean (under the reading of ``asymptotic to `H₁`'' of Remark 1.4):
a dilation of the model surface `M₀` is an embedded, symmetric, nonperiodic genus-`1` helicoid in
the sense of [HW08]. -/
theorem hw08_class_nonempty : HW08ClassNonempty := by
  have hC0 : InClassC paperM0 := theorem_1_5_part_1.1
  obtain ⟨hE0, H, Z, ℓ, w, v, hd0⟩ := hC0
  have hdat : IsClassCData paperM0 H Z ℓ := ⟨w, v, hd0⟩
  obtain ⟨U, hZ, hℓ⟩ := exists_standard_isometry ⟨hE0, H, Z, ℓ, w, v, hd0⟩ hdat
  obtain ⟨p, hN, -⟩ := standard_position ⟨hE0, H, Z, ℓ, w, v, hd0⟩ hdat U hZ hℓ
  obtain ⟨κ, hκ, hNκ⟩ := standard_eq_scaled_model hN
  have hdN := graphEnd_dist' hN.1.1 (graphEnd_of_standard hN.2.1 hN.2.2.1)
  have hp := hN.2.1
  set t := |p|⁻¹ with ht
  have htp : 0 < t := inv_pos.mpr (abs_pos.mpr hp)
  have hne : (helicoidSurface p).Nonempty := Set.range_nonempty (helicoidMap p)
  have hd1 := dist_smul_image htp hne hdN
  rw [helicoidSurface_smul t p htp, hNκ, image_image] at hd1
  have hsc : (fun x : E3 => t • κ • x) = fun x => (t * κ) • x := by funext x; rw [smul_smul]
  rw [hsc] at hd1
  have htκ : t * κ ≠ 0 := mul_ne_zero htp.ne' hκ
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have e : t * p = -1 := by rw [ht, abs_of_neg hneg]; field_simp
    rw [e] at hd1
    have hd2 := dist_isometry_image' (IsometryEquiv.neg E3) hd1
    have e2 : (IsometryEquiv.neg E3 : E3 ≃ᵢ E3) '' ((fun x : E3 => (t * κ) • x) '' paperM0) =
        (fun x : E3 => (-(t * κ)) • x) '' paperM0 := by
      rw [image_image]; congr 1; funext x; simp [neg_smul]
    have e3' : (IsometryEquiv.neg E3 : E3 ≃ᵢ E3) '' helicoidSurface (-1) = helicoidSurface 1 := by
      rw [← neg_helicoid]; rfl
    rw [e2, e3'] at hd2
    have hl : -(t * κ) ≠ 0 := neg_ne_zero.mpr htκ
    exact ⟨_, (classC_scaled_model hl).1, conformal_scaled_model hl, hd2,
      (axes_scaled_model hl).2, (axes_scaled_model hl).1⟩
  · have e : t * p = 1 := by rw [ht, abs_of_pos hpos]; field_simp
    rw [e] at hd1
    exact ⟨_, (classC_scaled_model htκ).1, conformal_scaled_model htκ, hd1,
      (axes_scaled_model htκ).2, (axes_scaled_model htκ).1⟩

/-! ### Theorem 1.2 from its asymptotic input -/

/-- The input `TwoLinesAsymptoticHelicoid` follows from [BB11a, Corollary 1.3]. -/
theorem two_lines_asymptotic_of_bb (bb : BernsteinBreinerAsymptoticHelicoid) :
    TwoLinesAsymptoticHelicoid :=
  fun M h _ => bb M h

/-- Theorem 1.2 (`thm:two-lines`) from the asymptotic input restricted to its own class. -/
theorem theorem_1_2_of_two_lines_asymptotic (ta : TwoLinesAsymptoticHelicoid) : Theorem12 := by
  intro M₁ M₂ h₁ o₁ h₂ o₂
  obtain ⟨c, U, hc, e⟩ := two_lines_similar_of_asymptotic h₁ o₁ (ta M₁ h₁ o₁) h₂ o₂ (ta M₂ h₂ o₂)
  exact ⟨c, U, hc, e⟩

end TwoAxisHelicoid.Paper
