import TwoAxisHelicoid.CM1PropIII11AttachRoute

/-!
# CM I Proposition III.1.1 — Attached 360° Exact-Target Catenoid Separation

Refines `cm1_vertical_point_exact_target_separation` (`TwoAxisHelicoid.CM1LemmaI011Ext`) by preserving the
explicit local access path `JoinedIn {q ∈ U | ‖X (Y q - Y p)‖ < 400 * B} p x_c` from the vertical
point `p` to the launch endpoint `x_c` (coming directly from `StandardBackwardBridgeFrom` in
`CM1LemmaI011.cm1_critical_projection_backward_bridge` followed by at most 5 calls to
`CM1LemmaI011Turn.cm1_halfspace_turn_step` via `TwoAxisHelicoid.CM1PropIII11AttachRoute`).

Non-circular: imports ONLY `TwoAxisHelicoid.CM1PropIII11AttachRoute` (zero imports of `CM1PropI016NBA*` or
`ThinSlabPropII13CM1Bridge`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ComplexConjugate

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma cm1_attach_coord_le (v : Fin 3 → ℝ) (i : Fin 3) :
    |v i| ≤ ‖coordinateToEuclidean v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖coordinateToEuclidean v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi : |v i| ^ 2 = ‖coordinateToEuclidean v i‖ ^ 2 := by
      simp [coordinateToEuclidean_apply, Real.norm_eq_abs]
    rw [hi]
    exact Finset.single_le_sum (f := fun j : Fin 3 => ‖coordinateToEuclidean v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [hsq, abs_nonneg (v i), norm_nonneg (coordinateToEuclidean v)]

/-- **Attached 360° exact-target catenoid separation**:
identical to `cm1_vertical_point_exact_target_separation` (with `2000 * B ≤ ‖w_target - Y p‖` and
`390 * B`-hull clearance), PLUS the explicit local attachment path
`JoinedIn {q ∈ U | ‖X (Y q - Y p)‖ < 400 * B} p x_c.1` from the vertical point `p` to `x_c`! -/
theorem cm1_propIII11_exact_target_attached
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {K : Set M} (compactK : IsCompact K) (hK_cl : K = closure U) (hKU : interior K = U)
    (hfr_ne : (frontier K).Nonempty)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = U)
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    (thinY : ∀ q ∈ K, |Y q 2| ≤ r / 400)
    {p : M} (hpU : p ∈ U)
    (hp_crit : ¬ Function.Injective
      ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp
          (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))))
    {w_target : Fin 3 → ℝ} (hw_2 : w_target 2 = 0)
    (hw_far : 2000 * B ≤ ‖coordinateToEuclidean (w_target - Y p)‖)
    (edge_hull : ∀ u : Fin 3 → ℝ,
      (‖coordinateToEuclidean (u - Y p)‖ ≤ 390 * B ∨
        ∃ v ∈ segment ℝ (Y p) w_target, ‖coordinateToEuclidean (u - v)‖ ≤ 390 * B) →
      ∀ q ∈ frontier K, B / 4 < ‖coordinateToEuclidean (Y q - u)‖) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    ∃ (p_c e_dir : Fin 3 → ℝ) (z₁ z₂ x_c y_c : V)
      (γ_in : Path x_c y_c) (ν₁ : Path x_c z₁) (ν₂ : Path y_c z₂),
      p_c 2 = 0 ∧ e_dir 2 = 0 ∧ ‖coordinateToEuclidean e_dir‖ = 1 ∧
      ‖coordinateToEuclidean (p_c - Y p)‖ ≤ 390 * B ∧
      w_target = p_c + ‖coordinateToEuclidean (w_target - p_c)‖ • e_dir ∧
      ‖coordinateToEuclidean (Y x_c.1 - p_c)‖ < 2 * r ∧
      ‖coordinateToEuclidean (Y y_c.1 - p_c)‖ < 2 * r ∧
      ‖coordinateToEuclidean (Y z₁.1 - w_target)‖ < 2 * r ∧
      ‖coordinateToEuclidean (Y z₂.1 - w_target)‖ < 2 * r ∧
      JoinedIn {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Y q - Y p)‖ < 400 * B} p x_c.1 ∧
      (∀ t, ‖coordinateToEuclidean (Y (γ_in t).1 - Y p)‖ < 400 * B) ∧
      (∀ t, ∃ u ∈ segment ℝ p_c w_target, ‖coordinateToEuclidean (Y (ν₁ t).1 - u)‖ < B / 7) ∧
      (∀ t, ∃ u ∈ segment ℝ p_c w_target, ‖coordinateToEuclidean (Y (ν₂ t).1 - u)‖ < B / 7) ∧
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) (range ν₁) (B / 8) ∧
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) (range ν₂) (B / 8) ∧
      connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} z₁ ≠
        connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} z₂ := by
  intro V
  have hB : 0 < B := by linarith only [hr, hgap]
  let p_h : Fin 3 → ℝ := ![Y p 0, Y p 1, 0]
  let Y' : M → Fin 3 → ℝ := fun q => Y q - p_h
  have hY'_dil : Y' = fun q => (1 : ℝ) • (Y q - p_h) := by funext q; simp [Y']
  have hY'_cont : Continuous Y' := continuousY.sub continuous_const
  have hY'_reg : ∀ q, RegularImmersionChart Y' (chartAt ℂ q) := fun q => by
    rw [hY'_dil]; exact regular_chart_positive_dilation (regular q) zero_lt_one p_h
  have hY'_min : ∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hcomp : Y' ∘ (chartAt ℂ q).symm = fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ q).symm) w - p_h) := by
      funext w; simp [Y']
    rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero p_h (minimal q)
  have hY'_thin : ∀ q ∈ K, |Y' q 2| ≤ r / 400 := fun q hq => by
    change |Y q 2 - 0| ≤ r / 400; rw [sub_zero]; exact thinY q hq
  have hp_diff : ‖coordinateToEuclidean (Y p - p_h)‖ ≤ r / 400 := by
    have hsq : ‖coordinateToEuclidean (Y p - p_h)‖ ^ 2 ≤ (r / 400) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (Y p 0 - Y p 0) ^ 2 + (Y p 1 - Y p 1) ^ 2 + (Y p 2 - 0) ^ 2 ≤ (r / 400) ^ 2
      simp only [sub_self, sub_zero, zero_pow two_ne_zero, zero_add]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (thinY p (interior_subset (hKU.symm ▸ hpU))) 2
    nlinarith only [hsq, hr, norm_nonneg (coordinateToEuclidean (Y p - p_h))]
  have hY'_edge16 : ∀ q ∈ frontier K, 16 * B ≤ ‖coordinateToEuclidean (Y' q)‖ := fun q hq => by
    by_contra hlt; push Not at hlt
    have hq_dist : ‖coordinateToEuclidean (Y q - Y p)‖ < 17 * B := by
      have htri : ‖coordinateToEuclidean (Y q - Y p)‖ ≤
          ‖coordinateToEuclidean (Y' q)‖ + ‖coordinateToEuclidean (Y p - p_h)‖ := by
        rw [show Y q - Y p = Y' q - (Y p - p_h) by dsimp only [Y']; abel, map_sub]
        exact norm_sub_le _ _
      linarith only [htri, hlt, hp_diff, hr, hgap]
    have hself := edge_hull (Y q) (Or.inl (by linarith only [hq_dist, hB])) q hq
    simp at hself; linarith only [hself, hB]
  have hY'_crit : ¬ Function.Injective
      ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp
          (fderiv ℝ (Y' ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))) := by
    have heq : fderiv ℝ (Y' ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) =
        fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) := by
      have hfun : Y' ∘ (chartAt ℂ p).symm = fun z => (Y ∘ (chartAt ℂ p).symm) z - p_h := rfl
      rw [hfun, fderiv_sub_const]
    rwa [heq]
  obtain ⟨b, u_rot, hu_unit, hb2, hb_norm, hZ_thinK, -, hbr⟩ :=
    cm1_critical_projection_backward_bridge hY'_cont hY'_reg hY'_min compactK
      (by rw [hKU]; exact hK_cl) hfr_ne parameter (image.trans hKU.symm) hr (by linarith only [hr, hgap])
      hY'_thin hY'_edge16 (hKU.symm ▸ hpU) (hp_diff.trans (by linarith only [hr, hgap])) hY'_crit
  let Z : M → Fin 3 → ℝ := lineAxisCoordinates u_rot hu_unit b ∘ Y'
  obtain ⟨hZ_cont, hZ_reg, hZ_min⟩ := line_axis_coordinates_regular_minimal hY'_cont hY'_reg hY'_min u_rot hu_unit b
  have hZ_thin : ∀ q ∈ U, |Z q 2| ≤ r / 200 := fun q hq => hZ_thinK q (interior_subset (hKU.symm ▸ hq))
  let A_lin : (Fin 3 → ℝ) → (Fin 3 → ℝ) := verticalRotation (conj u_rot)
  let A_inv_lin : (Fin 3 → ℝ) → (Fin 3 → ℝ) := verticalRotation u_rot
  have hu_sq : u_rot.re ^ 2 + u_rot.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu_unit; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith only [this]
  have hA_inv : ∀ v, A_inv_lin (A_lin v) = v := fun v => by
    dsimp [A_lin, A_inv_lin]; ext i; fin_cases i
    · simp [verticalRotation, Complex.conj_re, Complex.conj_im]; linear_combination (v 0) * hu_sq
    · simp [verticalRotation, Complex.conj_re, Complex.conj_im]; linear_combination (v 1) * hu_sq
    · simp [verticalRotation]
  have hA_lin_inv : ∀ v, A_lin (A_inv_lin v) = v := fun v => by
    dsimp [A_lin, A_inv_lin]; ext i; fin_cases i
    · simp [verticalRotation, Complex.conj_re, Complex.conj_im]; linear_combination (v 0) * hu_sq
    · simp [verticalRotation, Complex.conj_re, Complex.conj_im]; linear_combination (v 1) * hu_sq
    · simp [verticalRotation]
  have hA_add : ∀ v w, A_lin (v + w) = A_lin v + A_lin w := fun v w => by
    ext i; fin_cases i <;> simp [A_lin, verticalRotation]
  have hA_sub : ∀ v w, A_lin (v - w) = A_lin v - A_lin w := fun v w => by
    ext i; fin_cases i <;> simp [A_lin, verticalRotation]
  have hAinv_add : ∀ v w, A_inv_lin (v + w) = A_inv_lin v + A_inv_lin w := fun v w => by
    ext i; fin_cases i <;> simp [A_inv_lin, verticalRotation]
  have hAinv_sub : ∀ v w, A_inv_lin (v - w) = A_inv_lin v - A_inv_lin w := fun v w => by
    ext i; fin_cases i <;> simp [A_inv_lin, verticalRotation]
  have hAinv_smul : ∀ (c : ℝ) v, A_inv_lin (c • v) = c • A_inv_lin v := fun c v => by
    ext i; fin_cases i <;> simp [A_inv_lin, verticalRotation]
  have hA_norm : ∀ v, ‖coordinateToEuclidean (A_lin v)‖ = ‖coordinateToEuclidean v‖ := fun v =>
    unit_vertical_rotation_physical_norm (by simpa using hu_unit) v
  have hAinv_norm : ∀ v, ‖coordinateToEuclidean (A_inv_lin v)‖ = ‖coordinateToEuclidean v‖ := fun v =>
    unit_vertical_rotation_physical_norm hu_unit v
  have hA_inner : ∀ v w, ⟪coordinateToEuclidean (A_lin v), coordinateToEuclidean (A_lin w)⟫ =
      ⟪coordinateToEuclidean v, coordinateToEuclidean w⟫ := fun v w => by
    have hsq1 := congrArg (· ^ 2) (hA_norm (v + w))
    have hsq2 := congrArg (· ^ 2) (hA_norm (v - w))
    rw [hA_add, map_add, norm_add_sq_real] at hsq1
    rw [hA_sub, map_sub, norm_sub_sq_real] at hsq2
    rw [map_add, norm_add_sq_real] at hsq1
    rw [map_sub, norm_sub_sq_real] at hsq2
    linarith only [hsq1, hsq2]
  have hZ_eq : ∀ q, Z q = A_lin (Y q - (p_h + b)) := fun q => by
    change A_lin ((Y q - p_h) - b) = A_lin (Y q - (p_h + b)); rw [sub_sub]
  have hZ_to_Y_norm : ∀ q, ‖coordinateToEuclidean (Y q - Y p)‖ ≤ ‖coordinateToEuclidean (Z q)‖ + 7 * B := by
    intro q
    have h1 : Y q - Y p = (Y q - (p_h + b)) + b - (Y p - p_h) := by abel
    rw [h1, map_sub, map_add]
    have h2 := norm_sub_le (coordinateToEuclidean (Y q - (p_h + b)) + coordinateToEuclidean b)
      (coordinateToEuclidean (Y p - p_h))
    have h3 := norm_add_le (coordinateToEuclidean (Y q - (p_h + b))) (coordinateToEuclidean b)
    have h4 : ‖coordinateToEuclidean (Z q)‖ = ‖coordinateToEuclidean (Y q - (p_h + b))‖ := by
      rw [hZ_eq, hA_norm]
    linarith only [h2, h3, h4, hb_norm, hp_diff, hr, hgap]
  have hedge_Z_ball : ∀ z_pt : Fin 3 → ℝ, ‖coordinateToEuclidean z_pt‖ ≤ 380 * B →
      ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - z_pt)‖ := fun z_pt hz q hq => by
    let u_Y : Fin 3 → ℝ := p_h + b + A_inv_lin z_pt
    have hdist_eq : ‖coordinateToEuclidean (Z q - z_pt)‖ = ‖coordinateToEuclidean (Y q - u_Y)‖ := by
      rw [hZ_eq, ← hA_lin_inv z_pt, ← hA_sub, hA_norm]; congr 2; dsimp [u_Y]; abel
    have hu_near : ‖coordinateToEuclidean (u_Y - Y p)‖ ≤ 390 * B := by
      have h1 : u_Y - Y p = (A_inv_lin z_pt + b) - (Y p - p_h) := by dsimp [u_Y]; abel
      rw [h1, map_sub, map_add]
      have htri1 := norm_sub_le (coordinateToEuclidean (A_inv_lin z_pt) + coordinateToEuclidean b)
        (coordinateToEuclidean (Y p - p_h))
      have htri2 := norm_add_le (coordinateToEuclidean (A_inv_lin z_pt)) (coordinateToEuclidean b)
      rw [hAinv_norm] at htri2; linarith only [htri1, htri2, hz, hb_norm, hp_diff, hr, hgap]
    rw [hdist_eq]; exact (edge_hull u_Y (Or.inl hu_near) q hq).trans' (by linarith only [hB])
  have hedge_Z_seg : ∀ a₁ a₂ : Fin 3 → ℝ,
      ‖coordinateToEuclidean a₁‖ ≤ 380 * B → ‖coordinateToEuclidean a₂‖ ≤ 380 * B →
      ∀ u ∈ segment ℝ a₁ a₂, ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖ := by
    rintro a₁ a₂ ha₁ ha₂ u ⟨s, t, hs, ht, hst, rfl⟩ q hq
    refine hedge_Z_ball _ ?_ q hq
    rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have h1 := mul_le_mul_of_nonneg_left ha₁ hs
    have h2 := mul_le_mul_of_nonneg_left ha₂ ht
    have h3 : s * (380 * B) + t * (380 * B) = 380 * B := by rw [← add_mul, hst, one_mul]
    linarith only [h1, h2, h3]
  obtain ⟨_, _, x₀M, y₀M, hp_join_x₀, _, _, _, _, hx₀K, hy₀K, hx₀_near, hy₀_near, hxy₀_sepM,
      γ₀M, _, _, hγ₀_props⟩ := hbr
  rw [hKU] at hx₀K hy₀K
  let x₀ : V := ⟨x₀M, hx₀K⟩
  let y₀ : V := ⟨y₀M, hy₀K⟩
  let γ₀ : Path x₀ y₀ :=
    { toFun := fun t => ⟨γ₀M t, show γ₀M t ∈ U from hKU ▸ (hγ₀_props t).1⟩
      continuous_toFun := γ₀M.continuous.subtype_mk _
      source' := Subtype.ext γ₀M.source
      target' := Subtype.ext γ₀M.target }
  have hγ₀_box : ∀ t, -3 * B - 4 * r ≤ Z (γ₀ t).1 0 ∧ Z (γ₀ t).1 0 ≤ 4 * B ∧ |Z (γ₀ t).1 1| ≤ 4 * B ∧
      ‖coordinateToEuclidean (Z (γ₀ t).1)‖ < 6 * B := by
    intro t
    rcases (hγ₀_props t).2 with ht1 | ht2 | ht3
    · have ht1_save := ht1
      obtain ⟨s, hs, hdist⟩ := ht1
      change dist (coordinateToEuclidean (Z (γ₀ t).1))
        (AffineMap.lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ))
          (coordinateToEuclidean (backwardBridgeCenter B)) s) < 4 * r at hdist
      rw [AffineMap.lineMap_apply_module, map_zero, smul_zero, zero_add, dist_eq_norm,
        ← map_smul, ← map_sub] at hdist
      have h0 := (cm1_attach_coord_le _ 0).trans hdist.le
      have h1 := (cm1_attach_coord_le _ 1).trans hdist.le
      change |Z (γ₀ t).1 0 - s * (-3 * B)| ≤ 4 * r at h0
      change |Z (γ₀ t).1 1 - s * 0| ≤ 4 * r at h1
      rw [mul_zero, sub_zero] at h1
      have hs0 : -3 * B ≤ s * (-3 * B) := by nlinarith only [hs.2, hB]
      have hs1 : s * (-3 * B) ≤ 0 := by nlinarith only [hs.1, hB]
      refine ⟨by linarith only [(abs_le.mp h0).1, hs0], by linarith only [(abs_le.mp h0).2, hs1, hB, hr, hgap],
        by linarith only [h1, hB, hr, hgap], ?_⟩
      exact (backward_tube_norm_lt hr (by linarith only [hr, hgap]) ht1_save).trans (by linarith only [hB])
    · obtain ⟨s, hs, hdist⟩ := ht2
      change dist (coordinateToEuclidean (Z (γ₀ t).1))
        (AffineMap.lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ))
          (coordinateToEuclidean (horizontalBridgeCenter B)) s) < 4 * r at hdist
      rw [AffineMap.lineMap_apply_module, map_zero, smul_zero, zero_add, dist_eq_norm,
        ← map_smul, ← map_sub] at hdist
      have h0 := (cm1_attach_coord_le _ 0).trans hdist.le
      have h1 := (cm1_attach_coord_le _ 1).trans hdist.le
      change |Z (γ₀ t).1 0 - s * (5 * B / 2)| ≤ 4 * r at h0
      change |Z (γ₀ t).1 1 - s * 0| ≤ 4 * r at h1
      rw [mul_zero, sub_zero] at h1
      have hs0 : 0 ≤ s * (5 * B / 2) := by nlinarith only [hs.1, hB]
      have hs1 : s * (5 * B / 2) ≤ 5 * B / 2 := by nlinarith only [hs.2, hB]
      refine ⟨by linarith only [(abs_le.mp h0).1, hs0, hB], by linarith only [(abs_le.mp h0).2, hs1, hB, hr, hgap],
        by linarith only [h1, hB, hr, hgap], ?_⟩
      have htri : ‖coordinateToEuclidean (Z (γ₀ t).1)‖ ≤
          ‖coordinateToEuclidean (Z (γ₀ t).1 - s • horizontalBridgeCenter B)‖ +
            ‖coordinateToEuclidean (s • horizontalBridgeCenter B)‖ := by
        conv_lhs => rw [show Z (γ₀ t).1 = (Z (γ₀ t).1 - s • horizontalBridgeCenter B) + s • horizontalBridgeCenter B by abel, map_add]
        exact norm_add_le _ _
      have hsc : ‖coordinateToEuclidean (s • horizontalBridgeCenter B)‖ ≤ 5 * B / 2 := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hs.1]
        have hn : ‖coordinateToEuclidean (horizontalBridgeCenter B)‖ = 5 * B / 2 := by
          rw [EuclideanSpace.norm_eq]; simp [horizontalBridgeCenter, Fin.sum_univ_three]
          rw [Real.sqrt_sq (by linarith only [hB])]
        rw [hn]; nlinarith only [hs.2, hB]
      linarith only [htri, hdist, hsc, hr, hgap]
    · change ‖coordinateToEuclidean (Z (γ₀ t).1 - horizontalBridgeCenter B)‖ < 5 * B / 4 at ht3
      have h0 := (cm1_attach_coord_le _ 0).trans ht3.le
      have h1 := (cm1_attach_coord_le _ 1).trans ht3.le
      change |Z (γ₀ t).1 0 - 5 * B / 2| ≤ 5 * B / 4 at h0
      change |Z (γ₀ t).1 1 - 0| ≤ 5 * B / 4 at h1
      rw [sub_zero] at h1
      refine ⟨by linarith only [(abs_le.mp h0).1, hB, hr], by linarith only [(abs_le.mp h0).2, hB],
        by linarith only [h1, hB], ?_⟩
      have htri : ‖coordinateToEuclidean (Z (γ₀ t).1)‖ ≤
          ‖coordinateToEuclidean (Z (γ₀ t).1 - horizontalBridgeCenter B)‖ +
            ‖coordinateToEuclidean (horizontalBridgeCenter B)‖ := by
        conv_lhs => rw [show Z (γ₀ t).1 = (Z (γ₀ t).1 - horizontalBridgeCenter B) + horizontalBridgeCenter B by abel, map_add]
        exact norm_add_le _ _
      have hn : ‖coordinateToEuclidean (horizontalBridgeCenter B)‖ = 5 * B / 2 := by
        rw [EuclideanSpace.norm_eq]; simp [horizontalBridgeCenter, Fin.sum_univ_three]
        rw [Real.sqrt_sq (by linarith only [hB])]
      linarith only [htri, ht3, hn, hB]
  let S_acc : Set M := {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Z q)‖ < 385 * B}
  have hp_x₀_acc : JoinedIn S_acc p x₀.1 := hp_join_x₀.mono fun q hq =>
    ⟨hKU ▸ hq.1, hq.2.trans (by linarith only [hB])⟩
  have hxy₀_sepV : connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} x₀ ≠
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} y₀ := by
    intro heq
    have hy_in : y₀ ∈ connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} x₀ := by
      rw [heq]; exact mem_connectedComponentIn (hy₀_near.trans (by linarith only [hr, hgap]))
    have hsub : (Subtype.val : V → M) '' connectedComponentIn
        {q : V | ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} x₀ ⊆
        {q : M | ‖coordinateToEuclidean (Z q - backwardBridgeCenter B)‖ < B} := by
      rintro _ ⟨q, hq, rfl⟩
      exact connectedComponentIn_subset {q : V | ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} x₀ hq
    have hyM : y₀M ∈ connectedComponentIn {q : M | ‖coordinateToEuclidean (Z q - backwardBridgeCenter B)‖ < B} x₀M :=
      (isPreconnected_connectedComponentIn.image Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨x₀, mem_connectedComponentIn (hx₀_near.trans (by linarith only [hr, hgap])), rfl⟩ hsub ⟨y₀, hy_in, rfl⟩
    exact hxy₀_sepM (connectedComponentIn_eq hyM)
  let w_Z_raw : Fin 3 → ℝ := A_lin (w_target - (p_h + b))
  let w_Z : Fin 3 → ℝ := ![w_Z_raw 0, w_Z_raw 1, 0]
  have hwZ_2 : w_Z 2 = 0 := rfl
  have hwZ_raw2 : |w_Z_raw 2| ≤ r / 400 := by
    have h : w_Z_raw 2 = w_target 2 - (p_h 2 + b 2) := rfl
    rw [h, hw_2]; change |0 - (0 + b 2)| ≤ r / 400; rw [zero_add, zero_sub, abs_neg]; exact hb2
  have hwZ_raw_diff : ‖coordinateToEuclidean (w_Z - w_Z_raw)‖ ≤ r / 400 := by
    have hsq : ‖coordinateToEuclidean (w_Z - w_Z_raw)‖ ^ 2 ≤ (r / 400) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (w_Z_raw 0 - w_Z_raw 0) ^ 2 + (w_Z_raw 1 - w_Z_raw 1) ^ 2 + (0 - w_Z_raw 2) ^ 2 ≤ (r / 400) ^ 2
      simp only [sub_self, zero_sub, neg_sq, zero_pow two_ne_zero, zero_add]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwZ_raw2 2
    nlinarith only [hsq, hr, norm_nonneg (coordinateToEuclidean (w_Z - w_Z_raw))]
  have hwZ_norm : 1990 * B ≤ ‖coordinateToEuclidean w_Z‖ := by
    have h1 : ‖coordinateToEuclidean w_Z_raw‖ = ‖coordinateToEuclidean (w_target - (p_h + b))‖ := hA_norm _
    have h2 : ‖coordinateToEuclidean (w_target - Y p)‖ ≤
        ‖coordinateToEuclidean (w_target - (p_h + b))‖ + ‖coordinateToEuclidean b‖ + ‖coordinateToEuclidean (Y p - p_h)‖ := by
      have heq : w_target - Y p = (w_target - (p_h + b) + b) - (Y p - p_h) := by abel
      rw [heq, map_sub, map_add]
      have htri1 := norm_sub_le (coordinateToEuclidean (w_target - (p_h + b)) + coordinateToEuclidean b)
        (coordinateToEuclidean (Y p - p_h))
      have htri2 := norm_add_le (coordinateToEuclidean (w_target - (p_h + b))) (coordinateToEuclidean b)
      linarith only [htri1, htri2]
    have h3 : ‖coordinateToEuclidean w_Z_raw‖ ≤ ‖coordinateToEuclidean w_Z‖ + ‖coordinateToEuclidean (w_Z - w_Z_raw)‖ := by
      have heq : w_Z_raw = w_Z - (w_Z - w_Z_raw) := by abel
      conv_lhs => rw [heq, map_sub]
      exact norm_sub_le _ _
    linarith only [hw_far, h1, h2, h3, hb_norm, hp_diff, hwZ_raw_diff, hr, hgap]
  obtain ⟨p_k, x_k, y_k, γ_k, hpk2, hpk_norm, hxk_near, hyk_near, hp_xk_acc, hγk_acc, hxyk_sep, hγk_half⟩ :=
    cm1_propIII11_attach_compass_route hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image hr hgap hZ_thin
      hedge_Z_seg γ₀ hγ₀_box hp_x₀_acc hx₀_near hy₀_near hxy₀_sepV hwZ_2 hwZ_norm
  let L_k : ℝ := ‖coordinateToEuclidean (w_Z - p_k)‖
  have hLk_ge : 1600 * B ≤ L_k := by
    have htri : ‖coordinateToEuclidean w_Z‖ ≤ L_k + ‖coordinateToEuclidean p_k‖ := by
      conv_lhs => rw [show w_Z = (w_Z - p_k) + p_k by abel, map_add]
      exact norm_add_le _ _
    linarith only [htri, hwZ_norm, hpk_norm, hB]
  have hLk_pos : 0 < L_k := by linarith only [hLk_ge, hB]
  let e_Z : Fin 3 → ℝ := L_k⁻¹ • (w_Z - p_k)
  have heZ_2 : e_Z 2 = 0 := by change L_k⁻¹ * (w_Z 2 - p_k 2) = 0; rw [hwZ_2, hpk2]; ring
  have heZ_unit : ‖coordinateToEuclidean e_Z‖ = 1 := by
    rw [show e_Z = L_k⁻¹ • (w_Z - p_k) from rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hLk_pos.le), inv_mul_cancel₀ hLk_pos.ne']
  have hpk_end : p_k + L_k • e_Z = w_Z := by
    dsimp only [e_Z]; rw [smul_smul, mul_inv_cancel₀ hLk_pos.ne', one_smul, add_sub_cancel]
  have hedge_shoot : ∀ u ∈ segment ℝ p_k (p_k + L_k • e_Z),
      ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖ := by
    rw [hpk_end]
    rintro u ⟨s, t, hs, ht, hst, rfl⟩ q hq
    let u_Y : Fin 3 → ℝ := p_h + b + A_inv_lin (s • p_k + t • w_Z)
    have hdist_eq : ‖coordinateToEuclidean (Z q - (s • p_k + t • w_Z))‖ =
        ‖coordinateToEuclidean (Y q - u_Y)‖ := by
      rw [hZ_eq, ← hA_lin_inv (s • p_k + t • w_Z), ← hA_sub, hA_norm]; congr 2; dsimp [u_Y]; abel
    let v_seg : Fin 3 → ℝ := s • Y p + t • w_target
    have hv_seg_mem : v_seg ∈ segment ℝ (Y p) w_target := ⟨s, t, hs, ht, hst, rfl⟩
    have hu_v_dist : ‖coordinateToEuclidean (u_Y - v_seg)‖ ≤ 390 * B := by
      have hw_back : A_inv_lin w_Z_raw = w_target - (p_h + b) := hA_inv _
      have hdecomp : u_Y - v_seg = s • (A_inv_lin p_k + b - (Y p - p_h)) +
          t • A_inv_lin (w_Z - w_Z_raw) := by
        dsimp only [u_Y, v_seg]
        rw [hAinv_add, hAinv_smul, hAinv_smul, hAinv_sub, hw_back]
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(p_h i + b i) * hst
      rw [hdecomp, map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hAinv_norm]
      have hpart1 : ‖coordinateToEuclidean (A_inv_lin p_k + b - (Y p - p_h))‖ ≤ 390 * B := by
        rw [map_sub, map_add]
        have h1 := norm_sub_le (coordinateToEuclidean (A_inv_lin p_k) + coordinateToEuclidean b)
          (coordinateToEuclidean (Y p - p_h))
        have h2 := norm_add_le (coordinateToEuclidean (A_inv_lin p_k)) (coordinateToEuclidean b)
        rw [hAinv_norm] at h2; linarith only [h1, h2, hpk_norm, hb_norm, hp_diff, hr, hgap]
      have hpart2 : ‖coordinateToEuclidean (w_Z - w_Z_raw)‖ ≤ 390 * B :=
        hwZ_raw_diff.trans (by linarith only [hr, hgap])
      have ha := mul_le_mul_of_nonneg_left hpart1 hs
      have hb' := mul_le_mul_of_nonneg_left hpart2 ht
      have hc : s * (390 * B) + t * (390 * B) = 390 * B := by rw [← add_mul, hst, one_mul]
      linarith only [ha, hb', hc]
    rw [hdist_eq]; exact (edge_hull u_Y (Or.inr ⟨v_seg, hv_seg_mem, hu_v_dist⟩) q hq).trans' (by linarith only [hB])
  obtain ⟨z₁, z₂, ν₁, ν₂, hz₁_near, hz₂_near, hν₁_tube, hν₂_tube, hν₁_tight, hν₂_tight, hz_half, -⟩ :=
    cm1_halfspace_turn_step hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image
      hr hgap hZ_thin hpk2 heZ_2 heZ_unit (by linarith only [hLk_ge, hB]) hedge_shoot
      hxk_near hyk_near hxyk_sep γ_k hγk_half
  rw [hpk_end] at hz₁_near hz₂_near hν₁_tube hν₂_tube
  let p_c_raw : Fin 3 → ℝ := p_h + b + A_inv_lin p_k
  let p_c : Fin 3 → ℝ := ![p_c_raw 0, p_c_raw 1, 0]
  have hpc2 : p_c 2 = 0 := rfl
  have hpc_diff : ‖coordinateToEuclidean (p_c - p_c_raw)‖ ≤ r / 400 := by
    have hraw2 : |p_c_raw 2| ≤ r / 400 := by
      have h : p_c_raw 2 = p_h 2 + b 2 + p_k 2 := rfl
      rw [h, hpk2]; change |0 + b 2 + 0| ≤ r / 400; rw [zero_add, add_zero]; exact hb2
    have hsq : ‖coordinateToEuclidean (p_c - p_c_raw)‖ ^ 2 ≤ (r / 400) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (p_c_raw 0 - p_c_raw 0) ^ 2 + (p_c_raw 1 - p_c_raw 1) ^ 2 + (0 - p_c_raw 2) ^ 2 ≤ (r / 400) ^ 2
      simp only [sub_self, zero_sub, neg_sq, zero_pow two_ne_zero, zero_add]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hraw2 2
    nlinarith only [hsq, hr, norm_nonneg (coordinateToEuclidean (p_c - p_c_raw))]
  have hpc_near_p : ‖coordinateToEuclidean (p_c - Y p)‖ ≤ 390 * B := by
    have hdecomp : p_c - Y p = (p_c - p_c_raw) + (A_inv_lin p_k + b) - (Y p - p_h) := by
      dsimp only [p_c_raw]; abel
    rw [hdecomp, map_sub, map_add, map_add]
    have h1 := norm_sub_le (coordinateToEuclidean (p_c - p_c_raw) +
      (coordinateToEuclidean (A_inv_lin p_k) + coordinateToEuclidean b)) (coordinateToEuclidean (Y p - p_h))
    have h2 := norm_add_le (coordinateToEuclidean (p_c - p_c_raw))
      (coordinateToEuclidean (A_inv_lin p_k) + coordinateToEuclidean b)
    have h3 := norm_add_le (coordinateToEuclidean (A_inv_lin p_k)) (coordinateToEuclidean b)
    rw [hAinv_norm] at h3; linarith only [h1, h2, h3, hpc_diff, hpk_norm, hb_norm, hp_diff, hr, hgap]
  have hw_sub_pc_eq : w_target - p_c = A_inv_lin (w_Z - p_k) := by
    have hw_back : A_inv_lin w_Z_raw = w_target - (p_h + b) := hA_inv _
    ext i; fin_cases i
    · have h0 : (A_inv_lin w_Z) 0 = (A_inv_lin w_Z_raw) 0 := rfl
      change w_target 0 - p_c_raw 0 = (A_inv_lin (w_Z - p_k)) 0
      rw [hAinv_sub]; change w_target 0 - (p_h 0 + b 0 + (A_inv_lin p_k) 0) = (A_inv_lin w_Z) 0 - (A_inv_lin p_k) 0
      rw [h0, hw_back]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    · have h1 : (A_inv_lin w_Z) 1 = (A_inv_lin w_Z_raw) 1 := rfl
      change w_target 1 - p_c_raw 1 = (A_inv_lin (w_Z - p_k)) 1
      rw [hAinv_sub]; change w_target 1 - (p_h 1 + b 1 + (A_inv_lin p_k) 1) = (A_inv_lin w_Z) 1 - (A_inv_lin p_k) 1
      rw [h1, hw_back]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    · change w_target 2 - 0 = (w_Z 2 - p_k 2)
      rw [hw_2, hwZ_2, hpk2]
  have hnorm_w_pc : ‖coordinateToEuclidean (w_target - p_c)‖ = L_k := by
    rw [hw_sub_pc_eq, hAinv_norm]
  let e_dir : Fin 3 → ℝ := A_inv_lin e_Z
  have hed2 : e_dir 2 = 0 := heZ_2
  have hed_unit : ‖coordinateToEuclidean e_dir‖ = 1 := by rw [hAinv_norm]; exact heZ_unit
  have hw_eq : w_target = p_c + ‖coordinateToEuclidean (w_target - p_c)‖ • e_dir := by
    rw [hnorm_w_pc]
    have heq : L_k • e_dir = w_target - p_c := by
      dsimp only [e_dir, e_Z]
      rw [hAinv_smul, smul_smul, mul_inv_cancel₀ hLk_pos.ne', one_smul, hw_sub_pc_eq]
    rw [heq, add_sub_cancel]
  have hdist_ZY : ∀ (q : M) (z_pt : Fin 3 → ℝ),
      ‖coordinateToEuclidean (Z q - z_pt)‖ = ‖coordinateToEuclidean (Y q - (p_h + b + A_inv_lin z_pt))‖ := fun q z_pt => by
    conv_lhs => rw [hZ_eq, ← hA_lin_inv z_pt, ← hA_sub, hA_norm, sub_sub]
  have hinner_ZY : ∀ q : M,
      ⟪coordinateToEuclidean (Y q - p_c), coordinateToEuclidean e_dir⟫ =
        ⟪coordinateToEuclidean (Z q - p_k), coordinateToEuclidean e_Z⟫ := fun q => by
    have hdiff_2 : ∀ i : Fin 3, (p_c - p_c_raw) i * e_dir i = 0 := fun i => by
      fin_cases i
      · change (p_c_raw 0 - p_c_raw 0) * e_dir 0 = 0; ring
      · change (p_c_raw 1 - p_c_raw 1) * e_dir 1 = 0; ring
      · change (p_c - p_c_raw) 2 * e_dir 2 = 0; rw [hed2, mul_zero]
    have horth : ⟪coordinateToEuclidean (p_c - p_c_raw), coordinateToEuclidean e_dir⟫ = 0 := by
      rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, RCLike.inner_apply, conj_trivial]
      linarith only [hdiff_2 0, hdiff_2 1, hdiff_2 2]
    have h1 : Y q - p_c = (Y q - p_c_raw) - (p_c - p_c_raw) := by abel
    rw [h1, map_sub, inner_sub_left, horth, sub_zero]
    have h2 : A_lin (Y q - p_c_raw) = Z q - p_k := by
      rw [hZ_eq, ← hA_lin_inv p_k, ← hA_sub]; congr 1; dsimp [p_c_raw]; abel
    rw [← hA_inner (Y q - p_c_raw) e_dir, h2, show A_lin e_dir = e_Z from hA_lin_inv e_Z]
  have htight_Y : ∀ {S : Set V},
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Z x.1)) S (B / 8) →
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) S (B / 8) := by
    intro S hS a ha b' hb'
    have hdist : ∀ u v : V, dist (coordinateToEuclidean (Z u.1)) (coordinateToEuclidean (Z v.1)) =
        dist (coordinateToEuclidean (Y u.1)) (coordinateToEuclidean (Y v.1)) := fun u v => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, hZ_eq, hZ_eq, ← hA_sub, hA_norm]
      congr 2; abel
    have heq_set : S ∩ (fun x : V => coordinateToEuclidean (Y x.1)) ⁻¹'
          ball (coordinateToEuclidean (Y a.1)) (2 * (B / 8) + dist (coordinateToEuclidean (Y b'.1)) (coordinateToEuclidean (Y a.1))) =
        S ∩ (fun x : V => coordinateToEuclidean (Z x.1)) ⁻¹'
          ball (coordinateToEuclidean (Z a.1)) (2 * (B / 8) + dist (coordinateToEuclidean (Z b'.1)) (coordinateToEuclidean (Z a.1))) := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_ball, hdist]
    rw [heq_set]; exact hS a ha b' hb'
  have htube_pull : ∀ (q : M),
      (∃ u ∈ segment ℝ p_k w_Z, ‖coordinateToEuclidean (Z q - u)‖ < B / 8) →
      ∃ u' ∈ segment ℝ p_c w_target, ‖coordinateToEuclidean (Y q - u')‖ < B / 7 := by
    rintro q ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    refine ⟨s • p_c + t • w_target, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
    have h1 := hdist_ZY q (s • p_k + t • w_Z)
    rw [h1] at hlt
    have hw_back : A_inv_lin w_Z_raw = w_target - (p_h + b) := hA_inv _
    have hdiff : (s • p_c + t • w_target) - (p_h + b + A_inv_lin (s • p_k + t • w_Z)) =
        s • (p_c - p_c_raw) - t • A_inv_lin (w_Z - w_Z_raw) := by
      rw [hAinv_add, hAinv_smul, hAinv_smul, hAinv_sub, hw_back]
      dsimp only [p_c_raw]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (p_h i + b i) * hst
    have hnorm_d : ‖coordinateToEuclidean ((s • p_c + t • w_target) - (p_h + b + A_inv_lin (s • p_k + t • w_Z)))‖ ≤ r / 400 := by
      rw [hdiff, map_sub, map_smul, map_smul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hAinv_norm]
      have ha := mul_le_mul_of_nonneg_left hpc_diff hs
      have hb' := mul_le_mul_of_nonneg_left hwZ_raw_diff ht
      have hc : s * (r / 400) + t * (r / 400) = r / 400 := by rw [← add_mul, hst, one_mul]
      linarith only [ha, hb', hc]
    have htri : ‖coordinateToEuclidean (Y q - (s • p_c + t • w_target))‖ ≤
        ‖coordinateToEuclidean (Y q - (p_h + b + A_inv_lin (s • p_k + t • w_Z)))‖ +
          ‖coordinateToEuclidean ((s • p_c + t • w_target) - (p_h + b + A_inv_lin (s • p_k + t • w_Z)))‖ := by
      rw [show Y q - (s • p_c + t • w_target) =
        (Y q - (p_h + b + A_inv_lin (s • p_k + t • w_Z))) -
          ((s • p_c + t • w_target) - (p_h + b + A_inv_lin (s • p_k + t • w_Z))) by abel, map_sub]
      exact norm_sub_le _ _
    linarith only [htri, hlt, hnorm_d, hr, hgap]
  have hw_back_near : ∀ q : M, ‖coordinateToEuclidean (Z q - w_Z)‖ < r →
      ‖coordinateToEuclidean (Y q - w_target)‖ < 2 * r := fun q hq => by
    rw [hdist_ZY] at hq
    have hw_back : A_inv_lin w_Z_raw = w_target - (p_h + b) := hA_inv _
    have hdiff : (p_h + b + A_inv_lin w_Z) - w_target = A_inv_lin (w_Z - w_Z_raw) := by
      rw [hAinv_sub, hw_back]; abel
    have htri : ‖coordinateToEuclidean (Y q - w_target)‖ ≤
        ‖coordinateToEuclidean (Y q - (p_h + b + A_inv_lin w_Z))‖ +
          ‖coordinateToEuclidean ((p_h + b + A_inv_lin w_Z) - w_target)‖ := by
      rw [show Y q - w_target = (Y q - (p_h + b + A_inv_lin w_Z)) + ((p_h + b + A_inv_lin w_Z) - w_target) by abel, map_add]
      exact norm_add_le _ _
    rw [hdiff, hAinv_norm] at htri; linarith only [htri, hq, hwZ_raw_diff, hr]
  have hpc_back_near : ∀ q : M, ‖coordinateToEuclidean (Z q - p_k)‖ < r →
      ‖coordinateToEuclidean (Y q - p_c)‖ < 2 * r := fun q hq => by
    rw [hdist_ZY] at hq
    have htri : ‖coordinateToEuclidean (Y q - p_c)‖ ≤
        ‖coordinateToEuclidean (Y q - p_c_raw)‖ + ‖coordinateToEuclidean (p_c - p_c_raw)‖ := by
      rw [show Y q - p_c = (Y q - p_c_raw) - (p_c - p_c_raw) by abel, map_sub]
      exact norm_sub_le _ _
    linarith only [htri, hq, hpc_diff, hr]
  have hSacc_sub : S_acc ⊆ {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Y q - Y p)‖ < 400 * B} := fun q hq =>
    ⟨hq.1, (hZ_to_Y_norm q).trans_lt (by linarith only [hq.2, hB])⟩
  refine ⟨p_c, e_dir, z₁, z₂, x_k, y_k, γ_k, ν₁, ν₂, hpc2, hed2, hed_unit, hpc_near_p, hw_eq,
    hpc_back_near x_k.1 hxk_near, hpc_back_near y_k.1 hyk_near,
    hw_back_near z₁.1 hz₁_near, hw_back_near z₂.1 hz₂_near,
    hp_xk_acc.mono hSacc_sub, fun t => (hSacc_sub (hγk_acc t)).2,
    fun t => htube_pull (ν₁ t).1 (hν₁_tube t), fun t => htube_pull (ν₂ t).1 (hν₂_tube t),
    htight_Y hν₁_tight, htight_Y hν₂_tight, ?_⟩
  have hset_eq : {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} =
      {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p_k), coordinateToEuclidean e_Z⟫} := by
    ext q; simp only [mem_ofPred_eq, hinner_ZY q.1]
  rw [hset_eq]; exact hz_half

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_exact_target_attached
