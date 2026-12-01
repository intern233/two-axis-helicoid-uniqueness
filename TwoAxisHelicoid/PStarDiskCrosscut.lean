import TwoAxisHelicoid.ProvedPlanarSchoenflies

/-!
# `(P★)` §1 (Facts T3 & T4): Planar Disk Cross-Cut and Bite Removal

Proves the planar Jordan–Schönflies cross-cut and boundary-bite lemmas used in
`cm3-case-i-open-items.md` §1 (Facts T3 & T4), purely from `proved_planar_schoenflies`:

* `pstar_glued_arcs_circle_embedding`: gluing two simple arcs sharing only their endpoints yields
  a circle embedding `sphere (0:ℂ) 1 → ℂ`.
* `pstar_ball_exterior_cap_isPreconnected`: for `q ∈ sphere (0:ℂ) 1` and `ε > 0`, the exterior
  cap `ball q ε ∩ {z | 1 < ‖z‖}` is path-connected.
* `pstar_jordan_schoenflies_split`: `proved_planar_schoenflies` splits `(range γ)ᶜ` into bounded
  open connected interior `U` and unbounded open connected exterior `E`.
* **Fact T4** (`pstar_T4_crosscut_two_components`, `pstar_T4_complementary_arc_side`): a simple
  cross-cut arc `β` splits `ball (0:ℂ) 1 \ β([0, 1])` into exactly two open connected topological
  disks `U₊` and `U₋`.
* **Fact T3** (`pstar_T3_one_bite_closed_disk`, `pstar_T3_two_bites_connected`): removing one
  boundary bite from `closedBall (0:ℂ) 1` yields a closed disk, and removing two disjoint bites
  leaves `ball (0:ℂ) 1 \ (S₁ ∪ S₂)` homeomorphic to `ball (0:ℂ) 1` (hence connected).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function
open scoped Topology

/-- Gluing two simple arcs `β₁, β₂ : [0, 1] → ℂ` with matching endpoints and disjoint interiors
produces a topological embedding of `sphere (0:ℂ) 1` onto their union. -/
theorem pstar_glued_arcs_circle_embedding {β₁ β₂ : ℝ → ℂ}
    (hcont₁ : ContinuousOn β₁ (Icc 0 1)) (hcont₂ : ContinuousOn β₂ (Icc 0 1))
    (hinj₁ : InjOn β₁ (Icc 0 1)) (hinj₂ : InjOn β₂ (Icc 0 1))
    (h0 : β₁ 0 = β₂ 0) (h1 : β₁ 1 = β₂ 1)
    (hdisj : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, β₁ s = β₂ t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ γ : sphere (0:ℂ) 1 → ℂ, IsEmbedding γ ∧
      range γ = β₁ '' Icc 0 1 ∪ β₂ '' Icc 0 1 := by
  let sParam : sphere (0:ℂ) 1 → ℝ := fun z => (1 - z.1.re) / 2
  have hsq_sph : ∀ z : sphere (0:ℂ) 1, z.1.re ^ 2 + z.1.im ^ 2 = 1 := fun z => by
    have h2 := Complex.sq_norm z.1
    rw [mem_sphere_zero_iff_norm.mp z.2, one_pow, Complex.normSq_apply] at h2
    linarith
  have hs_mem : ∀ z : sphere (0:ℂ) 1, sParam z ∈ Icc (0:ℝ) 1 := fun z => by
    have hre : |z.1.re| ≤ 1 :=
      (Complex.abs_re_le_norm z.1).trans_eq (mem_sphere_zero_iff_norm.mp z.2)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hre
    change 0 ≤ (1 - z.1.re) / 2 ∧ (1 - z.1.re) / 2 ≤ 1
    exact ⟨by linarith, by linarith⟩
  have hs_cont : Continuous sParam :=
    (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).div_const 2
  let γ : sphere (0:ℂ) 1 → ℂ := fun z => if 0 ≤ z.1.im then β₁ (sParam z) else β₂ (sParam z)
  have hγ_cont : Continuous γ := by
    let A : Set (sphere (0:ℂ) 1) := {z | 0 ≤ z.1.im}
    let B : Set (sphere (0:ℂ) 1) := {z | z.1.im ≤ 0}
    have hA_cl : IsClosed A := isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
    have hB_cl : IsClosed B := isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
    have hAB : A ∪ B = univ := by ext z; simp [A, B, le_total]
    have hcontA : ContinuousOn γ A :=
      (hcont₁.comp hs_cont.continuousOn (fun z _ => hs_mem z)).congr fun z hz => by
        have hz' : 0 ≤ z.1.im := hz
        simp [γ, hz']
    have hcontB : ContinuousOn γ B :=
      (hcont₂.comp hs_cont.continuousOn (fun z _ => hs_mem z)).congr fun z hz => by
        have hz' : z.1.im ≤ 0 := hz
        by_cases h0im : 0 ≤ z.1.im
        · have him0 : z.1.im = 0 := le_antisymm hz' h0im
          have hsq := hsq_sph z; rw [him0] at hsq
          have hre : z.1.re = 1 ∨ z.1.re = -1 := by
            rcases mul_eq_zero.mp (show (z.1.re - 1) * (z.1.re + 1) = 0 by linarith) with h | h
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          simp only [γ, h0im, ↓reduceIte]
          rcases hre with h | h <;> simp [sParam, h, h0, h1]
        · simp [γ, h0im]
    rw [← continuousOn_univ, ← hAB]
    exact hcontA.union_of_isClosed hcontB hA_cl hB_cl
  have hγ_inj : Injective γ := by
    have hsame : ∀ a b : sphere (0:ℂ) 1, sParam a = sParam b →
        (0 ≤ a.1.im ∧ 0 ≤ b.1.im) ∨ (a.1.im ≤ 0 ∧ b.1.im ≤ 0) → a = b := by
      intro a b hsp hsign
      have hre : a.1.re = b.1.re := by simp only [sParam] at hsp; linarith
      have him2 : a.1.im ^ 2 = b.1.im ^ 2 := by
        have ha := hsq_sph a; have hb := hsq_sph b; rw [hre] at ha; linarith
      have him : a.1.im = b.1.im := by rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      exact Subtype.ext (Complex.ext hre him)
    have hnot_neg_end : ∀ w : sphere (0:ℂ) 1, ¬ 0 ≤ w.1.im → sParam w ≠ 0 ∧ sParam w ≠ 1 := by
      intro w hneg
      have hsq := hsq_sph w
      constructor <;> intro hs <;> simp only [sParam] at hs <;>
        exact hneg (by nlinarith : 0 ≤ w.1.im)
    intro z w hzw
    by_cases hz : 0 ≤ z.1.im <;> by_cases hw : 0 ≤ w.1.im
    · simp only [γ, hz, hw, ↓reduceIte] at hzw
      exact hsame z w (hinj₁ (hs_mem z) (hs_mem w) hzw) (Or.inl ⟨hz, hw⟩)
    · simp only [γ, hz, hw, ↓reduceIte] at hzw
      rcases hdisj _ (hs_mem z) _ (hs_mem w) hzw with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h (hnot_neg_end w hw).1
      · exact absurd h (hnot_neg_end w hw).2
    · simp only [γ, hz, hw, ↓reduceIte] at hzw
      rcases hdisj _ (hs_mem w) _ (hs_mem z) hzw.symm with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h (hnot_neg_end z hz).1
      · exact absurd h (hnot_neg_end z hz).2
    · simp only [γ, hz, hw, ↓reduceIte] at hzw
      exact hsame z w (hinj₂ (hs_mem z) (hs_mem w) hzw)
        (Or.inr ⟨(not_le.mp hz).le, (not_le.mp hw).le⟩)
  have pstarSphereCompact : CompactSpace (sphere (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  refine ⟨γ, (hγ_cont.isClosedEmbedding hγ_inj).isEmbedding, ?_⟩
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : 0 ≤ z.1.im
    · exact Or.inl ⟨sParam z, hs_mem z, by simp [γ, hz]⟩
    · exact Or.inr ⟨sParam z, hs_mem z, by simp [γ, hz]⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · let x : ℝ := 1 - 2 * s
      have hx : x ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      refine ⟨⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, by
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
        simp only
        rw [Real.mul_self_sqrt (sub_nonneg.mpr hx)]
        have : x * x + (1 - x ^ 2) = 1 := by ring
        rw [this, Real.sqrt_one]⟩, ?_⟩
      have him : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
      have hsp : (1 - x) / 2 = s := by dsimp [x]; ring
      simp [γ, sParam, him, hsp]
    · by_cases hs0 : s = 0
      · exact ⟨⟨1, by simp⟩, by simp [γ, sParam, hs0, h0]⟩
      · by_cases hs1 : s = 1
        · exact ⟨⟨-1, by simp⟩, by simp [γ, sParam, hs1, h1]⟩
        · let x : ℝ := 1 - 2 * s
          have hx : x ^ 2 < 1 := by
            have := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            have := lt_of_le_of_ne hs.2 hs1
            nlinarith
          refine ⟨⟨⟨x, -Real.sqrt (1 - x ^ 2)⟩, by
            rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
            simp only [neg_mul_neg]
            rw [Real.mul_self_sqrt (sub_nonneg.mpr hx.le)]
            have : x * x + (1 - x ^ 2) = 1 := by ring
            rw [this, Real.sqrt_one]⟩, ?_⟩
          have him : ¬ 0 ≤ -Real.sqrt (1 - x ^ 2) := by
            linarith [Real.sqrt_pos.mpr (sub_pos.mpr hx)]
          have hsp : (1 - x) / 2 = s := by dsimp [x]; ring
          simp [γ, sParam, him, hsp]

/-- For `q ∈ sphere (0:ℂ) 1` and `ε > 0`, the exterior cap `ball q ε ∩ {z | 1 < ‖z‖}` is
path-connected (hence preconnected). -/
theorem pstar_ball_exterior_cap_isPreconnected {q : ℂ} (hq : q ∈ sphere (0:ℂ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (ball q ε ∩ {z : ℂ | 1 < ‖z‖}) := by
  have hqnorm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hqnorm; norm_num at hqnorm
  have hrad_sq : ∀ (u : ℂ), ‖u‖ = 1 → ∀ r : ℝ,
      ‖(r : ℂ) * u - q‖ ^ 2 = (r - 1) ^ 2 + r * ‖u - q‖ ^ 2 := by
    intro u hu r
    have h1 : ‖(r : ℂ) * u - q‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 - 2 * r * inner ℝ u q + ‖q‖ ^ 2 := by
      have hsmul : (r : ℂ) * u = r • u := (Complex.real_smul).symm
      rw [hsmul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, RCLike.conj_to_real]; ring
    have h2 : ‖u - q‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u q + ‖q‖ ^ 2 := by rw [norm_sub_sq_real]
    rw [h1, h2, hu, hqnorm]; ring
  let p₀ : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * q
  have hp₀ : p₀ ∈ ball q ε ∩ {z : ℂ | 1 < ‖z‖} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show p₀ - q = ((ε / 2 : ℝ) : ℂ) * q by dsimp [p₀]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hqnorm, mul_one]; linarith
    · change 1 < ‖p₀‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hqnorm, mul_one]; linarith
  suffices hpc : IsPathConnected (ball q ε ∩ {z : ℂ | 1 < ‖z‖}) from (IsPathConnected.isConnected hpc).isPreconnected
  refine ⟨p₀, hp₀, fun z hz => ?_⟩
  have hz_ball : ‖z - q‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz.1
  have hz_gt : 1 < ‖z‖ := hz.2
  have hz_pos : 0 < ‖z‖ := by linarith
  let u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
      inv_mul_cancel₀ hz_pos.ne']
  have hz_eq : ((‖z‖ : ℝ) : ℂ) * u = z := by
    dsimp [u]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne', Complex.ofReal_one, one_mul]
  have hu_lt : ‖u - q‖ < ε := by
    have hsq := hrad_sq u hu_norm ‖z‖; rw [hz_eq] at hsq
    have : ‖z - q‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg (z - q)]
    nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg ‖u - q‖, norm_nonneg (u - q)]
  let δ : ℝ := min ((‖z‖ - 1) / 2) (min (ε / 2) ((ε - ‖u - q‖) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_lt_z : 1 + δ < ‖z‖ := by
    linarith [min_le_left ((‖z‖ - 1) / 2) (min (ε / 2) ((ε - ‖u - q‖) / 2))]
  have hδ_le_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_u : δ + ‖u - q‖ < ε := by
    have hδ_le : δ ≤ (ε - ‖u - q‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let p₁ : ℂ := ((1 + δ : ℝ) : ℂ) * q
  let p₂ : ℂ := ((1 + δ : ℝ) : ℂ) * u
  have h1 : JoinedIn (ball q ε ∩ {z : ℂ | 1 < ‖z‖}) p₀ p₁ := by
    refine ⟨⟨⟨fun s => (((1 + ε / 2) * (1 - (s : ℝ)) + (1 + δ) * (s : ℝ) : ℝ) : ℂ) * q,
      by fun_prop⟩, by simp [p₀], by simp [p₁]⟩, fun s => ?_⟩
    set r : ℝ := (1 + ε / 2) * (1 - (s : ℝ)) + (1 + δ) * (s : ℝ) with hr_def
    have hr1 : 1 < r := by rw [hr_def]; nlinarith [s.2.1, s.2.2]
    have hr2 : r ≤ 1 + ε / 2 := by rw [hr_def]; nlinarith [s.2.1, s.2.2]
    refine ⟨?_, ?_⟩
    · change (r : ℂ) * q ∈ ball q ε
      rw [mem_ball, dist_eq_norm, show (r : ℂ) * q - q = ((r - 1 : ℝ) : ℂ) * q by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hqnorm, mul_one]; linarith
    · change 1 < ‖(r : ℂ) * q‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hqnorm, mul_one]; exact hr1
  have h3 : JoinedIn (ball q ε ∩ {z : ℂ | 1 < ‖z‖}) p₂ z := by
    refine ⟨⟨⟨fun s => (((1 + δ) * (1 - (s : ℝ)) + ‖z‖ * (s : ℝ) : ℝ) : ℂ) * u,
      by fun_prop⟩, by simp [p₂], by simp [hz_eq]⟩, fun s => ?_⟩
    set r : ℝ := (1 + δ) * (1 - (s : ℝ)) + ‖z‖ * (s : ℝ) with hr_def
    have hr1 : 1 < r := by rw [hr_def]; nlinarith [s.2.1, s.2.2]
    have hr_le : r ≤ ‖z‖ := by rw [hr_def]; nlinarith [s.2.1, s.2.2]
    refine ⟨?_, ?_⟩
    · change (r : ℂ) * u ∈ ball q ε
      rw [mem_ball, dist_eq_norm]
      have hsq1 := hrad_sq u hu_norm r
      have hsq2 := hrad_sq u hu_norm ‖z‖; rw [hz_eq] at hsq2
      have hle_sq : ‖(r : ℂ) * u - q‖ ^ 2 ≤ ‖z - q‖ ^ 2 := by
        rw [hsq1, hsq2]; nlinarith [sq_nonneg ‖u - q‖]
      have hlt : ‖(r : ℂ) * u - q‖ ^ 2 < ε ^ 2 :=
        lt_of_le_of_lt hle_sq (by nlinarith [norm_nonneg (z - q)])
      nlinarith [norm_nonneg ((r : ℂ) * u - q)]
    · change 1 < ‖(r : ℂ) * u‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]; exact hr1
  let w : ℂ := u / q
  have hw_norm : ‖w‖ = 1 := by rw [norm_div, hu_norm, hqnorm, div_one]
  let α : ℝ := w.arg
  have hw_eq : Complex.exp ((α : ℂ) * I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at this; exact this
  have h2 : JoinedIn (ball q ε ∩ {z : ℂ | 1 < ‖z‖}) p₁ p₂ := by
    refine ⟨⟨⟨fun s => ((1 + δ : ℝ) : ℂ) * (q * Complex.exp (((s : ℝ) * α : ℝ) * I)),
      by fun_prop⟩, by simp [p₁], by
        simp only [Set.Icc.coe_one, one_mul, hw_eq, w]
        simp [p₂, mul_div_cancel₀ _ hq0]⟩, fun s => ?_⟩
    set e : ℂ := Complex.exp (((s : ℝ) * α : ℝ) * I)
    have hqe_norm : ‖q * e‖ = 1 := by rw [norm_mul, hqnorm, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, ?_⟩
    · change ((1 + δ : ℝ) : ℂ) * (q * e) ∈ ball q ε
      rw [mem_ball, dist_eq_norm]
      have htri : ‖((1 + δ : ℝ) : ℂ) * (q * e) - q‖ ≤ δ + ‖q * e - q‖ := by
        rw [show ((1 + δ : ℝ) : ℂ) * (q * e) - q = ((δ : ℝ) : ℂ) * (q * e) + (q * e - q) by
          push_cast; ring]
        calc ‖((δ : ℝ) : ℂ) * (q * e) + (q * e - q)‖
            ≤ ‖((δ : ℝ) : ℂ) * (q * e)‖ + ‖q * e - q‖ := norm_add_le _ _
          _ = δ + ‖q * e - q‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, hqe_norm, mul_one]
      have hcos_le : Real.cos α ≤ Real.cos ((s : ℝ) * α) := by
        have hα_le : |α| ≤ Real.pi := Complex.abs_arg_le_pi w
        have hsα_le : |(s : ℝ) * α| ≤ |α| := by
          rw [abs_mul, abs_of_nonneg s.2.1]; exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
        rw [← Real.cos_abs α, ← Real.cos_abs ((s : ℝ) * α)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hsα_le.trans hα_le⟩
          ⟨abs_nonneg _, hα_le⟩ hsα_le
      have hsq_e : ‖e - 1‖ ^ 2 = 2 - 2 * Real.cos ((s : ℝ) * α) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [e, sub_re, sub_im, one_re, one_im, sub_zero, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        nlinarith [Real.cos_sq_add_sin_sq ((s : ℝ) * α)]
      have hsq_w : ‖w - 1‖ ^ 2 = 2 - 2 * Real.cos α := by
        rw [← hw_eq, Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, sub_im, one_re, one_im, sub_zero, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        nlinarith [Real.cos_sq_add_sin_sq α]
      have hnorm_le : ‖e - 1‖ ≤ ‖w - 1‖ := by
        nlinarith [hsq_e, hsq_w, hcos_le, norm_nonneg (e - 1), norm_nonneg (w - 1)]
      have hqe_le : ‖q * e - q‖ ≤ ‖u - q‖ := by
        rw [show q * e - q = q * (e - 1) by ring, norm_mul, hqnorm, one_mul,
          show u - q = q * (w - 1) by dsimp [w]; field_simp, norm_mul, hqnorm, one_mul]
        exact hnorm_le
      linarith
    · change 1 < ‖((1 + δ : ℝ) : ℂ) * (q * e)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hqe_norm, mul_one]
      linarith
  exact (h1.trans h2).trans h3

/-- Standard Jordan–Schönflies decomposition of `ℂ \ range γ` into bounded interior `U` and
unbounded exterior `E`, built directly from `proved_planar_schoenflies`. -/
theorem pstar_jordan_schoenflies_split {γ : sphere (0:ℂ) 1 → ℂ} (hγ : IsEmbedding γ) :
    ∃ H : ℂ ≃ₜ ℂ,
      H '' range γ = sphere (0:ℂ) 1 ∧
      let U := H ⁻¹' ball (0:ℂ) 1
      let E := H ⁻¹' {z : ℂ | 1 < ‖z‖}
      IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ frontier U = range γ ∧
      IsOpen E ∧ IsConnected E ∧ frontier E = range γ ∧
      Disjoint U E ∧ U ∪ E = (range γ)ᶜ ∧
      (∀ S : Set ℂ, IsPreconnected S → Disjoint S (range γ) → ¬ Bornology.IsBounded S → S ⊆ E) := by
  obtain ⟨H, hH⟩ := proved_planar_schoenflies γ hγ
  refine ⟨H, hH, ?_⟩
  let U : Set ℂ := H ⁻¹' ball (0:ℂ) 1
  let E : Set ℂ := H ⁻¹' {z : ℂ | 1 < ‖z‖}
  have hU_open : IsOpen U := isOpen_ball.preimage H.continuous
  have hE_open : IsOpen E := (isOpen_lt continuous_const continuous_norm).preimage H.continuous
  have hU_im : U = H.symm '' ball (0:ℂ) 1 := by
    ext x; exact ⟨fun hx => ⟨H x, hx, H.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by change H x ∈ ball (0:ℂ) 1; rw [← hyx, H.apply_symm_apply]; exact hy⟩
  have hE_im : E = H.symm '' {z : ℂ | 1 < ‖z‖} := by
    ext x; exact ⟨fun hx => ⟨H x, hx, H.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by change 1 < ‖H x‖; rw [← hyx, H.apply_symm_apply]; exact hy⟩
  have hU_conn : IsConnected U := by
    rw [hU_im]
    exact IsConnected.image ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0:ℂ) 1).isPreconnected⟩
      H.symm H.symm.continuous.continuousOn
  have hE_conn : IsConnected E := by
    rw [hE_im]
    exact IsConnected.image ⟨⟨(2 : ℂ), by simp⟩, complex_norm_exterior_isPreconnected (by norm_num)⟩
      H.symm H.symm.continuous.continuousOn
  have hU_comp : IsCompact (closure U) := by
    rw [hU_im, ← H.symm.image_closure, closure_ball (0:ℂ) one_ne_zero]
    exact (isCompact_closedBall (0:ℂ) 1).image H.symm.continuous
  have hrg : range γ = H.symm '' sphere (0:ℂ) 1 := by
    ext x; constructor
    · intro hx; exact ⟨H x, hH ▸ mem_image_of_mem H hx, H.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← hH] at hy; obtain ⟨w, hw, rfl⟩ := hy; simpa using hw
  have hU_fr : frontier U = range γ := by
    rw [hU_im, ← H.symm.image_frontier, frontier_ball (0:ℂ) one_ne_zero, hrg]
  have hE_fr : frontier E = range γ := by
    rw [hE_im, ← H.symm.image_frontier, hrg]
    congr 1; ext z
    have hcl : closure {w : ℂ | 1 < ‖w‖} = {w : ℂ | 1 ≤ ‖w‖} := by
      refine Subset.antisymm (closure_minimal (fun w (hw : 1 < ‖w‖) => le_of_lt hw)
        (isClosed_le continuous_const continuous_norm)) fun w hw => ?_
      rw [Metric.mem_closure_iff]; intro ε hε
      by_cases hgt : 1 < ‖w‖
      · exact ⟨w, hgt, by simp [hε]⟩
      · have hw1 : ‖w‖ = 1 := le_antisymm (not_lt.mp hgt) hw
        refine ⟨((1 + ε / 2 : ℝ) : ℂ) * w, ?_, ?_⟩
        · change 1 < ‖((1 + ε / 2 : ℝ) : ℂ) * w‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw1, mul_one]; linarith
        · rw [dist_eq_norm, show w - ((1 + ε / 2 : ℝ) : ℂ) * w = -(((ε / 2 : ℝ) : ℂ) * w) by
            push_cast; ring, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), hw1, mul_one]; linarith
    simp only [frontier, Set.mem_sdiff, hcl, (isOpen_lt continuous_const continuous_norm).interior_eq,
      mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) h1, fun h => ⟨h.ge, not_lt.mpr h.le⟩⟩
  have hdisj : Disjoint U E := disjoint_left.mpr fun x hxU hxE =>
    (mem_ball_zero_iff.mp hxU).not_gt hxE
  have hunion : U ∪ E = (range γ)ᶜ := by
    ext x; constructor
    · rintro (hxU | hxE) hmem
      · exact (mem_ball_zero_iff.mp hxU).ne (mem_sphere_zero_iff_norm.mp (hH ▸ mem_image_of_mem H hmem))
      · exact (ne_of_gt hxE) (mem_sphere_zero_iff_norm.mp (hH ▸ mem_image_of_mem H hmem))
    · intro hnot
      have hne : ‖H x‖ ≠ 1 := fun h1 => by
        obtain ⟨y, hy, hyx⟩ := hH.symm ▸ mem_sphere_zero_iff_norm.mpr h1
        exact hnot (H.injective hyx ▸ hy)
      exact (lt_or_gt_of_ne hne).imp mem_ball_zero_iff.mpr id
  refine ⟨hU_open, hU_conn, hU_comp, hU_fr, hE_open, hE_conn, hE_fr, hdisj, hunion, ?_⟩
  intro S hS_conn hS_disj hS_unb
  rcases isPreconnected_iff_subset_of_disjoint.mp hS_conn U E hU_open hE_open
      (hunion.symm ▸ hS_disj.subset_compl_right) (by rw [hdisj.inter_eq, inter_empty]) with hU | hE
  · exact absurd (hU_comp.isBounded.subset (hU.trans subset_closure)) hS_unb
  · exact hE

/-! ## Fact T4: Simple cross-cut splits `ball (0:ℂ) 1` into two components -/

/-- **Fact T4 (disk cross-cut theorem, `cm3-case-i-open-items.md` §1).**
A simple cross-cut arc `β : [0, 1] → closedBall (0:ℂ) 1` joining `circleMap 0 1 a` to
`circleMap 0 1 b` (`a < b < a + 2π`) through `ball (0:ℂ) 1` splits `ball (0:ℂ) 1 \ β([0, 1])` into
exactly two open, connected, nonempty, disjoint topological disks `U₊` and `U₋`. -/
theorem pstar_T4_crosscut_two_components {β : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hba : b < a + 2 * Real.pi)
    (hβ_cont : ContinuousOn β (Icc 0 1)) (hβ_inj : InjOn β (Icc 0 1))
    (hβ0 : β 0 = circleMap 0 1 a) (hβ1 : β 1 = circleMap 0 1 b)
    (hβ_int : ∀ t ∈ Ioo (0:ℝ) 1, β t ∈ ball (0:ℂ) 1) :
    let Jpos := β '' Icc 0 1 ∪ circleMap 0 1 '' Icc a b
    let Jneg := β '' Icc 0 1 ∪ circleMap 0 1 '' Icc b (a + 2 * Real.pi)
    ∃ (Hpos Hneg : ℂ ≃ₜ ℂ),
      Hpos '' Jpos = sphere (0:ℂ) 1 ∧ Hneg '' Jneg = sphere (0:ℂ) 1 ∧
      let Upos := Hpos ⁻¹' ball (0:ℂ) 1
      let Uneg := Hneg ⁻¹' ball (0:ℂ) 1
      IsOpen Upos ∧ IsConnected Upos ∧ frontier Upos = Jpos ∧
      IsOpen Uneg ∧ IsConnected Uneg ∧ frontier Uneg = Jneg ∧
      Disjoint Upos Uneg ∧ Upos ∪ Uneg = ball (0:ℂ) 1 \ β '' Icc 0 1 ∧
      (∀ p ∈ Upos, connectedComponentIn (ball (0:ℂ) 1 \ β '' Icc 0 1) p = Upos) ∧
      (∀ p ∈ Uneg, connectedComponentIn (ball (0:ℂ) 1 \ β '' Icc 0 1) p = Uneg) := by
  intro Jpos Jneg
  let αpos : ℝ → ℂ := fun s => circleMap 0 1 (a * (1 - s) + b * s)
  let αneg : ℝ → ℂ := fun s => circleMap 0 1 ((a + 2 * Real.pi) * (1 - s) + b * s)
  have hαp_cont : ContinuousOn αpos (Icc 0 1) := (by unfold αpos circleMap; fun_prop : Continuous αpos).continuousOn
  have hαn_cont : ContinuousOn αneg (Icc 0 1) := (by unfold αneg circleMap; fun_prop : Continuous αneg).continuousOn
  have hαp_inj : InjOn αpos (Icc 0 1) := fun s₁ hs₁ s₂ hs₂ heq => by
    have := injOn_circleMap_of_abs_sub_le' (c := (0:ℂ)) (R := 1) one_ne_zero
      (a := a) (b := a + 2 * Real.pi) (by linarith)
      ⟨by nlinarith [hs₁.1, hs₁.2], by nlinarith [hs₁.1, hs₁.2]⟩
      ⟨by nlinarith [hs₂.1, hs₂.2], by nlinarith [hs₂.1, hs₂.2]⟩ heq
    nlinarith
  have hαn_inj : InjOn αneg (Icc 0 1) := fun s₁ hs₁ s₂ hs₂ heq => by
    have := injOn_circleMap_of_abs_sub_le' (c := (0:ℂ)) (R := 1) one_ne_zero
      (a := b) (b := b + 2 * Real.pi) (by linarith)
      ⟨by nlinarith [hs₁.1, hs₁.2], by nlinarith [hs₁.1, hs₁.2]⟩
      ⟨by nlinarith [hs₂.1, hs₂.2], by nlinarith [hs₂.1, hs₂.2]⟩ heq
    nlinarith
  have hαp_0 : αpos 0 = circleMap 0 1 a := by simp [αpos]
  have hαp_1 : αpos 1 = circleMap 0 1 b := by simp [αpos]
  have hαn_0 : αneg 0 = circleMap 0 1 a := by
    simpa [αneg] using (periodic_circleMap (0:ℂ) 1) a
  have hαn_1 : αneg 1 = circleMap 0 1 b := by simp [αneg]
  have hαp_im : αpos '' Icc 0 1 = circleMap 0 1 '' Icc a b := by
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨a * (1 - s) + b * s, ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hpos : 0 < b - a := by linarith
      refine ⟨(θ - a) / (b - a), ⟨div_nonneg (by linarith [hθ.1]) hpos.le,
        (div_le_one hpos).mpr (by linarith [hθ.2])⟩, ?_⟩
      simp only [αpos]; congr 1; field_simp [hpos.ne']; ring
  have hαn_im : αneg '' Icc 0 1 = circleMap 0 1 '' Icc b (a + 2 * Real.pi) := by
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(a + 2 * Real.pi) * (1 - s) + b * s,
        ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hpos : 0 < a + 2 * Real.pi - b := by linarith
      refine ⟨(a + 2 * Real.pi - θ) / (a + 2 * Real.pi - b),
        ⟨div_nonneg (by linarith [hθ.2]) hpos.le, (div_le_one hpos).mpr (by linarith [hθ.1])⟩, ?_⟩
      simp only [αneg]; congr 1; field_simp [hpos.ne']; ring
  have hdisj_arc : ∀ (α : ℝ → ℂ), InjOn α (Icc 0 1) →
      (∀ t ∈ Icc (0:ℝ) 1, ‖α t‖ = 1) → α 0 = β 0 → α 1 = β 1 →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, β s = α t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro α hαinj hαnorm h0' h1' s hs t ht heq
    have hnorm : ‖β s‖ = 1 := by rw [heq]; exact hαnorm t ht
    have hs_end : s = 0 ∨ s = 1 := by
      by_contra hmid; push Not at hmid
      exact (mem_ball_zero_iff.mp (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hmid.1),
        lt_of_le_of_ne hs.2 hmid.2⟩)).ne hnorm
    rcases hs_end with rfl | rfl
    · exact Or.inl ⟨rfl, hαinj ht (left_mem_Icc.mpr zero_le_one) (heq.symm.trans h0'.symm)⟩
    · exact Or.inr ⟨rfl, hαinj ht (right_mem_Icc.mpr zero_le_one) (heq.symm.trans h1'.symm)⟩
  obtain ⟨γp, hγp_emb, hγp_rg⟩ := pstar_glued_arcs_circle_embedding hβ_cont hαp_cont hβ_inj hαp_inj
    (hβ0.trans hαp_0.symm) (hβ1.trans hαp_1.symm)
    (hdisj_arc αpos hαp_inj (fun _ _ => mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one _))
      (hαp_0.trans hβ0.symm) (hαp_1.trans hβ1.symm))
  obtain ⟨γn, hγn_emb, hγn_rg⟩ := pstar_glued_arcs_circle_embedding hβ_cont hαn_cont hβ_inj hαn_inj
    (hβ0.trans hαn_0.symm) (hβ1.trans hαn_1.symm)
    (hdisj_arc αneg hαn_inj (fun _ _ => mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one _))
      (hαn_0.trans hβ0.symm) (hαn_1.trans hβ1.symm))
  have hrgp : range γp = Jpos := by rw [hγp_rg, hαp_im]
  have hrgn : range γn = Jneg := by rw [hγn_rg, hαn_im]
  obtain ⟨Hp, hHp, hUp_open, hUp_conn, -, hUp_fr, hEp_open, -, -, hUEp_disj, hUEp_union, hUnbp⟩ :=
    pstar_jordan_schoenflies_split hγp_emb
  obtain ⟨Hn, hHn, hUn_open, hUn_conn, -, hUn_fr, -, -, -, hUEn_disj, hUEn_union, hUnbn⟩ :=
    pstar_jordan_schoenflies_split hγn_emb
  rw [hrgp] at hHp hUp_fr hUEp_union hUnbp
  rw [hrgn] at hHn hUn_fr hUEn_union hUnbn
  let Up : Set ℂ := Hp ⁻¹' ball (0:ℂ) 1
  let Ep : Set ℂ := Hp ⁻¹' {z : ℂ | 1 < ‖z‖}
  let Un : Set ℂ := Hn ⁻¹' ball (0:ℂ) 1
  let En : Set ℂ := Hn ⁻¹' {z : ℂ | 1 < ‖z‖}
  have hβ_cl : β '' Icc 0 1 ⊆ closedBall (0:ℂ) 1 := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h0 : s = 0
    · rw [h0, hβ0]; exact sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one a)
    · by_cases h1 : s = 1
      · rw [h1, hβ1]; exact sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one b)
      · exact ball_subset_closedBall (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),
          lt_of_le_of_ne hs.2 h1⟩)
  have hext_unb : ¬ Bornology.IsBounded {z : ℂ | 1 < ‖z‖} := fun hb => by
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hwn : ‖((max R 1 + 1 : ℝ) : ℂ)‖ = max R 1 + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right R 1])]
    have := hR ((max R 1 + 1 : ℝ) : ℂ) (by change 1 < ‖_‖; rw [hwn]; linarith [le_max_right R 1])
    rw [hwn] at this; linarith [le_max_left R 1]
  have hJ_disj_ext : ∀ {J : Set ℂ}, J ⊆ closedBall (0:ℂ) 1 → Disjoint {z : ℂ | 1 < ‖z‖} J :=
    fun hJ => disjoint_left.mpr fun z hz hmem => by
      have hz' : 1 < ‖z‖ := hz
      have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hJ hmem)
      linarith
  have hext_Ep : {z : ℂ | 1 < ‖z‖} ⊆ Ep := hUnbp _ (complex_norm_exterior_isPreconnected (by norm_num))
    (hJ_disj_ext (union_subset hβ_cl fun _ ⟨_, _, h⟩ => h ▸ sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one _)))
    hext_unb
  have hext_En : {z : ℂ | 1 < ‖z‖} ⊆ En := hUnbn _ (complex_norm_exterior_isPreconnected (by norm_num))
    (hJ_disj_ext (union_subset hβ_cl fun _ ⟨_, _, h⟩ => h ▸ sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one _)))
    hext_unb
  have hsub_ball : ∀ {W E' : Set ℂ}, IsOpen W → Disjoint W E' → {z : ℂ | 1 < ‖z‖} ⊆ E' →
      W ⊆ ball (0:ℂ) 1 := by
    intro W E' hWo hWE hExt z hz
    rw [mem_ball_zero_iff]; by_contra hge; push Not at hge
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo z hz
    have hz_pos : 0 < ‖z‖ := by linarith
    let w : ℂ := ((1 + ε / (2 * ‖z‖) : ℝ) : ℂ) * z
    have hw_ball : w ∈ ball z ε := by
      rw [mem_ball, dist_eq_norm, show w - z = ((ε / (2 * ‖z‖) : ℝ) : ℂ) * z by dsimp [w]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [hz_pos.ne']; linarith
    have hw_gt : 1 < ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : (1 + ε / (2 * ‖z‖)) * ‖z‖ = ‖z‖ + ε / 2 := by field_simp [hz_pos.ne']
      linarith
    exact disjoint_left.mp hWE (hball hw_ball) (hExt hw_gt)
  have hUp_sub : Up ⊆ ball (0:ℂ) 1 \ β '' Icc 0 1 := fun z hz => by
    refine ⟨hsub_ball hUp_open hUEp_disj hext_Ep hz, fun hβ => ?_⟩
    have hzC : z ∈ Jposᶜ := by rw [← hUEp_union]; exact Or.inl hz
    exact hzC (Or.inl hβ)
  have hUn_sub : Un ⊆ ball (0:ℂ) 1 \ β '' Icc 0 1 := fun z hz => by
    refine ⟨hsub_ball hUn_open hUEn_disj hext_En hz, fun hβ => ?_⟩
    have hzC : z ∈ Jnegᶜ := by rw [← hUEn_union]; exact Or.inl hz
    exact hzC (Or.inl hβ)
  have hmid_neg : circleMap 0 1 ((b + (a + 2 * Real.pi)) / 2) ∈ Ep ∩ frontier Un := by
    set m := circleMap 0 1 ((b + (a + 2 * Real.pi)) / 2)
    have hinj := injOn_circleMap_of_abs_sub_le' (c := (0:ℂ)) (R := 1) one_ne_zero
      (a := a) (b := a + 2 * Real.pi) (by linarith)
    have hm_notJp : m ∉ Jpos := by
      rintro (⟨s, hs, hms⟩ | ⟨θ, hθ, hms⟩)
      · have hnorm : ‖β s‖ = 1 := hms ▸ mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one _)
        have hs_end : s = 0 ∨ s = 1 := by
          by_contra hmid; push Not at hmid
          exact (mem_ball_zero_iff.mp (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hmid.1),
            lt_of_le_of_ne hs.2 hmid.2⟩)).ne hnorm
        rcases hs_end with rfl | rfl
        · rw [hβ0] at hms; linarith [hinj ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hms]
        · rw [hβ1] at hms; linarith [hinj ⟨hab.le, by linarith⟩ ⟨by linarith, by linarith⟩ hms]
      · have heqθ := hinj ⟨hθ.1, by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ hms
        linarith [hθ.2]
    have hm_UE : m ∈ Up ∪ Ep := by rw [hUEp_union]; exact hm_notJp
    refine ⟨hm_UE.resolve_left fun hUp =>
      (mem_ball_zero_iff.mp (hUp_sub hUp).1).ne (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one _)),
      hUn_fr.symm ▸ Or.inr ⟨(b + (a + 2 * Real.pi)) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hUn_sub_Ep : Un ⊆ Ep := by
    have hUn_in : Un ⊆ Up ∪ Ep := hUEp_union.symm ▸ fun z hz hJp => by
      rcases hJp with hβ | ⟨θ, -, rfl⟩
      · exact (hUn_sub hz).2 hβ
      · exact (mem_ball_zero_iff.mp (hUn_sub hz).1).ne
          (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one θ))
    refine (isPreconnected_iff_subset_of_disjoint.mp hUn_conn.isPreconnected Up Ep
      hUp_open hEp_open hUn_in (by rw [hUEp_disj.inter_eq, inter_empty])).resolve_left fun hU => ?_
    obtain ⟨w, hwEp, hwUn⟩ := mem_closure_iff.mp (frontier_subset_closure hmid_neg.2)
      Ep hEp_open hmid_neg.1
    exact disjoint_left.mp hUEp_disj (hU hwUn) hwEp
  have hUpUn_disj : Disjoint Up Un := hUEp_disj.mono_right hUn_sub_Ep
  let V : Set ℂ := Up ∪ Un ∪ β '' Ioo 0 1
  have hV_sub_ball : V ⊆ ball (0:ℂ) 1 := by
    rintro z ((hz | hz) | ⟨t, ht, rfl⟩)
    · exact (hUp_sub hz).1
    · exact (hUn_sub hz).1
    · exact hβ_int t ht
  have hV_open : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]; intro p hp
    rcases hp with (hp | hp) | ⟨t, ht, rfl⟩
    · exact ⟨Up, subset_union_left.trans subset_union_left, hUp_open, hp⟩
    · exact ⟨Un, subset_union_right.trans subset_union_left, hUn_open, hp⟩
    · let q : ℂ := Hp (β t)
      have hq_sph : q ∈ sphere (0:ℂ) 1 := hHp ▸ mem_image_of_mem Hp (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      have hq_not_imSph : q ∉ Hp '' sphere (0:ℂ) 1 := by
        rintro ⟨w, hw, hwq⟩
        rw [Hp.injective hwq] at hw
        exact (mem_ball_zero_iff.mp (hβ_int t ht)).ne (mem_sphere_zero_iff_norm.mp hw)
      obtain ⟨ε, hε_pos, hε_disj⟩ := Metric.isOpen_iff.mp
        ((isCompact_sphere (0:ℂ) 1).image Hp.continuous).isClosed.isOpen_compl q hq_not_imSph
      have hcap_disj_fr : Disjoint (ball q ε ∩ {z : ℂ | 1 < ‖z‖}) (frontier (Hp '' Un)) := by
        rw [← Hp.image_frontier, hUn_fr, disjoint_left]
        rintro _ hz ⟨w, (hβ | ⟨θ, -, rfl⟩), rfl⟩
        · exact (ne_of_gt hz.2) (mem_sphere_zero_iff_norm.mp (hHp ▸ mem_image_of_mem Hp (Or.inl hβ)))
        · exact hε_disj hz.1 (mem_image_of_mem Hp (circleMap_mem_sphere 0 zero_le_one θ))
      have hcap_meets : ((ball q ε ∩ {z : ℂ | 1 < ‖z‖}) ∩ (Hp '' Un)).Nonempty := by
        have hq_frUn : q ∈ frontier (Hp '' Un) := by
          rw [← Hp.image_frontier, hUn_fr]
          exact mem_image_of_mem Hp (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
        obtain ⟨_, hzBall, ⟨w, hwUn, rfl⟩⟩ := mem_closure_iff.mp (frontier_subset_closure hq_frUn)
          (ball q ε) isOpen_ball (mem_ball_self hε_pos)
        exact ⟨Hp w, ⟨hzBall, hUn_sub_Ep hwUn⟩, mem_image_of_mem Hp hwUn⟩
      have hcap_sub : ball q ε ∩ {z : ℂ | 1 < ‖z‖} ⊆ Hp '' Un := by
        have hopen_imUn : IsOpen (Hp '' Un) := Hp.isOpenMap _ hUn_open
        refine (isPreconnected_iff_subset_of_disjoint.mp
          (pstar_ball_exterior_cap_isPreconnected hq_sph hε_pos) (Hp '' Un) (closure (Hp '' Un))ᶜ
          hopen_imUn isClosed_closure.isOpen_compl
          (fun z hz => by
            by_cases h : z ∈ Hp '' Un
            · exact Or.inl h
            · exact Or.inr fun hcl => disjoint_left.mp hcap_disj_fr hz ⟨hcl, hopen_imUn.interior_eq.symm ▸ h⟩)
          (by rw [(disjoint_compl_right.mono_left subset_closure).inter_eq, inter_empty])).resolve_right
          fun h2 => by obtain ⟨z, hzCap, hzUn⟩ := hcap_meets; exact h2 hzCap (subset_closure hzUn)
      refine ⟨Hp ⁻¹' ball q ε, fun w hw => ?_, isOpen_ball.preimage Hp.continuous, mem_ball_self hε_pos⟩
      rcases lt_trichotomy ‖Hp w‖ 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl (mem_ball_zero_iff.mpr hlt))
      · obtain ⟨y, hy, hyw⟩ := hHp.symm ▸ mem_sphere_zero_iff_norm.mpr heq
        rcases Hp.injective hyw ▸ hy with ⟨s, hs, rfl⟩ | ⟨θ, -, rfl⟩
        · have hs0 : s ≠ 0 := fun h => by
            have h0sph : β s ∈ sphere (0:ℂ) 1 := by
              rw [h, hβ0]; exact circleMap_mem_sphere 0 zero_le_one a
            exact hε_disj hw (mem_image_of_mem Hp h0sph)
          have hs1 : s ≠ 1 := fun h => by
            have h1sph : β s ∈ sphere (0:ℂ) 1 := by
              rw [h, hβ1]; exact circleMap_mem_sphere 0 zero_le_one b
            exact hε_disj hw (mem_image_of_mem Hp h1sph)
          exact Or.inr ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩, rfl⟩
        · exact absurd (mem_image_of_mem Hp (circleMap_mem_sphere 0 zero_le_one θ)) (hε_disj hw)
      · obtain ⟨y, hyUn, hyw⟩ := hcap_sub ⟨hw, hgt⟩
        exact Or.inl (Or.inr (Hp.injective hyw ▸ hyUn))
  have hV_closed : closure V ∩ ball (0:ℂ) 1 ⊆ V := by
    intro z ⟨hzCl, hzBall⟩
    have hcl_sub : closure V ⊆ (Up ∪ Jpos) ∪ (Un ∪ Jneg) ∪ β '' Icc 0 1 := by
      have hcl_eq : ∀ {W J : Set ℂ}, IsOpen W → frontier W = J → closure W = W ∪ J := by
        intro W J hWo hfr
        rw [← hfr, frontier, hWo.interior_eq]
        ext x; constructor
        · intro h; by_cases hx : x ∈ W; exact Or.inl hx; exact Or.inr ⟨h, hx⟩
        · rintro (h | h); exact subset_closure h; exact h.1
      refine closure_minimal ?_ (by
        rw [← hcl_eq hUp_open hUp_fr, ← hcl_eq hUn_open hUn_fr]
        exact (isClosed_closure.union isClosed_closure).union
          (isCompact_Icc.image_of_continuousOn hβ_cont).isClosed)
      rintro w ((hw | hw) | ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl hw))
      · exact Or.inl (Or.inr (Or.inl hw))
      · exact Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hnot_sph : ∀ θ, z ≠ circleMap 0 1 θ := fun θ h =>
      (mem_ball_zero_iff.mp hzBall).ne (h ▸ mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one θ))
    have hβ_int' : ∀ s ∈ Icc (0:ℝ) 1, β s = z → z ∈ β '' Ioo 0 1 := fun s hs hsz =>
      ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm fun h => hnot_sph a (hsz.symm.trans (h ▸ hβ0))),
        lt_of_le_of_ne hs.2 fun h => hnot_sph b (hsz.symm.trans (h ▸ hβ1))⟩, hsz⟩
    rcases hcl_sub hzCl with ((hz | (⟨s, hs, rfl⟩ | ⟨θ, -, rfl⟩)) | (hz | (⟨s, hs, rfl⟩ | ⟨θ, -, rfl⟩))) | ⟨s, hs, rfl⟩
    · exact Or.inl (Or.inl hz)
    · exact Or.inr (hβ_int' s hs rfl)
    · exact absurd rfl (hnot_sph θ)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (hβ_int' s hs rfl)
    · exact absurd rfl (hnot_sph θ)
    · exact Or.inr (hβ_int' s hs rfl)
  have hV_eq_ball : V = ball (0:ℂ) 1 := by
    refine Subset.antisymm hV_sub_ball ?_
    have hcompl_open : IsOpen (ball (0:ℂ) 1 \ V) := by
      have : ball (0:ℂ) 1 \ V = ball (0:ℂ) 1 ∩ (closure V)ᶜ := by
        ext z; exact ⟨fun ⟨hB, hV⟩ => ⟨hB, fun hcl => hV (hV_closed ⟨hcl, hB⟩)⟩,
          fun ⟨hB, hcl⟩ => ⟨hB, fun hV => hcl (subset_closure hV)⟩⟩
      rw [this]; exact isOpen_ball.inter isClosed_closure.isOpen_compl
    refine (isPreconnected_iff_subset_of_disjoint.mp (convex_ball (0:ℂ) 1).isPreconnected
      V (ball (0:ℂ) 1 \ V) hV_open hcompl_open
      (fun z hz => by by_cases h : z ∈ V; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
      (by rw [Set.inter_sdiff_self, inter_empty])).resolve_right fun h2 => ?_
    obtain ⟨z, hz⟩ := hUp_conn.nonempty
    exact (h2 (hUp_sub hz).1).2 (Or.inl (Or.inl hz))
  have hunion_eq : Up ∪ Un = ball (0:ℂ) 1 \ β '' Icc 0 1 :=
    Subset.antisymm (union_subset hUp_sub hUn_sub) fun z ⟨hzB, hnotβ⟩ =>
      (hV_eq_ball.symm ▸ hzB).resolve_right fun ⟨t, ht, htz⟩ => hnotβ ⟨t, Ioo_subset_Icc_self ht, htz⟩
  have hcomp_eq : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → IsConnected A → Disjoint A B →
      ∀ p ∈ A, connectedComponentIn (A ∪ B) p = A := by
    intro A B hAo hBo hAc hAB p hp
    exact Subset.antisymm ((isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn
      A B hAo hBo (connectedComponentIn_subset _ _) (by rw [hAB.inter_eq, inter_empty])).resolve_right
      fun h2 => disjoint_left.mp hAB hp (h2 (mem_connectedComponentIn (Or.inl hp))))
      (hAc.isPreconnected.subset_connectedComponentIn hp subset_union_left)
  refine ⟨Hp, Hn, hHp, hHn, hUp_open, hUp_conn, hUp_fr, hUn_open, hUn_conn, hUn_fr,
    hUpUn_disj, hunion_eq, ?_, ?_⟩
  · intro p hp; rw [← hunion_eq]; exact hcomp_eq hUp_open hUn_open hUp_conn hUpUn_disj p hp
  · intro p hp; rw [← hunion_eq, union_comm]; exact hcomp_eq hUn_open hUp_open hUn_conn hUpUn_disj.symm p hp

/-- **Fact T4 (complementary boundary arc stays on one side, `cm3-case-i-open-items.md` §1).**
Any connected subset (e.g. a complementary boundary arc `ν_t`) contained in
`Σ_{0, C₂ r₀} \ (Σ₁ ∪ Σ₂ ∪ ν)` that intersects the component `Σ₀` lies entirely in `Σ₀`. -/
theorem pstar_T4_complementary_arc_side {M : Type*} [TopologicalSpace M]
    {D₀ B C₀ : Set M} (hC₀ : ∃ p ∈ D₀ \ B, C₀ = connectedComponentIn (D₀ \ B) p)
    {arc : Set M} (harc_conn : IsPreconnected arc) (harc_sub : arc ⊆ D₀ \ B)
    (hmeet : (arc ∩ C₀).Nonempty) :
    arc ⊆ C₀ := by
  obtain ⟨p, -, rfl⟩ := hC₀
  obtain ⟨q, hqa, hqC⟩ := hmeet
  rw [connectedComponentIn_eq hqC]
  exact harc_conn.subset_connectedComponentIn hqa harc_sub

/-! ## Fact T3: Removing one or two disjoint boundary bites leaves a topological disk -/

/-- **Fact T3 (one bite, `cm3-case-i-open-items.md` §1).**
If `W ⊆ ball (0:ℂ) 1` is an open nonempty boundary bite bounded by a simple cross-cut arc
`σ : [0, 1] → closedBall (0:ℂ) 1` and the circle arc `A₊ = circleMap 0 1 '' [a, b]`
(`a < b < a + 2π`), with `S = closure W`, then `ball (0:ℂ) 1 \ S` is an open connected topological
disk whose closure is homeomorphic to `closedBall (0:ℂ) 1` via a global planar homeomorphism `H`
mapping `σ([0, 1]) ∪ A₋` onto `sphere (0:ℂ) 1`. -/
theorem pstar_T3_one_bite_closed_disk {W : Set ℂ} {a b : ℝ} {σ : ℝ → ℂ}
    (hab : a < b) (hba : b < a + 2 * Real.pi)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_sub : W ⊆ ball (0:ℂ) 1)
    (hσ_cont : ContinuousOn σ (Icc 0 1)) (hσ_inj : InjOn σ (Icc 0 1))
    (hσ0 : σ 0 = circleMap 0 1 a) (hσ1 : σ 1 = circleMap 0 1 b)
    (hσ_int : ∀ t ∈ Ioo (0:ℝ) 1, σ t ∈ ball (0:ℂ) 1)
    (hW_fr : frontier W = σ '' Icc 0 1 ∪ circleMap 0 1 '' Icc a b) :
    let S := closure W
    let Jneg := σ '' Icc 0 1 ∪ circleMap 0 1 '' Icc b (a + 2 * Real.pi)
    IsOpen (ball (0:ℂ) 1 \ S) ∧ IsConnected (ball (0:ℂ) 1 \ S) ∧
      ∃ H : ℂ ≃ₜ ℂ, H '' Jneg = sphere (0:ℂ) 1 ∧
        H ⁻¹' ball (0:ℂ) 1 = ball (0:ℂ) 1 \ S ∧
        (∃ D : closedBall (0:ℂ) 1 ≃ₜ closure (ball (0:ℂ) 1 \ S),
          ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ ball (0:ℂ) 1 \ S) := by
  intro S Jneg
  obtain ⟨Hp, Hn, hHp, hHn, hUp_open, -, -, hUn_open, hUn_conn, -, hUpUn_disj, hunion, -, -⟩ :=
    pstar_T4_crosscut_two_components hab hba hσ_cont hσ_inj hσ0 hσ1 hσ_int
  have hW_cl_comp : IsCompact (closure W) :=
    (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (hW_sub.trans ball_subset_closedBall) isClosed_closedBall)
  have hHpW_eq : Hp '' W = ball (0:ℂ) 1 :=
    bounded_domain_with_round_frontier (Hp.isOpenMap W hW_open) (hW_ne.image Hp)
      (by rw [← Hp.image_closure]; exact hW_cl_comp.image Hp.continuous)
      (by rw [← Hp.image_frontier, hW_fr, hHp])
  have hW_eq_Up : W = Hp ⁻¹' ball (0:ℂ) 1 := by
    ext z; simp only [mem_preimage]; rw [← hHpW_eq, Hp.injective.mem_set_image]
  have hS_eq : S = Hp ⁻¹' ball (0:ℂ) 1 ∪ (σ '' Icc 0 1 ∪ circleMap 0 1 '' Icc a b) := by
    change closure W = _; rw [← hW_fr, hW_eq_Up, frontier, hUp_open.interior_eq]
    ext z
    constructor
    · intro h
      by_cases hz : z ∈ Hp ⁻¹' ball (0:ℂ) 1
      · exact Or.inl hz
      · exact Or.inr ⟨h, hz⟩
    · rintro (h | h)
      · exact subset_closure h
      · exact h.1
  have hrem_eq : ball (0:ℂ) 1 \ S = Hn ⁻¹' ball (0:ℂ) 1 := by
    ext z; constructor
    · rintro ⟨hzB, hzNotS⟩
      have hmem : z ∈ Hp ⁻¹' ball (0:ℂ) 1 ∪ Hn ⁻¹' ball (0:ℂ) 1 := by
        rw [hunion]
        exact ⟨hzB, fun h => hzNotS (hS_eq ▸ Or.inr (Or.inl h))⟩
      exact hmem.resolve_left fun h => hzNotS (hS_eq ▸ Or.inl h)
    · intro hzUn
      have hmem : z ∈ ball (0:ℂ) 1 \ σ '' Icc 0 1 := hunion ▸ Or.inr hzUn
      refine ⟨hmem.1, fun hzS => ?_⟩
      rw [hS_eq] at hzS
      rcases hzS with hUp | (hσ | ⟨θ, -, rfl⟩)
      · exact disjoint_left.mp hUpUn_disj hUp hzUn
      · exact hmem.2 hσ
      · exact (mem_ball_zero_iff.mp hmem.1).ne
          (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one θ))
  have hcl_eq : Hn '' closure (ball (0:ℂ) 1 \ S) = closedBall (0:ℂ) 1 := by
    rw [hrem_eq, Hn.image_closure, Set.image_preimage_eq _ Hn.surjective,
      closure_ball (0:ℂ) one_ne_zero]
  let hImg := Hn.isEmbedding.homeomorphImage (closure (ball (0:ℂ) 1 \ S))
  let D : closedBall (0:ℂ) 1 ≃ₜ closure (ball (0:ℂ) 1 \ S) :=
    (hImg.trans (Homeomorph.setCongr hcl_eq)).symm
  refine ⟨hrem_eq ▸ hUn_open, hrem_eq ▸ hUn_conn, Hn, hHn, hrem_eq.symm, D, fun z => ?_⟩
  have hDz : Hn (D z).1 = z.1 :=
    congrArg Subtype.val ((hImg.trans (Homeomorph.setCongr hcl_eq)).apply_symm_apply z)
  have hmem_iff : (D z).1 ∈ ball (0:ℂ) 1 \ S ↔ Hn (D z).1 ∈ ball (0:ℂ) 1 :=
    Set.ext_iff.mp hrem_eq (D z).1
  rw [hmem_iff, hDz]

/-- **Fact T3 (two disjoint bites, `cm3-case-i-open-items.md` §1).**
Removing two disjoint boundary bites `S₁ = closure W₁` and `S₂ = closure W₂` from `ball (0:ℂ) 1`
leaves `ball (0:ℂ) 1 \ (S₁ ∪ S₂)` open, connected, and homeomorphic to `ball (0:ℂ) 1`. -/
theorem pstar_T3_two_bites_connected {W₁ W₂ : Set ℂ} {a₁ b₁ a₂ b₂ : ℝ} {σ₁ σ₂ : ℝ → ℂ}
    (hab₁ : a₁ < b₁) (hba₁ : b₁ < a₁ + 2 * Real.pi)
    (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty) (hW₁_sub : W₁ ⊆ ball (0:ℂ) 1)
    (hσ₁_cont : ContinuousOn σ₁ (Icc 0 1)) (hσ₁_inj : InjOn σ₁ (Icc 0 1))
    (hσ₁_0 : σ₁ 0 = circleMap 0 1 a₁) (hσ₁_1 : σ₁ 1 = circleMap 0 1 b₁)
    (hσ₁_int : ∀ t ∈ Ioo (0:ℝ) 1, σ₁ t ∈ ball (0:ℂ) 1)
    (hW₁_fr : frontier W₁ = σ₁ '' Icc 0 1 ∪ circleMap 0 1 '' Icc a₁ b₁)
    (hDisj : Disjoint (closure W₁) (closure W₂))
    (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty) (hW₂_sub : W₂ ⊆ ball (0:ℂ) 1)
    (hσ₂_cont : ContinuousOn σ₂ (Icc 0 1)) (hσ₂_inj : InjOn σ₂ (Icc 0 1))
    (hσ₂_int : ∀ t ∈ Ioo (0:ℝ) 1, σ₂ t ∈ ball (0:ℂ) 1)
    (hW₂_fr : frontier W₂ = σ₂ '' Icc 0 1 ∪ circleMap 0 1 '' Icc a₂ b₂)
    (hH₁_arc : ∀ H₁ : ℂ ≃ₜ ℂ, H₁ '' (σ₁ '' Icc 0 1 ∪ circleMap 0 1 '' Icc b₁ (a₁ + 2 * Real.pi)) =
        sphere (0:ℂ) 1 → H₁ ⁻¹' ball (0:ℂ) 1 = ball (0:ℂ) 1 \ closure W₁ →
        ∃ a₂' b₂' : ℝ, a₂' < b₂' ∧ b₂' < a₂' + 2 * Real.pi ∧
          H₁ (σ₂ 0) = circleMap 0 1 a₂' ∧ H₁ (σ₂ 1) = circleMap 0 1 b₂' ∧
          H₁ '' (circleMap 0 1 '' Icc a₂ b₂) = circleMap 0 1 '' Icc a₂' b₂') :
    IsOpen (ball (0:ℂ) 1 \ (closure W₁ ∪ closure W₂)) ∧
      IsConnected (ball (0:ℂ) 1 \ (closure W₁ ∪ closure W₂)) ∧
      Nonempty (ball (0:ℂ) 1 ≃ₜ (ball (0:ℂ) 1 \ (closure W₁ ∪ closure W₂) : Set ℂ)) := by
  obtain ⟨-, -, H₁, hH₁_sph, hH₁_ball, -⟩ :=
    pstar_T3_one_bite_closed_disk hab₁ hba₁ hW₁_open hW₁_ne hW₁_sub
      hσ₁_cont hσ₁_inj hσ₁_0 hσ₁_1 hσ₁_int hW₁_fr
  obtain ⟨a₂', b₂', hab₂', hba₂', h0', h1', harc'⟩ := hH₁_arc H₁ hH₁_sph hH₁_ball
  have hW₂'_sub : H₁ '' W₂ ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    change w ∈ H₁ ⁻¹' ball (0:ℂ) 1
    rw [hH₁_ball]
    exact ⟨hW₂_sub hw, fun hw1 => disjoint_left.mp hDisj hw1 (subset_closure hw)⟩
  have hσ₂'_int : ∀ t ∈ Ioo (0:ℝ) 1, H₁ (σ₂ t) ∈ ball (0:ℂ) 1 := fun t ht => by
    change σ₂ t ∈ H₁ ⁻¹' ball (0:ℂ) 1
    rw [hH₁_ball]
    exact ⟨hσ₂_int t ht, fun h1 => disjoint_left.mp hDisj h1
      (frontier_subset_closure (hW₂_fr.symm ▸ Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩))⟩
  have hW₂'_fr : frontier (H₁ '' W₂) = (H₁ ∘ σ₂) '' Icc 0 1 ∪ circleMap 0 1 '' Icc a₂' b₂' := by
    rw [← H₁.image_frontier, hW₂_fr, image_union, Set.image_comp, harc']
  obtain ⟨-, -, H₂, -, hH₂_ball, -⟩ := pstar_T3_one_bite_closed_disk hab₂' hba₂'
    (H₁.isOpenMap _ hW₂_open) (hW₂_ne.image H₁) hW₂'_sub
    (H₁.continuous.comp_continuousOn hσ₂_cont) (H₁.injective.injOn.comp hσ₂_inj (mapsTo_image _ _))
    h0' h1' hσ₂'_int hW₂'_fr
  have hH12 : (H₁.trans H₂) ⁻¹' ball (0:ℂ) 1 = ball (0:ℂ) 1 \ (closure W₁ ∪ closure W₂) := by
    change H₁ ⁻¹' (H₂ ⁻¹' ball (0:ℂ) 1) = _
    rw [hH₂_ball]
    ext z
    simp only [mem_preimage, Set.mem_sdiff, mem_union, not_or]
    rw [← H₁.image_closure, H₁.injective.mem_set_image]
    have h1 : H₁ z ∈ ball (0:ℂ) 1 ↔ z ∈ ball (0:ℂ) 1 \ closure W₁ := Set.ext_iff.mp hH₁_ball z
    rw [h1, Set.mem_sdiff]; tauto
  have him2 : (H₁.trans H₂).symm '' ball (0:ℂ) 1 = ball (0:ℂ) 1 \ (closure W₁ ∪ closure W₂) := by
    rw [← hH12]; ext z
    exact ⟨fun ⟨y, hy, hyz⟩ => by
      change (H₁.trans H₂) z ∈ ball (0:ℂ) 1; rw [← hyz, (H₁.trans H₂).apply_symm_apply]; exact hy,
      fun hz => ⟨(H₁.trans H₂) z, hz, (H₁.trans H₂).symm_apply_apply z⟩⟩
  exact ⟨hH12 ▸ isOpen_ball.preimage (H₁.trans H₂).continuous,
    him2 ▸ IsConnected.image ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0:ℂ) 1).isPreconnected⟩
      _ (H₁.trans H₂).symm.continuous.continuousOn,
    ⟨((H₁.trans H₂).symm.isEmbedding.homeomorphImage (ball (0:ℂ) 1)).trans
      (Homeomorph.setCongr him2)⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_glued_arcs_circle_embedding
#print axioms TwoAxisHelicoid.pstar_ball_exterior_cap_isPreconnected
#print axioms TwoAxisHelicoid.pstar_jordan_schoenflies_split
#print axioms TwoAxisHelicoid.pstar_T4_crosscut_two_components
#print axioms TwoAxisHelicoid.pstar_T4_complementary_arc_side
#print axioms TwoAxisHelicoid.pstar_T3_one_bite_closed_disk
#print axioms TwoAxisHelicoid.pstar_T3_two_bites_connected
