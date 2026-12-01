import TwoAxisHelicoid.PStarDiskCrosscut
import TwoAxisHelicoid.ThinSlabPropII13Topology

/-!
# Thin-slab CM IV Prop II.1.3 two-arc circle pairing & disk crosscut split

Pure 1D/2D topology on `sphere (0 : ℂ) 1` and `closedBall (0 : ℂ) 1` (combining circle angle
lifting with `pstar_T4_crosscut_two_components`):

1. `thinSlab_circle_two_disjoint_arcs`: any two disjoint continuous injective arcs
   `τ₁ : [a₁, b₁] → S¹`, `τ₂ : [a₂, b₂] → S¹` lift via `circleMap 0 1` to strictly monotone or
   antitone real functions onto disjoint intervals `[u₁, v₁]`, `[u₂, v₂]` with
   `u₁ < v₁ < u₂ < v₂ < u₁ + 2π`.
2. `thinSlab_disk_two_arcs_crosscut_split`: given in addition a continuous separator `F : S¹ → ℝ`
   positive at `τ₁ a₁, τ₂ a₂`, negative at `τ₁ b₁, τ₂ b₂`, and vanishing only on `τ₁ ∪ τ₂`, any
   simple crosscut `β : [0, 1] → closedBall 0 1` joining `τ₁ t₁` to `τ₂ t₂` (`tᵢ ∈ Ioo aᵢ bᵢ`)
   splits `ball 0 1 \ β([0, 1])` into two open connected disks `U_bot`, `U_top` whose boundary arcs
   on `S¹` are explicitly `τ₁([t₁, b₁]) ∪ C_bot ∪ τ₂([t₂, b₂])` (`F < 0` on `C_bot`) and
   `τ₁([a₁, t₁]) ∪ C_top ∪ τ₂([a₂, t₂])` (`F > 0` on `C_top`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function
open scoped Topology

/-! ## 1. Monotonicity of continuous injections on `[a, b]` and two disjoint arcs on `S¹` -/

private theorem continuous_injOn_Icc_mono_or_anti {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc a b)) (hinj : InjOn φ (Icc a b)) :
    StrictMonoOn φ (Icc a b) ∨ StrictAntiOn φ (Icc a b) := by
  have haux : ∀ {ψ : ℝ → ℝ}, ContinuousOn ψ (Icc a b) → InjOn ψ (Icc a b) →
      ψ a < ψ b → StrictMonoOn ψ (Icc a b) := by
    intro ψ hc hi hlt x hx y hy hxy
    by_contra hge; push Not at hge
    have hlt_yx : ψ y < ψ x := lt_of_le_of_ne hge (fun h => hxy.ne' (hi hy hx h))
    by_cases hxb : ψ x < ψ b
    · obtain ⟨z, hz, hzx⟩ := intermediate_value_Icc hy.2
        (hc.mono (Icc_subset_Icc hy.1 le_rfl)) ⟨hlt_yx.le, hxb.le⟩
      have heq : z = x := hi ⟨hy.1.trans hz.1, hz.2⟩ hx hzx
      linarith only [heq, hz.1, hxy]
    · push Not at hxb
      have hx_lt_b : x < b := hxy.trans_le hy.2
      have hbx : ψ b < ψ x := lt_of_le_of_ne hxb (fun h => hx_lt_b.ne' (hi (right_mem_Icc.mpr hab.le) hx h))
      obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hx.1
        (hc.mono (Icc_subset_Icc le_rfl hx.2)) ⟨hlt.le, hbx.le⟩
      have heq : z = b := hi ⟨hz.1, hz.2.trans hx.2⟩ (right_mem_Icc.mpr hab.le) hzb
      linarith only [heq, hz.2, hx_lt_b]
  have hne : φ a ≠ φ b := fun h => hab.ne (hinj (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (haux hcont hinj hlt)
  · right
    have hm := haux hcont.neg (fun x hx y hy h => hinj hx hy (neg_inj.mp h)) (neg_lt_neg hgt)
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (hm hx hy hxy)

/-- Every point of `sphere (0 : ℂ) 1` is `circleMap 0 1 θ` for some `θ : ℝ`, so `S¹` is connected. -/
private theorem sphere_univ_isPreconnected : IsPreconnected (univ : Set (sphere (0 : ℂ) 1)) := by
  let c : ℝ → sphere (0 : ℂ) 1 := fun θ => ⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩
  have hc_cont : Continuous c := Continuous.subtype_mk (continuous_circleMap 0 1) _
  have hsurj : range c = univ := by
    ext z; simp only [mem_range, mem_univ, iff_true]
    refine ⟨Complex.arg z.1, Subtype.ext ?_⟩
    have hpol := Complex.norm_mul_exp_arg_mul_I z.1
    rw [mem_sphere_zero_iff_norm.mp z.2, ofReal_one, one_mul] at hpol
    simpa [c, circleMap] using hpol
  rw [← hsurj, ← image_univ]
  exact isPreconnected_univ.image c hc_cont.continuousOn

/-- Any two disjoint continuous injective arcs `τ₁ : [a₁, b₁] → S¹` and `τ₂ : [a₂, b₂] → S¹`
lift via `circleMap 0 1` to strictly monotone/antitone real maps onto disjoint intervals
`[u₁, v₁]` and `[u₂, v₂]` satisfying `u₁ < v₁ < u₂ < v₂ < u₁ + 2π`. -/
theorem thinSlab_circle_two_disjoint_arcs {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {τ₁ τ₂ : ℝ → sphere (0 : ℂ) 1}
    (hτ₁_cont : ContinuousOn τ₁ (Icc a₁ b₁)) (hτ₁_inj : InjOn τ₁ (Icc a₁ b₁))
    (hτ₂_cont : ContinuousOn τ₂ (Icc a₂ b₂)) (hτ₂_inj : InjOn τ₂ (Icc a₂ b₂))
    (hdisj : Disjoint (τ₁ '' Icc a₁ b₁) (τ₂ '' Icc a₂ b₂)) :
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (u₁ v₁ u₂ v₂ : ℝ),
      u₁ < v₁ ∧ v₁ < u₂ ∧ u₂ < v₂ ∧ v₂ < u₁ + 2 * Real.pi ∧
      ContinuousOn ψ₁ (Icc a₁ b₁) ∧ (StrictMonoOn ψ₁ (Icc a₁ b₁) ∨ StrictAntiOn ψ₁ (Icc a₁ b₁)) ∧
      ψ₁ '' Icc a₁ b₁ = Icc u₁ v₁ ∧ (∀ t ∈ Icc a₁ b₁, circleMap 0 1 (ψ₁ t) = (τ₁ t).1) ∧
      ContinuousOn ψ₂ (Icc a₂ b₂) ∧ (StrictMonoOn ψ₂ (Icc a₂ b₂) ∨ StrictAntiOn ψ₂ (Icc a₂ b₂)) ∧
      ψ₂ '' Icc a₂ b₂ = Icc u₂ v₂ ∧ (∀ t ∈ Icc a₂ b₂, circleMap 0 1 (ψ₂ t) = (τ₂ t).1) := by
  let K₁ : Set (sphere (0 : ℂ) 1) := τ₁ '' Icc a₁ b₁
  let K₂ : Set (sphere (0 : ℂ) 1) := τ₂ '' Icc a₂ b₂
  have hK₁_cl : IsClosed K₁ := (isCompact_Icc.image_of_continuousOn hτ₁_cont).isClosed
  have hK₂_cl : IsClosed K₂ := (isCompact_Icc.image_of_continuousOn hτ₂_cont).isClosed
  have hnot_surj : ∃ z₀ : sphere (0 : ℂ) 1, z₀ ∉ K₁ ∪ K₂ := by
    by_contra hall; push Not at hall
    have hcov : (univ : Set (sphere (0 : ℂ) 1)) ⊆ K₂ᶜ ∪ K₁ᶜ := by
      intro z _
      rcases hall z with h1 | h2
      · exact Or.inl (disjoint_left.mp hdisj h1)
      · exact Or.inr (disjoint_right.mp hdisj h2)
    have hne1 : ((univ : Set (sphere (0 : ℂ) 1)) ∩ K₂ᶜ).Nonempty :=
      ⟨τ₁ a₁, trivial, disjoint_left.mp hdisj ⟨a₁, left_mem_Icc.mpr hab₁.le, rfl⟩⟩
    have hne2 : ((univ : Set (sphere (0 : ℂ) 1)) ∩ K₁ᶜ).Nonempty :=
      ⟨τ₂ a₂, trivial, disjoint_right.mp hdisj ⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩⟩
    obtain ⟨z, -, hz2, hz1⟩ := sphere_univ_isPreconnected K₂ᶜ K₁ᶜ
      hK₂_cl.isOpen_compl hK₁_cl.isOpen_compl hcov hne1 hne2
    exact (hall z).elim hz1 hz2
  obtain ⟨z₀, hz₀⟩ := hnot_surj
  have hz₀_ne : z₀.1 ≠ 0 := by
    intro h0; have := mem_sphere_zero_iff_norm.mp z₀.2; rw [h0, norm_zero] at this; norm_num at this
  let θ_z : ℝ := Complex.arg z₀.1
  have hz₀_eq : circleMap 0 1 θ_z = z₀.1 := by
    have hpol := Complex.norm_mul_exp_arg_mul_I z₀.1
    rw [mem_sphere_zero_iff_norm.mp z₀.2, ofReal_one, one_mul] at hpol
    simpa [θ_z, circleMap] using hpol
  let ang : sphere (0 : ℂ) 1 → ℝ := fun z => θ_z + Complex.arg (-(z.1 * z₀.1⁻¹)) + Real.pi
  have hslit : ∀ z : sphere (0 : ℂ) 1, z ≠ z₀ → -(z.1 * z₀.1⁻¹) ∈ Complex.slitPlane := by
    intro z hzne
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    rintro ⟨hre, him⟩
    have hnorm : ‖-(z.1 * z₀.1⁻¹)‖ = 1 := by
      rw [norm_neg, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp z.2,
        mem_sphere_zero_iff_norm.mp z₀.2, inv_one, mul_one]
    have hre_neg : (-(z.1 * z₀.1⁻¹)).re = -1 := by
      have hsq := Complex.sq_norm (-(z.1 * z₀.1⁻¹))
      rw [hnorm, one_pow, Complex.normSq_apply, him, Complex.zero_im, mul_zero, add_zero] at hsq
      rw [Complex.zero_re] at hre
      nlinarith only [hsq, hre]
    have hval : -(z.1 * z₀.1⁻¹) = -1 := Complex.ext hre_neg (by simpa using him)
    have h1 : z.1 * z₀.1⁻¹ = 1 := by linear_combination -hval
    exact hzne (Subtype.ext (by have := congrArg (· * z₀.1) h1; simpa [inv_mul_cancel_right₀ hz₀_ne] using this))
  have hang_eq : ∀ z : sphere (0 : ℂ) 1, z ≠ z₀ → circleMap 0 1 (ang z) = z.1 := by
    intro z hzne
    have hw_norm : ‖-(z.1 * z₀.1⁻¹)‖ = 1 := by
      rw [norm_neg, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp z.2,
        mem_sphere_zero_iff_norm.mp z₀.2, inv_one, mul_one]
    have hpol : Complex.exp ((Complex.arg (-(z.1 * z₀.1⁻¹)) : ℂ) * I) = -(z.1 * z₀.1⁻¹) := by
      have := Complex.norm_mul_exp_arg_mul_I (-(z.1 * z₀.1⁻¹))
      rw [hw_norm, ofReal_one, one_mul] at this; exact this
    simp only [circleMap, zero_add, ofReal_one, one_mul, ang]
    rw [show (((θ_z + Complex.arg (-(z.1 * z₀.1⁻¹)) + Real.pi : ℝ) : ℂ) * I) =
        ((θ_z : ℂ) * I) + ((Complex.arg (-(z.1 * z₀.1⁻¹)) : ℂ) * I) + ((Real.pi : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hpol]
    have htz : Complex.exp ((θ_z : ℂ) * I) = z₀.1 := by simpa [circleMap] using hz₀_eq
    rw [htz]; field_simp [hz₀_ne]
  have hang_range : ∀ z : sphere (0 : ℂ) 1, z ≠ z₀ → ang z ∈ Ioo θ_z (θ_z + 2 * Real.pi) := by
    intro z hzne
    have hlt_pi : Complex.arg (-(z.1 * z₀.1⁻¹)) < Real.pi := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi (-(z.1 * z₀.1⁻¹))) with hlt | heq
      · exact hlt
      · exfalso
        have ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp heq
        exact (Complex.mem_slitPlane_iff_not_le_zero.mp (hslit z hzne)) ⟨hre.le, him⟩
    exact ⟨by dsimp [ang]; linarith only [Complex.neg_pi_lt_arg (-(z.1 * z₀.1⁻¹))],
           by dsimp [ang]; linarith only [hlt_pi]⟩
  have hang_cont : ∀ {a b : ℝ} {τ : ℝ → sphere (0 : ℂ) 1},
      ContinuousOn τ (Icc a b) → (∀ t ∈ Icc a b, τ t ≠ z₀) →
      ContinuousOn (fun t => ang (τ t)) (Icc a b) := by
    intro a b τ htc hne t ht
    have h1 : ContinuousWithinAt (fun x => -((τ x).1 * z₀.1⁻¹)) (Icc a b) t :=
      ((continuous_subtype_val.continuousAt.comp_continuousWithinAt (htc t ht)).mul continuousWithinAt_const).neg
    have h2 : ContinuousAt Complex.arg (-((τ t).1 * z₀.1⁻¹)) := Complex.continuousAt_arg (hslit (τ t) (hne t ht))
    exact (continuousWithinAt_const.add (h2.comp_continuousWithinAt (f := fun x => -((τ x).1 * z₀.1⁻¹)) h1)).add
      continuousWithinAt_const
  let φ₁ : ℝ → ℝ := fun t => ang (τ₁ t)
  let φ₂ : ℝ → ℝ := fun t => ang (τ₂ t)
  have hτ₁_ne : ∀ t ∈ Icc a₁ b₁, τ₁ t ≠ z₀ := fun t ht h => hz₀ (Or.inl ⟨t, ht, h⟩)
  have hτ₂_ne : ∀ t ∈ Icc a₂ b₂, τ₂ t ≠ z₀ := fun t ht h => hz₀ (Or.inr ⟨t, ht, h⟩)
  have hφ₁_cont : ContinuousOn φ₁ (Icc a₁ b₁) := hang_cont hτ₁_cont hτ₁_ne
  have hφ₂_cont : ContinuousOn φ₂ (Icc a₂ b₂) := hang_cont hτ₂_cont hτ₂_ne
  have hφ₁_inj : InjOn φ₁ (Icc a₁ b₁) := fun x hx y hy hEq =>
    hτ₁_inj hx hy (Subtype.ext (by
      rw [← hang_eq _ (hτ₁_ne x hx), ← hang_eq _ (hτ₁_ne y hy)]
      exact congrArg (circleMap 0 1) hEq))
  have hφ₂_inj : InjOn φ₂ (Icc a₂ b₂) := fun x hx y hy hEq =>
    hτ₂_inj hx hy (Subtype.ext (by
      rw [← hang_eq _ (hτ₂_ne x hx), ← hang_eq _ (hτ₂_ne y hy)]
      exact congrArg (circleMap 0 1) hEq))
  have hφ₁_ma := continuous_injOn_Icc_mono_or_anti hab₁ hφ₁_cont hφ₁_inj
  have hφ₂_ma := continuous_injOn_Icc_mono_or_anti hab₂ hφ₂_cont hφ₂_inj
  have himg_eq : ∀ {a b : ℝ} {φ : ℝ → ℝ}, a < b → ContinuousOn φ (Icc a b) →
      (StrictMonoOn φ (Icc a b) ∨ StrictAntiOn φ (Icc a b)) →
      φ '' Icc a b = Icc (min (φ a) (φ b)) (max (φ a) (φ b)) ∧ min (φ a) (φ b) < max (φ a) (φ b) := by
    intro a b φ hab hc hma
    rcases hma with hm | ha
    · have hlt : φ a < φ b := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      refine ⟨Subset.antisymm ?_ (intermediate_value_Icc hab.le hc), hlt⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hm.monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1, hm.monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
    · have hlt : φ b < φ a := ha (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      refine ⟨Subset.antisymm ?_ (intermediate_value_Icc' hab.le hc), hlt⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨ha.antitoneOn ht (right_mem_Icc.mpr hab.le) ht.2, ha.antitoneOn (left_mem_Icc.mpr hab.le) ht ht.1⟩
  obtain ⟨himg₁, huv₁⟩ := himg_eq hab₁ hφ₁_cont hφ₁_ma
  obtain ⟨himg₂, huv₂⟩ := himg_eq hab₂ hφ₂_cont hφ₂_ma
  set u₁ := min (φ₁ a₁) (φ₁ b₁); set v₁ := max (φ₁ a₁) (φ₁ b₁)
  set u₂ := min (φ₂ a₂) (φ₂ b₂); set v₂ := max (φ₂ a₂) (φ₂ b₂)
  have hu₁_gt : θ_z < u₁ := lt_min (hang_range _ (hτ₁_ne _ (left_mem_Icc.mpr hab₁.le))).1
    (hang_range _ (hτ₁_ne _ (right_mem_Icc.mpr hab₁.le))).1
  have hv₁_lt : v₁ < θ_z + 2 * Real.pi := max_lt (hang_range _ (hτ₁_ne _ (left_mem_Icc.mpr hab₁.le))).2
    (hang_range _ (hτ₁_ne _ (right_mem_Icc.mpr hab₁.le))).2
  have hu₂_gt : θ_z < u₂ := lt_min (hang_range _ (hτ₂_ne _ (left_mem_Icc.mpr hab₂.le))).1
    (hang_range _ (hτ₂_ne _ (right_mem_Icc.mpr hab₂.le))).1
  have hv₂_lt : v₂ < θ_z + 2 * Real.pi := max_lt (hang_range _ (hτ₂_ne _ (left_mem_Icc.mpr hab₂.le))).2
    (hang_range _ (hτ₂_ne _ (right_mem_Icc.mpr hab₂.le))).2
  have hdisj_Icc : Disjoint (Icc u₁ v₁) (Icc u₂ v₂) := by
    rw [← himg₁, ← himg₂, disjoint_left]
    rintro θ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have hτ_eq : τ₁ t₁ = τ₂ t₂ := Subtype.ext (by
      rw [← hang_eq _ (hτ₁_ne t₁ ht₁), ← hang_eq _ (hτ₂_ne t₂ ht₂)]
      exact congrArg (circleMap 0 1) hEq.symm)
    exact disjoint_left.mp hdisj ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hτ_eq.symm⟩
  have hord : v₁ < u₂ ∨ v₂ < u₁ := by
    by_contra hnot; push Not at hnot
    exact disjoint_left.mp hdisj_Icc
      (show max u₁ u₂ ∈ Icc u₁ v₁ from ⟨le_max_left _ _, max_le huv₁.le hnot.1⟩)
      (show max u₁ u₂ ∈ Icc u₂ v₂ from ⟨le_max_right _ _, max_le hnot.2 huv₂.le⟩)
  rcases hord with hv₁u₂ | hv₂u₁
  · exact ⟨φ₁, φ₂, u₁, v₁, u₂, v₂, huv₁, hv₁u₂, huv₂, by linarith only [hu₁_gt, hv₂_lt],
      hφ₁_cont, hφ₁_ma, himg₁, fun t ht => hang_eq _ (hτ₁_ne t ht),
      hφ₂_cont, hφ₂_ma, himg₂, fun t ht => hang_eq _ (hτ₂_ne t ht)⟩
  · refine ⟨φ₁, fun t => φ₂ t + 2 * Real.pi, u₁, v₁, u₂ + 2 * Real.pi, v₂ + 2 * Real.pi,
      huv₁, by linarith only [hv₁_lt, hu₂_gt], by linarith only [huv₂], by linarith only [hv₂u₁],
      hφ₁_cont, hφ₁_ma, himg₁, fun t ht => hang_eq _ (hτ₁_ne t ht),
      hφ₂_cont.add continuousOn_const, ?_, ?_, ?_⟩
    · rcases hφ₂_ma with hm | ha
      · exact Or.inl fun x hx y hy hxy => by dsimp only; linarith only [hm hx hy hxy]
      · exact Or.inr fun x hx y hy hxy => by dsimp only; linarith only [ha hx hy hxy]
    · ext θ; constructor
      · rintro ⟨t, ht, rfl⟩
        have hmem : φ₂ t ∈ Icc u₂ v₂ := himg₂ ▸ ⟨t, ht, rfl⟩
        exact ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
      · intro hθ
        have hmem : θ - 2 * Real.pi ∈ φ₂ '' Icc a₂ b₂ := by
          rw [himg₂]; exact ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
        obtain ⟨t, ht, hEq⟩ := hmem
        exact ⟨t, ht, by linarith only [hEq]⟩
    · intro t ht
      rw [periodic_circleMap 0 1 (φ₂ t)]
      exact hang_eq _ (hτ₂_ne t ht)

/-! ## 2. Two-arc separator pairing + disk crosscut split -/

private theorem strictMono_Icc_split {a b t : ℝ} {ψ : ℝ → ℝ} (ht : t ∈ Ioo a b)
    (hcont : ContinuousOn ψ (Icc a b)) (hm : StrictMonoOn ψ (Icc a b)) :
    ψ '' Icc a t = Icc (ψ a) (ψ t) ∧ ψ '' Icc t b = Icc (ψ t) (ψ b) ∧
    ψ '' Ico a t = Ico (ψ a) (ψ t) ∧ ψ '' Ioc t b = Ioc (ψ t) (ψ b) := by
  have h1 : ψ '' Icc a t = Icc (ψ a) (ψ t) := Subset.antisymm
    (by rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm.monotoneOn (left_mem_Icc.mpr (ht.1.le.trans ht.2.le)) ⟨hx.1, hx.2.trans ht.2.le⟩ hx.1,
               hm.monotoneOn ⟨hx.1, hx.2.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hx.2⟩)
    (intermediate_value_Icc ht.1.le (hcont.mono (Icc_subset_Icc le_rfl ht.2.le)))
  have h2 : ψ '' Icc t b = Icc (ψ t) (ψ b) := Subset.antisymm
    (by rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm.monotoneOn ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hx.1, hx.2⟩ hx.1,
               hm.monotoneOn ⟨ht.1.le.trans hx.1, hx.2⟩ (right_mem_Icc.mpr (ht.1.le.trans ht.2.le)) hx.2⟩)
    (intermediate_value_Icc ht.2.le (hcont.mono (Icc_subset_Icc ht.1.le le_rfl)))
  have h3 : ψ '' Ico a t = Ico (ψ a) (ψ t) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hm.monotoneOn (left_mem_Icc.mpr (ht.1.le.trans ht.2.le)) ⟨hx.1, hx.2.le.trans ht.2.le⟩ hx.1,
             hm ⟨hx.1, hx.2.le.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hx.2⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ : y ∈ ψ '' Icc a t := h1.symm ▸ ⟨hy.1, hy.2.le⟩
      exact ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 (fun h => by subst h; exact hy.2.ne rfl)⟩, rfl⟩
  have h4 : ψ '' Ioc t b = Ioc (ψ t) (ψ b) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hm ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hx.1.le, hx.2⟩ hx.1,
             hm.monotoneOn ⟨ht.1.le.trans hx.1.le, hx.2⟩ (right_mem_Icc.mpr (ht.1.le.trans ht.2.le)) hx.2⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ : y ∈ ψ '' Icc t b := h2.symm ▸ ⟨hy.1.le, hy.2⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => by subst h; exact hy.1.ne rfl), hx.2⟩, rfl⟩
  exact ⟨h1, h2, h3, h4⟩

private theorem strictAnti_Icc_split {a b t : ℝ} {ψ : ℝ → ℝ} (ht : t ∈ Ioo a b)
    (hcont : ContinuousOn ψ (Icc a b)) (ha : StrictAntiOn ψ (Icc a b)) :
    ψ '' Icc a t = Icc (ψ t) (ψ a) ∧ ψ '' Icc t b = Icc (ψ b) (ψ t) ∧
    ψ '' Ico a t = Ioc (ψ t) (ψ a) ∧ ψ '' Ioc t b = Ico (ψ b) (ψ t) := by
  have hm : StrictMonoOn (fun x => -ψ x) (Icc a b) := fun x hx y hy hxy => neg_lt_neg (ha hx hy hxy)
  obtain ⟨h1, h2, h3, h4⟩ := strictMono_Icc_split ht hcont.neg hm
  have hneg : ∀ S : Set ℝ, ∀ p q : ℝ, (fun x => -ψ x) '' S = Icc (-q) (-p) → ψ '' S = Icc p q := by
    intro S p q h; ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hm' : -ψ x ∈ Icc (-q) (-p) := h ▸ ⟨x, hx, rfl⟩
      exact ⟨by linarith only [hm'.2], by linarith only [hm'.1]⟩
    · intro hy
      obtain ⟨x, hx, hxEq⟩ : -y ∈ (fun x => -ψ x) '' S := h.symm ▸ ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
      exact ⟨x, hx, by linarith only [hxEq]⟩
  refine ⟨hneg _ _ _ h1, hneg _ _ _ h2, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hm' : -ψ x ∈ Ico (-ψ a) (-ψ t) := h3 ▸ ⟨x, hx, rfl⟩
      exact ⟨by linarith only [hm'.2], by linarith only [hm'.1]⟩
    · intro hy
      obtain ⟨x, hx, hxEq⟩ : -y ∈ (-ψ) '' Ico a t := by
        rw [h3]; exact ⟨by change -(ψ a) ≤ -y; linarith only [hy.2], by change -y < -(ψ t); linarith only [hy.1]⟩
      exact ⟨x, hx, by change -(ψ x) = -y at hxEq; linarith only [hxEq]⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hm' : -ψ x ∈ Ioc (-ψ t) (-ψ b) := h4 ▸ ⟨x, hx, rfl⟩
      exact ⟨by linarith only [hm'.2], by linarith only [hm'.1]⟩
    · intro hy
      obtain ⟨x, hx, hxEq⟩ : -y ∈ (-ψ) '' Ioc t b := by
        rw [h4]; exact ⟨by change -(ψ t) < -y; linarith only [hy.2], by change -y ≤ -(ψ b); linarith only [hy.1]⟩
      exact ⟨x, hx, by change -(ψ x) = -y at hxEq; linarith only [hxEq]⟩

/-- **Two-arc disk crosscut theorem.**
Given two disjoint continuous injective boundary arcs `τ₁ : [a₁, b₁] → S¹`, `τ₂ : [a₂, b₂] → S¹`,
a continuous separator `F : S¹ → ℝ` positive at `τ₁ a₁, τ₂ a₂`, negative at `τ₁ b₁, τ₂ b₂`, and
vanishing only on `τ₁ ∪ τ₂`, and a simple crosscut `β : [0, 1] → closedBall 0 1` joining `τ₁ t₁`
to `τ₂ t₂` (`t₁ ∈ Ioo a₁ b₁`, `t₂ ∈ Ioo a₂ b₂`) through `ball 0 1`, `ball 0 1 \ β([0, 1])` splits
into two open connected disjoint disks `U_bot`, `U_top` whose boundary circles decompose into `β`
plus the respective bottom (`τ₁([t₁, b₁]) ∪ C_bot ∪ τ₂([t₂, b₂])`, `F < 0` on `C_bot`) and top
(`τ₁([a₁, t₁]) ∪ C_top ∪ τ₂([a₂, t₂])`, `F > 0` on `C_top`) boundary arcs. -/
theorem thinSlab_disk_two_arcs_crosscut_split {a₁ b₁ a₂ b₂ t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a₁ b₁) (ht₂ : t₂ ∈ Ioo a₂ b₂)
    {τ₁ τ₂ : ℝ → sphere (0 : ℂ) 1}
    (hτ₁_cont : ContinuousOn τ₁ (Icc a₁ b₁)) (hτ₁_inj : InjOn τ₁ (Icc a₁ b₁))
    (hτ₂_cont : ContinuousOn τ₂ (Icc a₂ b₂)) (hτ₂_inj : InjOn τ₂ (Icc a₂ b₂))
    (hdisj : Disjoint (τ₁ '' Icc a₁ b₁) (τ₂ '' Icc a₂ b₂))
    {F : sphere (0 : ℂ) 1 → ℝ} (hF_cont : Continuous F)
    (hFa₁ : 0 < F (τ₁ a₁)) (hFa₂ : 0 < F (τ₂ a₂))
    (hFb₁ : F (τ₁ b₁) < 0) (hFb₂ : F (τ₂ b₂) < 0)
    (hFzero : ∀ z : sphere (0 : ℂ) 1, F z = 0 → z ∈ τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂)
    {β : ℝ → ℂ} (hβ_cont : ContinuousOn β (Icc 0 1)) (hβ_inj : InjOn β (Icc 0 1))
    (hβ0 : β 0 = (τ₁ t₁).1) (hβ1 : β 1 = (τ₂ t₂).1)
    (hβ_int : ∀ s ∈ Ioo (0 : ℝ) 1, β s ∈ ball (0 : ℂ) 1) :
    ∃ (U_bot U_top : Set ℂ) (C_bot C_top : Set (sphere (0 : ℂ) 1)),
      IsOpen U_bot ∧ IsConnected U_bot ∧
      IsOpen U_top ∧ IsConnected U_top ∧
      Disjoint U_bot U_top ∧
      U_bot ∪ U_top = ball (0 : ℂ) 1 \ β '' Icc 0 1 ∧
      IsPreconnected C_bot ∧ IsPreconnected C_top ∧
      Disjoint C_bot (τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂) ∧
      Disjoint C_top (τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂) ∧
      (τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂ ∪ C_bot ∪ C_top = univ) ∧
      (∀ z ∈ C_bot, F z < 0) ∧ (∀ z ∈ C_top, 0 < F z) ∧
      τ₁ b₁ ∈ closure C_bot ∧ τ₂ b₂ ∈ closure C_bot ∧
      τ₁ a₁ ∈ closure C_top ∧ τ₂ a₂ ∈ closure C_top ∧
      frontier U_bot = β '' Icc 0 1 ∪ Subtype.val '' (τ₁ '' Icc t₁ b₁ ∪ C_bot ∪ τ₂ '' Icc t₂ b₂) ∧
      frontier U_top = β '' Icc 0 1 ∪ Subtype.val '' (τ₁ '' Icc a₁ t₁ ∪ C_top ∪ τ₂ '' Icc a₂ t₂) ∧
      (∀ z ∈ τ₁ '' Ico a₁ t₁ ∪ C_top ∪ τ₂ '' Ico a₂ t₂, z.1 ∉ closure U_bot) ∧
      (∀ z ∈ τ₁ '' Ioc t₁ b₁ ∪ C_bot ∪ τ₂ '' Ioc t₂ b₂, z.1 ∉ closure U_top) := by
  have hab₁ : a₁ < b₁ := ht₁.1.trans ht₁.2
  have hab₂ : a₂ < b₂ := ht₂.1.trans ht₂.2
  obtain ⟨ψ₁, ψ₂, u₁, v₁, u₂, v₂, huv₁, hv₁u₂, huv₂, hv₂u₁,
    hψ₁_cont, hψ₁_ma, hψ₁_img, hψ₁_eq, hψ₂_cont, hψ₂_ma, hψ₂_img, hψ₂_eq⟩ :=
    thinSlab_circle_two_disjoint_arcs hab₁ hab₂ hτ₁_cont hτ₁_inj hτ₂_cont hτ₂_inj hdisj
  let c : ℝ → sphere (0 : ℂ) 1 := fun θ => ⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩
  have hc_cont : Continuous c := Continuous.subtype_mk (continuous_circleMap 0 1) _
  have hc_inj : InjOn c (Ico u₁ (u₁ + 2 * Real.pi)) := fun x hx y hy hEq =>
    injOn_circleMap_of_abs_sub_le' (c := (0 : ℂ)) (R := 1) one_ne_zero
      (a := u₁) (b := u₁ + 2 * Real.pi) (by linarith) hx hy (congrArg Subtype.val hEq)
  have hτ₁_img_c : τ₁ '' Icc a₁ b₁ = c '' Icc u₁ v₁ := by
    rw [← hψ₁_img, image_image]
    exact image_congr fun t ht => Subtype.ext (hψ₁_eq t ht).symm
  have hτ₂_img_c : τ₂ '' Icc a₂ b₂ = c '' Icc u₂ v₂ := by
    rw [← hψ₂_img, image_image]
    exact image_congr fun t ht => Subtype.ext (hψ₂_eq t ht).symm
  -- Complementary open arcs `A₁₂ = c '' Ioo v₁ u₂` and `A₂₁ = c '' Ioo v₂ (u₁ + 2π)`.
  let A₁₂ : Set (sphere (0 : ℂ) 1) := c '' Ioo v₁ u₂
  let A₂₁ : Set (sphere (0 : ℂ) 1) := c '' Ioo v₂ (u₁ + 2 * Real.pi)
  have hA₁₂_disj : Disjoint A₁₂ (τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂) := by
    rw [hτ₁_img_c, hτ₂_img_c, disjoint_left]
    rintro _ ⟨θ, hθ, rfl⟩ (⟨φ, hφ, hEq⟩ | ⟨φ, hφ, hEq⟩)
    · have := hc_inj ⟨hφ.1, by linarith only [hφ.2, hv₁u₂, huv₂, hv₂u₁]⟩
        ⟨by linarith only [huv₁, hθ.1], by linarith only [hθ.2, huv₂, hv₂u₁]⟩ hEq
      linarith only [this, hφ.2, hθ.1]
    · have := hc_inj ⟨by linarith only [huv₁, hv₁u₂, hφ.1], by linarith only [hφ.2, hv₂u₁]⟩
        ⟨by linarith only [huv₁, hθ.1], by linarith only [hθ.2, huv₂, hv₂u₁]⟩ hEq
      linarith only [this, hφ.1, hθ.2]
  have hA₂₁_disj : Disjoint A₂₁ (τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂) := by
    rw [hτ₁_img_c, hτ₂_img_c, disjoint_left]
    rintro _ ⟨θ, hθ, rfl⟩ (⟨φ, hφ, hEq⟩ | ⟨φ, hφ, hEq⟩)
    · have := hc_inj ⟨hφ.1, by linarith only [hφ.2, hv₁u₂, huv₂, hv₂u₁]⟩
        ⟨by linarith only [huv₁, hv₁u₂, huv₂, hθ.1], hθ.2⟩ hEq
      linarith only [this, hφ.2, hv₁u₂, huv₂, hθ.1]
    · have := hc_inj ⟨by linarith only [huv₁, hv₁u₂, hφ.1], by linarith only [hφ.2, hv₂u₁]⟩
        ⟨by linarith only [huv₁, hv₁u₂, huv₂, hθ.1], hθ.2⟩ hEq
      linarith only [this, hφ.2, hθ.1]
  have hA₁₂_ne0 : ∀ θ ∈ Ioo v₁ u₂, F (c θ) ≠ 0 := fun θ hθ h0 =>
    disjoint_left.mp hA₁₂_disj ⟨θ, hθ, rfl⟩ (hFzero _ h0)
  have hA₂₁_ne0 : ∀ θ ∈ Ioo v₂ (u₁ + 2 * Real.pi), F (c θ) ≠ 0 := fun θ hθ h0 =>
    disjoint_left.mp hA₂₁_disj ⟨θ, hθ, rfl⟩ (hFzero _ h0)
  have hA₁₂_same_sign : (F (c v₁) < 0 ∧ F (c u₂) < 0 ∧ ∀ z ∈ A₁₂, F z < 0) ∨
      (0 < F (c v₁) ∧ 0 < F (c u₂) ∧ ∀ z ∈ A₁₂, 0 < F z) := by
    have hFc : ContinuousOn (fun θ => F (c θ)) (Icc v₁ u₂) := (hF_cont.comp hc_cont).continuousOn
    have hv₁_ne : F (c v₁) ≠ 0 := by
      have : c v₁ = τ₁ a₁ ∨ c v₁ = τ₁ b₁ := by
        rcases hψ₁_ma with hm | ha
        · right; have hlt := hm (left_mem_Icc.mpr hab₁.le) (right_mem_Icc.mpr hab₁.le) hab₁
          have hv : v₁ = ψ₁ b₁ := by
            have := congrArg sSup hψ₁_img
            have h1 : sSup (ψ₁ '' Icc a₁ b₁) = ψ₁ b₁ :=
              IsGreatest.csSup_eq ⟨⟨b₁, right_mem_Icc.mpr hab₁.le, rfl⟩,
                by rintro _ ⟨t, ht, rfl⟩; exact hm.monotoneOn ht (right_mem_Icc.mpr hab₁.le) ht.2⟩
            rw [h1, csSup_Icc huv₁.le] at this; exact this.symm
          rw [hv]; exact Subtype.ext (hψ₁_eq b₁ (right_mem_Icc.mpr hab₁.le))
        · left; have hv : v₁ = ψ₁ a₁ := by
            have := congrArg sSup hψ₁_img
            have h1 : sSup (ψ₁ '' Icc a₁ b₁) = ψ₁ a₁ :=
              IsGreatest.csSup_eq ⟨⟨a₁, left_mem_Icc.mpr hab₁.le, rfl⟩,
                by rintro _ ⟨t, ht, rfl⟩; exact ha.antitoneOn (left_mem_Icc.mpr hab₁.le) ht ht.1⟩
            rw [h1, csSup_Icc huv₁.le] at this; exact this.symm
          rw [hv]; exact Subtype.ext (hψ₁_eq a₁ (left_mem_Icc.mpr hab₁.le))
      rcases this with h | h <;> rw [h] <;> [exact hFa₁.ne'; exact hFb₁.ne]
    have hu₂_ne : F (c u₂) ≠ 0 := by
      have : c u₂ = τ₂ a₂ ∨ c u₂ = τ₂ b₂ := by
        rcases hψ₂_ma with hm | ha
        · left; have hu : u₂ = ψ₂ a₂ := by
            have := congrArg sInf hψ₂_img
            have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ a₂ :=
              IsLeast.csInf_eq ⟨⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩,
                by rintro _ ⟨t, ht, rfl⟩; exact hm.monotoneOn (left_mem_Icc.mpr hab₂.le) ht ht.1⟩
            rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
          rw [hu]; exact Subtype.ext (hψ₂_eq a₂ (left_mem_Icc.mpr hab₂.le))
        · right; have hu : u₂ = ψ₂ b₂ := by
            have := congrArg sInf hψ₂_img
            have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ b₂ :=
              IsLeast.csInf_eq ⟨⟨b₂, right_mem_Icc.mpr hab₂.le, rfl⟩,
                by rintro _ ⟨t, ht, rfl⟩; exact ha.antitoneOn ht (right_mem_Icc.mpr hab₂.le) ht.2⟩
            rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
          rw [hu]; exact Subtype.ext (hψ₂_eq b₂ (right_mem_Icc.mpr hab₂.le))
      rcases this with h | h <;> rw [h] <;> [exact hFa₂.ne'; exact hFb₂.ne]
    rcases lt_or_gt_of_ne hv₁_ne with hvneg | hvpos
    · left
      have huneg : F (c u₂) < 0 := by
        by_contra hge; push Not at hge
        have hpos : 0 < F (c u₂) := lt_of_le_of_ne hge hu₂_ne.symm
        obtain ⟨θ, hθ, h0⟩ := intermediate_value_Icc hv₁u₂.le hFc ⟨hvneg.le, hpos.le⟩
        have hθ_oo : θ ∈ Ioo v₁ u₂ := ⟨lt_of_le_of_ne hθ.1 (fun h => by subst h; exact hv₁_ne h0),
          lt_of_le_of_ne hθ.2 (fun h => by subst h; exact hu₂_ne h0)⟩
        exact hA₁₂_ne0 θ hθ_oo h0
      refine ⟨hvneg, huneg, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      by_contra hge; push Not at hge
      have hpos : 0 < F (c θ) := lt_of_le_of_ne hge (hA₁₂_ne0 θ hθ).symm
      obtain ⟨φ, hφ, h0⟩ := intermediate_value_Icc hθ.1.le (hFc.mono (Icc_subset_Icc le_rfl hθ.2.le))
        ⟨hvneg.le, hpos.le⟩
      have hφ_oo : φ ∈ Ioo v₁ u₂ := ⟨lt_of_le_of_ne hφ.1 (fun h => by subst h; exact hv₁_ne h0), hφ.2.trans_lt hθ.2⟩
      exact hA₁₂_ne0 φ hφ_oo h0
    · right
      have hupos : 0 < F (c u₂) := by
        by_contra hle; push Not at hle
        have hneg : F (c u₂) < 0 := lt_of_le_of_ne hle hu₂_ne
        obtain ⟨θ, hθ, h0⟩ := intermediate_value_Icc' hv₁u₂.le hFc ⟨hneg.le, hvpos.le⟩
        have hθ_oo : θ ∈ Ioo v₁ u₂ := ⟨lt_of_le_of_ne hθ.1 (fun h => by subst h; exact hv₁_ne h0),
          lt_of_le_of_ne hθ.2 (fun h => by subst h; exact hu₂_ne h0)⟩
        exact hA₁₂_ne0 θ hθ_oo h0
      refine ⟨hvpos, hupos, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      by_contra hle; push Not at hle
      have hneg : F (c θ) < 0 := lt_of_le_of_ne hle (hA₁₂_ne0 θ hθ)
      obtain ⟨φ, hφ, h0⟩ := intermediate_value_Icc' hθ.1.le (hFc.mono (Icc_subset_Icc le_rfl hθ.2.le))
        ⟨hneg.le, hvpos.le⟩
      have hφ_oo : φ ∈ Ioo v₁ u₂ := ⟨lt_of_le_of_ne hφ.1 (fun h => by subst h; exact hv₁_ne h0), hφ.2.trans_lt hθ.2⟩
      exact hA₁₂_ne0 φ hφ_oo h0
  have hA₂₁_sign : ∀ {s : ℝ → Prop}, (∀ y, s y ↔ y < 0) ∨ (∀ y, s y ↔ 0 < y) →
      s (F (c v₂)) → ∀ z ∈ A₂₁, s (F z) := by
    rintro s hs hbase _ ⟨θ, hθ, rfl⟩
    have hFc : ContinuousOn (fun φ => F (c φ)) (Icc v₂ (u₁ + 2 * Real.pi)) := (hF_cont.comp hc_cont).continuousOn
    rcases hs with hlt | hgt
    · rw [hlt] at hbase ⊢
      by_contra hge; push Not at hge
      have hpos : 0 < F (c θ) := lt_of_le_of_ne hge (hA₂₁_ne0 θ hθ).symm
      obtain ⟨φ, hφ, h0⟩ := intermediate_value_Icc hθ.1.le (hFc.mono (Icc_subset_Icc le_rfl hθ.2.le))
        ⟨hbase.le, hpos.le⟩
      exact hA₂₁_ne0 φ ⟨lt_of_le_of_ne hφ.1 (fun h => by subst h; exact hbase.ne h0), hφ.2.trans_lt hθ.2⟩ h0
    · rw [hgt] at hbase ⊢
      by_contra hle; push Not at hle
      have hneg : F (c θ) < 0 := lt_of_le_of_ne hle (hA₂₁_ne0 θ hθ)
      obtain ⟨φ, hφ, h0⟩ := intermediate_value_Icc' hθ.1.le (hFc.mono (Icc_subset_Icc le_rfl hθ.2.le))
        ⟨hneg.le, hbase.le⟩
      exact hA₂₁_ne0 φ ⟨lt_of_le_of_ne hφ.1 (fun h => by subst h; exact hbase.ne' h0), hφ.2.trans_lt hθ.2⟩ h0
  -- Apply `pstar_T4_crosscut_two_components` at `a := ψ₁ t₁`, `b := ψ₂ t₂`.
  have hψ₁_t₁ : ψ₁ t₁ ∈ Ioo u₁ v₁ := by
    rcases hψ₁_ma with hm | ha
    · have hu : u₁ = ψ₁ a₁ := by
        have := congrArg sInf hψ₁_img
        have h1 : sInf (ψ₁ '' Icc a₁ b₁) = ψ₁ a₁ :=
          IsLeast.csInf_eq ⟨⟨a₁, left_mem_Icc.mpr hab₁.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact hm.monotoneOn (left_mem_Icc.mpr hab₁.le) ht ht.1⟩
        rw [h1, csInf_Icc huv₁.le] at this; exact this.symm
      have hv : v₁ = ψ₁ b₁ := by
        have := congrArg sSup hψ₁_img
        have h1 : sSup (ψ₁ '' Icc a₁ b₁) = ψ₁ b₁ :=
          IsGreatest.csSup_eq ⟨⟨b₁, right_mem_Icc.mpr hab₁.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact hm.monotoneOn ht (right_mem_Icc.mpr hab₁.le) ht.2⟩
        rw [h1, csSup_Icc huv₁.le] at this; exact this.symm
      rw [hu, hv]
      exact ⟨hm (left_mem_Icc.mpr hab₁.le) ⟨ht₁.1.le, ht₁.2.le⟩ ht₁.1,
             hm ⟨ht₁.1.le, ht₁.2.le⟩ (right_mem_Icc.mpr hab₁.le) ht₁.2⟩
    · have hu : u₁ = ψ₁ b₁ := by
        have := congrArg sInf hψ₁_img
        have h1 : sInf (ψ₁ '' Icc a₁ b₁) = ψ₁ b₁ :=
          IsLeast.csInf_eq ⟨⟨b₁, right_mem_Icc.mpr hab₁.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact ha.antitoneOn ht (right_mem_Icc.mpr hab₁.le) ht.2⟩
        rw [h1, csInf_Icc huv₁.le] at this; exact this.symm
      have hv : v₁ = ψ₁ a₁ := by
        have := congrArg sSup hψ₁_img
        have h1 : sSup (ψ₁ '' Icc a₁ b₁) = ψ₁ a₁ :=
          IsGreatest.csSup_eq ⟨⟨a₁, left_mem_Icc.mpr hab₁.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact ha.antitoneOn (left_mem_Icc.mpr hab₁.le) ht ht.1⟩
        rw [h1, csSup_Icc huv₁.le] at this; exact this.symm
      rw [hu, hv]
      exact ⟨ha ⟨ht₁.1.le, ht₁.2.le⟩ (right_mem_Icc.mpr hab₁.le) ht₁.2,
             ha (left_mem_Icc.mpr hab₁.le) ⟨ht₁.1.le, ht₁.2.le⟩ ht₁.1⟩
  have hψ₂_t₂ : ψ₂ t₂ ∈ Ioo u₂ v₂ := by
    rcases hψ₂_ma with hm | ha
    · have hu : u₂ = ψ₂ a₂ := by
        have := congrArg sInf hψ₂_img
        have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ a₂ :=
          IsLeast.csInf_eq ⟨⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact hm.monotoneOn (left_mem_Icc.mpr hab₂.le) ht ht.1⟩
        rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
      have hv : v₂ = ψ₂ b₂ := by
        have := congrArg sSup hψ₂_img
        have h1 : sSup (ψ₂ '' Icc a₂ b₂) = ψ₂ b₂ :=
          IsGreatest.csSup_eq ⟨⟨b₂, right_mem_Icc.mpr hab₂.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact hm.monotoneOn ht (right_mem_Icc.mpr hab₂.le) ht.2⟩
        rw [h1, csSup_Icc huv₂.le] at this; exact this.symm
      rw [hu, hv]
      exact ⟨hm (left_mem_Icc.mpr hab₂.le) ⟨ht₂.1.le, ht₂.2.le⟩ ht₂.1,
             hm ⟨ht₂.1.le, ht₂.2.le⟩ (right_mem_Icc.mpr hab₂.le) ht₂.2⟩
    · have hu : u₂ = ψ₂ b₂ := by
        have := congrArg sInf hψ₂_img
        have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ b₂ :=
          IsLeast.csInf_eq ⟨⟨b₂, right_mem_Icc.mpr hab₂.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact ha.antitoneOn ht (right_mem_Icc.mpr hab₂.le) ht.2⟩
        rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
      have hv : v₂ = ψ₂ a₂ := by
        have := congrArg sSup hψ₂_img
        have h1 : sSup (ψ₂ '' Icc a₂ b₂) = ψ₂ a₂ :=
          IsGreatest.csSup_eq ⟨⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩,
            by rintro _ ⟨t, ht, rfl⟩; exact ha.antitoneOn (left_mem_Icc.mpr hab₂.le) ht ht.1⟩
        rw [h1, csSup_Icc huv₂.le] at this; exact this.symm
      rw [hu, hv]
      exact ⟨ha ⟨ht₂.1.le, ht₂.2.le⟩ (right_mem_Icc.mpr hab₂.le) ht₂.2,
             ha (left_mem_Icc.mpr hab₂.le) ⟨ht₂.1.le, ht₂.2.le⟩ ht₂.1⟩
  have hcut_lt : ψ₁ t₁ < ψ₂ t₂ := by linarith only [hψ₁_t₁.2, hv₁u₂, hψ₂_t₂.1]
  have hcut_2pi : ψ₂ t₂ < ψ₁ t₁ + 2 * Real.pi := by linarith only [hψ₁_t₁.1, hψ₂_t₂.2, hv₂u₁]
  obtain ⟨Hpos, Hneg, -, -, hUp_open, hUp_conn, hUp_fr, hUn_open, hUn_conn, hUn_fr,
    hU_disj, hU_union, -, -⟩ := pstar_T4_crosscut_two_components hcut_lt hcut_2pi hβ_cont hβ_inj
    (hβ0.trans (hψ₁_eq t₁ ⟨ht₁.1.le, ht₁.2.le⟩).symm)
    (hβ1.trans (hψ₂_eq t₂ ⟨ht₂.1.le, ht₂.2.le⟩).symm) hβ_int
  set Up := Hpos ⁻¹' ball (0 : ℂ) 1
  set Un := Hneg ⁻¹' ball (0 : ℂ) 1
  have hUp_sub_ball : Up ⊆ ball (0 : ℂ) 1 := fun z hz => (hU_union ▸ Or.inl hz : z ∈ ball (0 : ℂ) 1 \ β '' Icc 0 1).1
  have hUn_sub_ball : Un ⊆ ball (0 : ℂ) 1 := fun z hz => (hU_union ▸ Or.inr hz : z ∈ ball (0 : ℂ) 1 \ β '' Icc 0 1).1
  have hcl_A₁₂ : c v₁ ∈ closure A₁₂ ∧ c u₂ ∈ closure A₁₂ := by
    have hcl_Ioo : closure (Ioo v₁ u₂) = Icc v₁ u₂ := closure_Ioo hv₁u₂.ne
    have hsub := image_closure_subset_closure_image hc_cont (s := Ioo v₁ u₂)
    rw [hcl_Ioo] at hsub
    exact ⟨hsub ⟨v₁, left_mem_Icc.mpr hv₁u₂.le, rfl⟩, hsub ⟨u₂, right_mem_Icc.mpr hv₁u₂.le, rfl⟩⟩
  have hcl_A₂₁ : c v₂ ∈ closure A₂₁ ∧ c u₁ ∈ closure A₂₁ := by
    have hcl_Ioo : closure (Ioo v₂ (u₁ + 2 * Real.pi)) = Icc v₂ (u₁ + 2 * Real.pi) := closure_Ioo hv₂u₁.ne
    have hsub := image_closure_subset_closure_image hc_cont (s := Ioo v₂ (u₁ + 2 * Real.pi))
    rw [hcl_Ioo] at hsub
    refine ⟨hsub ⟨v₂, left_mem_Icc.mpr hv₂u₁.le, rfl⟩, ?_⟩
    have hu₁_per : c (u₁ + 2 * Real.pi) = c u₁ := Subtype.ext (periodic_circleMap 0 1 u₁)
    rw [← hu₁_per]; exact hsub ⟨u₁ + 2 * Real.pi, right_mem_Icc.mpr hv₂u₁.le, rfl⟩
  have hnot_cl_of_not_fr : ∀ {U : Set ℂ} {z : sphere (0 : ℂ) 1}, U ⊆ ball (0 : ℂ) 1 →
      IsOpen U → z.1 ∉ frontier U → z.1 ∉ closure U := by
    intro U z hUsub hUo hnot hcl
    exact hnot ⟨hcl, fun hint => (mem_ball_zero_iff.mp (hUsub (hUo.interior_eq ▸ hint))).ne
      (mem_sphere_zero_iff_norm.mp z.2)⟩
  -- Helper: split `circleMap 0 1 '' Icc (ψ₁ t₁) (ψ₂ t₂)` and `circleMap 0 1 '' Icc (ψ₂ t₂) (ψ₁ t₁ + 2π)`.
  have hpos_arc : circleMap 0 1 '' Icc (ψ₁ t₁) (ψ₂ t₂) =
      Subtype.val '' (c '' Icc (ψ₁ t₁) v₁ ∪ A₁₂ ∪ c '' Icc u₂ (ψ₂ t₂)) := by
    ext w; simp only [mem_image, mem_union, A₁₂]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      by_cases h1 : θ ≤ v₁
      · exact ⟨c θ, Or.inl (Or.inl ⟨θ, ⟨hθ.1, h1⟩, rfl⟩), rfl⟩
      · by_cases h2 : θ < u₂
        · exact ⟨c θ, Or.inl (Or.inr ⟨θ, ⟨not_le.mp h1, h2⟩, rfl⟩), rfl⟩
        · exact ⟨c θ, Or.inr ⟨θ, ⟨not_lt.mp h2, hθ.2⟩, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩, rfl⟩
      · exact ⟨θ, ⟨hθ.1, by linarith only [hθ.2, hv₁u₂, hψ₂_t₂.1]⟩, rfl⟩
      · exact ⟨θ, ⟨by linarith only [hψ₁_t₁.2, hθ.1], by linarith only [hθ.2, hψ₂_t₂.1]⟩, rfl⟩
      · exact ⟨θ, ⟨by linarith only [hψ₁_t₁.2, hv₁u₂, hθ.1], hθ.2⟩, rfl⟩
  have hneg_arc : circleMap 0 1 '' Icc (ψ₂ t₂) (ψ₁ t₁ + 2 * Real.pi) =
      Subtype.val '' (c '' Icc u₁ (ψ₁ t₁) ∪ A₂₁ ∪ c '' Icc (ψ₂ t₂) v₂) := by
    ext w; simp only [mem_image, mem_union, A₂₁]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      by_cases h1 : θ ≤ v₂
      · exact ⟨c θ, Or.inr ⟨θ, ⟨hθ.1, h1⟩, rfl⟩, rfl⟩
      · by_cases h2 : θ < u₁ + 2 * Real.pi
        · exact ⟨c θ, Or.inl (Or.inr ⟨θ, ⟨not_le.mp h1, h2⟩, rfl⟩), rfl⟩
        · refine ⟨c (θ - 2 * Real.pi), Or.inl (Or.inl ⟨θ - 2 * Real.pi,
            ⟨by linarith only [not_lt.mp h2], by linarith only [hθ.2]⟩, rfl⟩), ?_⟩
          change circleMap 0 1 (θ - 2 * Real.pi) = circleMap 0 1 θ
          have := periodic_circleMap (0 : ℂ) 1 (θ - 2 * Real.pi)
          simpa [sub_add_cancel] using this.symm
    · rintro ⟨z, (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩, rfl⟩
      · refine ⟨θ + 2 * Real.pi, ⟨by linarith only [hψ₂_t₂.2, hv₂u₁, hθ.1], by linarith only [hθ.2]⟩, ?_⟩
        exact periodic_circleMap 0 1 θ
      · exact ⟨θ, ⟨by linarith only [hψ₂_t₂.2, hθ.1], by linarith only [hθ.2, hψ₁_t₁.1]⟩, rfl⟩
      · exact ⟨θ, ⟨hθ.1, by linarith only [hθ.2, hv₂u₁, hψ₁_t₁.1]⟩, rfl⟩
  have hcov_sphere : τ₁ '' Icc a₁ b₁ ∪ τ₂ '' Icc a₂ b₂ ∪ A₁₂ ∪ A₂₁ = univ := by
    rw [hτ₁_img_c, hτ₂_img_c]; ext z; simp only [mem_union, mem_univ, iff_true, A₁₂, A₂₁]
    set w : ℂ := z.1 * (circleMap 0 1 u₁)⁻¹
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp z.2,
        mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one u₁), inv_one, mul_one]
    set δ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
    have hδ_mem : δ ∈ Ico 0 (2 * Real.pi) := by
      dsimp [δ]; split_ifs with h0
      · exact ⟨h0, by linarith only [Complex.arg_le_pi w, Real.pi_pos]⟩
      · exact ⟨by linarith only [Complex.neg_pi_lt_arg w, Real.pi_pos], by linarith only [not_le.mp h0]⟩
    have hc_eq : c (u₁ + δ) = z := Subtype.ext (by
      have hpol : Complex.exp ((δ : ℂ) * I) = w := by
        have h1 := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, ofReal_one, one_mul] at h1
        dsimp [δ]; split_ifs
        · exact h1
        · rw [show ((Complex.arg w + 2 * Real.pi : ℝ) : ℂ) * I =
              (Complex.arg w : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact h1
      change circleMap 0 1 (u₁ + δ) = z.1
      simp only [circleMap, zero_add, ofReal_one, one_mul]
      rw [show ((u₁ + δ : ℝ) : ℂ) * I = (u₁ : ℂ) * I + (δ : ℂ) * I by push_cast; ring,
        Complex.exp_add, hpol]
      have hne : Complex.exp ((u₁ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      dsimp [w, circleMap]; field_simp [hne]; ring)
    set θ := u₁ + δ
    by_cases h1 : θ ≤ v₁
    · exact Or.inl (Or.inl (Or.inl ⟨θ, ⟨by dsimp [θ]; linarith only [hδ_mem.1], h1⟩, hc_eq⟩))
    · by_cases h2 : θ < u₂
      · exact Or.inl (Or.inr ⟨θ, ⟨not_le.mp h1, h2⟩, hc_eq⟩)
      · by_cases h3 : θ ≤ v₂
        · exact Or.inl (Or.inl (Or.inr ⟨θ, ⟨not_lt.mp h2, h3⟩, hc_eq⟩))
        · exact Or.inr ⟨θ, ⟨not_le.mp h3, by dsimp [θ]; linarith only [hδ_mem.2]⟩, hc_eq⟩
  -- Case split on orientation of `ψ₁` (which forces the opposite orientation on `ψ₂`!).
  rcases hψ₁_ma with hψ₁_m | hψ₁_a
  · -- Case 1: `ψ₁` increasing (`ψ₁ a₁ = u₁`, `ψ₁ b₁ = v₁`), so `F (c v₁) < 0`, forcing `ψ₂` decreasing!
    have hu₁_eq : u₁ = ψ₁ a₁ := by
      have := congrArg sInf hψ₁_img
      have h1 : sInf (ψ₁ '' Icc a₁ b₁) = ψ₁ a₁ := IsLeast.csInf_eq ⟨⟨a₁, left_mem_Icc.mpr hab₁.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₁_m.monotoneOn (left_mem_Icc.mpr hab₁.le) ht ht.1⟩
      rw [h1, csInf_Icc huv₁.le] at this; exact this.symm
    have hv₁_eq : v₁ = ψ₁ b₁ := by
      have := congrArg sSup hψ₁_img
      have h1 : sSup (ψ₁ '' Icc a₁ b₁) = ψ₁ b₁ := IsGreatest.csSup_eq ⟨⟨b₁, right_mem_Icc.mpr hab₁.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₁_m.monotoneOn ht (right_mem_Icc.mpr hab₁.le) ht.2⟩
      rw [h1, csSup_Icc huv₁.le] at this; exact this.symm
    have hcv₁ : c v₁ = τ₁ b₁ := Subtype.ext (by rw [hv₁_eq]; exact hψ₁_eq b₁ (right_mem_Icc.mpr hab₁.le))
    have hcu₁ : c u₁ = τ₁ a₁ := Subtype.ext (by rw [hu₁_eq]; exact hψ₁_eq a₁ (left_mem_Icc.mpr hab₁.le))
    have hA₁₂_neg : F (c v₁) < 0 ∧ F (c u₂) < 0 ∧ ∀ z ∈ A₁₂, F z < 0 :=
      hA₁₂_same_sign.resolve_right fun h => by rw [hcv₁] at h; linarith only [h.1, hFb₁]
    have hψ₂_a : StrictAntiOn ψ₂ (Icc a₂ b₂) := hψ₂_ma.resolve_left fun hψ₂_m => by
      have hu₂_eq : u₂ = ψ₂ a₂ := by
        have := congrArg sInf hψ₂_img
        have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ a₂ := IsLeast.csInf_eq ⟨⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩,
          by rintro _ ⟨t, ht, rfl⟩; exact hψ₂_m.monotoneOn (left_mem_Icc.mpr hab₂.le) ht ht.1⟩
        rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
      have hcu₂ : c u₂ = τ₂ a₂ := Subtype.ext (by rw [hu₂_eq]; exact hψ₂_eq a₂ (left_mem_Icc.mpr hab₂.le))
      rw [hcu₂] at hA₁₂_neg; linarith only [hA₁₂_neg.2.1, hFa₂]
    have hu₂_eq : u₂ = ψ₂ b₂ := by
      have := congrArg sInf hψ₂_img
      have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ b₂ := IsLeast.csInf_eq ⟨⟨b₂, right_mem_Icc.mpr hab₂.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₂_a.antitoneOn ht (right_mem_Icc.mpr hab₂.le) ht.2⟩
      rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
    have hv₂_eq : v₂ = ψ₂ a₂ := by
      have := congrArg sSup hψ₂_img
      have h1 : sSup (ψ₂ '' Icc a₂ b₂) = ψ₂ a₂ := IsGreatest.csSup_eq ⟨⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₂_a.antitoneOn (left_mem_Icc.mpr hab₂.le) ht ht.1⟩
      rw [h1, csSup_Icc huv₂.le] at this; exact this.symm
    have hcu₂ : c u₂ = τ₂ b₂ := Subtype.ext (by rw [hu₂_eq]; exact hψ₂_eq b₂ (right_mem_Icc.mpr hab₂.le))
    have hcv₂ : c v₂ = τ₂ a₂ := Subtype.ext (by rw [hv₂_eq]; exact hψ₂_eq a₂ (left_mem_Icc.mpr hab₂.le))
    obtain ⟨h1a, h1b, h1ao, h1bo⟩ := strictMono_Icc_split ht₁ hψ₁_cont hψ₁_m
    obtain ⟨h2a, h2b, h2ao, h2bo⟩ := strictAnti_Icc_split ht₂ hψ₂_cont hψ₂_a
    have hc1b : c '' Icc (ψ₁ t₁) v₁ = τ₁ '' Icc t₁ b₁ := by
      rw [hv₁_eq, ← h1b, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₁_eq t ⟨ht₁.1.le.trans ht.1, ht.2⟩)
    have hc1a : c '' Icc u₁ (ψ₁ t₁) = τ₁ '' Icc a₁ t₁ := by
      rw [hu₁_eq, ← h1a, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₁_eq t ⟨ht.1, ht.2.trans ht₁.2.le⟩)
    have hc2b : c '' Icc u₂ (ψ₂ t₂) = τ₂ '' Icc t₂ b₂ := by
      rw [hu₂_eq, ← h2b, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₂_eq t ⟨ht₂.1.le.trans ht.1, ht.2⟩)
    have hc2a : c '' Icc (ψ₂ t₂) v₂ = τ₂ '' Icc a₂ t₂ := by
      rw [hv₂_eq, ← h2a, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₂_eq t ⟨ht.1, ht.2.trans ht₂.2.le⟩)
    have hfr_bot : frontier Up = β '' Icc 0 1 ∪ Subtype.val '' (τ₁ '' Icc t₁ b₁ ∪ A₁₂ ∪ τ₂ '' Icc t₂ b₂) := by
      rw [hUp_fr, hpos_arc, hc1b, hc2b]
    have hfr_top : frontier Un = β '' Icc 0 1 ∪ Subtype.val '' (τ₁ '' Icc a₁ t₁ ∪ A₂₁ ∪ τ₂ '' Icc a₂ t₂) := by
      rw [hUn_fr, hneg_arc, hc1a, hc2a]
    refine ⟨Up, Un, A₁₂, A₂₁, hUp_open, hUp_conn, hUn_open, hUn_conn, hU_disj, hU_union,
      isPreconnected_Ioo.image c hc_cont.continuousOn, isPreconnected_Ioo.image c hc_cont.continuousOn,
      hA₁₂_disj, hA₂₁_disj, hcov_sphere, hA₁₂_neg.2.2,
      hA₂₁_sign (Or.inr fun _ => Iff.rfl) (hcv₂.symm ▸ hFa₂),
      hcv₁ ▸ hcl_A₁₂.1, hcu₂ ▸ hcl_A₁₂.2, hcu₁ ▸ hcl_A₂₁.2, hcv₂ ▸ hcl_A₂₁.1,
      hfr_bot, hfr_top, ?_, ?_⟩
    · intro z hz
      refine hnot_cl_of_not_fr hUp_sub_ball hUp_open ?_
      rw [hfr_bot]; rintro (⟨s, hs, hEq⟩ | ⟨w, hw, hEq⟩)
      · have hs01 : s = 0 ∨ s = 1 := by
          by_contra hmid; push Not at hmid
          exact (mem_ball_zero_iff.mp (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hmid.1),
            lt_of_le_of_ne hs.2 hmid.2⟩)).ne (hEq.symm ▸ mem_sphere_zero_iff_norm.mp z.2)
        rcases hs01 with rfl | rfl
        · have hz1 : z = τ₁ t₁ := Subtype.ext (hEq.symm.trans hβ0)
          subst hz1
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact ht.2.ne (hτ₁_inj ⟨ht.1, ht.2.le.trans ht₁.2.le⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hE)
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inl ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩ ⟨t, ⟨ht.1, ht.2.le.trans ht₂.2.le⟩, hE⟩
        · have hz2 : z = τ₂ t₂ := Subtype.ext (hEq.symm.trans hβ1)
          subst hz2
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2.le⟩, hE⟩ ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inr ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩)
          · exact ht.2.ne (hτ₂_inj ⟨ht.1, ht.2.le.trans ht₂.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hE)
      · have hzw : z = w := Subtype.ext hEq.symm; subst hzw
        rcases hz with (⟨t, ht, rfl⟩ | hA) | ⟨t, ht, rfl⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact (ht.2.trans_le ht'.1).ne' (hτ₁_inj ⟨ht₁.1.le.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.le.trans ht₁.2.le⟩ hE)
          · exact disjoint_left.mp hA₁₂_disj hA' (Or.inl ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2.le⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2.le⟩, rfl⟩ ⟨t', ⟨ht₂.1.le.trans ht'.1, ht'.2⟩, hE⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inl ⟨t', ⟨ht₁.1.le.trans ht'.1, ht'.2⟩, hE⟩)
          · have hlt := hA₁₂_neg.2.2 z hA'
            have hgt := hA₂₁_sign (Or.inr fun _ => Iff.rfl) (hcv₂.symm ▸ hFa₂) z hA
            linarith only [hlt, hgt]
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inr ⟨t', ⟨ht₂.1.le.trans ht'.1, ht'.2⟩, hE⟩)
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hdisj ⟨t', ⟨ht₁.1.le.trans ht'.1, ht'.2⟩, hE⟩ ⟨t, ⟨ht.1, ht.2.le.trans ht₂.2.le⟩, rfl⟩
          · exact disjoint_left.mp hA₁₂_disj hA' (Or.inr ⟨t, ⟨ht.1, ht.2.le.trans ht₂.2.le⟩, rfl⟩)
          · exact (ht.2.trans_le ht'.1).ne' (hτ₂_inj ⟨ht₂.1.le.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.le.trans ht₂.2.le⟩ hE)
    · intro z hz
      refine hnot_cl_of_not_fr hUn_sub_ball hUn_open ?_
      rw [hfr_top]; rintro (⟨s, hs, hEq⟩ | ⟨w, hw, hEq⟩)
      · have hs01 : s = 0 ∨ s = 1 := by
          by_contra hmid; push Not at hmid
          exact (mem_ball_zero_iff.mp (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hmid.1),
            lt_of_le_of_ne hs.2 hmid.2⟩)).ne (hEq.symm ▸ mem_sphere_zero_iff_norm.mp z.2)
        rcases hs01 with rfl | rfl
        · have hz1 : z = τ₁ t₁ := Subtype.ext (hEq.symm.trans hβ0); subst hz1
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact ht.1.ne' (hτ₁_inj ⟨ht₁.1.le.trans ht.1.le, ht.2⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hE)
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inl ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩ ⟨t, ⟨ht₂.1.le.trans ht.1.le, ht.2⟩, hE⟩
        · have hz2 : z = τ₂ t₂ := Subtype.ext (hEq.symm.trans hβ1); subst hz2
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht₁.1.le.trans ht.1.le, ht.2⟩, hE⟩ ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inr ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩)
          · exact ht.1.ne' (hτ₂_inj ⟨ht₂.1.le.trans ht.1.le, ht.2⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hE)
      · have hzw : z = w := Subtype.ext hEq.symm; subst hzw
        rcases hz with (⟨t, ht, rfl⟩ | hA) | ⟨t, ht, rfl⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact (ht'.2.trans_lt ht.1).ne (hτ₁_inj ⟨ht'.1, ht'.2.trans ht₁.2.le⟩ ⟨ht₁.1.le.trans ht.1.le, ht.2⟩ hE)
          · exact disjoint_left.mp hA₂₁_disj hA' (Or.inl ⟨t, ⟨ht₁.1.le.trans ht.1.le, ht.2⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht₁.1.le.trans ht.1.le, ht.2⟩, rfl⟩ ⟨t', ⟨ht'.1, ht'.2.trans ht₂.2.le⟩, hE⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inl ⟨t', ⟨ht'.1, ht'.2.trans ht₁.2.le⟩, hE⟩)
          · have hlt := hA₁₂_neg.2.2 z hA
            have hgt := hA₂₁_sign (Or.inr fun _ => Iff.rfl) (hcv₂.symm ▸ hFa₂) z hA'
            linarith only [hlt, hgt]
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inr ⟨t', ⟨ht'.1, ht'.2.trans ht₂.2.le⟩, hE⟩)
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hdisj ⟨t', ⟨ht'.1, ht'.2.trans ht₁.2.le⟩, hE⟩ ⟨t, ⟨ht₂.1.le.trans ht.1.le, ht.2⟩, rfl⟩
          · exact disjoint_left.mp hA₂₁_disj hA' (Or.inr ⟨t, ⟨ht₂.1.le.trans ht.1.le, ht.2⟩, rfl⟩)
          · exact (ht'.2.trans_lt ht.1).ne (hτ₂_inj ⟨ht'.1, ht'.2.trans ht₂.2.le⟩ ⟨ht₂.1.le.trans ht.1.le, ht.2⟩ hE)
  · -- Case 2: `ψ₁` decreasing (`ψ₁ b₁ = u₁`, `ψ₁ a₁ = v₁`), so `F (c v₁) > 0`, forcing `ψ₂` increasing!
    have hu₁_eq : u₁ = ψ₁ b₁ := by
      have := congrArg sInf hψ₁_img
      have h1 : sInf (ψ₁ '' Icc a₁ b₁) = ψ₁ b₁ := IsLeast.csInf_eq ⟨⟨b₁, right_mem_Icc.mpr hab₁.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₁_a.antitoneOn ht (right_mem_Icc.mpr hab₁.le) ht.2⟩
      rw [h1, csInf_Icc huv₁.le] at this; exact this.symm
    have hv₁_eq : v₁ = ψ₁ a₁ := by
      have := congrArg sSup hψ₁_img
      have h1 : sSup (ψ₁ '' Icc a₁ b₁) = ψ₁ a₁ := IsGreatest.csSup_eq ⟨⟨a₁, left_mem_Icc.mpr hab₁.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₁_a.antitoneOn (left_mem_Icc.mpr hab₁.le) ht ht.1⟩
      rw [h1, csSup_Icc huv₁.le] at this; exact this.symm
    have hcv₁ : c v₁ = τ₁ a₁ := Subtype.ext (by rw [hv₁_eq]; exact hψ₁_eq a₁ (left_mem_Icc.mpr hab₁.le))
    have hcu₁ : c u₁ = τ₁ b₁ := Subtype.ext (by rw [hu₁_eq]; exact hψ₁_eq b₁ (right_mem_Icc.mpr hab₁.le))
    have hA₁₂_pos : 0 < F (c v₁) ∧ 0 < F (c u₂) ∧ ∀ z ∈ A₁₂, 0 < F z :=
      hA₁₂_same_sign.resolve_left fun h => by rw [hcv₁] at h; linarith only [h.1, hFa₁]
    have hψ₂_m : StrictMonoOn ψ₂ (Icc a₂ b₂) := hψ₂_ma.resolve_right fun hψ₂_a => by
      have hu₂_eq : u₂ = ψ₂ b₂ := by
        have := congrArg sInf hψ₂_img
        have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ b₂ := IsLeast.csInf_eq ⟨⟨b₂, right_mem_Icc.mpr hab₂.le, rfl⟩,
          by rintro _ ⟨t, ht, rfl⟩; exact hψ₂_a.antitoneOn ht (right_mem_Icc.mpr hab₂.le) ht.2⟩
        rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
      have hcu₂ : c u₂ = τ₂ b₂ := Subtype.ext (by rw [hu₂_eq]; exact hψ₂_eq b₂ (right_mem_Icc.mpr hab₂.le))
      rw [hcu₂] at hA₁₂_pos; linarith only [hA₁₂_pos.2.1, hFb₂]
    have hu₂_eq : u₂ = ψ₂ a₂ := by
      have := congrArg sInf hψ₂_img
      have h1 : sInf (ψ₂ '' Icc a₂ b₂) = ψ₂ a₂ := IsLeast.csInf_eq ⟨⟨a₂, left_mem_Icc.mpr hab₂.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₂_m.monotoneOn (left_mem_Icc.mpr hab₂.le) ht ht.1⟩
      rw [h1, csInf_Icc huv₂.le] at this; exact this.symm
    have hv₂_eq : v₂ = ψ₂ b₂ := by
      have := congrArg sSup hψ₂_img
      have h1 : sSup (ψ₂ '' Icc a₂ b₂) = ψ₂ b₂ := IsGreatest.csSup_eq ⟨⟨b₂, right_mem_Icc.mpr hab₂.le, rfl⟩,
        by rintro _ ⟨t, ht, rfl⟩; exact hψ₂_m.monotoneOn ht (right_mem_Icc.mpr hab₂.le) ht.2⟩
      rw [h1, csSup_Icc huv₂.le] at this; exact this.symm
    have hcu₂ : c u₂ = τ₂ a₂ := Subtype.ext (by rw [hu₂_eq]; exact hψ₂_eq a₂ (left_mem_Icc.mpr hab₂.le))
    have hcv₂ : c v₂ = τ₂ b₂ := Subtype.ext (by rw [hv₂_eq]; exact hψ₂_eq b₂ (right_mem_Icc.mpr hab₂.le))
    obtain ⟨h1a, h1b, -, -⟩ := strictAnti_Icc_split ht₁ hψ₁_cont hψ₁_a
    obtain ⟨h2a, h2b, -, -⟩ := strictMono_Icc_split ht₂ hψ₂_cont hψ₂_m
    have hc1a : c '' Icc (ψ₁ t₁) v₁ = τ₁ '' Icc a₁ t₁ := by
      rw [hv₁_eq, ← h1a, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₁_eq t ⟨ht.1, ht.2.trans ht₁.2.le⟩)
    have hc1b : c '' Icc u₁ (ψ₁ t₁) = τ₁ '' Icc t₁ b₁ := by
      rw [hu₁_eq, ← h1b, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₁_eq t ⟨ht₁.1.le.trans ht.1, ht.2⟩)
    have hc2a : c '' Icc u₂ (ψ₂ t₂) = τ₂ '' Icc a₂ t₂ := by
      rw [hu₂_eq, ← h2a, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₂_eq t ⟨ht.1, ht.2.trans ht₂.2.le⟩)
    have hc2b : c '' Icc (ψ₂ t₂) v₂ = τ₂ '' Icc t₂ b₂ := by
      rw [hv₂_eq, ← h2b, image_image]; exact image_congr fun t ht => Subtype.ext (hψ₂_eq t ⟨ht₂.1.le.trans ht.1, ht.2⟩)
    have hfr_top : frontier Up = β '' Icc 0 1 ∪ Subtype.val '' (τ₁ '' Icc a₁ t₁ ∪ A₁₂ ∪ τ₂ '' Icc a₂ t₂) := by
      rw [hUp_fr, hpos_arc, hc1a, hc2a]
    have hfr_bot : frontier Un = β '' Icc 0 1 ∪ Subtype.val '' (τ₁ '' Icc t₁ b₁ ∪ A₂₁ ∪ τ₂ '' Icc t₂ b₂) := by
      rw [hUn_fr, hneg_arc, hc1b, hc2b]
    refine ⟨Un, Up, A₂₁, A₁₂, hUn_open, hUn_conn, hUp_open, hUp_conn, hU_disj.symm, by rw [union_comm]; exact hU_union,
      isPreconnected_Ioo.image c hc_cont.continuousOn, isPreconnected_Ioo.image c hc_cont.continuousOn,
      hA₂₁_disj, hA₁₂_disj, by rw [union_right_comm]; exact hcov_sphere,
      hA₂₁_sign (Or.inl fun _ => Iff.rfl) (hcv₂.symm ▸ hFb₂), hA₁₂_pos.2.2,
      hcu₁ ▸ hcl_A₂₁.2, hcv₂ ▸ hcl_A₂₁.1, hcv₁ ▸ hcl_A₁₂.1, hcu₂ ▸ hcl_A₁₂.2,
      hfr_bot, hfr_top, ?_, ?_⟩
    · intro z hz
      refine hnot_cl_of_not_fr hUn_sub_ball hUn_open ?_
      rw [hfr_bot]; rintro (⟨s, hs, hEq⟩ | ⟨w, hw, hEq⟩)
      · have hs01 : s = 0 ∨ s = 1 := by
          by_contra hmid; push Not at hmid
          exact (mem_ball_zero_iff.mp (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hmid.1),
            lt_of_le_of_ne hs.2 hmid.2⟩)).ne (hEq.symm ▸ mem_sphere_zero_iff_norm.mp z.2)
        rcases hs01 with rfl | rfl
        · have hz1 : z = τ₁ t₁ := Subtype.ext (hEq.symm.trans hβ0); subst hz1
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact ht.2.ne (hτ₁_inj ⟨ht.1, ht.2.le.trans ht₁.2.le⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hE)
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inl ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩ ⟨t, ⟨ht.1, ht.2.le.trans ht₂.2.le⟩, hE⟩
        · have hz2 : z = τ₂ t₂ := Subtype.ext (hEq.symm.trans hβ1); subst hz2
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2.le⟩, hE⟩ ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inr ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩)
          · exact ht.2.ne (hτ₂_inj ⟨ht.1, ht.2.le.trans ht₂.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hE)
      · have hzw : z = w := Subtype.ext hEq.symm; subst hzw
        rcases hz with (⟨t, ht, rfl⟩ | hA) | ⟨t, ht, rfl⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact (ht.2.trans_le ht'.1).ne' (hτ₁_inj ⟨ht₁.1.le.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.le.trans ht₁.2.le⟩ hE)
          · exact disjoint_left.mp hA₂₁_disj hA' (Or.inl ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2.le⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2.le⟩, rfl⟩ ⟨t', ⟨ht₂.1.le.trans ht'.1, ht'.2⟩, hE⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inl ⟨t', ⟨ht₁.1.le.trans ht'.1, ht'.2⟩, hE⟩)
          · have hgt := hA₁₂_pos.2.2 z hA
            have hlt := hA₂₁_sign (Or.inl fun _ => Iff.rfl) (hcv₂.symm ▸ hFb₂) z hA'
            linarith only [hlt, hgt]
          · exact disjoint_left.mp hA₁₂_disj hA (Or.inr ⟨t', ⟨ht₂.1.le.trans ht'.1, ht'.2⟩, hE⟩)
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hdisj ⟨t', ⟨ht₁.1.le.trans ht'.1, ht'.2⟩, hE⟩ ⟨t, ⟨ht.1, ht.2.le.trans ht₂.2.le⟩, rfl⟩
          · exact disjoint_left.mp hA₂₁_disj hA' (Or.inr ⟨t, ⟨ht.1, ht.2.le.trans ht₂.2.le⟩, rfl⟩)
          · exact (ht.2.trans_le ht'.1).ne' (hτ₂_inj ⟨ht₂.1.le.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.le.trans ht₂.2.le⟩ hE)
    · intro z hz
      refine hnot_cl_of_not_fr hUp_sub_ball hUp_open ?_
      rw [hfr_top]; rintro (⟨s, hs, hEq⟩ | ⟨w, hw, hEq⟩)
      · have hs01 : s = 0 ∨ s = 1 := by
          by_contra hmid; push Not at hmid
          exact (mem_ball_zero_iff.mp (hβ_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hmid.1),
            lt_of_le_of_ne hs.2 hmid.2⟩)).ne (hEq.symm ▸ mem_sphere_zero_iff_norm.mp z.2)
        rcases hs01 with rfl | rfl
        · have hz1 : z = τ₁ t₁ := Subtype.ext (hEq.symm.trans hβ0); subst hz1
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact ht.1.ne' (hτ₁_inj ⟨ht₁.1.le.trans ht.1.le, ht.2⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hE)
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inl ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t₁, ⟨ht₁.1.le, ht₁.2.le⟩, rfl⟩ ⟨t, ⟨ht₂.1.le.trans ht.1.le, ht.2⟩, hE⟩
        · have hz2 : z = τ₂ t₂ := Subtype.ext (hEq.symm.trans hβ1); subst hz2
          rcases hz with (⟨t, ht, hE⟩ | hA) | ⟨t, ht, hE⟩
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht₁.1.le.trans ht.1.le, ht.2⟩, hE⟩ ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inr ⟨t₂, ⟨ht₂.1.le, ht₂.2.le⟩, rfl⟩)
          · exact ht.1.ne' (hτ₂_inj ⟨ht₂.1.le.trans ht.1.le, ht.2⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hE)
      · have hzw : z = w := Subtype.ext hEq.symm; subst hzw
        rcases hz with (⟨t, ht, rfl⟩ | hA) | ⟨t, ht, rfl⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact (ht'.2.trans_lt ht.1).ne (hτ₁_inj ⟨ht'.1, ht'.2.trans ht₁.2.le⟩ ⟨ht₁.1.le.trans ht.1.le, ht.2⟩ hE)
          · exact disjoint_left.mp hA₁₂_disj hA' (Or.inl ⟨t, ⟨ht₁.1.le.trans ht.1.le, ht.2⟩, rfl⟩)
          · exact disjoint_left.mp hdisj ⟨t, ⟨ht₁.1.le.trans ht.1.le, ht.2⟩, rfl⟩ ⟨t', ⟨ht'.1, ht'.2.trans ht₂.2.le⟩, hE⟩
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inl ⟨t', ⟨ht'.1, ht'.2.trans ht₁.2.le⟩, hE⟩)
          · have hgt := hA₁₂_pos.2.2 z hA'
            have hlt := hA₂₁_sign (Or.inl fun _ => Iff.rfl) (hcv₂.symm ▸ hFb₂) z hA
            linarith only [hlt, hgt]
          · exact disjoint_left.mp hA₂₁_disj hA (Or.inr ⟨t', ⟨ht'.1, ht'.2.trans ht₂.2.le⟩, hE⟩)
        · rcases hw with (⟨t', ht', hE⟩ | hA') | ⟨t', ht', hE⟩
          · exact disjoint_left.mp hdisj ⟨t', ⟨ht'.1, ht'.2.trans ht₁.2.le⟩, hE⟩ ⟨t, ⟨ht₂.1.le.trans ht.1.le, ht.2⟩, rfl⟩
          · exact disjoint_left.mp hA₁₂_disj hA' (Or.inr ⟨t, ⟨ht₂.1.le.trans ht.1.le, ht.2⟩, rfl⟩)
          · exact (ht'.2.trans_lt ht.1).ne (hτ₂_inj ⟨ht'.1, ht'.2.trans ht₂.2.le⟩ ⟨ht₂.1.le.trans ht.1.le, ht.2⟩ hE)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_circle_two_disjoint_arcs
#print axioms TwoAxisHelicoid.thinSlab_disk_two_arcs_crosscut_split
