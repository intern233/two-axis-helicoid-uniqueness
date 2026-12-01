import TwoAxisHelicoid.OtherHalfLemmaA

/-!
# Track 2 Foundation 1a: 1D Circle Complementary Arc & 2-Sphere Spiral Separator

Pure 1D circle topology + continuous `2π`-periodic separator on `S²_t` (zero Schoenflies / Jordan
curve machinery required):

1. `thinSlab_circle_complementary_arc`: any continuous injective arc `τ : [a, b] → S¹` (`a < b`)
   admits a continuous complementary arc `β : [0, 1] → S¹` from `τ a` to `τ b` whose open interior
   `β '' Ioo 0 1` avoids `τ '' Icc a b`.
2. `thinSlab_sphere_spiral_separator_hit`: any continuous path `c : [0, 1] → S²_t` joining the top
   endpoint `α₁ θ_a` to the bottom endpoint `α₁ θ_b` (`θ_a + 6π ≤ θ_b`) of a strictly decreasing
   spiral `α₁(θ) = (r θ cos θ, r θ sin θ, h θ)` on `S²_t` while avoiding `α₁([θ_a, θ_b])` on
   `Ioo 0 1` must hit `{P ∈ S²_t | h(φ + 2π) < P 2 < h(φ)}` for some `φ ∈ Ioo (θ_a + 2π) (θ_a + 4π)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ## 1. Complementary arc of an embedded closed interval in `S¹` -/

/-- Any continuous injection `τ : Icc a b → sphere (0 : ℂ) 1` (`a < b`) admits a continuous
complementary arc `β : Icc 0 1 → sphere (0 : ℂ) 1` with `β 0 = τ a`, `β 1 = τ b`, and
`∀ s ∈ Ioo 0 1, β s ∉ τ '' Icc a b`. -/
theorem thinSlab_circle_complementary_arc {a b : ℝ} (hab : a < b)
    {τ : ℝ → sphere (0 : ℂ) 1} (hcont : ContinuousOn τ (Icc a b)) (hinj : InjOn τ (Icc a b)) :
    ∃ β : ℝ → sphere (0 : ℂ) 1,
      ContinuousOn β (Icc 0 1) ∧ β 0 = τ a ∧ β 1 = τ b ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, β s ∉ τ '' Icc a b := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Step 1: `τ '' Icc a b` cannot be all of `S¹` (removing the midpoint disconnects `Icc a b`
  -- but `S¹ \ {p}` is connected).
  have hnot_surj : ∃ z₀ : sphere (0 : ℂ) 1, z₀ ∉ τ '' Icc a b := by
    by_contra hall
    push Not at hall
    let m : ℝ := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hcomp_Icc : IsCompact (Icc a b) := isCompact_Icc
    let IccSub : Type := Icc a b
    let instCompIcc : CompactSpace IccSub := isCompact_iff_compactSpace.mp hcomp_Icc
    let f : IccSub → sphere (0 : ℂ) 1 := fun x => τ x.1
    have hf_cont : Continuous f := continuousOn_iff_continuous_domRestrict.mp hcont
    have hf_inj : Injective f := fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
    have hf_surj : Surjective f := fun z => by
      obtain ⟨x, hx, hxz⟩ := hall z
      exact ⟨⟨x, hx⟩, hxz⟩
    let eHomeo : IccSub ≃ₜ sphere (0 : ℂ) 1 :=
      hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    -- `S¹ \ {τ m}` is preconnected as the continuous image of `Ioo 0 (2π)`.
    let p : sphere (0 : ℂ) 1 := τ m
    let rot : ℝ → sphere (0 : ℂ) 1 := fun t =>
      ⟨p.1 * Complex.exp ((t : ℂ) * I), by
        rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp p.2,
          Complex.norm_exp_ofReal_mul_I, mul_one]⟩
    have hrot_cont : Continuous rot :=
      Continuous.subtype_mk
        (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))) _
    have hcompl_eq : ({p}ᶜ : Set (sphere (0 : ℂ) 1)) = rot '' Ioo 0 (2 * Real.pi) := by
      ext z
      constructor
      · intro hz
        have hzne : z ≠ p := hz
        have hquot_norm : ‖z.1 * p.1⁻¹‖ = 1 := by
          rw [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp z.2,
            mem_sphere_zero_iff_norm.mp p.2, inv_one, mul_one]
        set w : ℂ := z.1 * p.1⁻¹
        set θ : ℝ := Complex.arg w
        have hθ_range : -Real.pi < θ ∧ θ ≤ Real.pi :=
          ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
        have hw_ne1 : w ≠ 1 := by
          intro h1
          apply hzne; apply Subtype.ext
          have hpne : p.1 ≠ 0 := by
            intro h0; have := mem_sphere_zero_iff_norm.mp p.2; rw [h0, norm_zero] at this; norm_num at this
          have hmul := congrArg (· * p.1) h1
          simpa [w, inv_mul_cancel_right₀ hpne] using hmul
        have hθ_ne0 : θ ≠ 0 := by
          intro h0
          apply hw_ne1
          have hpol := Complex.norm_mul_exp_arg_mul_I w
          dsimp only [θ] at h0
          rw [hquot_norm, h0] at hpol
          simpa using hpol.symm
        let t : ℝ := if 0 < θ then θ else θ + 2 * Real.pi
        have ht_mem : t ∈ Ioo 0 (2 * Real.pi) := by
          dsimp [t]; split_ifs with hpos
          · exact ⟨hpos, by linarith [hθ_range.2]⟩
          · have hneg : θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hθ_ne0
            exact ⟨by linarith [hθ_range.1], by linarith⟩
        refine ⟨t, ht_mem, Subtype.ext ?_⟩
        have hexp_t : Complex.exp ((t : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
          dsimp [t]; split_ifs
          · rfl
          · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hpol : Complex.exp ((θ : ℂ) * I) = w := by
          have := Complex.norm_mul_exp_arg_mul_I w
          rw [hquot_norm, ofReal_one, one_mul] at this
          exact this
        have hpne : p.1 ≠ 0 := by
          intro h0; have := mem_sphere_zero_iff_norm.mp p.2; rw [h0, norm_zero] at this; norm_num at this
        change p.1 * Complex.exp ((t : ℂ) * I) = z.1
        rw [hexp_t, hpol]; dsimp [w]; field_simp [hpne]
      · rintro ⟨t, ht, rfl⟩ hEq
        have hval := congrArg Subtype.val hEq
        have hpne : p.1 ≠ 0 := by
          intro h0; have := mem_sphere_zero_iff_norm.mp p.2; rw [h0, norm_zero] at this; norm_num at this
        have h1 : Complex.exp ((t : ℂ) * I) = 1 := by
          have : p.1 * Complex.exp ((t : ℂ) * I) = p.1 * 1 := by simpa using hval
          exact mul_left_cancel₀ hpne this
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have htk : t = (k : ℝ) * (2 * Real.pi) := by
          have him := congrArg Complex.im (show ((t : ℝ) : ℂ) * I =
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; linear_combination hk)
          simpa using him
        have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [ht.1, hpi]
        have hk_lt : (k : ℝ) < 1 := by nlinarith [ht.2, hpi]
        have hk1 : (1 : ℤ) ≤ k := by
          have : (0 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
    have hpre_compl : IsPreconnected ({p}ᶜ : Set (sphere (0 : ℂ) 1)) := by
      rw [hcompl_eq]
      exact isPreconnected_Ioo.image rot hrot_cont.continuousOn
    -- Pull back to `IccSub \ {⟨m, ...⟩}` which is disconnected!
    let mSub : IccSub := ⟨m, ⟨hm.1.le, hm.2.le⟩⟩
    have hm_img : eHomeo mSub = p := rfl
    have hpre_Icc : IsPreconnected ({mSub}ᶜ : Set IccSub) := by
      have hEq : ({mSub}ᶜ : Set IccSub) = eHomeo.symm '' ({p}ᶜ : Set (sphere (0 : ℂ) 1)) := by
        ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_image]
        constructor
        · intro hx; exact ⟨eHomeo x, fun h => hx (eHomeo.injective (h.trans hm_img.symm)), eHomeo.symm_apply_apply x⟩
        · rintro ⟨z, hz, rfl⟩ hEq; exact hz (by rw [← hm_img, ← hEq, eHomeo.apply_symm_apply])
      rw [hEq]
      exact hpre_compl.image eHomeo.symm eHomeo.symm.continuous.continuousOn
    let U₁ : Set IccSub := {x | x.1 < m}
    let U₂ : Set IccSub := {x | m < x.1}
    have hU₁ : IsOpen U₁ := isOpen_Iio.preimage continuous_subtype_val
    have hU₂ : IsOpen U₂ := isOpen_Ioi.preimage continuous_subtype_val
    have hcov : ({mSub}ᶜ : Set IccSub) ⊆ U₁ ∪ U₂ := by
      intro x hx
      rcases lt_trichotomy x.1 m with hlt | heq | hgt
      · exact Or.inl hlt
      · exact absurd (Subtype.ext heq) hx
      · exact Or.inr hgt
    have ha_mem : (⟨a, ⟨le_rfl, hab.le⟩⟩ : IccSub) ∈ ({mSub}ᶜ : Set IccSub) ∩ U₁ :=
      ⟨fun h => hm.1.ne (congrArg Subtype.val h), hm.1⟩
    have hb_mem : (⟨b, ⟨hab.le, le_rfl⟩⟩ : IccSub) ∈ ({mSub}ᶜ : Set IccSub) ∩ U₂ :=
      ⟨fun h => hm.2.ne' (congrArg Subtype.val h), hm.2⟩
    obtain ⟨x, -, hx1, hx2⟩ := hpre_Icc U₁ U₂ hU₁ hU₂ hcov ⟨_, ha_mem⟩ ⟨_, hb_mem⟩
    exact lt_asymm (show x.1 < m from hx1) (show m < x.1 from hx2)
  -- Step 2: Lift `τ` to a continuous injection `φ : Icc a b → Ioo 0 (2π)` via `z₀`!
  obtain ⟨z₀, hz₀⟩ := hnot_surj
  have hz₀_ne : z₀.1 ≠ 0 := by
    intro h0; have := mem_sphere_zero_iff_norm.mp z₀.2; rw [h0, norm_zero] at this; norm_num at this
  let ang : ℂ → ℝ := fun w =>
    let θ := Complex.arg (-w)
    θ + Real.pi
  let φ : ℝ → ℝ := fun x => ang (τ x * z₀.1⁻¹)
  have hrot_slit : ∀ x ∈ Icc a b, -((τ x).1 * z₀.1⁻¹) ∈ Complex.slitPlane := by
    intro x hx
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    rintro ⟨hre, him⟩
    have hnorm : ‖-((τ x).1 * z₀.1⁻¹)‖ = 1 := by
      rw [norm_neg, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp (τ x).2,
        mem_sphere_zero_iff_norm.mp z₀.2, inv_one, mul_one]
    have him0 : (-((τ x).1 * z₀.1⁻¹)).im = 0 := by simpa using him
    have hre0 : (-((τ x).1 * z₀.1⁻¹)).re ≤ 0 := by simpa using hre
    have hre_neg : (-((τ x).1 * z₀.1⁻¹)).re = -1 := by
      have hsq := Complex.sq_norm (-((τ x).1 * z₀.1⁻¹))
      rw [hnorm, one_pow, Complex.normSq_apply, him0, mul_zero, add_zero] at hsq
      nlinarith only [hsq, hre0]
    have hval : -((τ x).1 * z₀.1⁻¹) = -1 := Complex.ext hre_neg (by simpa using him0)
    have h1 : (τ x).1 * z₀.1⁻¹ = 1 := by linear_combination -hval
    have heq : τ x = z₀ := Subtype.ext (by
      have hmul := congrArg (· * z₀.1) h1
      simpa [inv_mul_cancel_right₀ hz₀_ne] using hmul)
    exact hz₀ ⟨x, hx, heq⟩
  have hφ_cont : ContinuousOn φ (Icc a b) := by
    intro x hx
    have h1 : ContinuousWithinAt (fun y => -((τ y).1 * z₀.1⁻¹)) (Icc a b) x :=
      ((continuous_subtype_val.continuousAt.comp_continuousWithinAt (hcont x hx)).mul continuousWithinAt_const).neg
    have h2 : ContinuousAt Complex.arg (-((τ x).1 * z₀.1⁻¹)) :=
      Complex.continuousAt_arg (hrot_slit x hx)
    exact (h2.comp_continuousWithinAt (f := fun y => -((τ y).1 * z₀.1⁻¹)) h1).add continuousWithinAt_const
  have hφ_range : ∀ x ∈ Icc a b, φ x ∈ Ioo 0 (2 * Real.pi) := by
    intro x hx
    have hne : -((τ x).1 * z₀.1⁻¹) ∈ Complex.slitPlane := hrot_slit x hx
    have hlt_pi : Complex.arg (-((τ x).1 * z₀.1⁻¹)) < Real.pi := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi (-((τ x).1 * z₀.1⁻¹))) with hlt | heq
      · exact hlt
      · exfalso
        have ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp heq
        exact (Complex.mem_slitPlane_iff_not_le_zero.mp hne) ⟨hre.le, him⟩
    exact ⟨by dsimp [φ, ang]; linarith [Complex.neg_pi_lt_arg (-((τ x).1 * z₀.1⁻¹))],
      by dsimp [φ, ang]; linarith⟩
  have hφ_exp : ∀ x ∈ Icc a b, z₀.1 * Complex.exp ((φ x : ℂ) * I) = (τ x).1 := by
    intro x hx
    set w : ℂ := (τ x).1 * z₀.1⁻¹
    have hwnorm : ‖-w‖ = 1 := by
      rw [norm_neg, norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp (τ x).2,
        mem_sphere_zero_iff_norm.mp z₀.2, inv_one, mul_one]
    have hpol := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [hwnorm, ofReal_one, one_mul] at hpol
    have hexp : Complex.exp ((φ x : ℂ) * I) = w := by
      dsimp only [φ, ang, w]; push_cast
      rw [add_mul, Complex.exp_add, hpol, Complex.exp_pi_mul_I]; ring
    rw [hexp]; dsimp [w]; field_simp [hz₀_ne]
  have hφ_inj : InjOn φ (Icc a b) := by
    intro x hx y hy hxy
    have h1 := hφ_exp x hx
    have h2 := hφ_exp y hy
    rw [hxy] at h1
    exact hinj hx hy (Subtype.ext (h1.symm.trans h2))
  -- Step 3: Continuous injection `φ` on `Icc a b` maps `Icc a b` between `φ a` and `φ b` (by IVT).
  have hφ_img_sub : ∀ x ∈ Icc a b,
      min (φ a) (φ b) ≤ φ x ∧ φ x ≤ max (φ a) (φ b) := by
    intro x hx
    constructor
    · by_contra hlt; push Not at hlt
      have hxa : φ x < φ a := lt_of_lt_of_le hlt (min_le_left _ _)
      have hxb : φ x < φ b := lt_of_lt_of_le hlt (min_le_right _ _)
      set y : ℝ := (φ x + min (φ a) (φ b)) / 2
      have hy_gt : φ x < y := by dsimp [y]; linarith
      have hy_lt_a : y < φ a := by dsimp [y]; linarith [min_le_left (φ a) (φ b)]
      have hy_lt_b : y < φ b := by dsimp [y]; linarith [min_le_right (φ a) (φ b)]
      obtain ⟨c₁, hc₁, hφc₁⟩ := intermediate_value_Icc' hx.1
        (hφ_cont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨hy_gt.le, hy_lt_a.le⟩
      obtain ⟨c₂, hc₂, hφc₂⟩ := intermediate_value_Icc hx.2
        (hφ_cont.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨hy_gt.le, hy_lt_b.le⟩
      have hc₁_lt : c₁ < x := lt_of_le_of_ne hc₁.2 (fun h => by rw [h] at hφc₁; linarith)
      have hc₂_gt : x < c₂ := lt_of_le_of_ne hc₂.1 (fun h => by rw [← h] at hφc₂; linarith)
      have heq := hφ_inj ⟨hc₁.1, hc₁.2.trans hx.2⟩ ⟨hx.1.trans hc₂.1, hc₂.2⟩ (hφc₁.trans hφc₂.symm)
      linarith
    · by_contra hgt; push Not at hgt
      have hxa : φ a < φ x := lt_of_le_of_lt (le_max_left _ _) hgt
      have hxb : φ b < φ x := lt_of_le_of_lt (le_max_right _ _) hgt
      set y : ℝ := (φ x + max (φ a) (φ b)) / 2
      have hy_lt : y < φ x := by dsimp [y]; linarith
      have hy_gt_a : φ a < y := by dsimp [y]; linarith [le_max_left (φ a) (φ b)]
      have hy_gt_b : φ b < y := by dsimp [y]; linarith [le_max_right (φ a) (φ b)]
      obtain ⟨c₁, hc₁, hφc₁⟩ := intermediate_value_Icc hx.1
        (hφ_cont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨hy_gt_a.le, hy_lt.le⟩
      obtain ⟨c₂, hc₂, hφc₂⟩ := intermediate_value_Icc' hx.2
        (hφ_cont.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨hy_gt_b.le, hy_lt.le⟩
      have hc₁_lt : c₁ < x := lt_of_le_of_ne hc₁.2 (fun h => by rw [h] at hφc₁; linarith)
      have hc₂_gt : x < c₂ := lt_of_le_of_ne hc₂.1 (fun h => by rw [← h] at hφc₂; linarith)
      have heq := hφ_inj ⟨hc₁.1, hc₁.2.trans hx.2⟩ ⟨hx.1.trans hc₂.1, hc₂.2⟩ (hφc₁.trans hφc₂.symm)
      linarith
  -- Step 4: Construct the complementary arc `β` wrapping past `z₀` (angle `0` / `2π`).
  have hφa : φ a ∈ Ioo 0 (2 * Real.pi) := hφ_range a (left_mem_Icc.mpr hab.le)
  have hφb : φ b ∈ Ioo 0 (2 * Real.pi) := hφ_range b (right_mem_Icc.mpr hab.le)
  let θ_end : ℝ := if φ a < φ b then φ b - 2 * Real.pi else φ b + 2 * Real.pi
  let β : ℝ → sphere (0 : ℂ) 1 := fun s =>
    ⟨z₀.1 * Complex.exp ((((1 - s) * φ a + s * θ_end : ℝ) : ℂ) * I), by
      rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp z₀.2,
        Complex.norm_exp_ofReal_mul_I, mul_one]⟩
  have hβ_cont : ContinuousOn β (Icc 0 1) := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).mul continuous_const))
  have hβ0 : β 0 = τ a := Subtype.ext (by simpa [β] using hφ_exp a (left_mem_Icc.mpr hab.le))
  have hβ1 : β 1 = τ b := Subtype.ext (by
    change z₀.1 * Complex.exp ((((1 - 1) * φ a + 1 * θ_end : ℝ) : ℂ) * I) = (τ b).1
    have hrew : (1 - (1 : ℝ)) * φ a + 1 * θ_end = θ_end := by ring
    rw [hrew]
    have hexp_end : Complex.exp ((θ_end : ℂ) * I) = Complex.exp ((φ b : ℂ) * I) := by
      dsimp only [θ_end]; split_ifs
      · push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp_end]
    exact hφ_exp b (right_mem_Icc.mpr hab.le))
  refine ⟨β, hβ_cont, hβ0, hβ1, ?_⟩
  rintro s hs ⟨x, hx, hxEq⟩
  have hval := congrArg Subtype.val hxEq
  rw [← hφ_exp x hx] at hval
  have hexp_eq : Complex.exp ((((1 - s) * φ a + s * θ_end : ℝ) : ℂ) * I) =
      Complex.exp ((φ x : ℂ) * I) := mul_left_cancel₀ hz₀_ne hval.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hdiff : (1 - s) * φ a + s * θ_end - φ x = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im (show ((((1 - s) * φ a + s * θ_end : ℝ) : ℂ) * I - (φ x : ℂ) * I) =
        ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by linear_combination hk)
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul,
      add_zero, sub_zero, intCast_re, intCast_im, re_ofNat, im_ofNat, mul_re] at him
    linarith only [him]
  have hbx := hφ_img_sub x hx
  have hne_ab : φ a ≠ φ b := fun h => hab.ne (hφ_inj (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) h)
  by_cases hlt : φ a < φ b
  · have hθe : θ_end = φ b - 2 * Real.pi := by simp [θ_end, hlt]
    have hφx_lo : φ a ≤ φ x := by simpa [min_eq_left hlt.le] using hbx.1
    have hφx_hi : φ x ≤ φ b := by simpa [max_eq_right hlt.le] using hbx.2
    have hlin_lt : (1 - s) * φ a + s * θ_end < φ a := by
      rw [hθe]; nlinarith [hs.1, hφb.2, hφa.1]
    have hlin_gt : φ b - 2 * Real.pi < (1 - s) * φ a + s * θ_end := by
      rw [hθe]; nlinarith [hs.2, hφa.1, hφb.2]
    have hneg : (k : ℝ) * (2 * Real.pi) < 0 := by linarith
    have hgt_neg1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
    have hk_lt0 : k < 0 := by
      have : (k : ℝ) < 0 := by nlinarith [hpi]
      exact_mod_cast this
    have hk_gt_neg1 : -1 < k := by
      have : (-1 : ℝ) < (k : ℝ) := by nlinarith [hpi]
      exact_mod_cast this
    omega
  · have hgt : φ b < φ a := lt_of_le_of_ne (not_lt.mp hlt) hne_ab.symm
    have hθe : θ_end = φ b + 2 * Real.pi := by simp [θ_end, hlt]
    have hφx_lo : φ b ≤ φ x := by simpa [min_eq_right hgt.le] using hbx.1
    have hφx_hi : φ x ≤ φ a := by simpa [max_eq_left hgt.le] using hbx.2
    have hlin_gt : φ a < (1 - s) * φ a + s * θ_end := by
      rw [hθe]; nlinarith [hs.1, hφa.2, hφb.1]
    have hlin_lt : (1 - s) * φ a + s * θ_end < φ b + 2 * Real.pi := by
      rw [hθe]; nlinarith [hs.2, hφa.2, hφb.1]
    have hpos : 0 < (k : ℝ) * (2 * Real.pi) := by linarith
    have hlt_one : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have hk_gt0 : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := by nlinarith [hpi]
      exact_mod_cast this
    have hk_lt1 : k < 1 := by
      have : (k : ℝ) < 1 := by nlinarith [hpi]
      exact_mod_cast this
    omega

/-! ## 2. 2-Sphere spiral-corridor crossing theorem (zero Schoenflies!) -/

/-- Continuous `2π`-periodic separator height `H(z)` on `ℂ \ {0}` built from two turns
`h(φ)` and `h(φ + 2π)` over `[θ₀, θ₀ + 2π]`, agreeing with `h(θ₀ + 2π)` on the seam ray
`exp (θ₀ * I)` and lying strictly between `h(φ + 2π)` and `h(φ)` off the seam ray. -/
private def sphereSpiralSepAngle (θ₀ : ℝ) (z : ℂ) : ℝ :=
  let θ := Complex.arg (-(z * Complex.exp (-(θ₀ : ℂ) * I)))
  θ₀ + θ + Real.pi

private lemma sphereSpiralSepAngle_props {θ₀ : ℝ} {z : ℂ} (_hz : z ≠ 0) :
    let φ := sphereSpiralSepAngle θ₀ z
    φ ∈ Ioc θ₀ (θ₀ + 2 * Real.pi) ∧
    z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by
  intro φ
  set w : ℂ := z * Complex.exp (-(θ₀ : ℂ) * I)
  have hw_norm : ‖-w‖ = ‖z‖ := by
    rw [norm_neg, norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpol := Complex.norm_mul_exp_arg_mul_I (-w)
  rw [hw_norm] at hpol
  have h1 : Complex.exp ((φ : ℂ) * I) = -Complex.exp ((Complex.arg (-w) : ℂ) * I) *
      Complex.exp ((θ₀ : ℂ) * I) := by
    dsimp only [φ, sphereSpiralSepAngle, w]; push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  refine ⟨⟨by dsimp [φ, sphereSpiralSepAngle]; linarith [Complex.neg_pi_lt_arg (-w)],
    by dsimp [φ, sphereSpiralSepAngle]; linarith [Complex.arg_le_pi (-w)]⟩, ?_⟩
  rw [h1]
  have h2 : (‖z‖ : ℂ) * (-Complex.exp ((Complex.arg (-w) : ℂ) * I) * Complex.exp ((θ₀ : ℂ) * I)) =
      -(((‖z‖ : ℂ) * Complex.exp ((Complex.arg (-w) : ℂ) * I)) * Complex.exp ((θ₀ : ℂ) * I)) := by ring
  rw [h2, hpol]
  dsimp [w]
  rw [neg_mul, neg_neg, mul_assoc, ← Complex.exp_add]
  have h0 : -(θ₀ : ℂ) * I + (θ₀ : ℂ) * I = 0 := by ring
  rw [h0, Complex.exp_zero, mul_one]

/-- **2-Sphere Spiral-Corridor Theorem:** any continuous path `c : Icc 0 1 → S²_t` joining the top
endpoint `α₁ θ_a` to the bottom endpoint `α₁ θ_b` (`θ_a + 6π ≤ θ_b`) of a strictly decreasing spiral
`α₁(θ) = (r θ cos θ, r θ sin θ, h θ)` on `S²_t` while avoiding `α₁ '' Icc θ_a θ_b` on `Ioo 0 1`
must hit an interleaved point `h(φ + 2π) < c s_* 2 < h(φ)` for some `φ ∈ Ioo (θ_a + 2π) (θ_a + 4π)`. -/
theorem thinSlab_sphere_spiral_separator_hit {t θ_a θ_b : ℝ} (ht : 0 < t)
    (hspan : θ_a + 6 * Real.pi ≤ θ_b)
    {r h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc θ_a θ_b))
    (hr_pos : ∀ θ ∈ Icc θ_a θ_b, 0 < r θ)
    (hsph_α : ∀ θ ∈ Icc θ_a θ_b, r θ ^ 2 + h θ ^ 2 = t ^ 2)
    (hdecr : ∀ θ ∈ Icc θ_a (θ_b - 2 * Real.pi), h (θ + 2 * Real.pi) < h θ)
    {c : ℝ → Fin 3 → ℝ} (hc_cont : ContinuousOn c (Icc 0 1))
    (hc_sph : ∀ s ∈ Icc (0 : ℝ) 1, c s 0 ^ 2 + c s 1 ^ 2 + c s 2 ^ 2 = t ^ 2)
    (hc0 : c 0 = otherHalfBandMap (r θ_a, θ_a, h θ_a))
    (hc1 : c 1 = otherHalfBandMap (r θ_b, θ_b, h θ_b))
    (havoid : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc θ_a θ_b, c s ≠ otherHalfBandMap (r θ, θ, h θ)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ φ ∈ Ioo (θ_a + 2 * Real.pi) (θ_a + 4 * Real.pi),
      0 < ‖spatialGraphProjection 0 1 (c s)‖ ∧
      spatialGraphProjection 0 1 (c s) =
        (‖spatialGraphProjection 0 1 (c s)‖ : ℂ) * Complex.exp ((φ : ℂ) * I) ∧
      h (φ + 2 * Real.pi) < c s 2 ∧ c s 2 < h φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ₀ : ℝ := θ_a + 2 * Real.pi
  have hsub2 : Icc θ₀ (θ₀ + 4 * Real.pi) ⊆ Icc θ_a θ_b := fun θ hθ =>
    ⟨by dsimp [θ₀] at hθ; linarith [hθ.1], by dsimp [θ₀] at hθ; linarith [hθ.2]⟩
  -- Iterated strict decrease in `2π`-steps.
  have hdecrN : ∀ (n : ℕ) (θ : ℝ), θ_a ≤ θ → θ + (n : ℝ) * (2 * Real.pi) ≤ θ_b →
      (n = 0 ∨ h (θ + (n : ℝ) * (2 * Real.pi)) < h θ) := fun n => by
    induction n with
    | zero => intro _ _ _; exact Or.inl rfl
    | succ n ih =>
      intro θ hlo hhi
      right
      have hrew : θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [hrew]
      have hstep := hdecr (θ + (n : ℝ) * (2 * Real.pi))
        ⟨by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith⟩
      rcases ih θ hlo (by linarith) with rfl | hprev
      · simpa using hstep
      · exact hstep.trans hprev
  -- Uniform strict bound `M < t` on `|h θ|` for `θ ∈ Icc θ₀ (θ₀ + 4π)`.
  have hh_comp : IsCompact (Icc θ₀ (θ₀ + 4 * Real.pi)) := isCompact_Icc
  have hh_ne : (Icc θ₀ (θ₀ + 4 * Real.pi)).Nonempty := ⟨θ₀, left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨θ_max, hθm_mem, hθm_max⟩ :=
    hh_comp.exists_isMaxOn hh_ne (hh_cont.mono hsub2).abs
  set M : ℝ := |h θ_max|
  have hM_lt : M < t := by
    have hsq := hsph_α θ_max (hsub2 hθm_mem)
    have hrp := hr_pos θ_max (hsub2 hθm_mem)
    have hM2 : M ^ 2 < t ^ 2 := by dsimp [M]; rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (h θ_max)]
  set R_cut : ℝ := (M + t) / 2
  have hM_lt_Rcut : M < R_cut := by dsimp [R_cut]; linarith
  have hRcut_lt_t : R_cut < t := by dsimp [R_cut]; linarith
  have hM_ge : ∀ θ ∈ Icc θ₀ (θ₀ + 4 * Real.pi), |h θ| ≤ M := fun θ hθ => hθm_max hθ
  -- Define continuous separator `H(z)` on `ℂ \ {0}`:
  -- `H(z) = ((θ₀ + 2π - φ) / 2π) * h(φ + 2π) + ((φ - θ₀) / 2π) * h(φ)` for `φ = sphereSpiralSepAngle θ₀ z ∈ (θ₀, θ₀ + 2π]`.
  let H : ℂ → ℝ := fun z =>
    let φ := sphereSpiralSepAngle θ₀ z
    ((θ₀ + 2 * Real.pi - φ) / (2 * Real.pi)) * h (φ + 2 * Real.pi) +
      ((φ - θ₀) / (2 * Real.pi)) * h φ
  have hH_bound : ∀ z : ℂ, z ≠ 0 → |H z| ≤ M := by
    intro z hz
    obtain ⟨hφ_mem, _⟩ := sphereSpiralSepAngle_props (θ₀ := θ₀) hz
    set φ := sphereSpiralSepAngle θ₀ z
    have h1 : |h (φ + 2 * Real.pi)| ≤ M := hM_ge _ ⟨by linarith [hφ_mem.1], by linarith [hφ_mem.2]⟩
    have h2 : |h φ| ≤ M := hM_ge _ ⟨hφ_mem.1.le, by linarith [hφ_mem.2]⟩
    set wt₁ : ℝ := (θ₀ + 2 * Real.pi - φ) / (2 * Real.pi)
    set wt₂ : ℝ := (φ - θ₀) / (2 * Real.pi)
    have hwt₁ : 0 ≤ wt₁ := div_nonneg (by linarith [hφ_mem.2]) (by positivity)
    have hwt₂ : 0 ≤ wt₂ := div_nonneg (by linarith [hφ_mem.1]) (by positivity)
    have hsum : wt₁ + wt₂ = 1 := by dsimp [wt₁, wt₂]; field_simp [hpi.ne']; ring
    have htri := abs_add_le (wt₁ * h (φ + 2 * Real.pi)) (wt₂ * h φ)
    rw [abs_mul, abs_mul, abs_of_nonneg hwt₁, abs_of_nonneg hwt₂] at htri
    change |wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ| ≤ M
    nlinarith
  -- Continuity of `H` at EVERY `z ≠ 0` (including across the branch cut `φ = θ₀ + 2π`!).
  have hH_cont : ContinuousOn H ({(0 : ℂ)}ᶜ) := by
    intro z₀ hz₀
    have hz₀_ne : z₀ ≠ 0 := hz₀
    set w₀ : ℂ := -(z₀ * Complex.exp (-(θ₀ : ℂ) * I))
    by_cases hslit : w₀ ∈ Complex.slitPlane
    · -- Off the seam ray: `sphereSpiralSepAngle` is continuous at `z₀`!
      have hφ_c : ContinuousAt (sphereSpiralSepAngle θ₀) z₀ := by
        have h1 : ContinuousAt (fun z => -(z * Complex.exp (-(θ₀ : ℂ) * I))) z₀ :=
          (continuous_id.mul continuous_const).neg.continuousAt
        have h2 : ContinuousAt Complex.arg w₀ := Complex.continuousAt_arg hslit
        exact (continuousAt_const.add (h2.comp (f := fun z => -(z * Complex.exp (-(θ₀ : ℂ) * I))) h1)).add
          continuousAt_const
      obtain ⟨hφ_mem, _⟩ := sphereSpiralSepAngle_props (θ₀ := θ₀) hz₀_ne
      have hφ_lt : sphereSpiralSepAngle θ₀ z₀ < θ₀ + 2 * Real.pi := by
        rcases lt_or_eq_of_le hφ_mem.2 with hlt | heq
        · exact hlt
        · exfalso
          have harg : Complex.arg w₀ = Real.pi := by
            dsimp [sphereSpiralSepAngle, w₀] at heq ⊢; linarith
          have ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp harg
          exact (Complex.mem_slitPlane_iff_not_le_zero.mp hslit) ⟨hre.le, him⟩
      have hsub_open : Ioo θ₀ (θ₀ + 2 * Real.pi) ⊆ Icc θ_a θ_b := fun θ hθ =>
        hsub2 ⟨hθ.1.le, by linarith [hθ.2]⟩
      have hsub_open2 : Ioo (θ₀ + 2 * Real.pi) (θ₀ + 4 * Real.pi) ⊆ Icc θ_a θ_b := fun θ hθ =>
        hsub2 ⟨by linarith [hθ.1], hθ.2.le⟩
      have hh1 : ContinuousAt h (sphereSpiralSepAngle θ₀ z₀ + 2 * Real.pi) :=
        hh_cont.continuousAt (Filter.mem_of_superset
          (isOpen_Ioo.mem_nhds ⟨by linarith [hφ_mem.1], by linarith [hφ_lt]⟩) hsub_open2)
      have hh2 : ContinuousAt h (sphereSpiralSepAngle θ₀ z₀) :=
        hh_cont.continuousAt (Filter.mem_of_superset
          (isOpen_Ioo.mem_nhds ⟨hφ_mem.1, hφ_lt⟩) hsub_open)
      have hfull : ContinuousAt H z₀ :=
        (((continuousAt_const.sub hφ_c).div_const _).mul
          (hh1.comp (f := fun z => sphereSpiralSepAngle θ₀ z + 2 * Real.pi) (hφ_c.add continuousAt_const))).add
          (((hφ_c.sub continuousAt_const).div_const _).mul (hh2.comp hφ_c))
      exact hfull.continuousWithinAt
    · -- On the seam ray `w₀ ∈ (-∞, 0)`: `H z₀ = h (θ₀ + 2π)`, and both sides approach `h (θ₀ + 2π)`!
      have hw₀_ne : w₀ ≠ 0 := by
        dsimp [w₀]; exact neg_ne_zero.mpr (mul_ne_zero hz₀_ne (Complex.exp_ne_zero _))
      have hw₀_neg : w₀.re < 0 ∧ w₀.im = 0 := by
        have h1 := Complex.mem_slitPlane_iff_not_le_zero.not.mp hslit
        push Not at h1
        exact ⟨lt_of_le_of_ne h1.1 (fun hre0 => hw₀_ne (Complex.ext hre0 h1.2)), h1.2⟩
      have harg_w₀ : Complex.arg w₀ = Real.pi := Complex.arg_eq_pi_iff.mpr hw₀_neg
      have hφ_z₀ : sphereSpiralSepAngle θ₀ z₀ = θ₀ + 2 * Real.pi := by
        dsimp [sphereSpiralSepAngle, w₀]; rw [harg_w₀]; ring
      have hHz₀ : H z₀ = h (θ₀ + 2 * Real.pi) := by
        dsimp [H]; rw [hφ_z₀]
        have h0 : (θ₀ + 2 * Real.pi - (θ₀ + 2 * Real.pi)) / (2 * Real.pi) = 0 := by simp
        have h1 : (θ₀ + 2 * Real.pi - θ₀) / (2 * Real.pi) = 1 := by field_simp [hpi.ne']; ring
        rw [h0, h1]; ring
      -- Prove `ContinuousWithinAt H ({0}ᶜ) z₀` directly by `ε-δ` using `ContinuousAt h (θ₀ + 2π)`.
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hh_c : ContinuousAt h (θ₀ + 2 * Real.pi) :=
        hh_cont.continuousAt (Filter.mem_of_superset
          (isOpen_Ioo.mem_nhds ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩)
          (fun θ hθ => ⟨hθ.1.le, hθ.2.le⟩))
      obtain ⟨δ_h, hδh_pos, hδh⟩ := Metric.continuousAt_iff.mp hh_c (ε / 2) (half_pos hε)
      set δ_ang : ℝ := min (Real.pi / 2) (min δ_h (ε * Real.pi / (2 * (M + 1))))
      have hδang_pos : 0 < δ_ang :=
        lt_min (by positivity) (lt_min hδh_pos (div_pos (by positivity) (by positivity)))
      -- Near `z₀`, `z * exp(-θ₀ I) = -w₀` lies in `slitPlane` (positive real axis!), so `arg(z * exp(-θ₀ I))` is continuous!
      have hpos_re : 0 < (z₀ * Complex.exp (-(θ₀ : ℂ) * I)).re := by
        have : w₀.re = -(z₀ * Complex.exp (-(θ₀ : ℂ) * I)).re := rfl
        linarith [hw₀_neg.1]
      have harg_rot_c : ContinuousAt (fun z => Complex.arg (z * Complex.exp (-(θ₀ : ℂ) * I))) z₀ :=
        (Complex.continuousAt_arg (Or.inl hpos_re)).comp (f := fun z => z * Complex.exp (-(θ₀ : ℂ) * I))
          (continuous_id.mul continuous_const).continuousAt
      have harg_rot0 : Complex.arg (z₀ * Complex.exp (-(θ₀ : ℂ) * I)) = 0 := by
        have him0 : (z₀ * Complex.exp (-(θ₀ : ℂ) * I)).im = 0 := by
          have : w₀.im = -(z₀ * Complex.exp (-(θ₀ : ℂ) * I)).im := rfl
          linarith [hw₀_neg.2]
        have hreal : z₀ * Complex.exp (-(θ₀ : ℂ) * I) = ((z₀ * Complex.exp (-(θ₀ : ℂ) * I)).re : ℂ) :=
          Complex.ext rfl (by rw [Complex.ofReal_im]; exact him0)
        rw [hreal, Complex.arg_ofReal_of_nonneg hpos_re.le]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp harg_rot_c δ_ang hδang_pos
      refine ⟨δ, hδ_pos, fun z hz hzd => ?_⟩
      have hψ_small : |Complex.arg (z * Complex.exp (-(θ₀ : ℂ) * I))| < δ_ang := by
        have := hδ hzd; rwa [harg_rot0, Real.dist_eq, sub_zero] at this
      set ψ : ℝ := Complex.arg (z * Complex.exp (-(θ₀ : ℂ) * I))
      set φ : ℝ := sphereSpiralSepAngle θ₀ z
      have hψ_lt_pi2 : |ψ| < Real.pi / 2 := hψ_small.trans_le (min_le_left _ _)
      have hz_ne : z ≠ 0 := hz
      obtain ⟨hφ_mem, hφ_exp⟩ := sphereSpiralSepAngle_props (θ₀ := θ₀) hz_ne
      -- Relate `φ` and `ψ`: `exp(φ * I) = exp((θ₀ + ψ) * I)`!
      have hexp_rel : Complex.exp ((φ : ℂ) * I) = Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * I) := by
        have hrot_norm : ‖z * Complex.exp (-(θ₀ : ℂ) * I)‖ = ‖z‖ := by
          rw [norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hpol := Complex.norm_mul_exp_arg_mul_I (z * Complex.exp (-(θ₀ : ℂ) * I))
        rw [hrot_norm] at hpol
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * I) := by
          have := congrArg (· * Complex.exp ((θ₀ : ℂ) * I)) hpol
          dsimp [ψ]
          calc z = (z * Complex.exp (-(θ₀ : ℂ) * I)) * Complex.exp ((θ₀ : ℂ) * I) := by
                  rw [mul_assoc, ← Complex.exp_add]; simp
            _ = ((‖z‖ : ℂ) * Complex.exp ((ψ : ℂ) * I)) * Complex.exp ((θ₀ : ℂ) * I) := this.symm
            _ = (‖z‖ : ℂ) * Complex.exp (((θ₀ + ψ : ℝ) : ℂ) * I) := by
                  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
        exact mul_left_cancel₀ hnorm_ne (hφ_exp.symm.trans hz_eq)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_rel
      have hφ_sub : φ - (θ₀ + ψ) = (k : ℝ) * (2 * Real.pi) := by
        have hceq : ((φ - (θ₀ + ψ) : ℝ) : ℂ) * I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
          rw [Complex.ofReal_sub, sub_mul, hk]; push_cast; ring
        simpa using congrArg Complex.im hceq
      have hk_range : k = 0 ∨ k = 1 := by
        have hlo : -Real.pi / 2 < (k : ℝ) * (2 * Real.pi) := by linarith [hφ_mem.1, (abs_lt.mp hψ_lt_pi2).2]
        have hhi : (k : ℝ) * (2 * Real.pi) < 5 * Real.pi / 2 := by linarith [hφ_mem.2, (abs_lt.mp hψ_lt_pi2).1]
        have hk_ge : -1 < k := by
          have : (-1 : ℝ) < (k : ℝ) := by nlinarith [hpi]
          exact_mod_cast this
        have hk_le : k < 2 := by
          have : (k : ℝ) < 2 := by nlinarith [hpi]
          exact_mod_cast this
        omega
      rw [Real.dist_eq, hHz₀]
      set wt₁ : ℝ := (θ₀ + 2 * Real.pi - φ) / (2 * Real.pi)
      set wt₂ : ℝ := (φ - θ₀) / (2 * Real.pi)
      have hsum : wt₁ + wt₂ = 1 := by dsimp [wt₁, wt₂]; field_simp [hpi.ne']; ring
      have hwt₁_nn : 0 ≤ wt₁ := div_nonneg (by linarith [hφ_mem.2]) (by positivity)
      have hwt₂_nn : 0 ≤ wt₂ := div_nonneg (by linarith [hφ_mem.1]) (by positivity)
      have h1_le : |h (φ + 2 * Real.pi)| ≤ M := hM_ge _ ⟨by linarith [hφ_mem.1], by linarith [hφ_mem.2]⟩
      have h2_le : |h φ| ≤ M := hM_ge _ ⟨hφ_mem.1.le, by linarith [hφ_mem.2]⟩
      have h0_le : |h (θ₀ + 2 * Real.pi)| ≤ M := hM_ge _ ⟨by linarith, by linarith⟩
      rcases hk_range with rfl | rfl
      · -- `k = 0`: `φ = θ₀ + ψ` near `θ₀`, so `φ + 2π` is near `θ₀ + 2π` and `wt₂ = ψ / 2π` is tiny!
        have hφ_eq : φ = θ₀ + ψ := by simp at hφ_sub; linarith only [hφ_sub]
        have hdist_h : |h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi)| < ε / 2 := by
          have hd : dist (φ + 2 * Real.pi) (θ₀ + 2 * Real.pi) < δ_h := by
            rw [Real.dist_eq, show φ + 2 * Real.pi - (θ₀ + 2 * Real.pi) = ψ by linarith only [hφ_eq]]
            exact hψ_small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          simpa only [Real.dist_eq] using hδh hd
        have hM_nn : 0 ≤ M := abs_nonneg _
        have hwt₂_small : wt₂ * (2 * M) < ε / 2 := by
          have hwt₂_lt : wt₂ < ε / (4 * (M + 1)) := by
            have h1 : ψ < ε * Real.pi / (2 * (M + 1)) :=
              (abs_lt.mp (hψ_small.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
            dsimp [wt₂]
            rw [show φ - θ₀ = ψ by linarith only [hφ_eq], div_lt_div_iff₀ (by positivity) (by positivity)]
            have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))).mp h1
            nlinarith only [h2]
          have hmul : wt₂ * (2 * M) < (ε / (4 * (M + 1))) * (2 * (M + 1)) := by
            have hlt1 := mul_lt_mul_of_pos_right hwt₂_lt (by positivity : (0 : ℝ) < 2 * (M + 1))
            have hle1 : wt₂ * (2 * M) ≤ wt₂ * (2 * (M + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith only) hwt₂_nn
            exact lt_of_le_of_lt hle1 hlt1
          have hsimp : (ε / (4 * (M + 1))) * (2 * (M + 1)) = ε / 2 := by
            field_simp [(by positivity : (M + 1 : ℝ) ≠ 0)]; ring
          linarith only [hmul, hsimp]
        have hdecomp : H z - h (θ₀ + 2 * Real.pi) =
            wt₁ * (h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi)) +
              wt₂ * (h φ - h (θ₀ + 2 * Real.pi)) := by
          calc H z - h (θ₀ + 2 * Real.pi)
              = wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ - (wt₁ + wt₂) * h (θ₀ + 2 * Real.pi) := by
                  rw [hsum, one_mul]
            _ = _ := by ring
        rw [hdecomp]
        have ht1 : |wt₁ * (h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi))| ≤ ε / 2 := by
          rw [abs_mul, abs_of_nonneg hwt₁_nn]
          have hwt₁_le1 : wt₁ ≤ 1 := by linarith only [hsum, hwt₂_nn]
          nlinarith only [hwt₁_nn, hwt₁_le1, hdist_h, abs_nonneg (h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi))]
        have ht2 : |wt₂ * (h φ - h (θ₀ + 2 * Real.pi))| < ε / 2 := by
          rw [abs_mul, abs_of_nonneg hwt₂_nn]
          have hdiff_le : |h φ - h (θ₀ + 2 * Real.pi)| ≤ 2 * M :=
            (abs_sub _ _).trans (by linarith only [h2_le, h0_le])
          nlinarith only [hwt₂_nn, hdiff_le, hwt₂_small]
        exact (abs_add_le _ _).trans_lt (by linarith only [ht1, ht2])
      · -- `k = 1`: `φ = θ₀ + 2π + ψ` near `θ₀ + 2π`, so `φ` is near `θ₀ + 2π` and `wt₁ = -ψ / 2π` is tiny!
        have hφ_eq : φ = θ₀ + 2 * Real.pi + ψ := by simp at hφ_sub; linarith only [hφ_sub]
        have hdist_h : |h φ - h (θ₀ + 2 * Real.pi)| < ε / 2 := by
          have hd : dist φ (θ₀ + 2 * Real.pi) < δ_h := by
            rw [Real.dist_eq, show φ - (θ₀ + 2 * Real.pi) = ψ by linarith only [hφ_eq]]
            exact hψ_small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          simpa only [Real.dist_eq] using hδh hd
        have hM_nn : 0 ≤ M := abs_nonneg _
        have hwt₁_small : wt₁ * (2 * M) < ε / 2 := by
          have hwt₁_lt : wt₁ < ε / (4 * (M + 1)) := by
            have h1 : -ψ < ε * Real.pi / (2 * (M + 1)) := by
              have := (abs_lt.mp (hψ_small.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1
              linarith only [this]
            dsimp [wt₁]
            rw [show θ₀ + 2 * Real.pi - φ = -ψ by linarith only [hφ_eq], div_lt_div_iff₀ (by positivity) (by positivity)]
            have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))).mp h1
            nlinarith only [h2]
          have hmul : wt₁ * (2 * M) < (ε / (4 * (M + 1))) * (2 * (M + 1)) := by
            have hlt1 := mul_lt_mul_of_pos_right hwt₁_lt (by positivity : (0 : ℝ) < 2 * (M + 1))
            have hle1 : wt₁ * (2 * M) ≤ wt₁ * (2 * (M + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith only) hwt₁_nn
            exact lt_of_le_of_lt hle1 hlt1
          have hsimp : (ε / (4 * (M + 1))) * (2 * (M + 1)) = ε / 2 := by
            field_simp [(by positivity : (M + 1 : ℝ) ≠ 0)]; ring
          linarith only [hmul, hsimp]
        have hdecomp : H z - h (θ₀ + 2 * Real.pi) =
            wt₁ * (h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi)) +
              wt₂ * (h φ - h (θ₀ + 2 * Real.pi)) := by
          calc H z - h (θ₀ + 2 * Real.pi)
              = wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ - (wt₁ + wt₂) * h (θ₀ + 2 * Real.pi) := by
                  rw [hsum, one_mul]
            _ = _ := by ring
        rw [hdecomp]
        have ht1 : |wt₁ * (h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi))| < ε / 2 := by
          rw [abs_mul, abs_of_nonneg hwt₁_nn]
          have hdiff_le : |h (φ + 2 * Real.pi) - h (θ₀ + 2 * Real.pi)| ≤ 2 * M :=
            (abs_sub _ _).trans (by linarith only [h1_le, h0_le])
          nlinarith only [hwt₁_nn, hdiff_le, hwt₁_small]
        have ht2 : |wt₂ * (h φ - h (θ₀ + 2 * Real.pi))| ≤ ε / 2 := by
          rw [abs_mul, abs_of_nonneg hwt₂_nn]
          have hwt₂_le1 : wt₂ ≤ 1 := by linarith only [hsum, hwt₁_nn]
          nlinarith only [hwt₂_nn, hwt₂_le1, hdist_h, abs_nonneg (h φ - h (θ₀ + 2 * Real.pi))]
        exact (abs_add_le _ _).trans_lt (by linarith only [ht1, ht2])
  -- Step 3: Split `Icc 0 1` by open sets `Above` and `Below` on `S²_t`!
  let πc : ℝ → ℂ := fun s => spatialGraphProjection 0 1 (c s)
  have hπc_cont : ContinuousOn πc (Icc 0 1) :=
    (spatialGraphProjection 0 1).continuous.comp_continuousOn hc_cont
  have hπc_ne_of_abs : ∀ s ∈ Icc (0 : ℝ) 1, |c s 2| < t → πc s ≠ 0 := by
    intro s hs hlt h0
    have h00 : c s 0 = 0 := congrArg Complex.re h0
    have h01 : c s 1 = 0 := congrArg Complex.im h0
    have hsq := hc_sph s hs
    rw [h00, h01] at hsq
    have hsq2 : c s 2 ^ 2 < t ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
    linarith
  let Above : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | R_cut < c s 2 ∨ (|c s 2| < t ∧ H (πc s) < c s 2)}
  let Below : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | c s 2 < -R_cut ∨ (|c s 2| < t ∧ c s 2 < H (πc s))}
  have hAbove_open : ∃ U : Set ℝ, IsOpen U ∧ Above = Icc 0 1 ∩ U := by
    have hcs2_c : ContinuousOn (fun s => c s 2) (Icc 0 1) :=
      (continuous_apply (2 : Fin 3)).comp_continuousOn hc_cont
    have h1 : IsOpen ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Above) := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨s, hs⟩ hsA
      rcases hsA.2 with hgt | ⟨hab, hHlt⟩
      · refine ⟨{x : Icc (0 : ℝ) 1 | R_cut < c x.1 2}, fun x hx => ⟨x.2, Or.inl hx⟩, ?_, hgt⟩
        exact isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp hcs2_c)
      · have hne : πc s ≠ 0 := hπc_ne_of_abs s hs hab
        let W : Set (Icc (0 : ℝ) 1) := {x | |c x.1 2| < t ∧ πc x.1 ≠ 0 ∧ H (πc x.1) < c x.1 2}
        have hW_sub : W ⊆ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Above :=
          fun x hx => ⟨x.2, Or.inr ⟨hx.1, hx.2.2⟩⟩
        have hπ_r : Continuous (fun x : Icc (0 : ℝ) 1 => πc x.1) :=
          continuousOn_iff_continuous_domRestrict.mp hπc_cont
        have hc2_r : Continuous (fun x : Icc (0 : ℝ) 1 => c x.1 2) :=
          continuousOn_iff_continuous_domRestrict.mp hcs2_c
        have hW_open : IsOpen W := by
          let W0 : Set (Icc (0 : ℝ) 1) := {x | |c x.1 2| < t ∧ πc x.1 ≠ 0}
          have hW0_open : IsOpen W0 :=
            (isOpen_Iio.preimage hc2_r.abs).inter (isOpen_ne.preimage hπ_r)
          have hW_eq : W = {x : Icc (0 : ℝ) 1 | x ∈ W0 ∧ H (πc x.1) < c x.1 2} := by
            ext x; simp [W, W0, and_assoc]
          rw [hW_eq, isOpen_iff_forall_mem_open]
          rintro x ⟨hxW0, hxH⟩
          have hH_at : ContinuousAt (fun y : Icc (0 : ℝ) 1 => H (πc y.1)) x :=
            (hH_cont.continuousAt (isOpen_compl_singleton.mem_nhds hxW0.2)).comp (f := fun y : Icc (0 : ℝ) 1 => πc y.1)
              hπ_r.continuousAt
          have hsub_at : ContinuousAt (fun y : Icc (0 : ℝ) 1 => c y.1 2 - H (πc y.1)) x :=
            hc2_r.continuousAt.sub hH_at
          obtain ⟨V, hV_sub, hV_open, hxV⟩ :=
            _root_.mem_nhds_iff.mp (Filter.inter_mem (hW0_open.mem_nhds hxW0)
              (hsub_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hxH))))
          exact ⟨V, fun y hy => ⟨(hV_sub hy).1, sub_pos.mp (hV_sub hy).2⟩, hV_open, hxV⟩
        exact ⟨W, hW_sub, hW_open, ⟨hab, hne, hHlt⟩⟩
    obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp h1
    refine ⟨U, hU_open, ?_⟩
    ext s; constructor
    · intro hs; exact ⟨hs.1, show (⟨s, hs.1⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' U by rw [hU_pre]; exact hs⟩
    · rintro ⟨hsI, hsU⟩
      exact show (⟨s, hsI⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' Above by rw [← hU_pre]; exact hsU
  have hBelow_open : ∃ U : Set ℝ, IsOpen U ∧ Below = Icc 0 1 ∩ U := by
    have hcs2_c : ContinuousOn (fun s => c s 2) (Icc 0 1) :=
      (continuous_apply (2 : Fin 3)).comp_continuousOn hc_cont
    have h1 : IsOpen ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Below) := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨s, hs⟩ hsB
      rcases hsB.2 with hlt | ⟨hab, hHgt⟩
      · refine ⟨{x : Icc (0 : ℝ) 1 | c x.1 2 < -R_cut}, fun x hx => ⟨x.2, Or.inl hx⟩, ?_, hlt⟩
        exact isOpen_Iio.preimage (continuousOn_iff_continuous_domRestrict.mp hcs2_c)
      · have hne : πc s ≠ 0 := hπc_ne_of_abs s hs hab
        let W : Set (Icc (0 : ℝ) 1) := {x | |c x.1 2| < t ∧ πc x.1 ≠ 0 ∧ c x.1 2 < H (πc x.1)}
        have hW_sub : W ⊆ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Below :=
          fun x hx => ⟨x.2, Or.inr ⟨hx.1, hx.2.2⟩⟩
        have hπ_r : Continuous (fun x : Icc (0 : ℝ) 1 => πc x.1) :=
          continuousOn_iff_continuous_domRestrict.mp hπc_cont
        have hc2_r : Continuous (fun x : Icc (0 : ℝ) 1 => c x.1 2) :=
          continuousOn_iff_continuous_domRestrict.mp hcs2_c
        have hW_open : IsOpen W := by
          let W0 : Set (Icc (0 : ℝ) 1) := {x | |c x.1 2| < t ∧ πc x.1 ≠ 0}
          have hW0_open : IsOpen W0 :=
            (isOpen_Iio.preimage hc2_r.abs).inter (isOpen_ne.preimage hπ_r)
          have hW_eq : W = {x : Icc (0 : ℝ) 1 | x ∈ W0 ∧ c x.1 2 < H (πc x.1)} := by
            ext x; simp [W, W0, and_assoc]
          rw [hW_eq, isOpen_iff_forall_mem_open]
          rintro x ⟨hxW0, hxH⟩
          have hH_at : ContinuousAt (fun y : Icc (0 : ℝ) 1 => H (πc y.1)) x :=
            (hH_cont.continuousAt (isOpen_compl_singleton.mem_nhds hxW0.2)).comp (f := fun y : Icc (0 : ℝ) 1 => πc y.1)
              hπ_r.continuousAt
          have hsub_at : ContinuousAt (fun y : Icc (0 : ℝ) 1 => H (πc y.1) - c y.1 2) x :=
            hH_at.sub hc2_r.continuousAt
          obtain ⟨V, hV_sub, hV_open, hxV⟩ :=
            _root_.mem_nhds_iff.mp (Filter.inter_mem (hW0_open.mem_nhds hxW0)
              (hsub_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hxH))))
          exact ⟨V, fun y hy => ⟨(hV_sub hy).1, sub_pos.mp (hV_sub hy).2⟩, hV_open, hxV⟩
        exact ⟨W, hW_sub, hW_open, ⟨hab, hne, hHgt⟩⟩
    obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp h1
    refine ⟨U, hU_open, ?_⟩
    ext s; constructor
    · intro hs; exact ⟨hs.1, show (⟨s, hs.1⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' U by rw [hU_pre]; exact hs⟩
    · rintro ⟨hsI, hsU⟩
      exact show (⟨s, hsI⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' Below by rw [← hU_pre]; exact hsU
  -- `Above` and `Below` are disjoint!
  have hDisj_AB : Disjoint Above Below := by
    rw [Set.disjoint_left]
    intro s hsA hsB
    have hM_lt_Rc := hM_lt_Rcut
    rcases hsA.2 with h1 | ⟨hab1, hH1⟩ <;> rcases hsB.2 with h2 | ⟨hab2, hH2⟩
    · linarith [abs_nonneg (h θ_max)]
    · have := (abs_le.mp (hH_bound (πc s) (hπc_ne_of_abs s hsA.1 hab2))).2; linarith
    · have := (abs_le.mp (hH_bound (πc s) (hπc_ne_of_abs s hsA.1 hab1))).1; linarith
    · linarith
  -- Endpoint `0 ∈ Above` and `1 ∈ Below`!
  have h0_Above : (0 : ℝ) ∈ Above := by
    refine ⟨left_mem_Icc.mpr zero_le_one, Or.inr ⟨?_, ?_⟩⟩
    · have hsq := hsph_α θ_a (left_mem_Icc.mpr (by linarith))
      have hrp := hr_pos θ_a (left_mem_Icc.mpr (by linarith))
      have h2 : c 0 2 = h θ_a := by rw [hc0]; rfl
      rw [h2]; have hsq2 : h θ_a ^ 2 < t ^ 2 := by nlinarith only [hsq, hrp]
      nlinarith only [hsq2, ht, sq_abs (h θ_a), abs_nonneg (h θ_a)]
    · have hπ0 : πc 0 = (r θ_a : ℂ) * Complex.exp ((θ_a : ℂ) * I) := by
        dsimp [πc]; rw [hc0, spatialGraphProjection_otherHalfBandMap]
      have hr0 := hr_pos θ_a (left_mem_Icc.mpr (by linarith))
      have hne0 : πc 0 ≠ 0 := by rw [hπ0]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
      obtain ⟨hφ0_mem, hφ0_exp⟩ := sphereSpiralSepAngle_props (θ₀ := θ₀) hne0
      have hnorm0 : ‖πc 0‖ = r θ_a := by
        rw [hπ0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp0 : Complex.exp ((sphereSpiralSepAngle θ₀ (πc 0) : ℂ) * I) = Complex.exp ((θ_a : ℂ) * I) := by
        rw [hnorm0] at hφ0_exp
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') (hφ0_exp.symm.trans hπ0)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
      have hsub : sphereSpiralSepAngle θ₀ (πc 0) - θ_a = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im (show ((sphereSpiralSepAngle θ₀ (πc 0) - θ_a : ℝ) : ℂ) * I =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; linear_combination hk)
        simpa using him
      have hk_eq : k = 2 := by
        have hlo : 2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀] at hφ0_mem; linarith [hφ0_mem.1]
        have hhi : (k : ℝ) * (2 * Real.pi) ≤ 4 * Real.pi := by dsimp [θ₀] at hφ0_mem; linarith [hφ0_mem.2]
        have h1 : (1 : ℤ) < k := by
          have : (1 : ℝ) < (k : ℝ) := by nlinarith only [hlo, hpi]
          exact_mod_cast this
        have h2 : k ≤ 2 := by
          have : (k : ℝ) ≤ 2 := by nlinarith only [hhi, hpi]
          exact_mod_cast this
        omega
      have hφ0_val : sphereSpiralSepAngle θ₀ (πc 0) = θ₀ + 2 * Real.pi := by
        subst hk_eq; simp at hsub; dsimp [θ₀]; linarith
      have hH0 : H (πc 0) = h (θ₀ + 2 * Real.pi) := by
        dsimp [H]; rw [hφ0_val]
        have hz : (θ₀ + 2 * Real.pi - (θ₀ + 2 * Real.pi)) / (2 * Real.pi) = 0 := by simp
        have ho : (θ₀ + 2 * Real.pi - θ₀) / (2 * Real.pi) = 1 := by field_simp [hpi.ne']; ring
        rw [hz, ho]; ring
      rw [hH0]; change h (θ₀ + 2 * Real.pi) < c 0 2
      rw [show c 0 2 = h θ_a by rw [hc0]; rfl]
      have hlt2 := hdecrN 2 θ_a le_rfl (by push_cast; linarith)
      rcases hlt2 with h0 | hlt
      · omega
      · have heq : θ₀ + 2 * Real.pi = θ_a + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
        rwa [heq]
  have h1_Below : (1 : ℝ) ∈ Below := by
    refine ⟨right_mem_Icc.mpr zero_le_one, Or.inr ⟨?_, ?_⟩⟩
    · have hsq := hsph_α θ_b (right_mem_Icc.mpr (by linarith))
      have hrp := hr_pos θ_b (right_mem_Icc.mpr (by linarith))
      have h2 : c 1 2 = h θ_b := by rw [hc1]; rfl
      rw [h2]; have hsq2 : h θ_b ^ 2 < t ^ 2 := by nlinarith only [hsq, hrp]
      nlinarith only [hsq2, ht, sq_abs (h θ_b), abs_nonneg (h θ_b)]
    · have hπ1 : πc 1 = (r θ_b : ℂ) * Complex.exp ((θ_b : ℂ) * I) := by
        dsimp [πc]; rw [hc1, spatialGraphProjection_otherHalfBandMap]
      have hr1 := hr_pos θ_b (right_mem_Icc.mpr (by linarith))
      have hne1 : πc 1 ≠ 0 := by rw [hπ1]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr1.ne') (Complex.exp_ne_zero _)
      obtain ⟨hφ1_mem, hφ1_exp⟩ := sphereSpiralSepAngle_props (θ₀ := θ₀) hne1
      set φ₁ := sphereSpiralSepAngle θ₀ (πc 1)
      have hnorm1 : ‖πc 1‖ = r θ_b := by
        rw [hπ1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp1 : Complex.exp ((θ_b : ℂ) * I) = Complex.exp ((φ₁ : ℂ) * I) := by
        rw [hnorm1] at hφ1_exp
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr1.ne') (hπ1.symm.trans hφ1_exp)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp1
      have hsub : θ_b - φ₁ = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im (show ((θ_b - φ₁ : ℝ) : ℂ) * I =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; linear_combination hk)
        simpa using him
      have hk_pos : 1 ≤ k := by
        have hlo : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀] at hφ1_mem; linarith [hφ1_mem.2]
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by nlinarith only [hlo, hpi]
        exact_mod_cast h1
      rw [show c 1 2 = h θ_b by rw [hc1]; rfl]
      by_cases hk1 : k = 1
      · -- `k = 1`: `θ_b = φ₁ + 2π`, so `φ₁ = θ₀ + 2π` and `H(πc 1) = h(θ₀ + 2π) = h φ₁ > h(φ₁ + 2π) = h θ_b`!
        have hθb_eq : θ_b = φ₁ + 2 * Real.pi := by subst hk1; simp at hsub; linarith
        have hφ1_eq : φ₁ = θ₀ + 2 * Real.pi := by dsimp [θ₀] at hφ1_mem ⊢; linarith [hφ1_mem.2]
        have hH1 : H (πc 1) = h φ₁ := by
          dsimp [H]; rw [show sphereSpiralSepAngle θ₀ (πc 1) = φ₁ from rfl, hφ1_eq]
          have hz : (θ₀ + 2 * Real.pi - (θ₀ + 2 * Real.pi)) / (2 * Real.pi) = 0 := by simp
          have ho : (θ₀ + 2 * Real.pi - θ₀) / (2 * Real.pi) = 1 := by field_simp [hpi.ne']; ring
          rw [hz, ho]; ring
        rw [hH1, hθb_eq]
        exact hdecr φ₁ ⟨by dsimp [θ₀] at hφ1_mem; linarith [hφ1_mem.1], by linarith⟩
      · -- `k ≥ 2`: `θ_b = (φ₁ + 2π) + (k - 1) * 2π`, so `h θ_b < h (φ₁ + 2π) ≤ H (πc 1)`!
        have hlt_φ₁ : h θ_b < h (φ₁ + 2 * Real.pi) := by
          let n : ℕ := (k - 1).toNat
          have hn_pos : 0 < n := by omega
          have hn_eq : (n : ℝ) = (k : ℝ) - 1 := by
            have : (n : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          have hθb_eq : θ_b = (φ₁ + 2 * Real.pi) + (n : ℝ) * (2 * Real.pi) := by rw [hn_eq]; linarith
          rw [hθb_eq]
          rcases hdecrN n (φ₁ + 2 * Real.pi) (by dsimp [θ₀] at hφ1_mem; linarith [hφ1_mem.1]) (by linarith) with h0 | hlt
          · omega
          · exact hlt
        have hφ₁_le_H : h (φ₁ + 2 * Real.pi) ≤ H (πc 1) := by
          have hstep := hdecr φ₁ ⟨by dsimp [θ₀] at hφ1_mem; linarith [hφ1_mem.1],
            by dsimp [θ₀] at hφ1_mem; linarith [hφ1_mem.2]⟩
          set wt₁ : ℝ := (θ₀ + 2 * Real.pi - φ₁) / (2 * Real.pi)
          set wt₂ : ℝ := (φ₁ - θ₀) / (2 * Real.pi)
          have hwt₂ : 0 ≤ wt₂ := div_nonneg (by linarith [hφ1_mem.1]) (by positivity)
          have hsum : wt₁ + wt₂ = 1 := by dsimp [wt₁, wt₂]; field_simp [hpi.ne']; ring
          change h (φ₁ + 2 * Real.pi) ≤ wt₁ * h (φ₁ + 2 * Real.pi) + wt₂ * h φ₁
          have hdiff : wt₁ * h (φ₁ + 2 * Real.pi) + wt₂ * h φ₁ - h (φ₁ + 2 * Real.pi) =
              wt₂ * (h φ₁ - h (φ₁ + 2 * Real.pi)) := by
            rw [show wt₁ = 1 - wt₂ by linarith only [hsum]]; ring
          have hnn : 0 ≤ wt₂ * (h φ₁ - h (φ₁ + 2 * Real.pi)) :=
            mul_nonneg hwt₂ (sub_nonneg.mpr hstep.le)
          linarith only [hdiff, hnn]
        exact hlt_φ₁.trans_le hφ₁_le_H
  -- Step 4: Connectedness of `Icc 0 1` yields `s_* ∈ Ioo 0 1` outside `Above ∪ Below`!
  obtain ⟨U_A, hUA_open, hUA_eq⟩ := hAbove_open
  obtain ⟨U_B, hUB_open, hUB_eq⟩ := hBelow_open
  have hnot_cov : ¬ Icc (0 : ℝ) 1 ⊆ U_A ∪ U_B := by
    intro hcov
    have hA_ne : (Icc (0 : ℝ) 1 ∩ U_A).Nonempty := ⟨0, hUA_eq ▸ h0_Above⟩
    have hB_ne : (Icc (0 : ℝ) 1 ∩ U_B).Nonempty := ⟨1, hUB_eq ▸ h1_Below⟩
    obtain ⟨s, hsI, hsA, hsB⟩ := isPreconnected_Icc U_A U_B hUA_open hUB_open hcov hA_ne hB_ne
    have hsA' : s ∈ Above := by rw [hUA_eq]; exact ⟨hsI, hsA⟩
    have hsB' : s ∈ Below := by rw [hUB_eq]; exact ⟨hsI, hsB⟩
    exact Set.disjoint_left.mp hDisj_AB hsA' hsB'
  rw [Set.not_subset] at hnot_cov
  obtain ⟨s, hsI, hs_not⟩ := hnot_cov
  have hs_notA : s ∉ Above := fun h => hs_not (Or.inl (hUA_eq ▸ h).2)
  have hs_notB : s ∉ Below := fun h => hs_not (Or.inr (hUB_eq ▸ h).2)
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hsI.1 fun h0 => hs_notA (h0 ▸ h0_Above),
      lt_of_le_of_ne hsI.2 fun h1 => hs_notB (h1.symm ▸ h1_Below)⟩
  have habs_le : |c s 2| ≤ R_cut := by
    rw [abs_le]
    exact ⟨not_lt.mp fun h => hs_notB ⟨hsI, Or.inl h⟩, not_lt.mp fun h => hs_notA ⟨hsI, Or.inl h⟩⟩
  have habs_lt : |c s 2| < t := habs_le.trans_lt hRcut_lt_t
  have hπ_ne : πc s ≠ 0 := hπc_ne_of_abs s hsI habs_lt
  have hcs2_eq : c s 2 = H (πc s) :=
    le_antisymm (not_lt.mp fun h => hs_notA ⟨hsI, Or.inr ⟨habs_lt, h⟩⟩)
      (not_lt.mp fun h => hs_notB ⟨hsI, Or.inr ⟨habs_lt, h⟩⟩)
  obtain ⟨hφ_mem, hφ_exp⟩ := sphereSpiralSepAngle_props (θ₀ := θ₀) hπ_ne
  set φ := sphereSpiralSepAngle θ₀ (πc s)
  have hφ_lt : φ < θ₀ + 2 * Real.pi := by
    rcases lt_or_eq_of_le hφ_mem.2 with hlt | heq
    · exact hlt
    · exfalso
      -- On the seam ray `φ = θ₀ + 2π`: `c s 2 = H(πc s) = h (θ₀ + 2π)` and `c s = α₁ (θ₀ + 2π)`, contradicting `havoid`!
      have hH_val : H (πc s) = h (θ₀ + 2 * Real.pi) := by
        dsimp [H]; rw [show sphereSpiralSepAngle θ₀ (πc s) = θ₀ + 2 * Real.pi from heq]
        have hz : (θ₀ + 2 * Real.pi - (θ₀ + 2 * Real.pi)) / (2 * Real.pi) = 0 := by simp
        have ho : (θ₀ + 2 * Real.pi - θ₀) / (2 * Real.pi) = 1 := by field_simp [hpi.ne']; ring
        rw [hz, ho]; ring
      have h2_eq : c s 2 = h (θ₀ + 2 * Real.pi) := hcs2_eq.trans hH_val
      have hθ_in : θ₀ + 2 * Real.pi ∈ Icc θ_a θ_b := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
      have hnorm_sq : ‖πc s‖ ^ 2 = r (θ₀ + 2 * Real.pi) ^ 2 := by
        have h1 : ‖πc s‖ ^ 2 = c s 0 ^ 2 + c s 1 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          change c s 0 * c s 0 + c s 1 * c s 1 = _
          ring
        have h2 := hc_sph s hsI
        have h3 := hsph_α (θ₀ + 2 * Real.pi) hθ_in
        rw [h2_eq] at h2; linarith
      have hnorm_eq : ‖πc s‖ = r (θ₀ + 2 * Real.pi) := by
        nlinarith only [hnorm_sq, norm_nonneg (πc s), hr_pos (θ₀ + 2 * Real.pi) hθ_in]
      have hcs_eq : c s = otherHalfBandMap (r (θ₀ + 2 * Real.pi), θ₀ + 2 * Real.pi, h (θ₀ + 2 * Real.pi)) := by
        rw [heq, hnorm_eq] at hφ_exp
        ext j; fin_cases j
        · have hre := congrArg Complex.re hφ_exp
          have hre0 : (πc s).re = c s 0 := by
            change (Complex.equivRealProdCLM.symm (c s 0, c s 1)).re = c s 0
            simp [Complex.equivRealProdCLM_symm_apply]
          rw [hre0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre
          change c s 0 = r (θ₀ + 2 * Real.pi) * Real.cos (θ₀ + 2 * Real.pi)
          linarith only [hre]
        · have him := congrArg Complex.im hφ_exp
          have him0 : (πc s).im = c s 1 := by
            change (Complex.equivRealProdCLM.symm (c s 0, c s 1)).im = c s 1
            simp [Complex.equivRealProdCLM_symm_apply]
          rw [him0, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at him
          change c s 1 = r (θ₀ + 2 * Real.pi) * Real.sin (θ₀ + 2 * Real.pi)
          linarith only [him]
        · exact h2_eq
      exact havoid s hs_Ioo (θ₀ + 2 * Real.pi) hθ_in hcs_eq
  -- Strictly inside `(θ₀, θ₀ + 2π)`: `H` is a strict convex combination of `h (φ + 2π) < h φ`!
  have hstep := hdecr φ ⟨by dsimp [θ₀] at hφ_mem; linarith [hφ_mem.1],
    by dsimp [θ₀] at hφ_lt; linarith⟩
  set wt₁ : ℝ := (θ₀ + 2 * Real.pi - φ) / (2 * Real.pi)
  set wt₂ : ℝ := (φ - θ₀) / (2 * Real.pi)
  have hwt₁_pos : 0 < wt₁ := div_pos (by linarith) (by positivity)
  have hwt₂_pos : 0 < wt₂ := div_pos (by linarith [hφ_mem.1]) (by positivity)
  have hsum : wt₁ + wt₂ = 1 := by dsimp [wt₁, wt₂]; field_simp [hpi.ne']; ring
  have hlo : h (φ + 2 * Real.pi) < c s 2 := by
    rw [hcs2_eq]; change h (φ + 2 * Real.pi) < wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ
    have hdiff : wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ - h (φ + 2 * Real.pi) =
        wt₂ * (h φ - h (φ + 2 * Real.pi)) := by
      rw [show wt₁ = 1 - wt₂ by linarith only [hsum]]; ring
    have hpos : 0 < wt₂ * (h φ - h (φ + 2 * Real.pi)) := mul_pos hwt₂_pos (sub_pos.mpr hstep)
    linarith only [hdiff, hpos]
  have hhi : c s 2 < h φ := by
    rw [hcs2_eq]; change wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ < h φ
    have hdiff : h φ - (wt₁ * h (φ + 2 * Real.pi) + wt₂ * h φ) =
        wt₁ * (h φ - h (φ + 2 * Real.pi)) := by
      rw [show wt₂ = 1 - wt₁ by linarith only [hsum]]; ring
    have hpos : 0 < wt₁ * (h φ - h (φ + 2 * Real.pi)) := mul_pos hwt₁_pos (sub_pos.mpr hstep)
    linarith only [hdiff, hpos]
  exact ⟨s, hs_Ioo, φ, ⟨hφ_mem.1, by dsimp [θ₀] at hφ_lt; linarith⟩, norm_pos_iff.mpr hπ_ne, hφ_exp, hlo, hhi⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_circle_complementary_arc
#print axioms TwoAxisHelicoid.thinSlab_sphere_spiral_separator_hit
