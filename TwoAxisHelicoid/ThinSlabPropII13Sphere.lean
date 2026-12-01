import TwoAxisHelicoid.PStarTopology
import TwoAxisHelicoid.ThinSlabPropII13SphereSep

/-!
# Track 2 Foundation 1b: 2-Sphere Spiral-Corridor Theorem (`E₁ ∩ Y '' V` Nonempty & `near_center₂`)

Combines `TwoAxisHelicoid.ThinSlabPropII13SphereSep` with `PStarTopology.pstar_T1_generic_ball_components_are_disks`
to prove unconditionally that the generic ball-component frontier hits the inter-sheet band
`otherHalfBandSpace`:

1. `thinSlab_sphere_radial_graph_arc`: generalizes `pstar_T2_radial_graph_ball_intersection` to an
   arbitrary `N`-turn spiral `[r_lo, r_hi] × [θ_a, θ_b]` with `|u| ≤ (15/16) t` and radial slope
   `≤ 1/100`.
2. `thinSlab_disk_frontier_hits_band`: produces a generic transverse radius `t ∈ (t₁, t₂)` and a
   point `q_hit ∈ frontier (connectedComponentIn (V ∩ X⁻¹(ball 0 t)) y_c)` with
   `Y q_hit ∈ otherHalfBandSpace r_lo r_hi θ_a (θ_b - 2π) u`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ## 3. Generalized radial-graph sphere intersection (`rStar`) & band equivalence -/

/-- Generalized `pstar_T2_radial_graph_ball_intersection` on `[r_lo, r_hi] × [θ_a, θ_b]` under
`|u| ≤ (15/16) t` and radial slope `≤ 1/100`: constructs the continuous radial graph `rStar(θ)`,
proves strict vertical monotonicity `u(rStar(θ + 2π), θ + 2π) < u(rStar θ, θ)` on `S²_t`, proves
that sphere-height interleaving implies `otherHalfBandSpace` membership, and proves path-connectivity
of the open ball-intersection strip. -/
theorem thinSlab_sphere_radial_graph_arc {r_lo r_hi θ_a θ_b t : ℝ}
    (hr_lo : 0 < r_lo) (hspan : θ_a + 2 * Real.pi < θ_b)
    (ht_pos : 0 < t) (ht_hi : t < r_hi)
    {u : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn u (Icc r_lo r_hi ×ˢ Icc θ_a θ_b))
    (hdiff : ∀ θ ∈ Icc θ_a θ_b, ∀ ρ ∈ Ioo r_lo r_hi, DifferentiableAt ℝ (fun r => u (r, θ)) ρ)
    (hslope : ∀ θ ∈ Icc θ_a θ_b, ∀ ρ ∈ Ioo r_lo r_hi, |deriv (fun r => u (r, θ)) ρ| ≤ 1 / 100)
    (hsep : ∀ ρ ∈ Icc r_lo r_hi, ∀ θ ∈ Icc θ_a (θ_b - 2 * Real.pi), u (ρ, θ + 2 * Real.pi) < u (ρ, θ))
    (hlow_t : ∀ θ ∈ Icc θ_a θ_b, r_lo ^ 2 + u (r_lo, θ) ^ 2 < t ^ 2)
    (hheight_t : ∀ ρ ∈ Icc r_lo r_hi, ∀ θ ∈ Icc θ_a θ_b, |u (ρ, θ)| ≤ (15 / 16 : ℝ) * t)
    (hcone_lo : ∀ ρ ∈ Icc r_lo r_hi, ∀ θ ∈ Icc θ_a θ_b, |u (ρ, θ)| ≤ 4 * ρ) :
    let Dom := Icc r_lo r_hi ×ˢ Icc θ_a θ_b
    let Strip := {p ∈ Dom | p.1 ^ 2 + u p ^ 2 < t ^ 2}
    ∃ rStar : ℝ → ℝ,
      ContinuousOn rStar (Icc θ_a θ_b) ∧
      (∀ θ ∈ Icc θ_a θ_b, rStar θ ∈ Ioc r_lo t ∧ rStar θ < r_hi ∧
        rStar θ ^ 2 + u (rStar θ, θ) ^ 2 = t ^ 2) ∧
      (∀ θ ∈ Icc θ_a θ_b, ∀ ρ ∈ Icc r_lo r_hi, ρ ^ 2 + u (ρ, θ) ^ 2 < t ^ 2 ↔ ρ < rStar θ) ∧
      (∀ θ ∈ Icc θ_a (θ_b - 2 * Real.pi), u (rStar (θ + 2 * Real.pi), θ + 2 * Real.pi) < u (rStar θ, θ)) ∧
      IsPathConnected Strip ∧
      (∀ (P : Fin 3 → ℝ) (φ : ℝ),
        P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = t ^ 2 →
        φ ∈ Ioo θ_a (θ_b - 2 * Real.pi) →
        0 < ‖spatialGraphProjection 0 1 P‖ →
        spatialGraphProjection 0 1 P = (‖spatialGraphProjection 0 1 P‖ : ℂ) * Complex.exp ((φ : ℂ) * I) →
        u (rStar (φ + 2 * Real.pi), φ + 2 * Real.pi) < P 2 →
        P 2 < u (rStar φ, φ) →
        P ∈ otherHalfBandSpace r_lo r_hi θ_a (θ_b - 2 * Real.pi) u) := by
  intro Dom Strip
  have hr_lt_t : r_lo < t := by
    have h1 := hlow_t θ_a (left_mem_Icc.mpr (by linarith [Real.pi_pos]))
    nlinarith [sq_nonneg (u (r_lo, θ_a))]
  have hr_le : r_lo ≤ r_hi := (hr_lt_t.trans ht_hi).le
  have hθ_le : θ_a ≤ θ_b := by linarith [Real.pi_pos]
  -- Step 1: Strict monotonicity of `ρ ↦ ρ² + u(ρ, θ)²` on `Icc r_lo r_hi`.
  have hslice_cont : ∀ θ ∈ Icc θ_a θ_b, ContinuousOn (fun ρ => u (ρ, θ)) (Icc r_lo r_hi) :=
    fun θ hθ => hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun ρ hρ => ⟨hρ, hθ⟩)
  have hmono : ∀ θ ∈ Icc θ_a θ_b, StrictMonoOn (fun ρ => ρ ^ 2 + u (ρ, θ) ^ 2) (Icc r_lo r_hi) := by
    intro θ hθ
    refine strictMonoOn_of_deriv_pos (convex_Icc r_lo r_hi)
      ((continuousOn_id.pow 2).add ((hslice_cont θ hθ).pow 2)) ?_
    rw [interior_Icc]
    intro ρ hρ
    have hd : HasDerivAt (fun r => r ^ 2 + u (r, θ) ^ 2)
        (2 * ρ + 2 * u (ρ, θ) * deriv (fun r => u (r, θ)) ρ) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
      have h2 : HasDerivAt (fun x : ℝ => u (x, θ) ^ 2) (2 * u (ρ, θ) * deriv (fun r => u (r, θ)) ρ) ρ := by
        have := (hdiff θ hθ ρ hρ).hasDerivAt.fun_pow 2; simpa [mul_assoc] using this
      exact h1.fun_add h2
    rw [hd.deriv]
    have hρp : 0 < ρ := hr_lo.trans hρ.1
    have hprod : |u (ρ, θ) * deriv (fun r => u (r, θ)) ρ| ≤ (4 * ρ) * (1 / 100) := by
      rw [abs_mul]
      exact mul_le_mul (hcone_lo ρ (Ioo_subset_Icc_self hρ) θ hθ) (hslope θ hθ ρ hρ)
        (abs_nonneg _) (by positivity)
    linarith [(abs_le.mp hprod).1]
  -- Step 2: Existence, uniqueness, and continuity of `rStar(θ)`.
  have hhigh : ∀ θ ∈ Icc θ_a θ_b, t ^ 2 < r_hi ^ 2 + u (r_hi, θ) ^ 2 := fun θ _ => by
    nlinarith [sq_nonneg (u (r_hi, θ))]
  have hex : ∀ θ ∈ Icc θ_a θ_b, ∃ r ∈ Icc r_lo r_hi, r ^ 2 + u (r, θ) ^ 2 = t ^ 2 := fun θ hθ =>
    intermediate_value_Icc hr_le ((continuousOn_id.pow 2).add ((hslice_cont θ hθ).pow 2))
      ⟨(hlow_t θ hθ).le, (hhigh θ hθ).le⟩
  let rStar : ℝ → ℝ := fun θ => if hθ : θ ∈ Icc θ_a θ_b then (hex θ hθ).choose else r_lo
  have hrMem : ∀ θ ∈ Icc θ_a θ_b, rStar θ ∈ Icc r_lo r_hi := fun θ hθ => by
    simp only [rStar, hθ, ↓reduceDIte]; exact (hex θ hθ).choose_spec.1
  have hrEq : ∀ θ ∈ Icc θ_a θ_b, rStar θ ^ 2 + u (rStar θ, θ) ^ 2 = t ^ 2 := fun θ hθ => by
    simp only [rStar, hθ, ↓reduceDIte]; exact (hex θ hθ).choose_spec.2
  have hr_ge_quarter : ∀ θ ∈ Icc θ_a θ_b, t / 4 < rStar θ := by
    intro θ hθ
    have hh := hheight_t (rStar θ) (hrMem θ hθ) θ hθ
    have hsq := hrEq θ hθ
    have h1 : u (rStar θ, θ) ^ 2 ≤ ((15 / 16 : ℝ) * t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    nlinarith [hr_lo.trans_le (hrMem θ hθ).1]
  have hrIoc : ∀ θ ∈ Icc θ_a θ_b, rStar θ ∈ Ioc r_lo t ∧ rStar θ < r_hi := by
    intro θ hθ
    have hm := hrMem θ hθ; have heq := hrEq θ hθ
    have hgt_lo : r_lo < rStar θ := lt_of_le_of_ne hm.1 fun h0 => by
      have := hlow_t θ hθ; rw [h0, heq] at this; exact lt_irrefl _ this
    have hlt_t : rStar θ ≤ t := by nlinarith [sq_nonneg (u (rStar θ, θ)), hr_lo.trans hgt_lo]
    exact ⟨⟨hgt_lo, hlt_t⟩, hlt_t.trans_lt ht_hi⟩
  have hlt_iff : ∀ θ ∈ Icc θ_a θ_b, ∀ ρ ∈ Icc r_lo r_hi,
      ρ ^ 2 + u (ρ, θ) ^ 2 < t ^ 2 ↔ ρ < rStar θ := fun θ hθ ρ hρ => by
    rw [← hrEq θ hθ]; exact (hmono θ hθ).lt_iff_lt hρ (hrMem θ hθ)
  -- Continuity of `rStar` on `Icc θ_a θ_b` (identical to `pstar_T2_radial_graph_ball_intersection`).
  have hrCont : ContinuousOn rStar (Icc θ_a θ_b) := by
    intro θ₀ hθ₀
    rw [Metric.continuousWithinAt_iff]; intro δ hδ
    have hm0 := hrMem θ₀ hθ₀
    have hFcont : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ 2 + u p ^ 2) Dom :=
      (continuousOn_fst.pow 2).add (hcont.pow 2)
    let r₁ := max r_lo (rStar θ₀ - δ / 2)
    have hr₁_lt : r₁ < rStar θ₀ := max_lt (hrIoc θ₀ hθ₀).1.1 (by linarith)
    have hr₁_mem : r₁ ∈ Icc r_lo r_hi := ⟨le_max_left _ _, hr₁_lt.le.trans hm0.2⟩
    have hval₁ : r₁ ^ 2 + u (r₁, θ₀) ^ 2 < t ^ 2 := (hlt_iff θ₀ hθ₀ r₁ hr₁_mem).mpr hr₁_lt
    have hcont₁ : ContinuousWithinAt (fun θ => r₁ ^ 2 + u (r₁, θ) ^ 2) (Icc θ_a θ_b) θ₀ :=
      (hFcont (r₁, θ₀) ⟨hr₁_mem, hθ₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun θ hθ => ⟨hr₁_mem, hθ⟩)
    obtain ⟨η₁, hη₁, hnb₁⟩ := Metric.continuousWithinAt_iff.mp hcont₁
      (t ^ 2 - (r₁ ^ 2 + u (r₁, θ₀) ^ 2)) (sub_pos.mpr hval₁)
    let r₂ := min r_hi (rStar θ₀ + δ / 2)
    have hr₂_gt : rStar θ₀ < r₂ := lt_min (hrIoc θ₀ hθ₀).2 (by linarith)
    have hr₂_mem : r₂ ∈ Icc r_lo r_hi := ⟨hm0.1.trans hr₂_gt.le, min_le_left _ _⟩
    have hval₂ : t ^ 2 < r₂ ^ 2 + u (r₂, θ₀) ^ 2 := by
      rw [← hrEq θ₀ hθ₀]; exact hmono θ₀ hθ₀ hm0 hr₂_mem hr₂_gt
    have hcont₂ : ContinuousWithinAt (fun θ => r₂ ^ 2 + u (r₂, θ) ^ 2) (Icc θ_a θ_b) θ₀ :=
      (hFcont (r₂, θ₀) ⟨hr₂_mem, hθ₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun θ hθ => ⟨hr₂_mem, hθ⟩)
    obtain ⟨η₂, hη₂, hnb₂⟩ := Metric.continuousWithinAt_iff.mp hcont₂
      (r₂ ^ 2 + u (r₂, θ₀) ^ 2 - t ^ 2) (sub_pos.mpr hval₂)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun θ hθ hdist => ?_⟩
    have hlt₁ : r₁ ^ 2 + u (r₁, θ) ^ 2 < t ^ 2 := by
      have hd := hnb₁ hθ (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have hgt₂ : t ^ 2 < r₂ ^ 2 + u (r₂, θ) ^ 2 := by
      have hd := hnb₂ hθ (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    have hlow' : r₁ < rStar θ := (hlt_iff θ hθ r₁ hr₁_mem).mp hlt₁
    have hup' : rStar θ < r₂ := by
      by_contra hge; push Not at hge
      have hle := (hmono θ hθ).monotoneOn hr₂_mem (hrMem θ hθ) hge
      rw [hrEq θ hθ] at hle; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right r_lo (rStar θ₀ - δ / 2)],
      by linarith [min_le_right r_hi (rStar θ₀ + δ / 2)]⟩
  -- Radial Lipschitz bound on `u (·, θ)` on `Icc r_lo r_hi`.
  have hrad_lip : ∀ θ ∈ Icc θ_a θ_b, ∀ ρ₁ ∈ Icc r_lo r_hi, ∀ ρ₂ ∈ Icc r_lo r_hi,
      |u (ρ₁, θ) - u (ρ₂, θ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂| := by
    intro θ hθ ρ₁ hρ₁ ρ₂ hρ₂
    have h1 : ∀ a b : ℝ, a ∈ Icc r_lo r_hi → b ∈ Icc r_lo r_hi → a ≤ b →
        |u (b, θ) - u (a, θ)| ≤ (1 / 100 : ℝ) * (b - a) := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun r => u (r, θ)) hlt
          ((hslice_cont θ hθ).mono (Icc_subset_Icc ha.1 hb.2))
          (fun x hx => (hdiff θ hθ x ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩).differentiableWithinAt)
        have hc_in : c ∈ Ioo r_lo r_hi := ⟨ha.1.trans_lt hc.1, lt_of_lt_of_le hc.2 hb.2⟩
        have hbd := hslope θ hθ c hc_in
        rw [hderiv, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hbd
        exact hbd
    rcases le_total ρ₁ ρ₂ with hle | hle
    · rw [abs_sub_comm (u (ρ₁, θ)), abs_sub_comm ρ₁, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1 ρ₁ ρ₂ hρ₁ hρ₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1 ρ₂ ρ₁ hρ₂ hρ₁ hle
  -- Step 3: Strict vertical sheet ordering on `S²_t`: `u(rStar(θ + 2π), θ + 2π) < u(rStar θ, θ)`.
  have hsph_decr : ∀ θ ∈ Icc θ_a (θ_b - 2 * Real.pi),
      u (rStar (θ + 2 * Real.pi), θ + 2 * Real.pi) < u (rStar θ, θ) := by
    intro θ hθ
    have hθ1 : θ ∈ Icc θ_a θ_b := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have hθ2 : θ + 2 * Real.pi ∈ Icc θ_a θ_b := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    set ρ₁ := rStar θ; set ρ₂ := rStar (θ + 2 * Real.pi)
    set h₁ := u (ρ₁, θ); set h₂ := u (ρ₂, θ + 2 * Real.pi)
    by_contra hle; push Not at hle
    have hlip := hrad_lip (θ + 2 * Real.pi) hθ2 ρ₂ (hrMem _ hθ2) ρ₁ (hrMem _ hθ1)
    have hsep1 := hsep ρ₁ (hrMem _ hθ1) θ hθ
    have hdiff_lt : h₂ - h₁ < (1 / 100 : ℝ) * |ρ₂ - ρ₁| := by
      have := (abs_le.mp hlip).2; linarith
    have hsq_diff : (ρ₁ - ρ₂) * (ρ₁ + ρ₂) = (h₂ - h₁) * (h₂ + h₁) := by
      have e1 := hrEq θ hθ1; have e2 := hrEq (θ + 2 * Real.pi) hθ2; nlinarith only [e1, e2]
    have hsum_ρ : t / 2 < ρ₁ + ρ₂ := by linarith only [hr_ge_quarter θ hθ1, hr_ge_quarter (θ + 2 * Real.pi) hθ2]
    have hsum_h : |h₂ + h₁| ≤ 2 * t := by
      have hh1 := hheight_t ρ₁ (hrMem _ hθ1) θ hθ1
      have hh2 := hheight_t ρ₂ (hrMem _ hθ2) (θ + 2 * Real.pi) hθ2
      exact (abs_add_le h₂ h₁).trans (by linarith only [hh1, hh2, ht_pos])
    have habs_eq : |ρ₂ - ρ₁| * (ρ₁ + ρ₂) = (h₂ - h₁) * |h₂ + h₁| := by
      have h1 : |ρ₁ - ρ₂| * |ρ₁ + ρ₂| = |h₂ - h₁| * |h₂ + h₁| := by
        rw [← abs_mul, ← abs_mul, hsq_diff]
      rw [abs_sub_comm ρ₁ ρ₂, abs_of_pos (show 0 < ρ₁ + ρ₂ by linarith only [hsum_ρ, ht_pos]),
        abs_of_nonneg (sub_nonneg.mpr hle)] at h1
      exact h1
    have hρ_le : |ρ₂ - ρ₁| ≤ 4 * (h₂ - h₁) := by
      nlinarith only [habs_eq, hsum_ρ, hsum_h, ht_pos, abs_nonneg (ρ₂ - ρ₁), sub_nonneg.mpr hle]
    linarith only [hdiff_lt, hρ_le, hle]
  -- Step 4: Path-connectivity of `Strip`.
  have hpath : IsPathConnected Strip := by
    refine ⟨(r_lo, θ_a), ⟨⟨left_mem_Icc.mpr hr_le, left_mem_Icc.mpr hθ_le⟩,
        hlow_t θ_a (left_mem_Icc.mpr hθ_le)⟩, fun p hp => ?_⟩
    have hpr : p.1 < rStar p.2 := (hlt_iff p.2 hp.1.2 p.1 hp.1.1).mp hp.2
    have hjoin1 : JoinedIn Strip (r_lo, θ_a) (r_lo, p.2) := by
      refine ⟨⟨⟨fun s => (r_lo, (1 - (s : ℝ)) * θ_a + (s : ℝ) * p.2),
        continuous_const.prodMk (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))⟩, by simp, by simp⟩, fun s => ?_⟩
      have hθs : (1 - (s : ℝ)) * θ_a + (s : ℝ) * p.2 ∈ Icc θ_a θ_b :=
        ⟨by nlinarith [hp.1.2.1, s.2.1, s.2.2], by nlinarith [hp.1.2.2, hθ_le, s.2.1, s.2.2]⟩
      exact ⟨⟨left_mem_Icc.mpr hr_le, hθs⟩, hlow_t _ hθs⟩
    have hjoin2 : JoinedIn Strip (r_lo, p.2) p := by
      refine ⟨⟨⟨fun s => ((1 - (s : ℝ)) * r_lo + (s : ℝ) * p.1, p.2),
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).prodMk continuous_const⟩, by simp, by simp⟩, fun s => ?_⟩
      have hρ_mem : (1 - (s : ℝ)) * r_lo + (s : ℝ) * p.1 ∈ Icc r_lo r_hi :=
        ⟨by nlinarith [hp.1.1.1, s.2.1, s.2.2], by nlinarith [hp.1.1.1, hp.1.1.2, s.2.1, s.2.2]⟩
      have hρ_lt : (1 - (s : ℝ)) * r_lo + (s : ℝ) * p.1 < rStar p.2 := by
        nlinarith [hp.1.1.1, hpr, s.2.1, s.2.2]
      exact ⟨⟨hρ_mem, hp.1.2⟩, (hlt_iff p.2 hp.1.2 _ hρ_mem).mpr hρ_lt⟩
    exact hjoin1.trans hjoin2
  -- Step 5: Sphere-height interleaving implies `otherHalfBandSpace` membership!
  refine ⟨rStar, hrCont, fun θ hθ => ⟨(hrIoc θ hθ).1, (hrIoc θ hθ).2, hrEq θ hθ⟩,
    hlt_iff, hsph_decr, hpath, ?_⟩
  intro P φ hPsph hφ hπ_pos hπ_eq hlo hhi
  set ρ_P : ℝ := ‖spatialGraphProjection 0 1 P‖
  have hφ1 : φ ∈ Icc θ_a θ_b := ⟨hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩
  have hφ2 : φ + 2 * Real.pi ∈ Icc θ_a θ_b := ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  set ρ₁ := rStar φ; set ρ₂ := rStar (φ + 2 * Real.pi)
  set h₁ := u (ρ₁, φ); set h₂ := u (ρ₂, φ + 2 * Real.pi)
  have hρP_sq : ρ_P ^ 2 + P 2 ^ 2 = t ^ 2 := by
    have h1 : ρ_P ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
      dsimp [ρ_P]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection]; ring
    linarith only [h1, hPsph]
  have hP2_abs : |P 2| ≤ (15 / 16 : ℝ) * t := by
    have hh1 := abs_le.mp (hheight_t ρ₁ (hrMem _ hφ1) φ hφ1)
    have hh2 := abs_le.mp (hheight_t ρ₂ (hrMem _ hφ2) (φ + 2 * Real.pi) hφ2)
    rw [abs_le]; exact ⟨by linarith only [hh2.1, hlo], by linarith only [hh1.2, hhi]⟩
  have hρP_gt_quarter : t / 4 < ρ_P := by
    have h1 : P 2 ^ 2 ≤ ((15 / 16 : ℝ) * t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP2_abs 2
    nlinarith only [hρP_sq, h1, hπ_pos, ht_pos]
  have hρP_Ioo : ρ_P ∈ Ioo r_lo r_hi := by
    have hP2_sq_lt : P 2 ^ 2 < max (h₁ ^ 2) (h₂ ^ 2) := by
      by_cases hnn : 0 ≤ P 2
      · exact lt_of_lt_of_le (by nlinarith only [hnn, hhi]) (le_max_left _ _)
      · exact lt_of_lt_of_le (by nlinarith only [hnn, hlo]) (le_max_right _ _)
    have hlo_sq : r_lo ^ 2 < ρ_P ^ 2 := by
      have e1 := hrEq φ hφ1; have e2 := hrEq (φ + 2 * Real.pi) hφ2
      have h1 : r_lo ^ 2 < ρ₁ ^ 2 := by nlinarith only [(hrIoc φ hφ1).1.1, hr_lo]
      have h2 : r_lo ^ 2 < ρ₂ ^ 2 := by nlinarith only [(hrIoc (φ + 2 * Real.pi) hφ2).1.1, hr_lo]
      rcases le_total (h₁ ^ 2) (h₂ ^ 2) with hle | hle
      · rw [max_eq_right hle] at hP2_sq_lt; linarith only [hρP_sq, e2, h2, hP2_sq_lt]
      · rw [max_eq_left hle] at hP2_sq_lt; linarith only [hρP_sq, e1, h1, hP2_sq_lt]
    have hρP_le_t : ρ_P ≤ t := by nlinarith only [hρP_sq, sq_nonneg (P 2), hπ_pos, ht_pos]
    exact ⟨by nlinarith only [hlo_sq, hr_lo, hπ_pos], hρP_le_t.trans_lt ht_hi⟩
  -- Upper bound `P 2 < u (ρ_P, φ)`:
  have hP2_lt : P 2 < u (ρ_P, φ) := by
    by_contra hge; push Not at hge
    have hlip := hrad_lip φ hφ1 ρ₁ (hrMem _ hφ1) ρ_P (Ioo_subset_Icc_self hρP_Ioo)
    have hdiff_le : h₁ - P 2 ≤ (1 / 100 : ℝ) * |ρ₁ - ρ_P| := by
      have := (abs_le.mp hlip).2; linarith only [this, hge]
    have hsq_diff : (ρ_P - ρ₁) * (ρ_P + ρ₁) = (h₁ - P 2) * (h₁ + P 2) := by
      have e1 := hrEq φ hφ1; nlinarith only [e1, hρP_sq]
    have hsum_ρ : t / 2 < ρ_P + ρ₁ := by linarith only [hρP_gt_quarter, hr_ge_quarter φ hφ1]
    have hsum_h : |h₁ + P 2| ≤ 2 * t :=
      (abs_add_le h₁ (P 2)).trans (by linarith only [hheight_t ρ₁ (hrMem _ hφ1) φ hφ1, hP2_abs, ht_pos])
    have habs_eq : |ρ₁ - ρ_P| * (ρ_P + ρ₁) = (h₁ - P 2) * |h₁ + P 2| := by
      have h1 : |ρ_P - ρ₁| * |ρ_P + ρ₁| = |h₁ - P 2| * |h₁ + P 2| := by
        rw [← abs_mul, ← abs_mul, hsq_diff]
      rw [abs_sub_comm ρ_P ρ₁, abs_of_pos (show 0 < ρ_P + ρ₁ by linarith only [hsum_ρ, ht_pos]),
        abs_of_pos (sub_pos.mpr hhi)] at h1
      exact h1
    have hρ_le : |ρ₁ - ρ_P| ≤ 4 * (h₁ - P 2) := by
      nlinarith only [habs_eq, hsum_ρ, hsum_h, ht_pos, abs_nonneg (ρ₁ - ρ_P), sub_pos.mpr hhi]
    linarith only [hdiff_le, hρ_le, hhi]
  -- Lower bound `u (ρ_P, φ + 2π) < P 2`:
  have hP2_gt : u (ρ_P, φ + 2 * Real.pi) < P 2 := by
    by_contra hge; push Not at hge
    have hlip := hrad_lip (φ + 2 * Real.pi) hφ2 ρ_P (Ioo_subset_Icc_self hρP_Ioo) ρ₂ (hrMem _ hφ2)
    have hdiff_le : P 2 - h₂ ≤ (1 / 100 : ℝ) * |ρ_P - ρ₂| := by
      have := (abs_le.mp hlip).2; linarith only [this, hge]
    have hsq_diff : (ρ₂ - ρ_P) * (ρ₂ + ρ_P) = (P 2 - h₂) * (P 2 + h₂) := by
      have e2 := hrEq (φ + 2 * Real.pi) hφ2; nlinarith only [e2, hρP_sq]
    have hsum_ρ : t / 2 < ρ₂ + ρ_P := by linarith only [hρP_gt_quarter, hr_ge_quarter (φ + 2 * Real.pi) hφ2]
    have hsum_h : |P 2 + h₂| ≤ 2 * t :=
      (abs_add_le (P 2) h₂).trans (by linarith only [hheight_t ρ₂ (hrMem _ hφ2) (φ + 2 * Real.pi) hφ2, hP2_abs, ht_pos])
    have habs_eq : |ρ_P - ρ₂| * (ρ₂ + ρ_P) = (P 2 - h₂) * |P 2 + h₂| := by
      have h1 : |ρ₂ - ρ_P| * |ρ₂ + ρ_P| = |P 2 - h₂| * |P 2 + h₂| := by
        rw [← abs_mul, ← abs_mul, hsq_diff]
      rw [abs_sub_comm ρ₂ ρ_P, abs_of_pos (show 0 < ρ₂ + ρ_P by linarith only [hsum_ρ, ht_pos]),
        abs_of_pos (sub_pos.mpr hlo)] at h1
      exact h1
    have hρ_le : |ρ_P - ρ₂| ≤ 4 * (P 2 - h₂) := by
      nlinarith only [habs_eq, hsum_ρ, hsum_h, ht_pos, abs_nonneg (ρ_P - ρ₂), sub_pos.mpr hlo]
    linarith only [hdiff_le, hρ_le, hlo]
  refine ⟨(ρ_P, φ, P 2), ⟨hρP_Ioo, hφ, hP2_gt, hP2_lt⟩, ?_⟩
  ext j; fin_cases j
  · have := congrArg Complex.re hπ_eq
    simpa [otherHalfBandMap, spatialGraphProjection, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] using this.symm
  · have := congrArg Complex.im hπ_eq
    simpa [otherHalfBandMap, spatialGraphProjection, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] using this.symm
  · rfl

/-! ## 4. Main Assembly: Minimal Disk Frontier Hits `otherHalfBandSpace` -/

/-- **2-Sphere Spiral-Corridor Disk Theorem (`hNonempty` & `near_center₂` generator):**
Given an embedded minimal disk `V` (`closedBall 0 1 ≃ₜ closure V`) containing a strictly decreasing
spiral `u` on `Icc r_lo r_hi ×ˢ Icc θ_a θ_b` (`θ_a + 6π ≤ θ_b`) whose inner edge connects into
`connectedComponentIn (V ∩ X⁻¹(ball 0 t₁)) y_c`, there exists a generic radius `t ∈ Ioo t₁ t₂` and
a point `q_hit ∈ frontier (connectedComponentIn (V ∩ X⁻¹(ball 0 t)) y_c)` (hence lying in
`connectedComponentIn (V ∩ X⁻¹(ball 0 t₂)) y_c`) such that
`Y q_hit ∈ otherHalfBandSpace r_lo r_hi θ_a (θ_b - 2π) u`. -/
theorem thinSlab_disk_frontier_hits_band {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0 : ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ V)
    {r_lo r_hi θ_a θ_b t₁ t₂ : ℝ} (hr_lo : 0 < r_lo) (hspan : θ_a + 6 * Real.pi ≤ θ_b)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂_hi : t₂ < r_hi)
    (away : ∀ q ∈ frontier V, t₂ < dist (coordinateToEuclidean (Y q)) 0)
    {u : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn u (Icc r_lo r_hi ×ˢ Icc θ_a θ_b))
    (hdiff : ∀ θ ∈ Icc θ_a θ_b, ∀ ρ ∈ Ioo r_lo r_hi, DifferentiableAt ℝ (fun r => u (r, θ)) ρ)
    (hslope : ∀ θ ∈ Icc θ_a θ_b, ∀ ρ ∈ Ioo r_lo r_hi, |deriv (fun r => u (r, θ)) ρ| ≤ 1 / 100)
    (hsep : ∀ ρ ∈ Icc r_lo r_hi, ∀ θ ∈ Icc θ_a (θ_b - 2 * Real.pi), u (ρ, θ + 2 * Real.pi) < u (ρ, θ))
    (hlow_t : ∀ θ ∈ Icc θ_a θ_b, r_lo ^ 2 + u (r_lo, θ) ^ 2 < t₁ ^ 2)
    (hheight_t : ∀ ρ ∈ Icc r_lo r_hi, ∀ θ ∈ Icc θ_a θ_b, |u (ρ, θ)| ≤ (15 / 16 : ℝ) * t₁)
    (hcone_lo : ∀ ρ ∈ Icc r_lo r_hi, ∀ θ ∈ Icc θ_a θ_b, |u (ρ, θ)| ≤ 4 * ρ)
    (hU_in_V : ∀ x ∈ Icc r_lo r_hi ×ˢ Icc θ_a θ_b, ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    {y_c : M} (hy_c : y_c ∈ V) (hy_ball : coordinateToEuclidean (Y y_c) ∈ ball (0 : SurfaceEuclideanSpace) t₁)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc θ_a θ_b)
    (hmeet : ∃ q₀ ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball 0 t₁) y_c,
      Y q₀ = otherHalfBandMap (r_lo, θ₀, u (r_lo, θ₀))) :
    ∃ t ∈ Ioo t₁ t₂, ∃ q_hit ∈ V,
      q_hit ∈ frontier (connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball 0 t) y_c) ∧
      q_hit ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball 0 t₂) y_c ∧
      Y q_hit ∈ otherHalfBandSpace r_lo r_hi θ_a (θ_b - 2 * Real.pi) u := by
  classical
  -- Step 1: Pick generic radius `t ∈ Ioo t₁ t₂` where `U_t = Σ_{y_c, t}` is a closed disk with circle frontier!
  obtain ⟨t, htIoo, hdisk_all⟩ := pstar_T1_generic_ball_components_are_disks
    embedded.continuous regular minimal openV H hH 0 ht₁ ht₁₂ away
  have ht_pos : 0 < t := ht₁.trans htIoo.1
  have hy_ball_t : coordinateToEuclidean (Y y_c) ∈ ball (0 : SurfaceEuclideanSpace) t :=
    ball_subset_ball htIoo.1.le hy_ball
  obtain ⟨hU_open, hy_U, hU_cl_V, -, hU_maps, hU_fr, -, ⟨eCircle⟩⟩ := hdisk_all y_c hy_c hy_ball_t
  let U_t : Set M := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball 0 t) y_c
  -- Step 2: Apply `thinSlab_sphere_radial_graph_arc` at radius `t`!
  obtain ⟨rStar, hrCont, hrSpec, hrLt, hsph_decr, hStrip_pc, hband_of_hit⟩ :=
    thinSlab_sphere_radial_graph_arc hr_lo (by linarith [Real.pi_pos]) ht_pos (htIoo.2.trans ht₂_hi)
      hcont hdiff hslope hsep
      (fun θ hθ => (hlow_t θ hθ).trans (by nlinarith [htIoo.1]))
      (fun ρ hρ θ hθ => (hheight_t ρ hρ θ hθ).trans (by nlinarith [htIoo.1]))
      hcone_lo
  -- Step 3: Lift the continuous spiral `S : Icc r_lo r_hi ×ˢ Icc θ_a θ_b → M` via `invFun Y`!
  let instNE : Nonempty M := ⟨y_c⟩
  let Dom : Set (ℝ × ℝ) := Icc r_lo r_hi ×ˢ Icc θ_a θ_b
  let S : ℝ × ℝ → M := fun x => invFun Y (otherHalfBandMap (x.1, x.2, u x))
  have hS_spec : ∀ x ∈ Dom, S x ∈ V ∧ Y (S x) = otherHalfBandMap (x.1, x.2, u x) := fun x hx => by
    obtain ⟨q, hqV, hYq⟩ := hU_in_V x hx
    have hinv : invFun Y (otherHalfBandMap (x.1, x.2, u x)) = q := by
      rw [← hYq]; exact leftInverse_invFun embedded.injective q
    dsimp only [S]
    rw [hinv]; exact ⟨hqV, hYq⟩
  have hS_cont : ContinuousOn S Dom := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (Y ∘ fun x : Dom => S x.1) := by
      have heq : (Y ∘ fun x : Dom => S x.1) = fun x : Dom => otherHalfBandMap (x.1.1, x.1.2, u x.1) :=
        funext fun x => (hS_spec x.1 x.2).2
      rw [heq]
      exact otherHalfBandMap_continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk (continuousOn_iff_continuous_domRestrict.mp hcont)))
    exact embedded.isEmbedding.continuous_iff.mpr hcomp
  -- Norm-squared formula for `otherHalfBandMap`:
  have hnorm_band : ∀ (ρ θ z : ℝ),
      dist (coordinateToEuclidean (otherHalfBandMap (ρ, θ, z))) 0 ^ 2 = ρ ^ 2 + z ^ 2 := fun ρ θ z => by
    rw [dist_zero_right, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, otherHalfBandMap, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (ρ * Real.cos θ) * (ρ * Real.cos θ) + (ρ * Real.sin θ) * (ρ * Real.sin θ) + z * z
        = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + z ^ 2 := by ring
      _ = ρ ^ 2 + z ^ 2 := by rw [hcs, mul_one]
  -- Every point of `Strip = {p ∈ Dom | p.1² + u p² < t²}` maps into `U_t`!
  let Strip : Set (ℝ × ℝ) := {p ∈ Dom | p.1 ^ 2 + u p ^ 2 < t ^ 2}
  have hStrip_sub_U : S '' Strip ⊆ U_t := by
    obtain ⟨q₀, hq₀_t₁, hYq₀⟩ := hmeet
    have hq₀_Ut : q₀ ∈ U_t :=
      connectedComponentIn_mono y_c
        (inter_subset_inter_right V (preimage_mono (ball_subset_ball htIoo.1.le))) hq₀_t₁
    have hr_le : r_lo ≤ r_hi :=
      (hrSpec θ_a (left_mem_Icc.mpr (by linarith [Real.pi_pos]))).1.1.le.trans
        (hrSpec θ_a (left_mem_Icc.mpr (by linarith [Real.pi_pos]))).2.1.le
    have hS0_mem : (r_lo, θ₀) ∈ Strip :=
      ⟨⟨left_mem_Icc.mpr hr_le, hθ₀⟩, (hlow_t θ₀ hθ₀).trans (by nlinarith [htIoo.1])⟩
    have hS0_eq : S (r_lo, θ₀) = q₀ := embedded.injective ((hS_spec _ hS0_mem.1).2.trans hYq₀.symm)
    refine pstar_T2_strip_subset_component
      (hStrip_pc.isConnected.isPreconnected.image S (hS_cont.mono fun _ h => h.1)) ?_ ⟨q₀, ⟨(r_lo, θ₀), hS0_mem, hS0_eq⟩, hq₀_Ut⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(hS_spec p hp.1).1, mem_ball.mpr ?_⟩
    change dist (coordinateToEuclidean (Y (S p))) 0 < t
    have hsq : dist (coordinateToEuclidean (Y (S p))) 0 ^ 2 < t ^ 2 := by
      rw [(hS_spec p hp.1).2, hnorm_band]; exact hp.2
    nlinarith [dist_nonneg (x := coordinateToEuclidean (Y (S p))) (y := 0)]
  -- Step 4: Therefore the boundary spiral `θ ↦ S (rStar θ, θ)` lies in `frontier U_t`!
  let α : ℝ → M := fun θ => S (rStar θ, θ)
  have hα_dom : ∀ θ ∈ Icc θ_a θ_b, (rStar θ, θ) ∈ Dom := fun θ hθ =>
    ⟨⟨(hrSpec θ hθ).1.1.le, (hrSpec θ hθ).2.1.le⟩, hθ⟩
  have hα_fr : ∀ θ ∈ Icc θ_a θ_b, α θ ∈ frontier U_t := by
    intro θ hθ
    have hnot_U : α θ ∉ U_t := by
      intro hU
      have hlt : dist (coordinateToEuclidean (Y (α θ))) 0 < t := mem_ball.mp (hU_maps hU)
      have heq : dist (coordinateToEuclidean (Y (α θ))) 0 ^ 2 = t ^ 2 := by
        rw [(hS_spec _ (hα_dom θ hθ)).2, hnorm_band]; exact (hrSpec θ hθ).2.2
      nlinarith [dist_nonneg (x := coordinateToEuclidean (Y (α θ))) (y := 0)]
    refine ⟨?_, by rw [hU_open.interior_eq]; exact hnot_U⟩
    -- Limit of `S (rStar θ - 1 / (n + k), θ) ∈ U_t`!
    rw [mem_closure_iff_seq_limit]
    let d₀ : ℝ := rStar θ - r_lo
    have hd₀_pos : 0 < d₀ := sub_pos.mpr (hrSpec θ hθ).1.1
    let seq : ℕ → ℝ × ℝ := fun n => (rStar θ - d₀ / (n + 2 : ℝ), θ)
    refine ⟨fun n => S (seq n), fun n => ?_, ?_⟩
    · have hlt_r : rStar θ - d₀ / (n + 2 : ℝ) < rStar θ := by
        have : 0 < d₀ / (n + 2 : ℝ) := by positivity
        linarith
      have hgt_lo : r_lo ≤ rStar θ - d₀ / (n + 2 : ℝ) := by
        have h1 : d₀ / (n + 2 : ℝ) ≤ d₀ := div_le_self hd₀_pos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        dsimp [d₀] at h1 ⊢; linarith
      have hmemD : seq n ∈ Dom := ⟨⟨hgt_lo, hlt_r.le.trans (hrSpec θ hθ).2.1.le⟩, hθ⟩
      exact hStrip_sub_U ⟨seq n, ⟨hmemD, (hrLt θ hθ _ hmemD.1).mpr hlt_r⟩, rfl⟩
    · have htend_seq : Tendsto seq atTop (𝓝[Dom] (rStar θ, θ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => d₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun n : ℕ => rStar θ - d₀ / ((n : ℝ) + 2)) atTop (𝓝 (rStar θ - 0)) :=
            tendsto_const_nhds.sub h0
          rw [sub_zero] at h1
          exact h1.prodMk_nhds tendsto_const_nhds
        · have h1 : d₀ / ((n : ℝ) + 2) ≤ d₀ := div_le_self hd₀_pos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          have h2 : 0 < d₀ / ((n : ℝ) + 2) := by positivity
          exact ⟨⟨by dsimp [seq, d₀] at h1 ⊢; linarith, by dsimp [seq]; linarith [(hrSpec θ hθ).2.1]⟩, hθ⟩
      exact (hS_cont (rStar θ, θ) (hα_dom θ hθ)).tendsto.comp htend_seq
  -- Step 5: Pull back `α` via `eCircle.symm : frontier U_t ≃ₜ S¹`, take complementary arc `β`, and push forward!
  let τ : ℝ → sphere (0 : ℂ) 1 := fun θ =>
    if hθ : θ ∈ Icc θ_a θ_b then eCircle.symm ⟨α θ, hα_fr θ hθ⟩ else ⟨1, by simp⟩
  have hα_cont : ContinuousOn α (Icc θ_a θ_b) :=
    hS_cont.comp (hrCont.prodMk continuousOn_id) hα_dom
  have hτ_cont : ContinuousOn τ (Icc θ_a θ_b) := by
    have hsub : Continuous (fun x : Icc θ_a θ_b => (⟨α x.1, hα_fr x.1 x.2⟩ : frontier U_t)) :=
      (continuousOn_iff_continuous_domRestrict.mp hα_cont).subtype_mk _
    have hcomp : Continuous (fun x : Icc θ_a θ_b => eCircle.symm ⟨α x.1, hα_fr x.1 x.2⟩) :=
      eCircle.symm.continuous.comp hsub
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcomp.congr fun x => by
      change eCircle.symm ⟨α x.1, hα_fr x.1 x.2⟩ = τ x.1
      simp only [τ, x.2, ↓reduceDIte]
  have hτ_inj : InjOn τ (Icc θ_a θ_b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    simp only [τ, hθ₁, hθ₂, ↓reduceDIte] at hEq
    have hα_eq : α θ₁ = α θ₂ := congrArg Subtype.val (eCircle.symm.injective hEq)
    have hY_eq : otherHalfBandMap (rStar θ₁, θ₁, u (rStar θ₁, θ₁)) =
        otherHalfBandMap (rStar θ₂, θ₂, u (rStar θ₂, θ₂)) := by
      rw [← (hS_spec _ (hα_dom θ₁ hθ₁)).2, ← (hS_spec _ (hα_dom θ₂ hθ₂)).2]
      change Y (α θ₁) = Y (α θ₂)
      rw [hα_eq]
    have hproj := congrArg (spatialGraphProjection 0 1) hY_eq
    rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj
    have hr1p : 0 < rStar θ₁ := hr_lo.trans (hrSpec θ₁ hθ₁).1.1
    have hr2p : 0 < rStar θ₂ := hr_lo.trans (hrSpec θ₂ hθ₂).1.1
    have hnorm := congrArg norm hproj
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1p.le, Real.norm_of_nonneg hr2p.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    have hexp : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr1p.ne') (by simpa [hnorm] using hproj)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hsub : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im (show ((θ₁ - θ₂ : ℝ) : ℂ) * I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; linear_combination hk)
      simpa using him
    have hu_eq : u (rStar θ₁, θ₁) = u (rStar θ₂, θ₂) := congrArg (fun P : Fin 3 → ℝ => P 2) hY_eq
    -- Iterated strict decrease on `S²_t` forces `k = 0`!
    have hdecrN_sph : ∀ (n : ℕ) (θ : ℝ), θ_a ≤ θ → θ + (n : ℝ) * (2 * Real.pi) ≤ θ_b →
        (n = 0 ∨ u (rStar (θ + (n : ℝ) * (2 * Real.pi)), θ + (n : ℝ) * (2 * Real.pi)) < u (rStar θ, θ)) := fun n => by
      induction n with
      | zero => intro _ _ _; exact Or.inl rfl
      | succ n ih =>
        intro θ hlo hhi; right
        have hrew : θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
          push_cast; ring
        rw [hrew]
        have hstep := hsph_decr (θ + (n : ℝ) * (2 * Real.pi))
          ⟨by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.pi_pos], by linarith⟩
        rcases ih θ hlo (by linarith [Real.pi_pos]) with rfl | hprev
        · simpa using hstep
        · exact hstep.trans hprev
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let n : ℕ := (-k).toNat
        have hn_pos : 0 < n := by omega
        have hn_eq : (n : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
        have hθ2_eq : θ₂ = θ₁ + (n : ℝ) * (2 * Real.pi) := by rw [hn_eq]; linarith
        rcases hdecrN_sph n θ₁ hθ₁.1 (by linarith [hθ₂.2]) with h0 | hlt_u
        · omega
        · rw [← hθ2_eq] at hlt_u; linarith
      · let n : ℕ := k.toNat
        have hn_pos : 0 < n := by omega
        have hn_eq : (n : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
        have hθ1_eq : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by rw [hn_eq]; linarith
        rcases hdecrN_sph n θ₂ hθ₂.1 (by linarith [hθ₁.2]) with h0 | hlt_u
        · omega
        · rw [← hθ1_eq] at hlt_u; linarith
    subst hk0; simp at hsub; linarith
  obtain ⟨β, hβ_cont, hβ0, hβ1, hβ_avoid⟩ :=
    thinSlab_circle_complementary_arc (by linarith [Real.pi_pos]) hτ_cont hτ_inj
  -- Step 6: Push `β` into `S²_t` via `Y ∘ Subtype.val ∘ eCircle` and apply `thinSlab_sphere_spiral_separator_hit`!
  let c : ℝ → Fin 3 → ℝ := fun s => Y (eCircle (β s)).1
  have hc_cont : ContinuousOn c (Icc 0 1) :=
    (embedded.continuous.comp (continuous_subtype_val.comp eCircle.continuous)).comp_continuousOn hβ_cont
  have hc_sph : ∀ s ∈ Icc (0 : ℝ) 1, c s 0 ^ 2 + c s 1 ^ 2 + c s 2 ^ 2 = t ^ 2 := fun s _ => by
    have hmem := mem_sphere_zero_iff_norm.mp (hU_fr (eCircle (β s)).1 (eCircle (β s)).2)
    have hsq := congrArg (· ^ 2) hmem
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three] at hsq
    change c s 0 ^ 2 + c s 1 ^ 2 + c s 2 ^ 2 = t ^ 2
    nlinarith
  have hθa_mem : θ_a ∈ Icc θ_a θ_b := left_mem_Icc.mpr (by linarith [Real.pi_pos])
  have hθb_mem : θ_b ∈ Icc θ_a θ_b := right_mem_Icc.mpr (by linarith [Real.pi_pos])
  have hc0 : c 0 = otherHalfBandMap (rStar θ_a, θ_a, u (rStar θ_a, θ_a)) := by
    dsimp [c]; rw [hβ0]; simp only [τ, hθa_mem, ↓reduceDIte, Homeomorph.apply_symm_apply]
    exact (hS_spec _ (hα_dom θ_a hθa_mem)).2
  have hc1 : c 1 = otherHalfBandMap (rStar θ_b, θ_b, u (rStar θ_b, θ_b)) := by
    dsimp [c]; rw [hβ1]; simp only [τ, hθb_mem, ↓reduceDIte, Homeomorph.apply_symm_apply]
    exact (hS_spec _ (hα_dom θ_b hθb_mem)).2
  have hc_avoid : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc θ_a θ_b,
      c s ≠ otherHalfBandMap (rStar θ, θ, u (rStar θ, θ)) := by
    intro s hs θ hθ hEq
    have hq_eq : (eCircle (β s)).1 = α θ := embedded.injective (hEq.trans (hS_spec _ (hα_dom θ hθ)).2.symm)
    have hsub_eq : eCircle (β s) = ⟨α θ, hα_fr θ hθ⟩ := Subtype.ext hq_eq
    have hβ_eq : β s = τ θ := by
      simp only [τ, hθ, ↓reduceDIte]
      rw [← hsub_eq, Homeomorph.symm_apply_apply]
    exact hβ_avoid s hs ⟨θ, hθ, hβ_eq.symm⟩
  have hh_cont : ContinuousOn (fun θ => u (rStar θ, θ)) (Icc θ_a θ_b) :=
    hcont.comp (hrCont.prodMk continuousOn_id) hα_dom
  obtain ⟨s_hit, hs_hit, φ_hit, hφ_hit, hπ_pos, hπ_eq, hlo, hhi⟩ :=
    thinSlab_sphere_spiral_separator_hit ht_pos hspan hh_cont
      (fun θ hθ => hr_lo.trans (hrSpec θ hθ).1.1)
      (fun θ hθ => (hrSpec θ hθ).2.2) hsph_decr hc_cont hc_sph hc0 hc1 hc_avoid
  let q_hit : M := (eCircle (β s_hit)).1
  have hq_fr : q_hit ∈ frontier U_t := (eCircle (β s_hit)).2
  have hq_V : q_hit ∈ V := hU_cl_V (frontier_subset_closure hq_fr)
  have hq_band : Y q_hit ∈ otherHalfBandSpace r_lo r_hi θ_a (θ_b - 2 * Real.pi) u :=
    hband_of_hit (Y q_hit) φ_hit (hc_sph s_hit (Ioo_subset_Icc_self hs_hit))
      ⟨by linarith [hφ_hit.1, Real.pi_pos], by linarith [hφ_hit.2, Real.pi_pos]⟩ hπ_pos hπ_eq hlo hhi
  -- Finally, `q_hit ∈ closure U_t ⊆ connectedComponentIn (V ∩ ball 0 t₂) y_c`!
  have hq_t₂ : q_hit ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball 0 t₂) y_c := by
    have hcl_sub : closure U_t ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : SurfaceEuclideanSpace) t₂ := by
      intro p hp
      refine ⟨hU_cl_V hp, mem_ball.mpr ?_⟩
      have hdist_le : dist (coordinateToEuclidean (Y p)) 0 ≤ t := by
        have hsub : U_t ⊆ {q | dist (coordinateToEuclidean (Y q)) 0 ≤ t} :=
          fun q hq => (mem_ball.mp (hU_maps hq)).le
        exact closure_minimal hsub
          (isClosed_le ((coordinateToEuclidean.continuous.comp embedded.continuous).dist continuous_const)
            continuous_const) hp
      exact hdist_le.trans_lt htIoo.2
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hy_U) hcl_sub (frontier_subset_closure hq_fr)
  exact ⟨t, htIoo, q_hit, hq_V, hq_fr, hq_t₂, hq_band⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_sphere_radial_graph_arc
#print axioms TwoAxisHelicoid.thinSlab_disk_frontier_hits_band
