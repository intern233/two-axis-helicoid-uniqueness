import TwoAxisHelicoid.CM1PushoffLoop
import TwoAxisHelicoid.CM1PushoffIsolate

/-!
# CM I Push-off F6 Disk, Connected Near-Slab Arc, Channel Hit & Escape Path

Wires `TwoAxisHelicoid.CM1PushoffLoop.cm1_pushoff_four_region_loop` into
`TwoAxisHelicoid.CM1PushoffIsolate.cm1_disk_isolated_TI_pushoff_with_escape_path` to produce:

1. An unconditionally immersed F6 Morrey disk `Q` (`(barrierRegularLocus Q : Set ℂ) = ball 0 1`)
   lying strictly in `Ω ∩ ball 0 R_S` and completely disjoint from `X '' U` (unaffected by any
   extraneous components of `M \ U`), with boundary loop `γU` avoiding any prescribed closed set
   `S_av ⊆ ball 0 R_F`;
2. A single connected boundary arc `Near ⊆ sphere 0 1` (`IsPreconnected Near`) satisfying the
   exact Part II (`SpacerCorII31` / `SpacerLemmaII38` / `SpacerSwept`) hypotheses:
   `∀ z ∈ Near, |F z 0| ≤ a_slab` and `∀ z ∈ sphere 0 1, z ∉ Near → R_F ≤ ‖Q z‖`;
3. An interior channel hit point `c ∈ ball 0 1` with `‖Π(F c)‖ = ρ`, `arg(Π(F c)) ∈ (-π, π)`
   (automatically excluding the slit `arg = π` via disjointness from `X '' U`), strictly
   sandwiched between consecutive sheets `u_g(log ρ + (8π + arg) i) < F c 2 < u_g(log ρ + (6π + arg) i)`,
   together with both the `JoinedIn` escape path to `Near` and `param_disk_recov_escape F Near r₀_II c`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Monotone/antitone degree-1 circle lift helpers -/

private lemma cm1_periodic_shift_int {f : ℝ → ℝ} (hper : ∀ t, f (t + 1) = f t + 1)
    (t : ℝ) (k : ℤ) : f (t + (k : ℝ)) = f t + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show t + ((n : ℝ) + 1) = (t + (n : ℝ)) + 1 by ring, hper, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := hper (t - (n : ℝ) - 1)
    have h2 : t - (n : ℝ) - 1 + 1 = t + (-(n : ℝ)) := by ring
    rw [h2] at h1
    have h3 : t + (-(n : ℝ) - 1) = t - (n : ℝ) - 1 := by ring
    rw [h3]; linarith

private lemma cm1_periodic_shift_surj {f : ℝ → ℝ} (hcont : Continuous f)
    (hper : ∀ t, f (t + 1) = f t + 1) (y : ℝ) : ∃ a : ℝ, f a = y := by
  let k : ℤ := ⌊y - f 0⌋
  have hk_le : f (k : ℝ) ≤ y := by
    have h1 := cm1_periodic_shift_int hper 0 k
    rw [zero_add] at h1
    have h2 : (k : ℝ) ≤ y - f 0 := Int.floor_le (y - f 0)
    linarith
  have hk_ge : y ≤ f ((k : ℝ) + 1) := by
    have h1 := cm1_periodic_shift_int hper 0 (k + 1)
    rw [zero_add] at h1; push_cast at h1
    have h2 : y - f 0 < (k : ℝ) + 1 := Int.lt_floor_add_one (y - f 0)
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
    hcont.continuousOn ⟨hk_le, hk_ge⟩
  exact ⟨a, ha⟩

private lemma cm1_sphere_eq_complexCircleTraversal_in_Ico {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (a : ℝ) : ∃ t ∈ Ico a (a + 1), (complexCircleTraversal t : ℂ) = z := by
  let t₀ : ℝ := Complex.arg z / (2 * Real.pi)
  let k : ℤ := ⌊t₀ - a⌋
  refine ⟨t₀ - (k : ℝ), ⟨by linarith [Int.floor_le (t₀ - a)], by linarith [Int.lt_floor_add_one (t₀ - a)]⟩, ?_⟩
  change circleMap 0 1 (2 * Real.pi * (t₀ - (k : ℝ))) = z
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  have hexp_eq : ((2 * Real.pi * (t₀ - (k : ℝ)) : ℝ) : ℂ) * I =
      ((Complex.arg z : ℂ) * I) - ((k : ℂ) * (2 * Real.pi * I)) := by
    have ht0 : 2 * Real.pi * t₀ = Complex.arg z := mul_div_cancel₀ _ (by positivity)
    have hmul : 2 * Real.pi * (t₀ - (k : ℝ)) = Complex.arg z - (k : ℝ) * (2 * Real.pi) := by
      linarith
    rw [hmul]; push_cast; ring
  rw [hexp_eq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rwa [mem_sphere_zero_iff_norm.mp hz, Complex.ofReal_one, one_mul] at hpolar

private lemma cm1_addCircle_coe_add_one (u : ℝ) : (((u + 1 : ℝ) : loopCircle)) = (u : loopCircle) :=
  AddCircle.coe_add_period (1 : ℝ) u

private lemma cm1_addCircle_coe_sub_one (u : ℝ) : (((u - 1 : ℝ) : loopCircle)) = (u : loopCircle) := by
  have h := AddCircle.coe_add_period (1 : ℝ) (u - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Reparametrizes the four marked points `0 < t_far < t₀ < t₁ < 1` along any weakly-monotone
degree-1 boundary homeomorphism `σ : C(loopCircle, loopCircle)` (both monotone and antitone cases),
producing `(ψ, τ₀, τ₁, Near, sign)` with `IsPreconnected Near`, `(P_side)` intervals `[τ₀, τ₁]` and
`[τ₁, τ₀ + 1]`, and sign `sign ∈ {1, -1}`! -/
private theorem cm1_monotone_lift_reparam
    {σ : C(loopCircle, loopCircle)} (hσ : IsWeaklyMonotoneOnce σ)
    {t_far t₀ t₁ : ℝ} (ht_far : 0 < t_far) (ht_far0 : t_far < t₀) (ht01 : t₀ < t₁) (ht1 : t₁ < 1) :
    ∃ (ψ : ℝ → ℝ) (τ₀ τ₁ sign : ℝ) (Near : Set ℂ),
      (∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) ∧
      τ₀ < τ₁ ∧ τ₁ < τ₀ + 1 ∧ (sign = 1 ∨ sign = -1) ∧
      Near ⊆ sphere (0 : ℂ) 1 ∧ IsPreconnected Near ∧
      (complexCircleTraversal τ₁ : ℂ) ∈ Near ∧
      (∀ t ∈ Icc τ₀ τ₁, ∃ u ∈ Icc t₀ t₁, (ψ t : loopCircle) = (u : loopCircle)) ∧
      (∀ t ∈ Icc τ₁ (τ₀ + 1), ∃ u ∈ Icc t₁ (t₀ + 1), (ψ t : loopCircle) = (u : loopCircle)) ∧
      (sign = 1 → (ψ τ₀ : loopCircle) = (t₀ : loopCircle) ∧ (ψ τ₁ : loopCircle) = (t₁ : loopCircle)) ∧
      (sign = -1 → (ψ τ₀ : loopCircle) = (t₁ : loopCircle) ∧ (ψ τ₁ : loopCircle) = (t₀ : loopCircle)) ∧
      (∀ z ∈ Near, ∃ t : ℝ, (complexCircleTraversal t : ℂ) = z ∧
        ∃ u ∈ Icc t_far 1, (ψ t : loopCircle) = (u : loopCircle)) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → ∃ t : ℝ, (complexCircleTraversal t : ℂ) = z ∧
        ∃ u ∈ Icc 0 t_far, (ψ t : loopCircle) = (u : loopCircle)) := by
  obtain ⟨ψ, hψc, hψσ, hψdir⟩ := hσ
  rcases hψdir with ⟨hmono, hper⟩ | ⟨hanti, hper⟩
  · -- Monotone case: `ψ (t + 1) = ψ t + 1`.
    obtain ⟨s_far, hsfar⟩ := cm1_periodic_shift_surj hψc hper t_far
    have hsfar1 : ψ (s_far + 1) = t_far + 1 := by rw [hper, hsfar]
    obtain ⟨τ₀, hτ0_mem, hτ0⟩ := intermediate_value_Icc (by linarith : s_far ≤ s_far + 1)
      hψc.continuousOn (show t₀ ∈ Icc (ψ s_far) (ψ (s_far + 1)) by rw [hsfar, hsfar1]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨τ₁, hτ1_mem, hτ1⟩ := intermediate_value_Icc hτ0_mem.2
      hψc.continuousOn (show t₁ ∈ Icc (ψ τ₀) (ψ (s_far + 1)) by rw [hτ0, hsfar1]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨s_end, hsend_mem, hsend⟩ := intermediate_value_Icc hτ1_mem.2
      hψc.continuousOn (show (1 : ℝ) ∈ Icc (ψ τ₁) (ψ (s_far + 1)) by rw [hτ1, hsfar1]; exact ⟨by linarith, by linarith⟩)
    have hlt_far0 : s_far < τ₀ := lt_of_le_of_ne hτ0_mem.1 fun h => by rw [← h, hsfar] at hτ0; linarith
    have hlt_01 : τ₀ < τ₁ := lt_of_le_of_ne hτ1_mem.1 fun h => by rw [← h, hτ0] at hτ1; linarith
    have hlt_1end : τ₁ < s_end := lt_of_le_of_ne hsend_mem.1 fun h => by rw [← h, hτ1] at hsend; linarith
    have hlt_end1 : s_end < s_far + 1 := lt_of_le_of_ne hsend_mem.2 fun h => by rw [h, hsfar1] at hsend; linarith
    let Near : Set ℂ := (fun s : ℝ => (complexCircleTraversal s : ℂ)) '' Icc s_far s_end
    refine ⟨ψ, τ₀, τ₁, 1, Near, hψσ, hlt_01, by linarith, Or.inl rfl,
      by rintro _ ⟨s, -, rfl⟩; exact (complexCircleTraversal s).2,
      isPreconnected_Icc.image _ (continuous_subtype_val.comp complexCircleTraversal_continuous).continuousOn,
      ⟨τ₁, ⟨by linarith, hlt_1end.le⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; exact ⟨ψ t, ⟨hτ0 ▸ hmono ht.1, hτ1 ▸ hmono ht.2⟩, rfl⟩
    · intro t ht
      have hhi : ψ t ≤ t₀ + 1 := by
        have := hmono ht.2; rwa [hper, hτ0] at this
      exact ⟨ψ t, ⟨hτ1 ▸ hmono ht.1, hhi⟩, rfl⟩
    · intro _; exact ⟨by rw [hτ0], by rw [hτ1]⟩
    · intro h; norm_num at h
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t, rfl, ψ t, ⟨hsfar ▸ hmono ht.1, hsend ▸ hmono ht.2⟩, rfl⟩
    · intro z hz hzNot
      obtain ⟨t, ht, htz⟩ := cm1_sphere_eq_complexCircleTraversal_in_Ico hz s_far
      have ht_gt : s_end < t := by
        by_contra hle; push Not at hle
        exact hzNot ⟨t, ⟨ht.1, hle⟩, htz⟩
      have hlo : 1 ≤ ψ t := hsend ▸ hmono ht_gt.le
      have hhi : ψ t ≤ t_far + 1 := hsfar1 ▸ hmono ht.2.le
      exact ⟨t, htz, ψ t - 1, ⟨by linarith, by linarith⟩, (cm1_addCircle_coe_sub_one (ψ t)).symm⟩
  · -- Antitone case: `ψ (t + 1) = ψ t - 1`, apply monotone surjectivity to `-ψ`.
    let g : ℝ → ℝ := fun t => -ψ t
    have hgc : Continuous g := hψc.neg
    have hgper : ∀ t, g (t + 1) = g t + 1 := fun t => by dsimp only [g]; rw [hper]; ring
    have hgmono : Monotone g := fun _ _ h => neg_le_neg (hanti h)
    obtain ⟨s_end, hsend_g⟩ := cm1_periodic_shift_surj hgc hgper (-1)
    have hsend : ψ s_end = 1 := by dsimp only [g] at hsend_g; linarith
    have hsend1 : ψ (s_end + 1) = 0 := by rw [hper, hsend]; ring
    obtain ⟨τ₀, hτ0_mem, hτ0_g⟩ := intermediate_value_Icc (by linarith : s_end ≤ s_end + 1)
      hgc.continuousOn (show (-t₁ : ℝ) ∈ Icc (g s_end) (g (s_end + 1)) by
        dsimp only [g]; rw [hsend, hsend1]; exact ⟨by linarith, by linarith⟩)
    have hτ0 : ψ τ₀ = t₁ := by dsimp only [g] at hτ0_g; linarith
    obtain ⟨τ₁, hτ1_mem, hτ1_g⟩ := intermediate_value_Icc hτ0_mem.2
      hgc.continuousOn (show (-t₀ : ℝ) ∈ Icc (g τ₀) (g (s_end + 1)) by
        dsimp only [g]; rw [hτ0, hsend1]; exact ⟨by linarith, by linarith⟩)
    have hτ1 : ψ τ₁ = t₀ := by dsimp only [g] at hτ1_g; linarith
    obtain ⟨s_far, hsfar_mem, hsfar_g⟩ := intermediate_value_Icc hτ1_mem.2
      hgc.continuousOn (show (-t_far : ℝ) ∈ Icc (g τ₁) (g (s_end + 1)) by
        dsimp only [g]; rw [hτ1, hsend1]; exact ⟨by linarith, by linarith⟩)
    have hsfar : ψ s_far = t_far := by dsimp only [g] at hsfar_g; linarith
    have hlt_end0 : s_end < τ₀ := lt_of_le_of_ne hτ0_mem.1 fun h => by rw [← h, hsend] at hτ0; linarith
    have hlt_01 : τ₀ < τ₁ := lt_of_le_of_ne hτ1_mem.1 fun h => by rw [← h, hτ0] at hτ1; linarith
    have hlt_1far : τ₁ < s_far := lt_of_le_of_ne hsfar_mem.1 fun h => by rw [← h, hτ1] at hsfar; linarith
    have hlt_far1 : s_far < s_end + 1 := lt_of_le_of_ne hsfar_mem.2 fun h => by rw [h, hsend1] at hsfar; linarith
    let Near : Set ℂ := (fun s : ℝ => (complexCircleTraversal s : ℂ)) '' Icc s_end s_far
    refine ⟨ψ, τ₀, τ₁, -1, Near, hψσ, hlt_01, by linarith, Or.inr rfl,
      by rintro _ ⟨s, -, rfl⟩; exact (complexCircleTraversal s).2,
      isPreconnected_Icc.image _ (continuous_subtype_val.comp complexCircleTraversal_continuous).continuousOn,
      ⟨τ₁, ⟨by linarith, hlt_1far.le⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; exact ⟨ψ t, ⟨hτ1 ▸ hanti ht.2, hτ0 ▸ hanti ht.1⟩, rfl⟩
    · intro t ht
      have hlo : t₁ - 1 ≤ ψ t := by
        have := hanti ht.2; rwa [hper, hτ0] at this
      have hhi : ψ t ≤ t₀ := hτ1 ▸ hanti ht.1
      exact ⟨ψ t + 1, ⟨by linarith, by linarith⟩, (cm1_addCircle_coe_add_one (ψ t)).symm⟩
    · intro h; norm_num at h
    · intro _; exact ⟨by rw [hτ0], by rw [hτ1]⟩
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t, rfl, ψ t, ⟨hsfar ▸ hanti ht.2, hsend ▸ hanti ht.1⟩, rfl⟩
    · intro z hz hzNot
      obtain ⟨t, ht, htz⟩ := cm1_sphere_eq_complexCircleTraversal_in_Ico hz s_end
      have ht_gt : s_far < t := by
        by_contra hle; push Not at hle
        exact hzNot ⟨t, ⟨ht.1, hle⟩, htz⟩
      have hlo : 0 ≤ ψ t := hsend1 ▸ hanti ht.2.le
      have hhi : ψ t ≤ t_far := hsfar ▸ hanti ht_gt.le
      exact ⟨t, htz, ψ t, ⟨hlo, hhi⟩, rfl⟩

/-! ### 1b. Strict channel-hit sheet sandwich helper -/

private theorem cm1_pushoff_disk_channel_bounds
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set M} {Ψ_g : ℂ → M} {u_g : ℂ → ℝ}
    {r_in r_out ε_g M_u r_box x_P ρ ρ_plus r₀_II H : ℝ} {N₁ : ℕ}
    (hr_in : 0 < r_in) (hMu : 0 < M_u)
    (hr_box : r_in < r_box) (hx_P : r_box < x_P) (hρ : x_P < ρ)
    (hρ_plus : ρ < ρ_plus) (hr₀_II : ρ_plus < r₀_II) (hr_out : r₀_II < r_out)
    (hH : 2 * M_u < H)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    (hu_bdd : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), |u_g w| ≤ M_u)
    {p : 𝔼} (hp_avoid : ∀ m ∈ U, p ≠ coordinateToEuclidean (Y m))
    (hg0 : max (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv p)‖ - ρ)
      (|surfaceCartesianEquiv p 2| - H) = 0)
    (hhf0 : surfaceCartesianEquiv p 2 -
      cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) = 0) :
    ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv p)‖ = ρ ∧
    Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) ∈ Ioo (-Real.pi) Real.pi ∧
    u_g ((Real.log ρ : ℂ) +
      ((8 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) : ℝ) : ℂ) * I) <
      surfaceCartesianEquiv p 2 ∧
    surfaceCartesianEquiv p 2 <
      u_g ((Real.log ρ : ℂ) +
        ((6 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) : ℝ) : ℂ) * I) := by
  set x : Fin 3 → ℝ := surfaceCartesianEquiv p
  have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
  have hFc2_eq : x 2 = cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 x) :=
    sub_eq_zero.mp hhf0
  have hFc2_le : |x 2| ≤ M_u := by
    rw [hFc2_eq]
    refine cm1SpanningHeight_abs_le (by linarith : 0 < r_box) (by linarith : r_box ≤ ρ_plus) hMu.le ?_ _
    intro z hz
    have hzR : z ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨(Real.log_lt_log hr_in hr_box).trans_le hz.1,
        hz.2.1.trans_lt (Real.log_lt_log (by linarith) (hr₀_II.trans hr_out)),
        by linarith [hz.2.2.1, Real.pi_pos],
        by rw [hN1_cast]; nlinarith [hz.2.2.2, Real.pi_pos]⟩
    exact hu_bdd z hzR
  have hnorm_Fc : ‖spatialGraphProjection 0 1 x‖ = ρ := by
    have hltH : |x 2| - H < 0 := by linarith
    rcases max_choice (‖spatialGraphProjection 0 1 x‖ - ρ) (|x 2| - H) with h1 | h2
    · rw [h1] at hg0; linarith
    · rw [h2] at hg0; linarith
  have hlog_lo : Real.log r_in < Real.log ρ := Real.log_lt_log hr_in (by linarith)
  have hlog_hi : Real.log ρ < Real.log r_out := Real.log_lt_log (by linarith) (by linarith)
  have harg_ne_pi : Complex.arg (spatialGraphProjection 0 1 x) ≠ Real.pi := by
    intro harg
    have hEqAnn := cm1SpanningHeight_eq_annulus (u := u_g) (θ₀ := 6 * Real.pi) (r₀ := r_box) (ρ := ρ_plus)
      (by linarith : 0 < r_box) (by rw [hnorm_Fc]; linarith) (by rw [hnorm_Fc]; linarith)
    rw [hEqAnn] at hFc2_eq
    unfold cm1SpanningAnnulus at hFc2_eq
    dsimp only at hFc2_eq
    have ht1_val : (Complex.arg (spatialGraphProjection 0 1 x) + Real.pi) / (2 * Real.pi) = 1 := by
      rw [harg]; field_simp [Real.pi_pos.ne']; ring
    rw [ht1_val, sub_self, zero_mul, one_mul, zero_add, hnorm_Fc, harg] at hFc2_eq
    let w_bad : ℂ := (Real.log ρ : ℂ) + ((6 * Real.pi + Real.pi : ℝ) : ℂ) * I
    have hwbad_R : w_bad ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨by simp [w_bad, hlog_lo],
        by simp [w_bad, hlog_hi],
        by simp [w_bad]; linarith [Real.pi_pos],
        by simp [w_bad, hN1_cast]; nlinarith [Real.pi_pos]⟩
    have hY_bad : Y (Ψ_g w_bad) = x := by
      have hgr : Y (Ψ_g w_bad) = logarithmicGraph u_g w_bad := by simpa using hmg.graph w_bad hwbad_R
      rw [hgr]
      have hexp : Complex.exp w_bad = spatialGraphProjection 0 1 x := by
        have hpolar := Complex.norm_mul_exp_arg_mul_I (spatialGraphProjection 0 1 x)
        rw [hnorm_Fc, harg] at hpolar
        rw [← hpolar]
        dsimp only [w_bad]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith : 0 < ρ)]
        congr 1
        have h6 : ((6 * Real.pi + Real.pi : ℝ) : ℂ) * I =
            (Real.pi : ℂ) * I + ((3 : ℕ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
        rw [h6, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      ext i; fin_cases i
      · exact congrArg Complex.re hexp
      · exact congrArg Complex.im hexp
      · exact hFc2_eq.symm
    have hp_eq : p = coordinateToEuclidean (Y (Ψ_g w_bad)) := by
      rw [hY_bad]; exact (surfaceEuclidean_toCartesian p).symm
    exact hp_avoid (Ψ_g w_bad) (hΨ_U w_bad hwbad_R) hp_eq
  have harg_Ioo : Complex.arg (spatialGraphProjection 0 1 x) ∈ Ioo (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) harg_ne_pi⟩
  have hsandwich :
      u_g ((Real.log ρ : ℂ) + ((8 * Real.pi + Complex.arg (spatialGraphProjection 0 1 x) : ℝ) : ℂ) * I) < x 2 ∧
      x 2 < u_g ((Real.log ρ : ℂ) + ((6 * Real.pi + Complex.arg (spatialGraphProjection 0 1 x) : ℝ) : ℂ) * I) := by
    have hEqAnn := cm1SpanningHeight_eq_annulus (u := u_g) (θ₀ := 6 * Real.pi) (r₀ := r_box) (ρ := ρ_plus)
      (by linarith : 0 < r_box) (by rw [hnorm_Fc]; linarith) (by rw [hnorm_Fc]; linarith)
    rw [hEqAnn] at hFc2_eq
    unfold cm1SpanningAnnulus at hFc2_eq
    dsimp only at hFc2_eq
    rw [hnorm_Fc] at hFc2_eq
    set αs := Complex.arg (spatialGraphProjection 0 1 x)
    set t := (αs + Real.pi) / (2 * Real.pi)
    have ht_pos : 0 < t := div_pos (by linarith [harg_Ioo.1]) (by positivity)
    have ht_lt1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith [harg_Ioo.2])
    let w_hi : ℂ := (Real.log ρ : ℂ) + ((6 * Real.pi + αs : ℝ) : ℂ) * I
    have hw_hi_R : w_hi ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨by simp [w_hi, hlog_lo],
        by simp [w_hi, hlog_hi],
        by simp [w_hi]; linarith [harg_Ioo.1, Real.pi_pos],
        by simp [w_hi, hN1_cast]; nlinarith [harg_Ioo.2, Real.pi_pos]⟩
    have hw_step : w_hi + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((8 * Real.pi + αs : ℝ) : ℂ) * I := by
      dsimp only [w_hi, logarithmicGraphStep]; push_cast; ring
    have hw_lo_R : w_hi + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
      rw [hw_step]
      exact ⟨by simp [hlog_lo],
        by simp [hlog_hi],
        by simp; linarith [harg_Ioo.1, Real.pi_pos],
        by simp [hN1_cast]; nlinarith [harg_Ioo.2, Real.pi_pos]⟩
    have hlt := hdec w_hi hw_hi_R hw_lo_R
    rw [hw_step] at hlt
    have heq68 : (6 * Real.pi + 2 * Real.pi + αs : ℝ) = 8 * Real.pi + αs := by ring
    rw [heq68] at hFc2_eq
    rw [hFc2_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨hnorm_Fc, harg_Ioo, hsandwich.1, hsandwich.2⟩

/-! ### 2. Full disk-isolated `T_I` push-off F6 disk with `Near`, channel hit & escape path -/

/-- **Unconditional disk-isolated F6 Morrey push-off disk with connected `Near` arc, strict
inter-sheet channel hit `c`, and escape path `η`.** -/
theorem cm1_pushoff_disk_with_escape_and_channel
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_S : ℝ} (hR_S : 0 < R_S)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_S → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R_S))
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_S)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out ε_g M_u : ℝ} {N₁ : ℕ}
    (hN₁ : 1 ≤ N₁) (hr_in : 0 < r_in) (hMu : 0 < M_u)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    (hu_bdd : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), |u_g w| ≤ M_u)
    {r_box x_P ρ ρ_plus r₀_II R_F H η a_slab : ℝ}
    (hr_box : r_in < r_box) (hx_P : r_box < x_P) (hρ : x_P < ρ)
    (hρ_plus : ρ < ρ_plus) (hr₀_II : ρ_plus < r₀_II) (hr_out : r₀_II < r_out)
    (hR_F_pos : 0 < R_F) (hR_F_lt : R_F < R_S)
    (hH : 2 * M_u < H) (hη : 0 < η)
    (ha_slab : x_P < a_slab)
    (hR_F_box : r₀_II ^ 2 + (H + η) ^ 2 < R_F ^ 2)
    (hNBA :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
        ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ρ_plus → |Y q 2| ≤ H + η →
        Y q 2 ≠ cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 (Y q)))
    {S_av : Set 𝔼} (hSav_closed : IsClosed S_av)
    (hSav_ball : ∀ y ∈ S_av, ‖y‖ < R_F)
    (hSav_Kin : Disjoint S_av ((coordinateToEuclidean ∘ Y) '' cm1PushoffInnerStrip Ψ_g r_box x_P N₁))
    (hSav_nodal :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      Disjoint S_av ((coordinateToEuclidean ∘ Y) '' (connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b))) :
    ∃ (S_disk Ω : Set 𝔼) (ℓ : ℝ), 0 < ℓ ∧
      ∃ (h : IsTubeRegionBarrier S_disk Ω (0 : 𝔼) R_S (6 * ℓ)
          (tubeBarrier Ω S_disk (0 : 𝔼) R_S (3 * ℓ)))
        (γU : freeLoop h.positive) (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
        IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
        IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
          h.positive h.mem_positive) γU q ∧
        SmoothDiskExtension (E := 𝔼) q Q ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          tubeBarrier Ω S_disk (0 : 𝔼) R_S (3 * ℓ) (Q z) = 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
        (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1 ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, (Q z : 𝔼) ∈ ball (0 : 𝔼) R_S) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ m ∈ U, (Q z : 𝔼) ≠ coordinateToEuclidean (Y m)) ∧
        (∀ θ : loopCircle, (γU θ : 𝔼) ∉ S_av) ∧
        let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
        ∃ (Near : Set ℂ) (c : ℂ) (τ_end : ℝ),
          Near ⊆ sphere (0 : ℂ) 1 ∧ IsPreconnected Near ∧
          (∀ z ∈ Near, |F z 0| ≤ a_slab) ∧
          (∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → R_F ≤ ‖(Q z : 𝔼)‖) ∧
          c ∈ ball (0 : ℂ) 1 ∧
          ‖spatialGraphProjection 0 1 (F c)‖ = ρ ∧
          Complex.arg (spatialGraphProjection 0 1 (F c)) ∈ Ioo (-Real.pi) Real.pi ∧
          u_g ((Real.log ρ : ℂ) + ((8 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (F c)) : ℝ) : ℂ) * I) < F c 2 ∧
          F c 2 < u_g ((Real.log ρ : ℂ) + ((6 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (F c)) : ℝ) : ℂ) * I) ∧
          (complexCircleTraversal τ_end : ℂ) ∈ Near ∧
          JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ < r₀_II ∧
            |F z 2| < H + η} c (complexCircleTraversal τ_end) ∧
          param_disk_recov_escape F Near r₀_II c := by
  classical
  let g : (Fin 3 → ℝ) → ℝ := fun x => max (‖spatialGraphProjection 0 1 x‖ - ρ) (|x 2| - H)
  let hf : (Fin 3 → ℝ) → ℝ := fun x =>
    x 2 - cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 x)
  have hg_cont : Continuous g :=
    ((spatialGraphProjection 0 1).continuous.norm.sub continuous_const).max
      ((continuous_apply 2).abs.sub continuous_const)
  have hhf_cont : Continuous hf := by
    refine (continuous_apply 2).sub ?_
    refine (cm1SpanningHeight_continuous (by linarith : 0 < r_box) (by linarith : r_box ≤ ρ_plus) ?_).comp
      (spatialGraphProjection 0 1).continuous
    intro z hz
    have hzR : z ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
      have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
      refine ⟨(Real.log_lt_log hr_in hr_box).trans_le hz.1,
        hz.2.1.trans_lt (Real.log_lt_log (by linarith) (hr₀_II.trans hr_out)),
        by linarith [hz.2.2.1, Real.pi_pos],
        by rw [hN1_cast]; nlinarith [hz.2.2.2, Real.pi_pos]⟩
    exact (hmg.smooth z hzR).continuousAt.continuousWithinAt
  -- 1. Build smooth embedded 4-region push-off loop `(φ, n)` inside `X '' U`.
  obtain ⟨φ, n, t_far, t₀, t₁, δ_g, δ_sign, δ_hf, δ_av, δ_rad, δ_slab,
      htfar_pos, htfar_t0, ht01, ht1_lt1,
      hδg_pos, hδsign_pos, hδhf_pos, hδav_pos, hδrad_pos, hδslab_pos,
      hφ_sm, hn_sm, hφ_surf, hφ_ball, hφ_inj, hφ_imm,
      hφ_in, hφ_t0, hφ_t1, hφ_out, hφ_slab, hφ_far, hφ_av⟩ :=
    cm1_pushoff_four_region_loop embedded regular minimal hR_S hUopen hUdisk hUmaps hUfr
      hN₁ hr_in hMu hmg hΨ_U hdec hu_bdd hr_box hx_P hρ hρ_plus hr₀_II hr_out hR_F_pos hR_F_lt hH hη
      ha_slab hR_F_box hNBA hSav_closed hSav_ball hSav_Kin hSav_nodal
  -- 2. Isolate disk `U` via `cm1_disk_isolated_collar` and pick positive-side component `Ω`.
  obtain ⟨m₀, hm₀_U, hm₀_eq, hm₀_norm⟩ := hφ_surf 0 (mem_closedBall_self zero_le_one)
  obtain ⟨S_disk, r_iso, hr_iso, -, hS_closed, hS_sub, -, hS_ball, hInfEq, hMemEq⟩ :=
    cm1_disk_isolated_collar embedded regular hR_S hUopen hm₀_U hUdisk hUmaps hUfr transverse
  obtain ⟨Ω, hΩ_open, hΩ_sub, hΩ_clopen, hΩ_side⟩ :=
    cm1_disk_isolated_auto_side_component embedded regular hS_closed hS_sub (hUmaps hm₀_U) hm₀_norm
  have hside0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω := by rwa [hm₀_eq]
  have hφ_surfS : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      φ z ∈ S_disk ∧ TubeUnitNormalAt Y m (n z) := fun z hz => by
    obtain ⟨m, hmU, h1, h2⟩ := hφ_surf z hz
    have hmem : φ z ∈ S_disk ∩ ball (0 : 𝔼) R_S := by rw [hS_ball]; exact ⟨m, hmU, h1.symm⟩
    exact ⟨m, h1, hmem.1, h2⟩
  -- 3. Obtain the disk-isolated `T_I` push-off family for `0 < ℓ < ℓ₀`.
  obtain ⟨ℓ₀, hℓ₀_pos, hpush_fam⟩ :=
    cm1_disk_isolated_TI_pushoff_with_escape_path embedded regular minimal hR_S transverse
      hr_iso hS_closed hS_sub hInfEq hMemEq hΩ_open hΩ_sub hΩ_clopen
      hφ_sm hn_sm hφ_surfS hφ_ball hφ_inj hφ_imm hside0
  -- 4. Uniform continuity of `g ∘ cart` and `hf ∘ cart` on `closedBall (0 : 𝔼) R_S`.
  obtain ⟨ε_p, hεp_pos, hεp_g, hεp_sign, hεp_hf⟩ :
      ∃ ε_p : ℝ, 0 < ε_p ∧ ε_p ≤ δ_g / 2 ∧ ε_p ≤ δ_sign / 2 ∧ ε_p ≤ δ_hf / 2 :=
    ⟨min (min (δ_g / 2) (δ_sign / 2)) (δ_hf / 2),
      lt_min (lt_min (by positivity) (by positivity)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have huc_g := (isCompact_closedBall (0 : 𝔼) R_S).uniformContinuousOn_of_continuous
    (hg_cont.comp surfaceCartesianEquiv.continuous).continuousOn
  have huc_hf := (isCompact_closedBall (0 : 𝔼) R_S).uniformContinuousOn_of_continuous
    (hhf_cont.comp surfaceCartesianEquiv.continuous).continuousOn
  obtain ⟨δ_ug, hδug_pos, hδug⟩ := Metric.uniformContinuousOn_iff.mp huc_g ε_p hεp_pos
  obtain ⟨δ_uhf, hδuhf_pos, hδuhf⟩ := Metric.uniformContinuousOn_iff.mp huc_hf ε_p hεp_pos
  obtain ⟨ℓ, hℓ_pos, hℓ_lt0, h3ℓ_ug, h3ℓ_uhf, h3ℓ_av, h3ℓ_rad, h3ℓ_slab, h3ℓ_ρ, h3ℓ_η⟩ :
      ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < ℓ₀ ∧ 3 * ℓ < δ_ug ∧ 3 * ℓ < δ_uhf ∧ 3 * ℓ < δ_av ∧
        3 * ℓ < δ_rad ∧ 3 * ℓ < δ_slab ∧ 3 * ℓ < ρ_plus - ρ ∧ 3 * ℓ < η := by
    let ℓ' : ℝ := min (ℓ₀ / 2) (min (δ_ug / 4) (min (δ_uhf / 4) (min (δ_av / 4)
      (min (δ_rad / 4) (min (δ_slab / 4) (min ((ρ_plus - ρ) / 4) (η / 4)))))))
    refine ⟨ℓ', lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (by positivity))))))),
      (min_le_left _ _).trans_lt (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : ℓ' ≤ δ_ug / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
    · have h : ℓ' ≤ δ_uhf / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · have h : ℓ' ≤ δ_av / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
    · have h : ℓ' ≤ δ_rad / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))); linarith
    · have h : ℓ' ≤ δ_slab / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))); linarith
    · have h : ℓ' ≤ (ρ_plus - ρ) / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))); linarith
    · have h : ℓ' ≤ η / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))); linarith
  -- 5. Instantiate the F6 Morrey disk `Q` at `ℓ`.
  obtain ⟨h, γU, hγ_sm, hγ_form, -, q, Q, hq, hQ, hcore, hharm, hinΩB, hReg, hescape⟩ :=
    hpush_fam ℓ hℓ_pos hℓ_lt0
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have hQ_avoid_U : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ m ∈ U, (Q z : 𝔼) ≠ coordinateToEuclidean (Y m) := by
    intro z hz m hm heq
    have hS : (Q z : 𝔼) ∈ S_disk := by
      have : (Q z : 𝔼) ∈ S_disk ∩ ball (0 : 𝔼) R_S := by rw [hS_ball]; exact ⟨m, hm, heq.symm⟩
      exact this.1
    exact (hΩ_sub (hinΩB z hz).1).2 hS
  -- Boundary perturbation estimates for `γU (u : loopCircle)` vs `φ (complexCircleTraversal u)`.
  have hγ_dist : ∀ u : ℝ,
      dist (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u)) = 3 * ℓ := fun u => by
    rw [hγ_form u]
    have hnorm_n : ‖n (circleMap 0 1 (2 * Real.pi * u))‖ = 1 := by
      obtain ⟨_, -, -, hn⟩ := hφ_surf (circleMap 0 1 (2 * Real.pi * u))
        (sphere_subset_closedBall (circleMap_mem_sphere 0 (by norm_num) _))
      exact hn.1
    change dist (φ (circleMap 0 1 (2 * Real.pi * u)) + (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * u)))
      (φ (circleMap 0 1 (2 * Real.pi * u))) = 3 * ℓ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm_n, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hγ_ball : ∀ u : ℝ, (γU (u : loopCircle) : 𝔼) ∈ closedBall (0 : 𝔼) R_S := fun u => by
    obtain ⟨σ, hσ, htr⟩ := hq.trace
    obtain ⟨ψ, hψc, hψσ, hψdir⟩ := hσ
    have hsurj : ∃ s : ℝ, (ψ s : loopCircle) = (u : loopCircle) := by
      rcases hψdir with ⟨-, hper⟩ | ⟨-, hper⟩
      · obtain ⟨s, hs⟩ := cm1_periodic_shift_surj hψc hper u; exact ⟨s, by rw [hs]⟩
      · obtain ⟨s, hs⟩ := cm1_periodic_shift_surj hψc.neg
          (fun t => by change -(ψ (t + 1)) = -(ψ t) + 1; rw [hper]; ring) (-u)
        change -(ψ s) = -u at hs
        have hsu : ψ s = u := by linarith
        exact ⟨s, by rw [hsu]⟩
    obtain ⟨s, hs⟩ := hsurj
    have heq : (γU (u : loopCircle) : 𝔼) = (Q (complexCircleTraversal s) : 𝔼) := by
      have h1 : (Q (diskBoundary (s : loopCircle) : ℂ) : 𝔼) = (q (diskBoundary (s : loopCircle)) : 𝔼) :=
        congrArg Subtype.val (hQ.1 (diskBoundary (s : loopCircle)))
      have h2 : (q (diskBoundary (s : loopCircle)) : 𝔼) = (γU (σ (s : loopCircle)) : 𝔼) := by
        have := congrArg (fun f : freeLoop h.positive => (f (s : loopCircle) : 𝔼)) htr
        exact this
      have hbd : (diskBoundary (s : loopCircle) : ℂ) = (complexCircleTraversal s : ℂ) := by
        rw [diskBoundary_coe]; simp [complexCircleTraversal, circleMap]
      rw [← hs, hψσ s, ← h2, ← h1, hbd]
    rw [heq]; exact ball_subset_closedBall (hinΩB _ (sphere_subset_closedBall (complexCircleTraversal s).2)).2
  have hγ_notSav : ∀ θ : loopCircle, (γU θ : 𝔼) ∉ S_av := fun θ hmem => by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep θ
    have h1 := hφ_av (complexCircleTraversal u) (complexCircleTraversal u).2 _ hmem
    have h2 := hγ_dist u
    rw [dist_comm] at h2
    linarith
  -- 6. Reparametrize boundary via `IsWeaklyMonotoneOnce` of `hq.trace`.
  obtain ⟨σ, hσ, htr⟩ := hq.trace
  obtain ⟨ψ, τ₀, τ₁, sign, Near, hψσ, hτ01, hτ10, hsign_cases, hNear_sub, hNear_conn, hτ1_Near,
      hIcc_in, hIcc_out, hsign1, hsignm1, hNear_u, hFar_u⟩ :=
    cm1_monotone_lift_reparam hσ htfar_pos htfar_t0 ht01 ht1_lt1
  have hQ_trav : ∀ t : ℝ, (Q (complexCircleTraversal t) : 𝔼) = (γU (ψ t : loopCircle) : 𝔼) := fun t => by
    have h1 : (Q (diskBoundary (t : loopCircle) : ℂ) : 𝔼) = (q (diskBoundary (t : loopCircle)) : 𝔼) :=
      congrArg Subtype.val (hQ.1 (diskBoundary (t : loopCircle)))
    have h2 : (q (diskBoundary (t : loopCircle)) : 𝔼) = (γU (σ (t : loopCircle)) : 𝔼) :=
      congrArg (fun f : freeLoop h.positive => (f (t : loopCircle) : 𝔼)) htr
    have hbd : (diskBoundary (t : loopCircle) : ℂ) = (complexCircleTraversal t : ℂ) := by
      rw [diskBoundary_coe]; simp [complexCircleTraversal, circleMap]
    rw [← hbd, h1, h2, hψσ t]
  -- Coordinate and projection 1-Lipschitz helpers.
  have hcoord_lip : ∀ (x y : 𝔼) (i : Fin 3), |surfaceCartesianEquiv x i - surfaceCartesianEquiv y i| ≤ dist x y := by
    intro x y i
    have h := PiLp.norm_apply_le (x - y) i
    rw [← dist_eq_norm, Real.norm_eq_abs] at h
    exact h
  have hproj_lip : ∀ x y : 𝔼,
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
        spatialGraphProjection 0 1 (surfaceCartesianEquiv y)‖ ≤ dist x y := by
    intro x y
    have hsq : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
        spatialGraphProjection 0 1 (surfaceCartesianEquiv y)‖ ^ 2 ≤ dist x y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Complex.sub_re, Complex.sub_im,
        spatialGraphProjection]
      change (x.ofLp 0 - y.ofLp 0) * (x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1) * (x.ofLp 1 - y.ofLp 1) ≤
        (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 + (x.ofLp 2 - y.ofLp 2) ^ 2
      nlinarith only
    nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
      spatialGraphProjection 0 1 (surfaceCartesianEquiv y)), dist_nonneg (x := x) (y := y)]
  -- Verify `Near` slab bound and `sphere 0 1 \ Near` far norm bound!
  have hNear_slab : ∀ z ∈ Near, |F z 0| ≤ a_slab := by
    intro z hz
    obtain ⟨t, rfl, u, hu, hψu⟩ := hNear_u z hz
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by
      rw [hQ_trav t, hψu]
    have h1 := hφ_slab u hu
    have h2 := hcoord_lip (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u)) 0
    rw [hγ_dist u] at h2
    dsimp only [F]; rw [hQeq]
    have htri := abs_sub_abs_le_abs_sub (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼) 0)
      (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 0)
    linarith
  have hFar_big : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → R_F ≤ ‖(Q z : 𝔼)‖ := by
    intro z hz hzNot
    obtain ⟨t, rfl, u, hu, hψu⟩ := hFar_u z hz hzNot
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by
      rw [hQ_trav t, hψu]
    have h1 := hφ_far u hu
    have h2 : ‖φ (complexCircleTraversal u)‖ - ‖(γU (u : loopCircle) : 𝔼)‖ ≤ 3 * ℓ := by
      have := norm_sub_norm_le (φ (complexCircleTraversal u)) (γU (u : loopCircle) : 𝔼)
      rw [← dist_eq_norm, dist_comm, hγ_dist u] at this; exact this
    rw [hQeq]; linarith
  -- 7. Verify all 5 `(P_side)` conditions for `(g, sign * hf, Rplus, τ₀, τ₁)`!
  let hf_s : (Fin 3 → ℝ) → ℝ := fun x => sign * hf x
  have hhfs_cont : Continuous hf_s := continuous_const.mul hhf_cont
  let Rplus : Set (Fin 3 → ℝ) := {x | ‖spatialGraphProjection 0 1 x‖ < r₀_II ∧ |x 2| < H + η}
  have hRplus_open : IsOpen Rplus :=
    (isOpen_lt (spatialGraphProjection 0 1).continuous.norm continuous_const).inter
      (isOpen_lt (continuous_apply 2).abs continuous_const)
  have hg_sub_Rplus : ∀ x, g x ≤ 0 → x ∈ Rplus := fun x hx => by
    have h1 : ‖spatialGraphProjection 0 1 x‖ - ρ ≤ 0 := (le_max_left _ _).trans hx
    have h2 : |x 2| - H ≤ 0 := (le_max_right _ _).trans hx
    exact ⟨by linarith, by linarith⟩
  have hRplus_rad : ∀ x ∈ Rplus, ‖spatialGraphProjection 0 1 x‖ ≤ r₀_II := fun _ hx => hx.1.le
  have hRplus_near : ∀ z ∈ sphere (0 : ℂ) 1, F z ∈ Rplus → z ∈ Near := by
    intro z hz hR
    by_contra hzNot
    have hbig := hFar_big z hz hzNot
    have hsq : ‖(Q z : 𝔼)‖ ^ 2 < R_F ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hp : (F z 0) ^ 2 + (F z 1) ^ 2 = ‖spatialGraphProjection 0 1 (F z)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
      have h1 : ‖spatialGraphProjection 0 1 (F z)‖ ^ 2 ≤ r₀_II ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hR.1.le 2
      have h2 : (F z 2) ^ 2 ≤ (H + η) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR.2.le 2
      change (F z 0) ^ 2 + (F z 1) ^ 2 + (F z 2) ^ 2 < R_F ^ 2
      nlinarith only [hp, h1, h2, hR_F_box]
    nlinarith only [hbig, hsq, hR_F_pos]
  have hg_close : ∀ u : ℝ,
      |g (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) -
        g (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| < δ_g / 2 := fun u => by
    have h1 := hδug _ (hγ_ball u) _ (ball_subset_closedBall (hφ_ball _ (sphere_subset_closedBall (complexCircleTraversal u).2)))
      (by rw [hγ_dist u]; exact h3ℓ_ug)
    rw [Real.dist_eq] at h1
    exact h1.trans_le hεp_g
  have hhf_close_sign : ∀ u : ℝ,
      |hf (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) -
        hf (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| < δ_sign / 2 := fun u => by
    have h1 := hδuhf _ (hγ_ball u) _ (ball_subset_closedBall (hφ_ball _ (sphere_subset_closedBall (complexCircleTraversal u).2)))
      (by rw [hγ_dist u]; exact h3ℓ_uhf)
    rw [Real.dist_eq] at h1
    exact h1.trans_le hεp_sign
  have hhf_close_hf : ∀ u : ℝ,
      |hf (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) -
        hf (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| < δ_hf / 2 := fun u => by
    have h1 := hδuhf _ (hγ_ball u) _ (ball_subset_closedBall (hφ_ball _ (sphere_subset_closedBall (complexCircleTraversal u).2)))
      (by rw [hγ_dist u]; exact h3ℓ_uhf)
    rw [Real.dist_eq] at h1
    exact h1.trans_le hεp_hf
  have hP_in_strict : ∀ t ∈ Icc τ₀ τ₁, g (F (complexCircleTraversal t)) < 0 := by
    intro t ht
    obtain ⟨u, hu, hψu⟩ := hIcc_in t ht
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by rw [hQ_trav t, hψu]
    dsimp only [F]; rw [hQeq]
    have h1 := hφ_in u hu
    have h2 := (abs_lt.mp (hg_close u)).2
    linarith
  have hP_edge : ∀ t ∈ Icc τ₀ τ₁, g (F (complexCircleTraversal t)) = 0 →
      hf_s (F (complexCircleTraversal t)) ≠ 0 := fun t ht h0 =>
    absurd h0 (hP_in_strict t ht).ne
  have hP_out : ∀ t ∈ Icc τ₁ (τ₀ + 1), g (F (complexCircleTraversal t)) ≤ 0 →
      hf_s (F (complexCircleTraversal t)) ≠ 0 := by
    intro t ht hg_le
    obtain ⟨u, hu, hψu⟩ := hIcc_out t ht
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by rw [hQ_trav t, hψu]
    dsimp only [F] at hg_le ⊢
    rw [hQeq] at hg_le ⊢
    have hp_x : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼))‖ ≤ ρ := by
      have := (le_max_left _ _).trans hg_le; linarith
    have hz_x : |surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼) 2| ≤ H := by
      have := (le_max_right _ _).trans hg_le; linarith
    have hp_y : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u)))‖ ≤ ρ_plus := by
      have h1 := hproj_lip (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u))
      rw [hγ_dist u] at h1
      have h2 := norm_sub_norm_le
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u))))
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)))
      rw [norm_sub_rev] at h2
      linarith
    have hz_y : |surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2| ≤ H + η := by
      have h1 := hcoord_lip (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u)) 2
      rw [hγ_dist u] at h1
      have h2 := abs_sub_abs_le_abs_sub (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2)
        (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼) 2)
      rw [abs_sub_comm] at h2
      linarith
    rcases hφ_out u hu with hfar_y | hhf_y
    · exfalso
      have hsq : ‖φ (complexCircleTraversal u)‖ ^ 2 < R_F ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hp_sq : (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 0) ^ 2 +
            (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 1) ^ 2 =
            ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u)))‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
        have h1 : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u)))‖ ^ 2 ≤ r₀_II ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        have h2 : (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2) ^ 2 ≤ (H + η) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz_y 2
        change (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 0) ^ 2 +
          (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 1) ^ 2 +
          (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2) ^ 2 < R_F ^ 2
        nlinarith only [hp_sq, h1, h2, hR_F_box]
      nlinarith only [hfar_y, hsq, hδrad_pos, hR_F_pos]
    · have hbig : δ_hf ≤ |hf (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| := hhf_y ⟨hp_y, hz_y⟩
      have hcl := hhf_close_hf u
      have hnz : hf (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) ≠ 0 := by
        intro h0; rw [h0, zero_sub, abs_neg] at hcl; linarith
      dsimp only [hf_s]
      exact mul_ne_zero (by rcases hsign_cases with rfl | rfl <;> norm_num) hnz
  have hP_up : 0 < hf_s (F (complexCircleTraversal τ₁)) := by
    dsimp only [hf_s, F]
    rcases hsign_cases with rfl | rfl
    · rw [one_mul, hQ_trav τ₁, (hsign1 rfl).2]
      have h1 := (abs_lt.mp (hhf_close_sign t₁)).1; linarith
    · rw [hQ_trav τ₁, (hsignm1 rfl).2]
      have h1 := (abs_lt.mp (hhf_close_sign t₀)).2; linarith
  have hP_down : hf_s (F (complexCircleTraversal τ₀)) < 0 := by
    dsimp only [hf_s, F]
    rcases hsign_cases with rfl | rfl
    · rw [one_mul, hQ_trav τ₀, (hsign1 rfl).1]
      have h1 := (abs_lt.mp (hhf_close_sign t₀)).2; linarith
    · rw [hQ_trav τ₀, (hsignm1 rfl).1]
      have h1 := (abs_lt.mp (hhf_close_sign t₁)).1; linarith
  -- 8. Run `hescape` to get the hit point `c ∈ ball 0 1`, escape path, and `param_disk_recov_escape`!
  obtain ⟨c, hc_ball, hgc0, hhfsc0, hjoin, hrecov⟩ :=
    hescape hg_cont hhfs_cont hRplus_open hg_sub_Rplus hτ01 hτ10
      (fun t ht => (hP_in_strict t ht).le) hP_edge hP_out hP_up hP_down hRplus_rad hRplus_near
  have hhfc0 : hf (F c) = 0 := by
    dsimp only [hf_s] at hhfsc0
    exact (mul_eq_zero.mp hhfsc0).resolve_left (by rcases hsign_cases with rfl | rfl <;> norm_num)
  -- 9. Analyze `c`: `‖Π(F c)‖ = ρ`, `arg(Π(F c)) ∈ (-π, π)`, and strict sheet sandwich!
  obtain ⟨hnorm_Fc, harg_Ioo, hsand_lo, hsand_hi⟩ :=
    cm1_pushoff_disk_channel_bounds hr_in hMu hr_box hx_P hρ hρ_plus hr₀_II hr_out hH
      hmg hΨ_U hdec hu_bdd (hQ_avoid_U c (ball_subset_closedBall hc_ball)) hgc0 hhfc0
  exact ⟨S_disk, Ω, ℓ, hℓ_pos, h, γU, q, Q, hγ_sm, hq, hQ, hcore, hharm, hReg,
    fun z hz => (hinΩB z hz).2, hQ_avoid_U, hγ_notSav,
    Near, c, τ₁, hNear_sub, hNear_conn, hNear_slab, hFar_big, hc_ball, hnorm_Fc, harg_Ioo,
    hsand_lo, hsand_hi, hτ1_Near, hjoin, hrecov⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_pushoff_disk_with_escape_and_channel
