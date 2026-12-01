import TwoAxisHelicoid.NormalGraphGauge

/-!
# CM II Lemma 2.15: the first hit is the transversal normal graph

Let `S` be a surface (only its local structure is used) and `X`, `n` a sheet with its normal.
If the normal line of `X` at `z₀` first meets `S` at height `t₀ > 0`, at a point where `S` is
locally the parametrized sheet `Y`, and the intersection is transversal, then near `z₀` the
first-hit height of the normal line is the smooth height `t(z)` of the transversal solution of
`X z + t n z = Y w` (`first_hit_eq_transverse_solution`).

The proof is a compactness argument. On a compact box of base points and heights, the hits
form a compact set; at `z₀` it consists of the trivial hit `(z₀, 0)` (on `X` itself) and of
`(z₀, t₀)`. Near both, solutions of the normal-line equation are unique
(`normal_line_solutions_unique`, the inverse function theorem for `normalLineMap`): near
`(z₀, 0)` the only hit is the trivial one, near `(z₀, t₀)` it is `t(z)`. Away from these two
points there are no hits for `z` close to `z₀`.

The hypotheses on `S` are the local structure of an embedded surface (near `X z₀` and near
the hit point, `S` is the image of the given sheet), compactness of `S` near the segment, and
transversality at both points.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `(z, w, s) ↦ (z, Y w - X z - s n z)` whose zeros (second component) are the hits
of the normal lines of `X` on `Y`. -/
def normalLineMap (X n Y : ℂ → E) (p : ℂ × (ℂ × ℝ)) : ℂ × E :=
  (p.1, Y p.2.1 - X p.1 - p.2.2 • n p.1)

/-- The derivative of `normalLineMap` at a transversal point is an isomorphism (the same
block-triangular computation as in `local_normal_graph_of_transverse`). -/
theorem normalLineMap_inverse_data {X n Y : ℂ → E} {z₀ w₀ : ℂ} {t₀ : ℝ}
    (hX : ContDiffAt ℝ ∞ X z₀) (hn : ContDiffAt ℝ ∞ n z₀) (hY : ContDiffAt ℝ ∞ Y w₀)
    (T : (ℂ × ℝ) ≃L[ℝ] E) (hT : ∀ v : ℂ, ∀ s : ℝ, T (v, s) = fderiv ℝ Y w₀ v - s • n z₀) :
    ∃ DΨ : (ℂ × (ℂ × ℝ)) ≃L[ℝ] (ℂ × E),
      ContDiffAt ℝ ∞ (normalLineMap X n Y) (z₀, (w₀, t₀)) ∧
      HasFDerivAt (normalLineMap X n Y) (DΨ : (ℂ × (ℂ × ℝ)) →L[ℝ] (ℂ × E)) (z₀, (w₀, t₀)) := by
  let a : ℂ × (ℂ × ℝ) := (z₀, (w₀, t₀))
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℝ) => Y p.2.1) a :=
    hY.comp a (contDiffAt_snd.fst)
  have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℝ) => X p.1) a := hX.comp a contDiffAt_fst
  have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℝ) => p.2.2 • n p.1) a :=
    (contDiffAt_snd.snd).smul (hn.comp a contDiffAt_fst)
  have hΨ : ContDiffAt ℝ ∞ (normalLineMap X n Y) a := contDiffAt_fst.prodMk ((h1.sub h2).sub h3)
  let P1 : (ℂ × (ℂ × ℝ)) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℝ)
  let Pw : (ℂ × (ℂ × ℝ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ))
  let Ps : (ℂ × (ℂ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ))
  have d1 : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => Y p.2.1) ((fderiv ℝ Y w₀).comp Pw) a :=
    (hY.differentiableAt (by simp)).hasFDerivAt.comp a Pw.hasFDerivAt
  have d2 : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => X p.1) ((fderiv ℝ X z₀).comp P1) a :=
    (hX.differentiableAt (by simp)).hasFDerivAt.comp a P1.hasFDerivAt
  have dn : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => n p.1) ((fderiv ℝ n z₀).comp P1) a :=
    (hn.differentiableAt (by simp)).hasFDerivAt.comp a P1.hasFDerivAt
  have d3 : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => p.2.2 • n p.1)
      (t₀ • (fderiv ℝ n z₀).comp P1 + Ps.smulRight (n z₀)) a :=
    Ps.hasFDerivAt.smul dn
  have dΨ : HasFDerivAt (normalLineMap X n Y)
      (P1.prod (((fderiv ℝ Y w₀).comp Pw - (fderiv ℝ X z₀).comp P1) -
        (t₀ • (fderiv ℝ n z₀).comp P1 + Ps.smulRight (n z₀)))) a :=
    P1.hasFDerivAt.prodMk ((d1.sub d2).sub d3)
  let DΨ : (ℂ × (ℂ × ℝ)) ≃L[ℝ] (ℂ × E) :=
    ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl ℝ ℂ) T
      (-(fderiv ℝ X z₀ + t₀ • fderiv ℝ n z₀))
  have hL : P1.prod (((fderiv ℝ Y w₀).comp Pw - (fderiv ℝ X z₀).comp P1) -
      (t₀ • (fderiv ℝ n z₀).comp P1 + Ps.smulRight (n z₀))) =
      (DΨ : (ℂ × (ℂ × ℝ)) →L[ℝ] (ℂ × E)) := by
    refine ContinuousLinearMap.ext (fun p => ?_)
    show (p.1, (fderiv ℝ Y w₀ p.2.1 - fderiv ℝ X z₀ p.1) -
        (t₀ • fderiv ℝ n z₀ p.1 + p.2.2 • n z₀)) =
      (p.1, T p.2 + -(fderiv ℝ X z₀ p.1 + t₀ • fderiv ℝ n z₀ p.1))
    refine Prod.ext rfl ?_
    show (fderiv ℝ Y w₀ p.2.1 - fderiv ℝ X z₀ p.1) - (t₀ • fderiv ℝ n z₀ p.1 + p.2.2 • n z₀) =
      T (p.2.1, p.2.2) + -(fderiv ℝ X z₀ p.1 + t₀ • fderiv ℝ n z₀ p.1)
    rw [hT]
    abel
  exact ⟨DΨ, hΨ, dΨ.congr_fderiv hL⟩

/-- **Uniqueness of normal-line hits near a transversal hit.** -/
theorem normal_line_solutions_unique {X n Y : ℂ → E} {z₀ w₀ : ℂ} {t₀ : ℝ}
    (hX : ContDiffAt ℝ ∞ X z₀) (hn : ContDiffAt ℝ ∞ n z₀) (hY : ContDiffAt ℝ ∞ Y w₀)
    (T : (ℂ × ℝ) ≃L[ℝ] E) (hT : ∀ v : ℂ, ∀ s : ℝ, T (v, s) = fderiv ℝ Y w₀ v - s • n z₀) :
    ∃ U ∈ 𝓝 ((z₀, (w₀, t₀)) : ℂ × (ℂ × ℝ)), ∀ p ∈ U, ∀ q ∈ U, p.1 = q.1 →
      X p.1 + p.2.2 • n p.1 = Y p.2.1 → X q.1 + q.2.2 • n q.1 = Y q.2.1 → p = q := by
  obtain ⟨DΨ, hΨ, hDΨ⟩ := normalLineMap_inverse_data (t₀ := t₀) hX hn hY T hT
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hΨ.toOpenPartialHomeomorph (normalLineMap X n Y) hDΨ hne
  refine ⟨φ.source, φ.open_source.mem_nhds (hΨ.mem_toOpenPartialHomeomorph_source hDΨ hne), ?_⟩
  intro p hp q hq h1 hsp hsq
  apply φ.injOn hp hq
  show normalLineMap X n Y p = normalLineMap X n Y q
  have zp : Y p.2.1 - X p.1 - p.2.2 • n p.1 = 0 := by rw [← hsp]; abel
  have zq : Y q.2.1 - X q.1 - q.2.2 • n q.1 = 0 := by rw [← hsq]; abel
  refine Prod.ext h1 ?_
  show Y p.2.1 - X p.1 - p.2.2 • n p.1 = Y q.2.1 - X q.1 - q.2.2 • n q.1
  rw [zp, zq]

/-- **The first hit is the transversal normal graph.** -/
theorem first_hit_eq_transverse_solution {S : Set E} {X n Y : ℂ → E} {z₀ w₁ : ℂ} {t₀ r₀ : ℝ}
    (hX : ContDiffAt ℝ ∞ X z₀) (hn : ContDiffAt ℝ ∞ n z₀) (hY : ContDiffAt ℝ ∞ Y w₁)
    (ht₀ : 0 < t₀) (hit : X z₀ + t₀ • n z₀ = Y w₁)
    (first : ∀ s ∈ Ioo 0 t₀, X z₀ + s • n z₀ ∉ S)
    (T₁ : (ℂ × ℝ) ≃L[ℝ] E) (hT₁ : ∀ v : ℂ, ∀ s : ℝ, T₁ (v, s) = fderiv ℝ Y w₁ v - s • n z₀)
    (T₀ : (ℂ × ℝ) ≃L[ℝ] E) (hT₀ : ∀ v : ℂ, ∀ s : ℝ, T₀ (v, s) = fderiv ℝ X z₀ v - s • n z₀)
    (surfaceY : ∀ᶠ w in 𝓝 w₁, Y w ∈ S)
    (localY : ∀ V ∈ 𝓝 w₁, ∀ᶠ q in 𝓝 (Y w₁), q ∈ S → ∃ w ∈ V, q = Y w)
    (localX : ∀ V ∈ 𝓝 z₀, ∀ᶠ q in 𝓝 (X z₀), q ∈ S → ∃ w ∈ V, q = X w)
    (compactS : IsCompact (S ∩ closedBall (X z₀) r₀)) (hr₀ : t₀ * ‖n z₀‖ < r₀) :
    ∃ t : ℂ → ℝ, t z₀ = t₀ ∧ ContDiffAt ℝ ∞ t z₀ ∧
      ∀ᶠ z in 𝓝 z₀, 0 < t z ∧ X z + t z • n z ∈ S ∧ ∀ s ∈ Ioo 0 (t z), X z + s • n z ∉ S := by
  obtain ⟨w, t, hw0, ht0, hw, ht, rel⟩ := local_normal_graph_of_transverse hX hn hY hit T₁ hT₁
  obtain ⟨U₁, hU₁, uniq₁⟩ := normal_line_solutions_unique (t₀ := t₀) hX hn hY T₁ hT₁
  obtain ⟨U₀, hU₀, uniq₀⟩ :=
    normal_line_solutions_unique (Y := X) (w₀ := z₀) (t₀ := 0) hX hn hX T₀ hT₀
  obtain ⟨ε₁, ε₁pos, hε₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨ε₀, ε₀pos, hε₀⟩ := Metric.mem_nhds_iff.mp hU₀
  have triple {a b : ℂ} {c ε : ℝ} {z w' : ℂ} {s : ℝ} (h1 : dist z a < ε) (h2 : dist w' b < ε)
      (h3 : dist s c < ε) : (z, (w', s)) ∈ ball ((a, (b, c)) : ℂ × (ℂ × ℝ)) ε := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt h1 (max_lt h2 h3)
  have pairDist {a z : ℂ} {c s ε : ℝ} (h : (z, s) ∈ ball ((a, c) : ℂ × ℝ) ε) :
      dist z a < ε ∧ dist s c < ε := by
    rw [mem_ball, Prod.dist_eq] at h
    exact ⟨lt_of_le_of_lt (le_max_left _ _) h, lt_of_le_of_lt (le_max_right _ _) h⟩
  -- the hit map `H(z, s) = X z + s n z`
  let H : ℂ × ℝ → E := fun p => X p.1 + p.2 • n p.1
  have h1X : ContDiffAt ℝ 1 X z₀ := hX.of_le (by simp)
  have h1n : ContDiffAt ℝ 1 n z₀ := hn.of_le (by simp)
  obtain ⟨δ₀, δ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
    ((h1X.eventually (by simp)).and (h1n.eventually (by simp)))
  have cHat (p : ℂ × ℝ) (hp : dist p.1 z₀ < δ₀) : ContinuousAt H p :=
    (((hδ₀ hp).1.continuousAt).comp continuousAt_fst).add
      (continuousAt_snd.smul (((hδ₀ hp).2.continuousAt).comp continuousAt_fst))
  have H₁ : H (z₀, t₀) = Y w₁ := hit
  have H₀ : H (z₀, 0) = X z₀ := by
    show X z₀ + (0:ℝ) • n z₀ = X z₀
    rw [zero_smul, add_zero]
  -- neighbourhoods of the two hits at `z₀`
  obtain ⟨η₁, η₁pos, hη₁⟩ := Metric.eventually_nhds_iff.mp (localY _ (ball_mem_nhds w₁ ε₁pos))
  obtain ⟨η₀, η₀pos, hη₀⟩ := Metric.eventually_nhds_iff.mp (localX _ (ball_mem_nhds z₀ ε₀pos))
  obtain ⟨c₁', c₁'pos, hc₁'⟩ := Metric.eventually_nhds_iff.mp
    ((cHat (z₀, t₀) (by simpa using δ₀pos)).eventually (ball_mem_nhds (H (z₀, t₀)) η₁pos))
  obtain ⟨c₀', c₀'pos, hc₀'⟩ := Metric.eventually_nhds_iff.mp
    ((cHat (z₀, 0) (by simpa using δ₀pos)).eventually (ball_mem_nhds (H (z₀, 0)) η₀pos))
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = min c₁' ε₁ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = min c₀' ε₀ := ⟨_, rfl⟩
  have c₁pos : 0 < c₁ := by rw [hc₁]; exact lt_min c₁'pos ε₁pos
  have c₀pos : 0 < c₀ := by rw [hc₀]; exact lt_min c₀'pos ε₀pos
  have c₁le : c₁ ≤ c₁' ∧ c₁ ≤ ε₁ := by rw [hc₁]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have c₀le : c₀ ≤ c₀' ∧ c₀ ≤ ε₀ := by rw [hc₀]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  -- near `(z₀, 0)` the only hit is the trivial one
  have near₀ : ∀ z s, (z, s) ∈ ball ((z₀, 0) : ℂ × ℝ) c₀ → dist z z₀ < ε₀ →
      H (z, s) ∈ S → s = 0 := by
    intro z s hzs hz hS
    obtain ⟨hz0, hs0⟩ := pairDist hzs
    have hq : H (z, s) ∈ ball (X z₀) η₀ := by
      rw [← H₀]
      exact hc₀' (lt_of_lt_of_le (mem_ball.mp hzs) c₀le.1)
    obtain ⟨w', hw', hq'⟩ := hη₀ (mem_ball.mp hq) hS
    have eq := uniq₀ (z, (w', s)) (hε₀ (triple (lt_of_lt_of_le hz0 c₀le.2) hw'
        (lt_of_lt_of_le hs0 c₀le.2)))
      (z, (z, 0)) (hε₀ (triple hz hz (by simpa using ε₀pos))) rfl hq'
      (by show X z + (0:ℝ) • n z = X z; rw [zero_smul, add_zero])
    exact congrArg (fun p : ℂ × (ℂ × ℝ) => p.2.2) eq
  -- near `(z₀, t₀)` the only hit is `t z`
  have near₁ : ∀ z s, (z, s) ∈ ball ((z₀, t₀) : ℂ × ℝ) c₁ → dist (w z) w₁ < ε₁ →
      dist (t z) t₀ < ε₁ → X z + t z • n z = Y (w z) → H (z, s) ∈ S → s = t z := by
    intro z s hzs hwz htz relz hS
    obtain ⟨hz0, hs0⟩ := pairDist hzs
    have hq : H (z, s) ∈ ball (Y w₁) η₁ := by
      rw [← H₁]
      exact hc₁' (lt_of_lt_of_le (mem_ball.mp hzs) c₁le.1)
    obtain ⟨w', hw', hq'⟩ := hη₁ (mem_ball.mp hq) hS
    have eq := uniq₁ (z, (w', s)) (hε₁ (triple (lt_of_lt_of_le hz0 c₁le.2) hw'
        (lt_of_lt_of_le hs0 c₁le.2)))
      (z, (w z, t z)) (hε₁ (triple (lt_of_lt_of_le hz0 c₁le.2) hwz htz)) rfl hq' relz
    exact congrArg (fun p : ℂ × (ℂ × ℝ) => p.2.2) eq
  -- the window of heights and the compact box
  have nn : 0 ≤ ‖n z₀‖ := norm_nonneg _
  obtain ⟨δ', hδ'⟩ : ∃ d : ℝ, d = min (c₁ / 2) ((r₀ - t₀ * ‖n z₀‖) / (2 * (‖n z₀‖ + 1))) :=
    ⟨_, rfl⟩
  have gap : 0 < r₀ - t₀ * ‖n z₀‖ := by linarith
  have δ'pos : 0 < δ' := by rw [hδ']; exact lt_min (by linarith) (by positivity)
  have δ'c : δ' < c₁ := by rw [hδ']; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have δ'n : δ' * ‖n z₀‖ ≤ (r₀ - t₀ * ‖n z₀‖) / 2 := by
    have hle : δ' ≤ (r₀ - t₀ * ‖n z₀‖) / (2 * (‖n z₀‖ + 1)) := by rw [hδ']; exact min_le_right _ _
    have hpos : 0 < 2 * (‖n z₀‖ + 1) := by positivity
    calc δ' * ‖n z₀‖ ≤ (r₀ - t₀ * ‖n z₀‖) / (2 * (‖n z₀‖ + 1)) * ‖n z₀‖ :=
          mul_le_mul_of_nonneg_right hle nn
      _ ≤ (r₀ - t₀ * ‖n z₀‖) / (2 * (‖n z₀‖ + 1)) * (‖n z₀‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (r₀ - t₀ * ‖n z₀‖) / 2 := by field_simp
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = t₀ + δ' := ⟨_, rfl⟩
  have Lpos : 0 < L := by rw [hL]; linarith
  have gapL : 0 < r₀ - L * ‖n z₀‖ := by rw [hL]; nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (r₀ - L * ‖n z₀‖) / (2 * (1 + L)) := ⟨_, rfl⟩
  have κpos : 0 < κ := by rw [hκ]; positivity
  obtain ⟨dX, dXpos, hdX⟩ := Metric.continuousAt_iff.mp hX.continuousAt κ κpos
  obtain ⟨dn, dnpos, hdn⟩ := Metric.continuousAt_iff.mp hn.continuousAt κ κpos
  obtain ⟨δ, hδ⟩ : ∃ d : ℝ, d = min (min dX dn) δ₀ := ⟨_, rfl⟩
  have δpos : 0 < δ := by rw [hδ]; exact lt_min (lt_min dXpos dnpos) δ₀pos
  have δle : δ ≤ dX ∧ δ ≤ dn ∧ δ ≤ δ₀ := by
    rw [hδ]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  let box : Set (ℂ × ℝ) := closedBall z₀ (δ / 2) ×ˢ Icc 0 L
  have boxBall : ∀ p ∈ box, H p ∈ closedBall (X z₀) r₀ := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    have hz' : dist z z₀ < δ := lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
    have e1 : ‖X z - X z₀‖ < κ := by
      rw [← dist_eq_norm]; exact hdX (lt_of_lt_of_le hz' δle.1)
    have e2 : ‖n z - n z₀‖ < κ := by
      rw [← dist_eq_norm]; exact hdn (lt_of_lt_of_le hz' δle.2.1)
    rw [mem_closedBall, dist_eq_norm]
    have decomp : H (z, s) - X z₀ = (X z - X z₀) + s • (n z - n z₀) + s • n z₀ := by
      show X z + s • n z - X z₀ = (X z - X z₀) + s • (n z - n z₀) + s • n z₀
      rw [smul_sub]
      abel
    rw [decomp]
    have hs0 : 0 ≤ s := hs.1
    have hsL : s ≤ L := hs.2
    calc ‖(X z - X z₀) + s • (n z - n z₀) + s • n z₀‖
        ≤ ‖X z - X z₀‖ + ‖s • (n z - n z₀)‖ + ‖s • n z₀‖ := norm_add₃_le
      _ = ‖X z - X z₀‖ + s * ‖n z - n z₀‖ + s * ‖n z₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ κ + L * κ + L * ‖n z₀‖ := by
          have := mul_le_mul hsL e2.le (norm_nonneg _) Lpos.le
          have := mul_le_mul_of_nonneg_right hsL nn
          linarith
      _ = (r₀ - L * ‖n z₀‖) / 2 + L * ‖n z₀‖ := by rw [hκ]; field_simp
      _ ≤ r₀ := by linarith
  have boxCompact : IsCompact box := (isCompact_closedBall z₀ (δ / 2)).prod isCompact_Icc
  have cH : ContinuousOn H box := fun p hp =>
    (cHat p (lt_of_le_of_lt (mem_closedBall.mp hp.1) (by linarith [δle.2.2]))).continuousWithinAt
  let B : Set (ℂ × ℝ) := box ∩ H ⁻¹' (S ∩ closedBall (X z₀) r₀)
  have Bclosed : IsClosed B :=
    cH.preimage_isClosed_of_isClosed (isClosed_closedBall.prod isClosed_Icc) compactS.isClosed
  have Bcompact : IsCompact B := boxCompact.of_isClosed_subset Bclosed inter_subset_left
  let N : Set (ℂ × ℝ) := ball ((z₀, 0) : ℂ × ℝ) c₀ ∪ ball ((z₀, t₀) : ℂ × ℝ) c₁
  have Nopen : IsOpen N := isOpen_ball.union isOpen_ball
  let K' : Set (ℂ × ℝ) := B ∩ Nᶜ
  have K'compact : IsCompact K' := Bcompact.inter_right Nopen.isClosed_compl
  have imgClosed : IsClosed (Prod.fst '' K') := (K'compact.image continuous_fst).isClosed
  have z₀out : z₀ ∉ Prod.fst '' K' := by
    rintro ⟨⟨z, s⟩, ⟨⟨hbox, hpre⟩, hNc⟩, hfst⟩
    have hz : z = z₀ := hfst
    have hs : s ∈ Icc 0 L := hbox.2
    have hsS : H (z₀, s) ∈ S := by rw [← hz]; exact hpre.1
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · apply hNc
      left
      rw [hz, ← h0]
      exact mem_ball_self c₀pos
    · rcases lt_or_ge s t₀ with hlt | hge
      · exact first s ⟨hpos, hlt⟩ hsS
      · apply hNc
        right
        rw [hz, mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (by linarith)]
        refine max_lt c₁pos ?_
        have : s ≤ L := hs.2
        rw [hL] at this
        linarith
  have W : (Prod.fst '' K')ᶜ ∈ 𝓝 z₀ := imgClosed.isOpen_compl.mem_nhds z₀out
  refine ⟨t, ht0, ht, ?_⟩
  have wNear : ∀ᶠ z in 𝓝 z₀, dist (w z) w₁ < ε₁ := by
    have := hw.continuousAt.eventually (ball_mem_nhds (w z₀) ε₁pos)
    rw [hw0] at this
    exact this
  have tNear : ∀ᶠ z in 𝓝 z₀, dist (t z) t₀ < min (min ε₁ t₀) δ' := by
    have := ht.continuousAt.eventually
      (ball_mem_nhds (t z₀) (lt_min (lt_min ε₁pos ht₀) δ'pos))
    rw [ht0] at this
    exact this
  have wS : ∀ᶠ z in 𝓝 z₀, Y (w z) ∈ S := by
    have surfaceY' : ∀ᶠ w' in 𝓝 (w z₀), Y w' ∈ S := by rw [hw0]; exact surfaceY
    exact hw.continuousAt.eventually surfaceY'
  filter_upwards [W, wNear, tNear, wS, rel, ball_mem_nhds z₀ (lt_min (half_pos δpos) ε₀pos)]
    with z hzW hwz htz hYS relz hzball
  have hz : dist z z₀ < min (δ / 2) ε₀ := hzball
  have htz' : |t z - t₀| < min (min ε₁ t₀) δ' := by rw [← Real.dist_eq]; exact htz
  have tpos : 0 < t z := by
    have := lt_of_lt_of_le htz' ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at this
    linarith
  refine ⟨tpos, by rw [relz]; exact hYS, ?_⟩
  intro s hs hsS
  have hsL : s ≤ L := by
    have := lt_of_lt_of_le htz' (min_le_right _ _)
    rw [abs_lt] at this
    rw [hL]
    linarith [hs.2]
  have inBox : (z, s) ∈ box :=
    ⟨mem_closedBall.mpr (lt_of_lt_of_le hz (min_le_left _ _)).le, ⟨hs.1.le, hsL⟩⟩
  have inB : (z, s) ∈ B := ⟨inBox, hsS, boxBall _ inBox⟩
  have inN : (z, s) ∈ N := by
    by_contra hnot
    exact hzW ⟨(z, s), ⟨inB, hnot⟩, rfl⟩
  rcases inN with h0 | h1
  · have := near₀ z s h0 (lt_of_lt_of_le hz (min_le_right _ _)) hsS
    linarith [hs.1]
  · have := near₁ z s h1 hwz
      (by rw [Real.dist_eq]; exact lt_of_lt_of_le htz' ((min_le_left _ _).trans (min_le_left _ _)))
      relz hsS
    linarith [hs.2]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_line_solutions_unique
#print axioms TwoAxisHelicoid.first_hit_eq_transverse_solution
