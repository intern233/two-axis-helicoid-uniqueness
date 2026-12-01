import TwoAxisHelicoid.ParamDiskCrosscutCountingSigma
import TwoAxisHelicoid.ParamDiskCrosscutCountingCircle

/-!
# Cor II.3.1: the crosscut regions `Σ(a, b)` (Prop 5.3)

Prop 5.3 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §5 (CM I
l. 1446–1452, the parts of (II.3.5) that the distance bound uses).

For indices `0 ≤ a < b ≤ m₀ - 1` and a σ-family (Prop 5.2):
* `param_disk_cross_kappa … a b = σ a ∪ φ ({ρ} × [θ' a, θ' b]) ∪ σ b`, an arc from `z a` to `z b`
  (`param_disk_cross_kappa_arc`), meeting the unit circle only at its ends;
* far arcs `α a b ⊆ S¹ ∖ Near` from T9 (`param_disk_cross_far_arcs`, existence
  `param_disk_cross_far_arcs_exist` from (B1): `Near` preconnected);
* `param_disk_cross_loop … a b = κ_{ab} ∪ α a b`, a Jordan curve of the closed disk
  (`param_disk_cross_loop_jordan`); `Σ(a, b)` is its inside.

The data are bundled in `param_disk_cross_setting` (strip (G), η as a continuum `K` with
`K ∩ S¹ ⊆ Near`, the σ-family and the far arcs). Results:
* `param_disk_cross_region_sides` (Prop 5.3 (b), "`n_γ` points into `Σ(a, b)`"): at every angle
  `θ ∈ [2πa + π, 2πb - π]` of the circle `ρ` and every `ε < min (π/2, ρ - r₂, R₂ - ρ)`, the loop
  crosses the box around `(ρ, θ)` exactly along `x.1 = ρ`, the inner half box is outside the loop
  and the outer half box is inside it.
* `param_disk_cross_circle_outside` and `param_disk_cross_region_others` (Prop 5.3 (c)): the rest
  of the circle `ρ` and the arcs `σ c ∖ {z c}`, `c ∉ [a, b]`, are outside the loop.
* `param_disk_cross_region_near` (Prop 5.3 (a)): `Near` is outside the loop.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Definitions -/

/-- `κ_{ab}`: the arc `σ a` (from `z a` back to `y'_a`), the circle `ρ` of the strip from `θ' a`
to `θ' b`, and `σ b`. -/
def param_disk_cross_kappa (φ : ℝ × ℝ → ℂ) (ρ : ℝ) (σ : ℤ → Set ℂ) (θ' : ℤ → ℝ) (a b : ℤ) :
    Set ℂ :=
  σ a ∪ φ '' ({ρ} ×ˢ Icc (θ' a) (θ' b)) ∪ σ b

/-- `λ_{ab} = κ_{ab} ∪ α a b`. Its inside is CM's region `Σ(a, b)`. -/
def param_disk_cross_loop (φ : ℝ × ℝ → ℂ) (ρ : ℝ) (σ : ℤ → Set ℂ) (θ' : ℤ → ℝ)
    (α : ℤ → ℤ → Set ℂ) (a b : ℤ) : Set ℂ :=
  param_disk_cross_kappa φ ρ σ θ' a b ∪ α a b

/-- Far arcs `α a b ⊆ S¹ ∖ Near` from `z a` to `z b` (T9). -/
structure param_disk_cross_far_arcs (Near : Set ℂ) (z : ℤ → ℂ) (m₀ : ℕ)
    (α : ℤ → ℤ → Set ℂ) : Prop where
  arc : ∀ a b : ℤ, 0 ≤ a → a < b → b ≤ (m₀:ℤ) - 1 → param_disk_cross_arc (α a b) (z a) (z b)
  onCircle : ∀ a b : ℤ, 0 ≤ a → a < b → b ≤ (m₀:ℤ) - 1 → α a b ⊆ sphere (0:ℂ) 1
  awayNear : ∀ a b : ℤ, 0 ≤ a → a < b → b ≤ (m₀:ℤ) - 1 → Disjoint (α a b) Near
  relOpen : ∀ a b : ℤ, 0 ≤ a → a < b → b ≤ (m₀:ℤ) - 1 → ∀ w ∈ α a b, w ≠ z a → w ≠ z b →
    ∃ r > 0, ball w r ∩ sphere (0:ℂ) 1 ⊆ α a b

/-- The data of the crosscut regions of Cor II.3.1: the strip (G) on
`[r₂, R₂] × [-π, (2 m₀ - 1) π]`, the radius `ρ` with `4 r₂ < ρ < R₂`, CM's escape continuum `K`
(η) from the inner edge to the unit circle inside `{|Π| ≤ r₂}`, meeting the circle only in `Near`,
the σ-family of Prop 5.2 and far arcs avoiding `Near`. -/
structure param_disk_cross_setting (F : ℂ → Fin 3 → ℝ) (φ : ℝ × ℝ → ℂ) (r₂ R₂ ρ : ℝ) (m₀ : ℕ)
    (θη : ℝ) (K Near : Set ℂ) (e : ℂ) (σ : ℤ → Set ℂ) (z : ℤ → ℂ) (θ' : ℤ → ℝ)
    (α : ℤ → ℤ → Set ℂ) : Prop where
  strip : param_disk_minp_strip F φ r₂ R₂ (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)
  inner : 4 * r₂ < ρ
  outer : ρ < R₂
  etaAngle : θη ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)
  etaConn : IsPreconnected K
  etaStart : φ (r₂, θη) ∈ K
  etaEnd : e ∈ K
  etaSphere : e ∈ sphere (0:ℂ) 1
  etaSub : K ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F q)‖ ≤ r₂}
  etaNear : K ∩ sphere (0:ℂ) 1 ⊆ Near
  sigma : param_disk_cross_sigma F φ r₂ R₂ ρ m₀ σ z θ'
  far : param_disk_cross_far_arcs Near z m₀ α

/-! ### Existence of the far arcs -/

/-- **T9 for all pairs.** If `Near ⊆ S¹` is preconnected and the `z k` are distinct points of
`S¹ ∖ Near`, far arcs exist. -/
theorem param_disk_cross_far_arcs_exist {Near : Set ℂ} (nearSub : Near ⊆ sphere (0:ℂ) 1)
    (connNear : IsPreconnected Near) {z : ℤ → ℂ} {m₀ : ℕ}
    (zS : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → z k ∈ sphere (0:ℂ) 1)
    (zFar : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → z k ∉ Near)
    (zInj : ∀ a b : ℤ, 0 ≤ a → a < b → b ≤ (m₀:ℤ) - 1 → z a ≠ z b) :
    ∃ α : ℤ → ℤ → Set ℂ, param_disk_cross_far_arcs Near z m₀ α := by
  have choice : ∀ a b : ℤ, ∃ α : Set ℂ, 0 ≤ a → a < b → b ≤ (m₀:ℤ) - 1 →
      param_disk_cross_arc α (z a) (z b) ∧ α ⊆ sphere (0:ℂ) 1 ∧ Disjoint α Near ∧
        ∀ w ∈ α, w ≠ z a → w ≠ z b → ∃ r > 0, ball w r ∩ sphere (0:ℂ) 1 ⊆ α := by
    intro a b
    by_cases h : 0 ≤ a ∧ a < b ∧ b ≤ (m₀:ℤ) - 1
    · obtain ⟨ha, hab, hb⟩ := h
      obtain ⟨α, rest⟩ := param_disk_cross_far_arc (zS a ha (by omega)) (zS b (by omega) hb)
        (zInj a b ha hab hb) nearSub connNear (zFar a ha (by omega)) (zFar b (by omega) hb)
      exact ⟨α, fun _ _ _ => rest⟩
    · exact ⟨∅, fun ha hab hb => absurd ⟨ha, hab, hb⟩ h⟩
  choose α spec using choice
  exact ⟨α, fun a b ha hab hb => (spec a b ha hab hb).1,
    fun a b ha hab hb => (spec a b ha hab hb).2.1,
    fun a b ha hab hb => (spec a b ha hab hb).2.2.1,
    fun a b ha hab hb => (spec a b ha hab hb).2.2.2⟩

/-! ### Elementary facts of the setting -/

variable {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} {θη : ℝ} {K Near : Set ℂ}
  {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α : ℤ → ℤ → Set ℂ}

theorem param_disk_cross_mem_loop {a b : ℤ} {w : ℂ} :
    w ∈ param_disk_cross_loop φ ρ σ θ' α a b ↔
      w ∈ σ a ∨ w ∈ φ '' ({ρ} ×ˢ Icc (θ' a) (θ' b)) ∨ w ∈ σ b ∨ w ∈ α a b := by
  simp only [param_disk_cross_loop, param_disk_cross_kappa, mem_union]
  tauto

theorem param_disk_cross_setting.ρdom
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) : ρ ∈ Icc r₂ R₂ :=
  ⟨by linarith [H.inner, H.strip.pos], H.outer.le⟩

theorem param_disk_cross_setting.thetaBounds
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {k : ℤ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ (m₀:ℤ) - 1) :
    2 * Real.pi * k - Real.pi / 2 < θ' k ∧ θ' k < 2 * Real.pi * k + Real.pi / 2 ∧
      -Real.pi < θ' k ∧ θ' k < (2 * (m₀:ℝ) - 1) * Real.pi := by
  have pipos := Real.pi_pos
  have h := abs_lt.mp (H.sigma.angle k hk0 hk1)
  have h0 : (0:ℝ) ≤ k := by exact_mod_cast hk0
  have h1 : (k:ℝ) ≤ (m₀:ℝ) - 1 := by exact_mod_cast hk1
  refine ⟨by linarith [h.1], by linarith [h.2], by nlinarith [h.1], by nlinarith [h.2]⟩

theorem param_disk_cross_setting.thetaDom
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {k : ℤ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ (m₀:ℤ) - 1) : θ' k ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
  ⟨(H.thetaBounds hk0 hk1).2.2.1.le, (H.thetaBounds hk0 hk1).2.2.2.le⟩

theorem param_disk_cross_setting.thetaLt
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) : θ' a + Real.pi < θ' b := by
  have pipos := Real.pi_pos
  have h1 := H.thetaBounds ha (by omega)
  have h2 := H.thetaBounds (by omega : (0:ℤ) ≤ b) hb
  have hab' : (a:ℝ) + 1 ≤ b := by exact_mod_cast hab
  nlinarith [h1.2.1, h2.1]

/-- A point of the strip whose angle is at least `π/2` away from `2πk` is not on `σ k`. -/
theorem param_disk_cross_setting.not_mem_sigma_of_angle
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {k : ℤ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ (m₀:ℤ) - 1) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    (far : Real.pi / 2 ≤ |x.2 - 2 * Real.pi * k|) : φ x ∉ σ k := fun h =>
  absurd (H.sigma.located k hk0 hk1 x hx h) (not_lt.mpr far)

/-- A point with `x₁ ≤ 3ρ/4` is not on any `σ k`. -/
theorem param_disk_cross_setting.not_mem_sigma_of_low
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {k : ℤ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ (m₀:ℤ) - 1) {q : ℂ} (low : F q 0 ≤ 3 * ρ / 4) : q ∉ σ k := fun h =>
  absurd (H.sigma.level k hk0 hk1 h).2 (not_lt.mpr low)

/-! ### `κ_{ab}` and `λ_{ab}` -/

theorem param_disk_cross_kappa_arc
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) :
    param_disk_cross_arc (param_disk_cross_kappa φ ρ σ θ' a b) (z a) (z b) := by
  have pipos := Real.pi_pos
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have da := H.thetaDom ha ha1
  have db := H.thetaDom hb0 hb
  have lt := H.thetaLt ha hab hb
  have arcγ := param_disk_cross_strip_arc H.strip H.ρdom da.1 (by linarith) db.2
  have meet1 : ∀ w ∈ σ a, w ∈ φ '' ({ρ} ×ˢ Icc (θ' a) (θ' b)) → w = φ (ρ, θ' a) := by
    rintro w hw ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have xeq : x = (ρ, x.2) := Prod.ext (mem_singleton_iff.mp hx1) rfl
    rw [xeq] at hw ⊢
    rw [H.sigma.cut a ha ha1 x.2 ⟨da.1.trans hx2.1, hx2.2.trans db.2⟩ hw]
  have meet2 : ∀ w ∈ σ a ∪ φ '' ({ρ} ×ˢ Icc (θ' a) (θ' b)), w ∈ σ b → w = φ (ρ, θ' b) := by
    rintro w (hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) hwb
    · exact absurd hwb (Set.disjoint_left.mp (H.sigma.disjoint a b ha ha1 hb0 hb (by omega)) hw)
    · have xeq : x = (ρ, x.2) := Prod.ext (mem_singleton_iff.mp hx1) rfl
      rw [xeq] at hwb ⊢
      rw [H.sigma.cut b hb0 hb x.2 ⟨da.1.trans hx2.1, hx2.2.trans db.2⟩ hwb]
  exact ((H.sigma.arc a ha ha1).symm.trans arcγ meet1).trans (H.sigma.arc b hb0 hb) meet2

theorem param_disk_cross_kappa_subset
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) :
    param_disk_cross_kappa φ ρ σ θ' a b ⊆ closedBall (0:ℂ) 1 := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have da := H.thetaDom ha ha1
  have db := H.thetaDom hb0 hb
  rintro w ((hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hw)
  · exact (H.sigma.level a ha ha1 hw).1
  · exact ball_subset_closedBall (H.strip.disk ⟨by rw [mem_singleton_iff.mp hx1]; exact H.ρdom,
      da.1.trans hx2.1, hx2.2.trans db.2⟩)
  · exact (H.sigma.level b hb0 hb hw).1

theorem param_disk_cross_loop_subset
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) :
    param_disk_cross_loop φ ρ σ θ' α a b ⊆ closedBall (0:ℂ) 1 :=
  union_subset (param_disk_cross_kappa_subset H ha hab hb)
    ((H.far.onCircle a b ha hab hb).trans sphere_subset_closedBall)

/-- On the unit circle, `κ_{ab}` consists of its two ends. -/
theorem param_disk_cross_kappa_rim
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {w : ℂ} (hw : w ∈ param_disk_cross_kappa φ ρ σ θ' a b)
    (wS : w ∈ sphere (0:ℂ) 1) : w = z a ∨ w = z b := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have notBall : w ∉ ball (0:ℂ) 1 := by
    intro h
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp wS] at h
    exact lt_irrefl _ h
  rcases hw with (hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hw
  · by_contra h
    push Not at h
    exact notBall ((H.sigma.rim a ha ha1).2 ⟨hw, h.1⟩)
  · exact absurd (H.strip.disk ⟨by rw [mem_singleton_iff.mp hx1]; exact H.ρdom,
      (H.thetaDom ha ha1).1.trans hx2.1, hx2.2.trans (H.thetaDom hb0 hb).2⟩) notBall
  · by_contra h
    push Not at h
    exact notBall ((H.sigma.rim b hb0 hb).2 ⟨hw, h.2⟩)

theorem param_disk_cross_loop_jordan
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) :
    param_disk_minp_jordan (param_disk_cross_loop φ ρ σ θ' α a b) :=
  param_disk_cross_jordan_union (param_disk_cross_kappa_arc H ha hab hb) (H.far.arc a b ha hab hb)
    (fun _ hw hα => param_disk_cross_kappa_rim H ha hab hb hw (H.far.onCircle a b ha hab hb hα))

/-! ### Points off the loop -/

/-- A strip point is off `λ_{ab}` if it is off `σ a`, `σ b` and off the circle piece. -/
theorem param_disk_cross_off_loop
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    (offγ : x.1 = ρ → x.2 ∉ Icc (θ' a) (θ' b)) (offA : φ x ∉ σ a) (offB : φ x ∉ σ b) :
    φ x ∉ param_disk_cross_loop φ ρ σ θ' α a b := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  intro h
  rcases param_disk_cross_mem_loop.mp h with h | h | h | h
  · exact offA h
  · obtain ⟨h1, h2⟩ := param_disk_cross_strip_mem_circle H.strip H.ρdom (H.thetaDom ha ha1).1
      (H.thetaDom hb0 hb).2 hx h
    exact offγ h1 h2
  · exact offB h
  · have h1 := mem_sphere_zero_iff_norm.mp (H.far.onCircle a b ha hab hb h)
    have h2 := mem_ball_zero_iff.mp (H.strip.disk hx)
    linarith

/-- The escape continuum misses every loop. -/
theorem param_disk_cross_eta_off
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) :
    Disjoint K (param_disk_cross_loop φ ρ σ θ' α a b) := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have r₂pos := H.strip.pos
  have inner := H.inner
  rw [Set.disjoint_left]
  intro q qK hq
  obtain ⟨qcl, qrad⟩ := H.etaSub qK
  have low : F q 0 ≤ 3 * ρ / 4 := by linarith [param_disk_cross_coord_le_radius (F q)]
  rcases param_disk_cross_mem_loop.mp hq with h | ⟨x, ⟨hx1, hx2⟩, rfl⟩ | h | h
  · exact H.not_mem_sigma_of_low ha ha1 low h
  · have hxdom : x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
      ⟨by rw [mem_singleton_iff.mp hx1]; exact H.ρdom, (H.thetaDom ha ha1).1.trans hx2.1,
        hx2.2.trans (H.thetaDom hb0 hb).2⟩
    rw [param_disk_minp_strip_radius H.strip hxdom, mem_singleton_iff.mp hx1] at qrad
    linarith
  · exact H.not_mem_sigma_of_low hb0 hb low h
  · exact Set.disjoint_left.mp (H.far.awayNear a b ha hab hb) h
      (H.etaNear ⟨qK, H.far.onCircle a b ha hab hb h⟩)

/-- The inner edge of the strip misses every loop. -/
theorem param_disk_cross_edge_off
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {t : ℝ}
    (ht : t ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) :
    φ (r₂, t) ∉ param_disk_cross_loop φ ρ σ θ' α a b := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have r₂pos := H.strip.pos
  have inner := H.inner
  have tdom : (r₂, t) ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
    ⟨⟨le_rfl, H.strip.radii.le⟩, ht⟩
  have low : F (φ (r₂, t)) 0 ≤ 3 * ρ / 4 := by
    rw [param_disk_minp_strip_coord0 H.strip tdom]
    show r₂ * Real.cos t ≤ 3 * ρ / 4
    nlinarith [Real.cos_le_one t]
  refine param_disk_cross_off_loop H ha hab hb tdom (fun h => absurd h (by
    show r₂ ≠ ρ
    linarith)) (H.not_mem_sigma_of_low ha ha1 low) (H.not_mem_sigma_of_low hb0 hb low)

/-- **The escape chain for `λ_{ab}`.** A strip point `φ (r, θ)` whose radial segment down to the
inner edge misses `λ_{ab}` is outside `λ_{ab}`. -/
theorem param_disk_cross_radial_outside
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {r θ : ℝ} (hr : r ∈ Icc r₂ R₂)
    (hθ : θ ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    (radialOff : ∀ s ∈ Icc r₂ r, φ (s, θ) ∉ param_disk_cross_loop φ ρ σ θ' α a b) :
    φ (r, θ) ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) :=
  param_disk_cross_escape H.strip (param_disk_cross_loop_subset H ha hab hb) H.etaAngle H.etaConn
    H.etaStart H.etaEnd H.etaSphere (param_disk_cross_eta_off H ha hab hb) hr hθ radialOff
    (fun _ ht => param_disk_cross_edge_off H ha hab hb (uIcc_subset_Icc hθ H.etaAngle ht))

/-! ### Prop 5.3 (b): the sides of the circle `ρ` between `σ a` and `σ b` -/

/-- **Prop 5.3 (b).** At an angle `θ ∈ [2πa + π, 2πb - π]` of the circle `ρ`, for every small `ε`,
`λ_{ab}` crosses the box around `(ρ, θ)` exactly along `x.1 = ρ`; the inner half box is outside
`λ_{ab}` and the outer half box is inside, i.e. in `Σ(a, b)`. -/
theorem param_disk_cross_region_sides
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {θ : ℝ} (hθ₁ : 2 * Real.pi * a + Real.pi ≤ θ)
    (hθ₂ : θ ≤ 2 * Real.pi * b - Real.pi) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (hεin : ε < ρ - r₂) (hεout : ε < R₂ - ρ) :
    Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆
        Ioo r₂ R₂ ×ˢ Ioo (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) ∧
      (∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε),
        φ x ∈ param_disk_cross_loop φ ρ σ θ' α a b ↔ x.1 = ρ) ∧
      φ '' (Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε)) ⊆
        param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) ∧
      φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆
        param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α a b) := by
  have pipos := Real.pi_pos
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have a0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  have bm : (b:ℝ) ≤ (m₀:ℝ) - 1 := by exact_mod_cast hb
  have ta := H.thetaBounds ha ha1
  have tb := H.thetaBounds hb0 hb
  have box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆
      Ioo r₂ R₂ ×ˢ Ioo (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) := by
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩
  have boxDom : Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) ⊆
      Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) := fun x hx =>
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      (box (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hx))
  have farA : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∉ σ a := by
    intro x hx
    refine H.not_mem_sigma_of_angle ha ha1 (boxDom hx) ?_
    rw [abs_of_pos (by linarith [hx.2.1])]
    linarith [hx.2.1]
  have farB : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∉ σ b := by
    intro x hx
    refine H.not_mem_sigma_of_angle hb0 hb (boxDom hx) ?_
    rw [abs_of_neg (by linarith [hx.2.2])]
    linarith [hx.2.2]
  have crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε),
      φ x ∈ param_disk_cross_loop φ ρ σ θ' α a b ↔ x.1 = ρ := by
    intro x hx
    constructor
    · intro h
      by_contra hne
      exact param_disk_cross_off_loop H ha hab hb (boxDom hx) (fun h1 => absurd h1 hne)
        (farA x hx) (farB x hx) h
    · intro h1
      refine param_disk_cross_mem_loop.mpr (Or.inr (Or.inl ⟨x, ⟨mem_singleton_iff.mpr h1, ?_, ?_⟩,
        rfl⟩))
      · linarith [hx.2.1]
      · linarith [hx.2.2]
  have innerOut : φ '' (Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε)) ⊆
      param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
    rintro _ ⟨x, hx, rfl⟩
    have xbox : x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
      ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
    have hxdom := boxDom xbox
    have xeq : x = (x.1, x.2) := rfl
    rw [xeq]
    refine param_disk_cross_radial_outside H ha hab hb hxdom.1 hxdom.2 ?_
    intro s hs
    have sdom : (s, x.2) ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
      ⟨⟨hs.1, hs.2.trans hxdom.1.2⟩, hxdom.2⟩
    refine param_disk_cross_off_loop H ha hab hb sdom (fun h1 => absurd h1 (by
      show s ≠ ρ
      linarith [hs.2, hx.1.2])) ?_ ?_
    · refine H.not_mem_sigma_of_angle ha ha1 sdom ?_
      show Real.pi / 2 ≤ |x.2 - 2 * Real.pi * a|
      rw [abs_of_pos (by linarith [hx.2.1])]
      linarith [hx.2.1]
    · refine H.not_mem_sigma_of_angle hb0 hb sdom ?_
      show Real.pi / 2 ≤ |x.2 - 2 * Real.pi * b|
      rw [abs_of_neg (by linarith [hx.2.2])]
      linarith [hx.2.2]
  obtain ⟨-, cont, openAt⟩ := param_disk_minp_strip_local H.strip box hε
  refine ⟨box, crossing, innerOut, ?_⟩
  exact param_disk_minp_escape_side_inside (param_disk_cross_loop_jordan H ha hab hb) cont openAt
    crossing (x₀ := (ρ - ε / 2, θ))
    (param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith))
    (innerOut (mem_image_of_mem φ
      (param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith))))

/-! ### Prop 5.3 (c): the rest of the circle `ρ` and the other arcs are outside -/

/-- A point of the circle `ρ` whose angle is joined to an end angle `θe` of the strip (where
`cos θe = -1`) without meeting `[θ' a, θ' b]` lies outside `λ_{ab}`. -/
theorem param_disk_cross_circle_outside
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {t θe : ℝ}
    (ht : t ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    (hθe : θe ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) (cosE : Real.cos θe = -1)
    (apart : Disjoint (uIcc t θe) (Icc (θ' a) (θ' b))) :
    φ (ρ, t) ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have offPiece : ∀ s ∈ uIcc t θe, φ (ρ, s) ∉ param_disk_cross_loop φ ρ σ θ' α a b := by
    intro s hs
    have sdom : (ρ, s) ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
      ⟨H.ρdom, uIcc_subset_Icc ht hθe hs⟩
    have notIn : s ∉ Icc (θ' a) (θ' b) := Set.disjoint_left.mp apart hs
    refine param_disk_cross_off_loop H ha hab hb sdom (fun _ => notIn) ?_ ?_
    · intro h
      exact notIn (by
        rw [H.sigma.cut a ha ha1 s (uIcc_subset_Icc ht hθe hs) h]
        exact ⟨le_rfl, by linarith [H.thetaLt ha hab hb, Real.pi_pos]⟩)
    · intro h
      exact notIn (by
        rw [H.sigma.cut b hb0 hb s (uIcc_subset_Icc ht hθe hs) h]
        exact ⟨by linarith [H.thetaLt ha hab hb, Real.pi_pos], le_rfl⟩)
  have endOut : φ (ρ, θe) ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
    refine param_disk_cross_radial_outside H ha hab hb H.ρdom hθe ?_
    intro s hs
    have sdom : (s, θe) ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
      ⟨⟨hs.1, hs.2.trans H.ρdom.2⟩, hθe⟩
    have low : F (φ (s, θe)) 0 ≤ 3 * ρ / 4 := by
      rw [param_disk_minp_strip_coord0 H.strip sdom]
      show s * Real.cos θe ≤ 3 * ρ / 4
      rw [cosE]
      linarith [hs.1, H.strip.pos]
    exact param_disk_cross_off_loop H ha hab hb sdom
      (fun _ => Set.disjoint_left.mp apart right_mem_uIcc)
      (H.not_mem_sigma_of_low ha ha1 low) (H.not_mem_sigma_of_low hb0 hb low)
  have maps : MapsTo (fun s : ℝ => (ρ, s)) (uIcc t θe)
      (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) :=
    fun s hs => ⟨H.ρdom, uIcc_subset_Icc ht hθe hs⟩
  have conn : IsPreconnected ((fun s : ℝ => φ (ρ, s)) '' uIcc t θe) :=
    isPreconnected_uIcc.image _
      (H.strip.cont.comp (continuous_const.prodMk continuous_id).continuousOn maps)
  have off : Disjoint ((fun s : ℝ => φ (ρ, s)) '' uIcc t θe)
      (param_disk_cross_loop φ ρ σ θ' α a b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    exact offPiece s hs
  exact param_disk_minp_subset_outside conn off ⟨θe, right_mem_uIcc, rfl⟩ endOut
    ⟨t, left_mem_uIcc, rfl⟩

theorem param_disk_cross_cos_end (m₀ : ℕ) : Real.cos ((2 * (m₀:ℝ) - 1) * Real.pi) = -1 := by
  have h := param_disk_cross_cos_odd ((m₀:ℤ) - 1)
  push_cast at h
  rw [show (2 * (m₀:ℝ) - 1) * Real.pi = 2 * Real.pi * ((m₀:ℝ) - 1) + Real.pi by ring]
  exact h

/-- **Prop 5.3 (c).** For `c ∉ [a, b]`, `σ c ∖ {z c}` lies outside `λ_{ab}`. -/
theorem param_disk_cross_region_others
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {c : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ (m₀:ℤ) - 1)
    (hc : c < a ∨ b < c) :
    σ c \ {z c} ⊆ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
  have pipos := Real.pi_pos
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have dc := H.thetaDom hc0 hc1
  have outside_c : θ' c < θ' a ∨ θ' b < θ' c := by
    rcases hc with h | h
    · exact Or.inl (by linarith [H.thetaLt hc0 h ha1])
    · exact Or.inr (by linarith [H.thetaLt hb0 h hc1])
  have m0 : (1:ℝ) ≤ m₀ := by
    have : (1:ℤ) ≤ m₀ := by omega
    exact_mod_cast this
  have endL : -Real.pi ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
    ⟨le_rfl, by nlinarith⟩
  have endR : (2 * (m₀:ℝ) - 1) * Real.pi ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
    ⟨by nlinarith, le_rfl⟩
  have yOut : φ (ρ, θ' c) ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
    rcases outside_c with h | h
    · refine param_disk_cross_circle_outside H ha hab hb dc endL (by rw [Real.cos_neg, Real.cos_pi])
        ?_
      rw [Set.disjoint_left]
      intro s hs hs'
      rw [uIcc_of_ge dc.1] at hs
      linarith [hs.2, hs'.1]
    · refine param_disk_cross_circle_outside H ha hab hb dc endR (param_disk_cross_cos_end m₀) ?_
      rw [Set.disjoint_left]
      intro s hs hs'
      rw [uIcc_of_le dc.2] at hs
      linarith [hs.1, hs'.2]
  have arcc := H.sigma.arc c hc0 hc1
  have yz : φ (ρ, θ' c) ≠ z c := by
    intro h
    have h1 := mem_sphere_zero_iff_norm.mp (H.sigma.rim c hc0 hc1).1
    have h2 := mem_ball_zero_iff.mp
      (H.strip.disk (param_disk_cross_mem_box H.ρdom.1 H.ρdom.2 dc.1 dc.2))
    rw [h] at h2
    linarith
  have off : Disjoint (σ c \ {z c}) (param_disk_cross_loop φ ρ σ θ' α a b) := by
    rw [Set.disjoint_left]
    rintro w ⟨wσ, wz⟩ hw
    rcases param_disk_cross_mem_loop.mp hw with h | ⟨x, ⟨hx1, hx2⟩, rfl⟩ | h | h
    · exact Set.disjoint_left.mp (H.sigma.disjoint c a hc0 hc1 ha ha1 (by omega)) wσ h
    · have xeq : x = (ρ, x.2) := Prod.ext (mem_singleton_iff.mp hx1) rfl
      rw [xeq] at wσ
      have hcut := H.sigma.cut c hc0 hc1 x.2 ⟨(H.thetaDom ha ha1).1.trans hx2.1,
        hx2.2.trans (H.thetaDom hb0 hb).2⟩ wσ
      rcases outside_c with h | h
      · linarith [hx2.1]
      · linarith [hx2.2]
    · exact Set.disjoint_left.mp (H.sigma.disjoint c b hc0 hc1 hb0 hb (by omega)) wσ h
    · have h1 := mem_sphere_zero_iff_norm.mp (H.far.onCircle a b ha hab hb h)
      have h2 := mem_ball_zero_iff.mp ((H.sigma.rim c hc0 hc1).2 ⟨wσ, wz⟩)
      linarith
  exact param_disk_minp_subset_outside arcc.isPreconnected_diff_right off
    ⟨arcc.left_mem, yz⟩ yOut

/-- **Prop 5.3 (a).** `Near` (the part of the boundary circle away from `∂B_{R₀}`), on which
`x₁ ≤ 3ρ/4`, lies outside every loop. -/
theorem param_disk_cross_region_near
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) (nearSub : Near ⊆ sphere (0:ℂ) 1)
    (nearLow : ∀ w ∈ Near, F w 0 ≤ 3 * ρ / 4) :
    Near ⊆ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  intro w hw
  refine param_disk_minp_sphere_outside (param_disk_cross_loop_subset H ha hab hb) (nearSub hw) ?_
  intro h
  rcases param_disk_cross_mem_loop.mp h with h | ⟨x, ⟨hx1, hx2⟩, rfl⟩ | h | h
  · exact H.not_mem_sigma_of_low ha ha1 (nearLow w hw) h
  · have h1 := mem_sphere_zero_iff_norm.mp (nearSub hw)
    have h2 := mem_ball_zero_iff.mp (H.strip.disk ⟨by rw [mem_singleton_iff.mp hx1]; exact H.ρdom,
      (H.thetaDom ha ha1).1.trans hx2.1, hx2.2.trans (H.thetaDom hb0 hb).2⟩)
    linarith
  · exact H.not_mem_sigma_of_low hb0 hb (nearLow w hw) h
  · exact Set.disjoint_left.mp (H.far.awayNear a b ha hab hb) h hw

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_far_arcs_exist
#print axioms TwoAxisHelicoid.param_disk_cross_kappa_arc
#print axioms TwoAxisHelicoid.param_disk_cross_loop_jordan
#print axioms TwoAxisHelicoid.param_disk_cross_off_loop
#print axioms TwoAxisHelicoid.param_disk_cross_radial_outside
#print axioms TwoAxisHelicoid.param_disk_cross_region_sides
#print axioms TwoAxisHelicoid.param_disk_cross_circle_outside
#print axioms TwoAxisHelicoid.param_disk_cross_region_others
#print axioms TwoAxisHelicoid.param_disk_cross_region_near
