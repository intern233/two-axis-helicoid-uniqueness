import TwoAxisHelicoid.CM1LemmaI011

/-!
# CM I Lemma I.0.11 & Prop I.0.16 Step 1 (Half-Space Turn & 360° Exact-Target Catenoid Extension)

Builds the complete line-free thin-slab catenoid-extension engine on top of `TwoAxisHelicoid.CM1LemmaI011`:

1. `cm1Loop4`: continuous 4-segment closed loop on `[0, 4]` assembling `(ν₁⁻¹, γ_prev, ν₂, η⁻¹)`.
2. `cm1_backward_bridge_halfspace_separation`: extends `StandardBackwardBridgeFrom Z K r B p`
   from `(-3B, 0, 0)` to `p₁ = (-8B, 0, 0)` along `(-1, 0, 0)` using `catenoid_monotone_corollary_A10`
   at scale `B / 32`, proving via `cm1_monotone_loop_sweep_contradiction` that the endpoints
   cannot connect in `{q ∈ U | Z q 0 < -35 * B / 10}` (hence are distinct in `B_B(p₁) ∩ U`).
3. `cm1_halfspace_turn_step`: universal inductive half-space turn lemma — given `x₀, y₀ ∈ B_r(p₀)`
   in distinct components of `B_B(p₀) ∩ U` joined by `γ_prev ⊆ {⟨Z q - p₀, e⟩ ≤ B / 5}`,
   extends along `[p₀, p₀ + L • e]` (`L ≥ 2 B`) at scale `B / 32`, proving the new endpoints
   `x₁, y₁ ∈ B_r(p₀ + L • e)` cannot connect in `{q ∈ U | 3 * B / 5 < ⟨Z q - p₀, e⟩}`
   (hence are distinct in `B_B(p₀ + L • e) ∩ U`).
4. `cm1_vertical_point_exact_target_separation`: combines `cm1_critical_projection_backward_bridge`,
   `cm1_backward_bridge_halfspace_separation`, and 4 overlapping 120° compass turns (`West`, `North`,
   `South`, `East`) to shoot from ANY vertical point `p ∈ U` to ANY horizontal target `w_target`
   at distance `≥ 1300 * B` from `Y p`, yielding `z₁, z₂ ∈ B_r(w_target)` and curves `ν₁, ν₂`
   in the `(B / 8)`-tube of `[p_c, w_target]` (`‖p_c - Y p‖ ≤ 180 * B`) that cannot connect in the
   half-space `{q ∈ U | 3 * B / 5 < ⟨Y q - p_c, u'⟩}` (and hence are distinct in `B_{B}(w_target) ∩ U`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Continuous 4-path closed loop on `[0, 4]` -/

/-- Continuous 4-piece closed loop `ℝ → X` traversing `p₁` on `[0,1]`, `p₂` on `[1,2]`,
`p₃` on `[2,3]`, and `p₄` on `[3,4]`, constant outside `[0,4]`. -/
def cm1Loop4 {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a) : ℝ → X :=
  fun t =>
    if t ≤ 1 then p₁ (projIcc 0 1 zero_le_one t)
    else if t ≤ 2 then p₂ (projIcc 0 1 zero_le_one (t - 1))
    else if t ≤ 3 then p₃ (projIcc 0 1 zero_le_one (t - 2))
    else p₄ (projIcc 0 1 zero_le_one (t - 3))

theorem cm1Loop4_continuous {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a) :
    Continuous (cm1Loop4 p₁ p₂ p₃ p₄) := by
  have h1 : Continuous (fun t : ℝ => p₁ (projIcc 0 1 zero_le_one t)) :=
    p₁.continuous.comp continuous_projIcc
  have h2 : Continuous (fun t : ℝ => p₂ (projIcc 0 1 zero_le_one (t - 1))) :=
    p₂.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
  have h3 : Continuous (fun t : ℝ => p₃ (projIcc 0 1 zero_le_one (t - 2))) :=
    p₃.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
  have h4 : Continuous (fun t : ℝ => p₄ (projIcc 0 1 zero_le_one (t - 3))) :=
    p₄.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
  have h34 : Continuous (fun t : ℝ => if t ≤ 3 then p₃ (projIcc 0 1 zero_le_one (t - 2))
      else p₄ (projIcc 0 1 zero_le_one (t - 3))) := by
    refine Continuous.if_le h3 h4 continuous_id continuous_const fun t ht => ?_
    rw [ht]; simp only [show (3 : ℝ) - 2 = 1 by norm_num, show (3 : ℝ) - 3 = 0 by norm_num,
      projIcc_right, projIcc_left]
    change p₃ 1 = p₄ 0; rw [p₃.target, p₄.source]
  have h234 : Continuous (fun t : ℝ => if t ≤ 2 then p₂ (projIcc 0 1 zero_le_one (t - 1))
      else if t ≤ 3 then p₃ (projIcc 0 1 zero_le_one (t - 2))
      else p₄ (projIcc 0 1 zero_le_one (t - 3))) := by
    refine Continuous.if_le h2 h34 continuous_id continuous_const fun t ht => ?_
    rw [ht, ite_eq_left_iff.mpr fun h => absurd (by norm_num : (2 : ℝ) ≤ 3) h]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
      projIcc_right, projIcc_left]
    change p₂ 1 = p₃ 0; rw [p₂.target, p₃.source]
  refine Continuous.if_le h1 h234 continuous_id continuous_const fun t ht => ?_
  rw [ht, ite_eq_left_iff.mpr fun h => absurd (by norm_num : (1 : ℝ) ≤ 2) h]
  simp only [show (1 : ℝ) - 1 = 0 by norm_num, projIcc_right, projIcc_left]
  change p₁ 1 = p₂ 0; rw [p₁.target, p₂.source]

theorem cm1Loop4_closes {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a) :
    cm1Loop4 p₁ p₂ p₃ p₄ 4 = cm1Loop4 p₁ p₂ p₃ p₄ 0 := by
  unfold cm1Loop4
  simp only [show ¬ ((4 : ℝ) ≤ 1) by norm_num, show ¬ ((4 : ℝ) ≤ 2) by norm_num,
    show ¬ ((4 : ℝ) ≤ 3) by norm_num, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
    show (4 : ℝ) - 3 = 1 by norm_num, projIcc_right, projIcc_left]
  change p₄ 1 = p₁ 0; rw [p₄.target, p₁.source]

theorem cm1Loop4_seg1 {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cm1Loop4 p₁ p₂ p₃ p₄ t ∈ range p₁ := by
  unfold cm1Loop4; rw [ite_eq_left_iff.mpr fun h => absurd ht.2 h]; exact mem_range_self _

theorem cm1Loop4_seg2 {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a)
    {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
    cm1Loop4 p₁ p₂ p₃ p₄ t ∈ range p₂ := by
  unfold cm1Loop4
  rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr ht.1),
    ite_eq_left_iff.mpr fun h => absurd ht.2.le h]
  exact mem_range_self _

theorem cm1Loop4_seg3 {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a)
    {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    cm1Loop4 p₁ p₂ p₃ p₄ t ∈ range p₃ := by
  unfold cm1Loop4
  by_cases h2 : t = 2
  · subst h2
    simp only [show ¬ ((2 : ℝ) ≤ 1) by norm_num, le_rfl, ↓reduceIte,
      show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]
    refine ⟨0, ?_⟩; change p₃ 0 = p₂ 1; rw [p₃.source, p₂.target]
  · have h2lt : 2 < t := lt_of_le_of_ne ht.1 (Ne.symm h2)
    rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith),
      ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr h2lt),
      ite_eq_left_iff.mpr fun h => absurd ht.2 h]
    exact mem_range_self _

theorem cm1Loop4_seg4 {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a)
    {t : ℝ} (ht : t ∈ Ioo (3 : ℝ) 4) :
    cm1Loop4 p₁ p₂ p₃ p₄ t ∈ range p₄ := by
  unfold cm1Loop4
  rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith [ht.1]),
    ite_eq_right_iff.mpr fun h => absurd h (by linarith [ht.1]),
    ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr ht.1)]
  exact mem_range_self _

theorem cm1Loop4_mem_union {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p₁ : Path a b) (p₂ : Path b c) (p₃ : Path c d) (p₄ : Path d a)
    {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 4) :
    cm1Loop4 p₁ p₂ p₃ p₄ t ∈ range p₁ ∪ range p₂ ∪ range p₃ ∪ range p₄ := by
  unfold cm1Loop4
  split_ifs
  · exact Or.inl (Or.inl (Or.inl (mem_range_self _)))
  · exact Or.inl (Or.inl (Or.inr (mem_range_self _)))
  · exact Or.inl (Or.inr (mem_range_self _))
  · exact Or.inr (mem_range_self _)

/-! ### 2. Lifting `catenoid_monotone_corollary_A10` into an open disk `V = Opens.mk U hUopen` -/

/-- Pushforward of `catenoid_monotone_tight` along a continuous map. -/
private lemma cm1_monotone_tight_image {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace E] {f : X → Y} (hf : Continuous f) {G : Y → E} {S : Set X} {R : ℝ}
    (h : catenoid_monotone_tight (G ∘ f) S R) :
    catenoid_monotone_tight G (f '' S) R := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have h1 := h p hp q hq
  have hp_mem : p ∈ S ∩ (G ∘ f) ⁻¹' ball (G (f p)) (2 * R + dist (G (f q)) (G (f p))) :=
    connectedComponentIn_nonempty_iff.mp ⟨q, h1⟩
  have hsub : f '' (S ∩ (G ∘ f) ⁻¹' ball (G (f p)) (2 * R + dist (G (f q)) (G (f p)))) ⊆
      f '' S ∩ G ⁻¹' ball (G (f p)) (2 * R + dist (G (f q)) (G (f p))) := by
    rintro _ ⟨x, ⟨hxS, hxB⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, hxB⟩
  exact (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
    ⟨p, mem_connectedComponentIn hp_mem, rfl⟩
    ((Set.image_mono (connectedComponentIn_subset _ _)).trans hsub)
    ⟨q, h1, rfl⟩

/-- Convenience wrapper applying `catenoid_monotone_corollary_A10` at scale `B_c = B / 32`
(tube radius `4 * B_c = B / 8`), lifting the resulting path directly into `V = Opens.mk U hUopen`. -/
theorem cm1_catenoid_segment_in_V
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Z : M → Fin 3 → ℝ} (continuousZ : Continuous Z)
    (regular : ∀ q, RegularImmersionChart Z (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) {K : Set M} (compactK : IsCompact K) (hKU : interior K = U)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = U)
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    (thinZ : ∀ q ∈ U, |Z q 2| ≤ r / 200)
    {p₀ p₁ : Fin 3 → ℝ} (hp0_2 : p₀ 2 = 0) (hp1_2 : p₁ 2 = 0)
    (edge_seg : ∀ u ∈ segment ℝ p₀ p₁, ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖)
    {a : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (hstart : ‖coordinateToEuclidean (Z a.1 - p₀)‖ < r) :
    ∃ (b : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)) (ν : Path a b),
      ‖coordinateToEuclidean (Z b.1 - p₁)‖ < r ∧
      (∀ t, ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (Z (ν t).1 - u)‖ < B / 8) ∧
      catenoid_monotone_tight (fun x : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) =>
        coordinateToEuclidean (Z x.1)) (range ν) (B / 8) := by
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  have hBc_eq : 4 * (B / 32) = B / 8 := by ring
  obtain ⟨za, hza⟩ : a.1 ∈ range χ := image.symm ▸ a.2
  have hthin : ∀ w ∈ segment ℝ p₀ p₁, ∀ x : Schoenflies.Plane, |(Z (χ x) - w) 2| ≤ r / 100 := by
    rintro w ⟨s, t, hs, ht, hst, rfl⟩ x
    have hw2 : (s • p₀ + t • p₁) 2 = 0 := by simp [hp0_2, hp1_2]
    change |Z (χ x) 2 - (s • p₀ + t • p₁) 2| ≤ r / 100
    rw [hw2, sub_zero]
    exact (thinZ (χ x) (image ▸ mem_range_self x)).trans (by linarith)
  have hgap_c : r < B / 32 := by linarith
  obtain ⟨zb, hzb_near, γ, hγ_tube, hγ_tight, -⟩ :=
    catenoid_monotone_corollary_A10 (B := B / 32) continuousZ regular minimal compactK parameter
      (image.trans hKU.symm) hr hgap_c hthin
      (fun w hw q hq => by rw [hBc_eq]; exact edge_seg w hw q hq)
      (by rwa [hza])
  let b : V := ⟨χ zb, show χ zb ∈ U by rw [← image]; exact mem_range_self zb⟩
  let toV : Schoenflies.Plane → V := fun x => ⟨χ x, show χ x ∈ U by rw [← image]; exact mem_range_self x⟩
  have htoV_cont : Continuous toV := parameter.continuous.subtype_mk _
  let ν : Path a b :=
    { toFun := fun t => toV (γ t)
      continuous_toFun := htoV_cont.comp γ.continuous
      source' := Subtype.ext (by change χ (γ 0) = a.1; rw [γ.source, hza])
      target' := Subtype.ext (by change χ (γ 1) = χ zb; rw [γ.target]) }
  refine ⟨b, ν, hzb_near, fun t => ?_, ?_⟩
  · obtain ⟨u, hu, hlt⟩ := hγ_tube t
    exact ⟨u, hu, by rwa [hBc_eq] at hlt⟩
  · have hrange : range ν = toV '' range γ := by
      ext v; constructor
      · rintro ⟨t, rfl⟩; exact ⟨γ t, mem_range_self t, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    rw [hrange]
    refine cm1_monotone_tight_image (G := fun x : V => coordinateToEuclidean (Z x.1)) htoV_cont ?_
    rwa [hBc_eq] at hγ_tight

/-- Helper: distinct components in an open set `O` of `M` lift to distinct components in `V`. -/
private lemma cm1_distinct_components_to_V {M : Type*} [TopologicalSpace M]
    {U : Set M} (hUopen : IsOpen U) {O : Set M} {x y : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (hdist : connectedComponentIn O x.1 ≠ connectedComponentIn O y.1) :
    connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) | q.1 ∈ O} x ≠
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) | q.1 ∈ O} y := by
  intro heq
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let OV : Set V := {q : V | q.1 ∈ O}
  by_cases hxO : x ∈ OV
  · have hy_in : y ∈ connectedComponentIn OV x := by
      rw [heq]; exact mem_connectedComponentIn (by
        have hne : (connectedComponentIn OV x).Nonempty := ⟨x, mem_connectedComponentIn hxO⟩
        rw [heq] at hne
        exact connectedComponentIn_nonempty_iff.mp hne)
    have hsub : (Subtype.val : V → M) '' connectedComponentIn OV x ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩; exact (connectedComponentIn_subset OV x hq)
    have hyM : y.1 ∈ connectedComponentIn O x.1 :=
      (isPreconnected_connectedComponentIn.image Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hxO, rfl⟩ hsub ⟨y, hy_in, rfl⟩
    exact hdist (connectedComponentIn_eq hyM)
  · have hxM : x.1 ∉ O := hxO
    have hyM : y.1 ∉ O := fun hyO => by
      have hne : (connectedComponentIn OV y).Nonempty := ⟨y, mem_connectedComponentIn hyO⟩
      rw [← heq] at hne
      exact hxO (connectedComponentIn_nonempty_iff.mp hne)
    rw [connectedComponentIn_eq_empty hxM, connectedComponentIn_eq_empty hyM] at hdist
    exact hdist rfl

/-- Helper: `¬ JoinedIn H x y` for an open set `H ⊆ V` (with `V ≃ₜ ℂ`) implies distinct components. -/
lemma cm1_distinct_components_of_not_joinedIn
    {M : Type*} [TopologicalSpace M] {U : Set M} (hUopen : IsOpen U)
    (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {H : Set (⟨U, hUopen⟩ : TopologicalSpace.Opens M)} (hHopen : IsOpen H)
    {x y : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)} (hxH : x ∈ H) (hyH : y ∈ H)
    (hnot : ¬ JoinedIn H x y) :
    connectedComponentIn H x ≠ connectedComponentIn H y := by
  intro heq
  have hyC : y ∈ connectedComponentIn H x := by rw [heq]; exact mem_connectedComponentIn hyH
  let H_C : Set ℂ := Φ ⁻¹' H
  have hHC_open : IsOpen H_C := hHopen.preimage Φ.continuous
  have hx_C : Φ.symm x ∈ H_C := by show Φ (Φ.symm x) ∈ H; rw [Φ.apply_symm_apply]; exact hxH
  have hsub_C : Φ.symm '' connectedComponentIn H x ⊆ H_C := by
    rintro _ ⟨q, hq, rfl⟩; show Φ (Φ.symm q) ∈ H; rw [Φ.apply_symm_apply]
    exact connectedComponentIn_subset H x hq
  have hy_CC : Φ.symm y ∈ connectedComponentIn H_C (Φ.symm x) :=
    (isPreconnected_connectedComponentIn.image Φ.symm Φ.symm.continuous.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hxH, rfl⟩ hsub_C ⟨y, hyC, rfl⟩
  have hCC_pc : IsPathConnected (connectedComponentIn H_C (Φ.symm x)) :=
    hHC_open.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hx_C)
  obtain ⟨γ, hγ⟩ := hCC_pc.joinedIn (Φ.symm x) (mem_connectedComponentIn hx_C) (Φ.symm y) hy_CC
  refine hnot ⟨{
    toFun := fun t => Φ (γ t)
    continuous_toFun := Φ.continuous.comp γ.continuous
    source' := by rw [γ.source, Φ.apply_symm_apply]
    target' := by rw [γ.target, Φ.apply_symm_apply] }, fun t => connectedComponentIn_subset H_C (Φ.symm x) (hγ t)⟩

/-- Pure `ℝ^3` ray-avoidance geometry for Step 2 of Lemma I.0.11: any point `w` on the sphere
`‖w - (3B,0,0)‖ = 6.3 B` outside `B_B(-3B,0,0)` with `|w 2| ≤ B / 100` has a horizontal unit
ray `w + τ • v` (`τ ≥ 0`) staying at distance `> 5 * (B / 32)` from the bridge ball
`B_{6.1 B}(3B,0,0)`, the tube `[-8B - B/8, -3B + B/8] × [-B/8, B/8]`, and the half-space
`{q 0 < -3.5 B}`. -/
private lemma cm1_backward_bridge_ray_avoid {B : ℝ} (hB : 0 < B) {w : Fin 3 → ℝ}
    (hw_cr : ‖coordinateToEuclidean (w - ![3 * B, 0, 0])‖ = 63 * B / 10)
    (hw_cb : B ≤ ‖coordinateToEuclidean (w - backwardBridgeCenter B)‖)
    (hw_2 : |w 2| ≤ B / 100) :
    ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ ‖coordinateToEuclidean v‖ = 1 ∧
      ∀ τ : ℝ, 0 ≤ τ →
        (∀ q : Fin 3 → ℝ, q 0 ≤ -3 * B + B / 8 → |q 1| ≤ B / 8 →
          5 * (B / 32) < ‖coordinateToEuclidean (q - (w + τ • v))‖) ∧
        (∀ q : Fin 3 → ℝ, ‖coordinateToEuclidean (q - ![3 * B, 0, 0])‖ < 61 * B / 10 →
          5 * (B / 32) < ‖coordinateToEuclidean (q - (w + τ • v))‖) ∧
        (∀ q : Fin 3 → ℝ, q 0 < -35 * B / 10 →
          5 * (B / 32) < ‖coordinateToEuclidean (q - (w + τ • v))‖) := by
  let c_right : Fin 3 → ℝ := ![3 * B, 0, 0]
  have hcoord_le : ∀ (u : Fin 3 → ℝ) (i : Fin 3), |u i| ≤ ‖coordinateToEuclidean u‖ := fun u i => by
    have h := PiLp.norm_apply_le (coordinateToEuclidean u) i
    simpa [Real.norm_eq_abs] using h
  have hsq_cr : (w 0 - 3 * B) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = (63 * B / 10) ^ 2 := by
    have h := congrArg (· ^ 2) hw_cr
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    change (w 0 - 3 * B) ^ 2 + (w 1 - 0) ^ 2 + (w 2 - 0) ^ 2 = (63 * B / 10) ^ 2 at h
    simpa only [sub_zero] using h
  have hsq_cb : B ^ 2 ≤ (w 0 + 3 * B) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    have h := pow_le_pow_left₀ hB.le hw_cb 2
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    change B ^ 2 ≤ (w 0 - -3 * B) ^ 2 + (w 1 - 0) ^ 2 + (w 2 - 0) ^ 2 at h
    nlinarith only [h]
  have hw0_ge : -3225 * B / 1000 ≤ w 0 := by nlinarith only [hsq_cr, hsq_cb, hB]
  by_cases hcase : 3 * B ≤ w 0
  · refine ⟨![1, 0, 0], rfl, ?_, fun τ hτ => ?_⟩
    · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    · have hray_cr : 63 * B / 10 ≤ ‖coordinateToEuclidean ((w + τ • ![1, 0, 0]) - c_right)‖ := by
        have hsq : (63 * B / 10) ^ 2 ≤ ‖coordinateToEuclidean ((w + τ • ![1, 0, 0]) - c_right)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (63 * B / 10) ^ 2 ≤ (w 0 + τ * 1 - 3 * B) ^ 2 + (w 1 + τ * 0 - 0) ^ 2 +
            (w 2 + τ * 0 - 0) ^ 2
          nlinarith only [hsq_cr, hcase, hτ]
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean ((w + τ • ![1, 0, 0]) - c_right)), hB]
      refine ⟨fun q hq0 _ => ?_, fun q hqcr => ?_, fun q hq0 => ?_⟩
      · have h0 := hcoord_le (q - (w + τ • ![1, 0, 0])) 0
        change |q 0 - (w 0 + τ * 1)| ≤ _ at h0
        linarith [(abs_le.mp h0).1]
      · have htri : ‖coordinateToEuclidean ((w + τ • ![1, 0, 0]) - c_right)‖ ≤
            ‖coordinateToEuclidean (q - (w + τ • ![1, 0, 0]))‖ +
              ‖coordinateToEuclidean (q - c_right)‖ := by
          rw [show (w + τ • ![1, 0, 0]) - c_right =
            -(q - (w + τ • ![1, 0, 0])) + (q - c_right) by abel, map_add, map_neg]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        linarith
      · have h0 := hcoord_le (q - (w + τ • ![1, 0, 0])) 0
        change |q 0 - (w 0 + τ * 1)| ≤ _ at h0
        linarith [(abs_le.mp h0).1]
  · push Not at hcase
    have hw2_sq : (w 2) ^ 2 ≤ (B / 100) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_2 2
    have hw1_sq : (9 * B / 10) ^ 2 ≤ (w 1) ^ 2 := by
      nlinarith only [hsq_cr, hsq_cb, hw2_sq, hcase, hB]
    let sg : ℝ := if 0 ≤ w 1 then 1 else -1
    have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
    have hsg_mul : sg * w 1 = |w 1| := by
      dsimp [sg]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    refine ⟨![0, sg, 0], rfl, ?_, fun τ hτ => ?_⟩
    · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, hsg_sq]
    · have hcross : 0 ≤ τ * (sg * w 1) := by rw [hsg_mul]; exact mul_nonneg hτ (abs_nonneg _)
      have hray_cr : 63 * B / 10 ≤ ‖coordinateToEuclidean ((w + τ • ![0, sg, 0]) - c_right)‖ := by
        have hsq : (63 * B / 10) ^ 2 ≤ ‖coordinateToEuclidean ((w + τ • ![0, sg, 0]) - c_right)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (63 * B / 10) ^ 2 ≤ (w 0 + τ * 0 - 3 * B) ^ 2 + (w 1 + τ * sg - 0) ^ 2 +
            (w 2 + τ * 0 - 0) ^ 2
          nlinarith only [hsq_cr, hsg_sq, hcross, sq_nonneg τ]
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean ((w + τ • ![0, sg, 0]) - c_right)), hB]
      have hray_y : 9 * B / 10 ≤ |w 1 + τ * sg| := by
        have hsq : (9 * B / 10) ^ 2 ≤ (w 1 + τ * sg) ^ 2 := by
          nlinarith only [hw1_sq, hsg_sq, hcross, sq_nonneg τ]
        rw [← sq_abs (w 1 + τ * sg)] at hsq
        nlinarith only [hsq, abs_nonneg (w 1 + τ * sg), hB]
      refine ⟨fun q _ hq1 => ?_, fun q hqcr => ?_, fun q hq0 => ?_⟩
      · have h1c := hcoord_le (q - (w + τ • ![0, sg, 0])) 1
        change |q 1 - (w 1 + τ * sg)| ≤ _ at h1c
        have htri := abs_sub_abs_le_abs_sub (w 1 + τ * sg) (q 1)
        rw [abs_sub_comm] at htri; linarith
      · have htri : ‖coordinateToEuclidean ((w + τ • ![0, sg, 0]) - c_right)‖ ≤
            ‖coordinateToEuclidean (q - (w + τ • ![0, sg, 0]))‖ +
              ‖coordinateToEuclidean (q - c_right)‖ := by
          rw [show (w + τ • ![0, sg, 0]) - c_right =
            -(q - (w + τ • ![0, sg, 0])) + (q - c_right) by abel, map_add, map_neg]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        linarith
      · have h0 := hcoord_le (q - (w + τ • ![0, sg, 0])) 0
        change |q 0 - (w 0 + τ * 0)| ≤ _ at h0
        linarith [(abs_le.mp h0).1]

/-! ### 3. Step 2 of Lemma I.0.11: Half-space separation from `StandardBackwardBridgeFrom` -/

/-- **Line-free CM I Lemma I.0.11 Step 2**: extends `StandardBackwardBridgeFrom Z K r B p`
along `[(-3B, 0, 0), (-8B, 0, 0)]` to `x₁, y₁ ∈ B_r(-8B, 0, 0) ∩ U`, proving they cannot
connect in `{q ∈ U | Z q 0 < -35 * B / 10}` (and hence lie in distinct components of
`B_B(-8B, 0, 0) ∩ U`), with connecting path `γ₁` inside `γ₀ ∪ T_{B/8}([(-3B,0,0), (-8B,0,0)])`. -/
theorem cm1_backward_bridge_halfspace_separation
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Z : M → Fin 3 → ℝ} (continuousZ : Continuous Z)
    (regular : ∀ q, RegularImmersionChart Z (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {K : Set M} (compactK : IsCompact K) (hKU : interior K = U)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = U)
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    (thinZ : ∀ q ∈ U, |Z q 2| ≤ r / 200)
    (edge_seg : ∀ u ∈ segment ℝ (backwardBridgeCenter B) ![-8 * B, 0, 0],
      ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖)
    {p : M} (hbr : StandardBackwardBridgeFrom Z K r B p) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    ∃ (x₁ y₁ : V) (γ₁ : Path x₁ y₁),
      ‖coordinateToEuclidean (Z x₁.1 - ![-8 * B, 0, 0])‖ < r ∧
      ‖coordinateToEuclidean (Z y₁.1 - ![-8 * B, 0, 0])‖ < r ∧
      (∀ t, (-31 * B / 10 ≤ Z (γ₁ t).1 0 ∧ Z (γ₁ t).1 0 ≤ 4 * B ∧ |Z (γ₁ t).1 1| ≤ 4 * B) ∨
        (-8 * B - B / 8 ≤ Z (γ₁ t).1 0 ∧ Z (γ₁ t).1 0 ≤ -3 * B + B / 8 ∧ |Z (γ₁ t).1 1| ≤ B / 8)) ∧
      connectedComponentIn {q : V | Z q.1 0 < -35 * B / 10} x₁ ≠
        connectedComponentIn {q : V | Z q.1 0 < -35 * B / 10} y₁ ∧
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - ![-8 * B, 0, 0])‖ < B} x₁ ≠
        connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - ![-8 * B, 0, 0])‖ < B} y₁ := by
  intro V
  have hB : 0 < B := by linarith
  obtain ⟨_, _, x, y, -, -, -, -, -, hxK, hyK, hx_near, hy_near, hxy_sep, γ₀, -, -, hγ₀⟩ := hbr
  let xV : V := ⟨x, show x ∈ U by rw [← hKU]; exact hxK⟩
  let yV : V := ⟨y, show y ∈ U by rw [← hKU]; exact hyK⟩
  let γ₀V : Path xV yV :=
    { toFun := fun t => ⟨γ₀ t, show γ₀ t ∈ U by rw [← hKU]; exact (hγ₀ t).1⟩
      continuous_toFun := γ₀.continuous.subtype_mk _
      source' := Subtype.ext γ₀.source
      target' := Subtype.ext γ₀.target }
  have hcback_2 : backwardBridgeCenter B 2 = 0 := rfl
  have hp1_2 : (![-8 * B, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  obtain ⟨x₁, ν₁, hx₁_near, hν₁_tube, hν₁_tight⟩ :=
    cm1_catenoid_segment_in_V continuousZ regular minimal hUopen compactK hKU parameter image
      hr hgap thinZ hcback_2 hp1_2 edge_seg (a := xV) hx_near
  obtain ⟨y₁, ν₂, hy₁_near, hν₂_tube, hν₂_tight⟩ :=
    cm1_catenoid_segment_in_V continuousZ regular minimal hUopen compactK hKU parameter image
      hr hgap thinZ hcback_2 hp1_2 edge_seg (a := yV) hy_near
  -- Helper: Euclidean coordinate bound `|v i| ≤ ‖X v‖`.
  have hcoord_le : ∀ (v : Fin 3 → ℝ) (i : Fin 3), |v i| ≤ ‖coordinateToEuclidean v‖ := fun v i => by
    have h := PiLp.norm_apply_le (coordinateToEuclidean v) i
    simpa [Real.norm_eq_abs] using h
  -- Segment `[(-3B,0,0), (-8B,0,0)]` coordinate bounds.
  have hseg_coords : ∀ q : Fin 3 → ℝ,
      (∃ u ∈ segment ℝ (backwardBridgeCenter B) ![-8 * B, 0, 0],
        ‖coordinateToEuclidean (q - u)‖ < B / 8) →
      -8 * B - B / 8 ≤ q 0 ∧ q 0 ≤ -3 * B + B / 8 ∧ |q 1| ≤ B / 8 ∧ |q 2| ≤ B / 8 := by
    rintro q ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    have hu0 : (s • backwardBridgeCenter B + t • (![-8 * B, 0, 0] : Fin 3 → ℝ)) 0 =
        -(3 * s + 8 * t) * B := by
      simp [backwardBridgeCenter]; ring
    have hu1 : (s • backwardBridgeCenter B + t • (![-8 * B, 0, 0] : Fin 3 → ℝ)) 1 = 0 := by
      simp [backwardBridgeCenter]
    have hu2 : (s • backwardBridgeCenter B + t • (![-8 * B, 0, 0] : Fin 3 → ℝ)) 2 = 0 := by
      simp [backwardBridgeCenter]
    have h0 := (hcoord_le _ 0).trans hlt.le
    have h1 := (hcoord_le _ 1).trans hlt.le
    have h2 := (hcoord_le _ 2).trans hlt.le
    change |q 0 - _| ≤ B / 8 at h0
    change |q 1 - _| ≤ B / 8 at h1
    change |q 2 - _| ≤ B / 8 at h2
    rw [hu0] at h0; rw [hu1, sub_zero] at h1; rw [hu2, sub_zero] at h2
    have hlo : -8 * B ≤ -(3 * s + 8 * t) * B := by nlinarith
    have hhi : -(3 * s + 8 * t) * B ≤ -3 * B := by nlinarith
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2], h1, h2⟩
  -- Bridge `γ₀` bounds: `‖X(Z(γ₀ t) - c_right)‖ < 61 * B / 10` and `Z 0 ∈ [-31B/10, 4B]`, `|Z 1| ≤ 4B`.
  let c_right : Fin 3 → ℝ := ![3 * B, 0, 0]
  have hγ₀_props : ∀ t, ‖coordinateToEuclidean (Z (γ₀V t).1 - c_right)‖ < 61 * B / 10 ∧
      -31 * B / 10 ≤ Z (γ₀V t).1 0 ∧ Z (γ₀V t).1 0 ≤ 4 * B ∧ |Z (γ₀V t).1 1| ≤ 4 * B := by
    intro t
    rcases (hγ₀ t).2 with hbt | hft | hball
    · obtain ⟨s, hs, hsmall⟩ := hbt
      let L : Fin 3 → ℝ := AffineMap.lineMap (0 : Fin 3 → ℝ) (backwardBridgeCenter B) s
      have hL0 : L 0 = -3 * s * B := by simp [L, AffineMap.lineMap_apply_module', backwardBridgeCenter]; ring
      have hL1 : L 1 = 0 := by simp [L, AffineMap.lineMap_apply_module', backwardBridgeCenter]
      have hL2 : L 2 = 0 := by simp [L, AffineMap.lineMap_apply_module', backwardBridgeCenter]
      have hdist_L : ‖coordinateToEuclidean (Z (γ₀V t).1 - L)‖ < 4 * r := by
        change ‖coordinateToEuclidean (Z (γ₀ t) - L)‖ < 4 * r
        change dist (coordinateToEuclidean (Z (γ₀ t))) _ < 4 * r at hsmall
        simpa [L, dist_eq_norm, map_sub, AffineMap.lineMap_apply_module'] using hsmall
      have hL_cr : ‖coordinateToEuclidean (L - c_right)‖ ≤ 6 * B := by
        have hsq : ‖coordinateToEuclidean (L - c_right)‖ ^ 2 ≤ (6 * B) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (L 0 - 3 * B) ^ 2 + (L 1 - 0) ^ 2 + (L 2 - 0) ^ 2 ≤ (6 * B) ^ 2
          rw [hL0, hL1, hL2]
          have hab : |-3 * s * B - 3 * B| ≤ 6 * B := abs_le.mpr ⟨by nlinarith [hs.2, hB], by nlinarith [hs.1, hB]⟩
          have h0s : (-3 * s * B - 3 * B) ^ 2 ≤ (6 * B) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
          linarith
        nlinarith [norm_nonneg (coordinateToEuclidean (L - c_right))]
      have htri : ‖coordinateToEuclidean (Z (γ₀V t).1 - c_right)‖ ≤
          ‖coordinateToEuclidean (Z (γ₀V t).1 - L)‖ + ‖coordinateToEuclidean (L - c_right)‖ := by
        rw [show Z (γ₀V t).1 - c_right = (Z (γ₀V t).1 - L) + (L - c_right) by abel, map_add]
        exact norm_add_le _ _
      have h0 := (hcoord_le _ 0).trans hdist_L.le
      have h1 := (hcoord_le _ 1).trans hdist_L.le
      change |Z (γ₀V t).1 0 - L 0| ≤ 4 * r at h0
      change |Z (γ₀V t).1 1 - L 1| ≤ 4 * r at h1
      rw [hL0] at h0; rw [hL1, sub_zero] at h1
      exact ⟨by linarith, by nlinarith [(abs_le.mp h0).1, hs.2],
        by nlinarith [(abs_le.mp h0).2, hs.1], by linarith⟩
    · obtain ⟨s, hs, hsmall⟩ := hft
      let L : Fin 3 → ℝ := AffineMap.lineMap (0 : Fin 3 → ℝ) (horizontalBridgeCenter B) s
      have hL0 : L 0 = 5 * s * B / 2 := by simp [L, AffineMap.lineMap_apply_module', horizontalBridgeCenter]; ring
      have hL1 : L 1 = 0 := by simp [L, AffineMap.lineMap_apply_module', horizontalBridgeCenter]
      have hL2 : L 2 = 0 := by simp [L, AffineMap.lineMap_apply_module', horizontalBridgeCenter]
      have hdist_L : ‖coordinateToEuclidean (Z (γ₀V t).1 - L)‖ < 4 * r := by
        change ‖coordinateToEuclidean (Z (γ₀ t) - L)‖ < 4 * r
        change dist (coordinateToEuclidean (Z (γ₀ t))) _ < 4 * r at hsmall
        simpa [L, dist_eq_norm, map_sub, AffineMap.lineMap_apply_module'] using hsmall
      have hL_cr : ‖coordinateToEuclidean (L - c_right)‖ ≤ 3 * B := by
        have hsq : ‖coordinateToEuclidean (L - c_right)‖ ^ 2 ≤ (3 * B) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (L 0 - 3 * B) ^ 2 + (L 1 - 0) ^ 2 + (L 2 - 0) ^ 2 ≤ (3 * B) ^ 2
          rw [hL0, hL1, hL2]
          have hab : |5 * s * B / 2 - 3 * B| ≤ 3 * B := abs_le.mpr ⟨by nlinarith [hs.1, hB], by nlinarith [hs.2, hB]⟩
          have h0s : (5 * s * B / 2 - 3 * B) ^ 2 ≤ (3 * B) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
          linarith
        nlinarith [norm_nonneg (coordinateToEuclidean (L - c_right))]
      have htri : ‖coordinateToEuclidean (Z (γ₀V t).1 - c_right)‖ ≤
          ‖coordinateToEuclidean (Z (γ₀V t).1 - L)‖ + ‖coordinateToEuclidean (L - c_right)‖ := by
        rw [show Z (γ₀V t).1 - c_right = (Z (γ₀V t).1 - L) + (L - c_right) by abel, map_add]
        exact norm_add_le _ _
      have h0 := (hcoord_le _ 0).trans hdist_L.le
      have h1 := (hcoord_le _ 1).trans hdist_L.le
      change |Z (γ₀V t).1 0 - L 0| ≤ 4 * r at h0
      change |Z (γ₀V t).1 1 - L 1| ≤ 4 * r at h1
      rw [hL0] at h0; rw [hL1, sub_zero] at h1
      exact ⟨by linarith, by nlinarith [(abs_le.mp h0).1, hs.1],
        by nlinarith [(abs_le.mp h0).2, hs.2], by linarith⟩
    · have hball' : ‖coordinateToEuclidean (Z (γ₀V t).1 - horizontalBridgeCenter B)‖ < 5 * B / 4 := hball
      have hhc_cr : ‖coordinateToEuclidean (horizontalBridgeCenter B - c_right)‖ ≤ B / 2 := by
        have hsq : ‖coordinateToEuclidean (horizontalBridgeCenter B - c_right)‖ ^ 2 ≤ (B / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (5 * B / 2 - 3 * B) ^ 2 + ((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 ≤ (B / 2) ^ 2
          nlinarith
        nlinarith [norm_nonneg (coordinateToEuclidean (horizontalBridgeCenter B - c_right))]
      have htri : ‖coordinateToEuclidean (Z (γ₀V t).1 - c_right)‖ ≤
          ‖coordinateToEuclidean (Z (γ₀V t).1 - horizontalBridgeCenter B)‖ +
            ‖coordinateToEuclidean (horizontalBridgeCenter B - c_right)‖ := by
        rw [show Z (γ₀V t).1 - c_right =
          (Z (γ₀V t).1 - horizontalBridgeCenter B) + (horizontalBridgeCenter B - c_right) by abel, map_add]
        exact norm_add_le _ _
      have h0 := (hcoord_le _ 0).trans hball'.le
      have h1 := (hcoord_le _ 1).trans hball'.le
      change |Z (γ₀V t).1 0 - 5 * B / 2| ≤ 5 * B / 4 at h0
      change |Z (γ₀V t).1 1 - 0| ≤ 5 * B / 4 at h1
      rw [sub_zero] at h1
      exact ⟨by linarith, by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2], by linarith⟩
  -- Prove `¬ JoinedIn H_left x₁ y₁` via `cm1_monotone_loop_sweep_contradiction`!
  let H_left : Set V := {q : V | Z q.1 0 < -35 * B / 10}
  have hHleft_open : IsOpen H_left :=
    isOpen_lt ((continuous_apply 0).comp (continuousZ.comp continuous_subtype_val)) continuous_const
  have hx₁_H : x₁ ∈ H_left := by
    have h0 := (hcoord_le _ 0).trans hx₁_near.le
    change |Z x₁.1 0 - -8 * B| ≤ r at h0; show Z x₁.1 0 < -35 * B / 10; linarith [(abs_le.mp h0).2]
  have hy₁_H : y₁ ∈ H_left := by
    have h0 := (hcoord_le _ 0).trans hy₁_near.le
    change |Z y₁.1 0 - -8 * B| ≤ r at h0; show Z y₁.1 0 < -35 * B / 10; linarith [(abs_le.mp h0).2]
  have hnot_joined : ¬ JoinedIn H_left x₁ y₁ := by
    rintro ⟨η, hη⟩
    let ℓ : ℝ → V := cm1Loop4 ν₁.symm γ₀V ν₂ η.symm
    let f : V → ℝ := fun q => ‖coordinateToEuclidean (Z q.1 - c_right)‖
    have hf_cont : Continuous f :=
      (coordinateToEuclidean.continuous.comp
        ((continuousZ.comp continuous_subtype_val).sub continuous_const)).norm
    let O_back : Set V := {q : V | ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B}
    have hdist_O : connectedComponentIn O_back xV ≠ connectedComponentIn O_back yV :=
      cm1_distinct_components_to_V hUopen
        (O := {q : M | ‖coordinateToEuclidean (Z q - backwardBridgeCenter B)‖ < B}) hxy_sep
    -- Level points on `ν₁` or `ν₂` with `f q = 63 * B / 10` stay inside `O_back`-component of `xV`/`yV`.
    have hlevel_in_O : ∀ {a_pt b_pt : V} (ν : Path a_pt b_pt),
        ‖coordinateToEuclidean (Z a_pt.1 - backwardBridgeCenter B)‖ < r →
        (∀ t, ∃ u ∈ segment ℝ (backwardBridgeCenter B) ![-8 * B, 0, 0],
          ‖coordinateToEuclidean (Z (ν t).1 - u)‖ < B / 8) →
        catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Z x.1)) (range ν) (B / 8) →
        ∀ q ∈ range ν, f q = 63 * B / 10 → q ∈ connectedComponentIn O_back a_pt := by
      intro a_pt b_pt ν ha_near hν_tube hν_tight q ⟨τ, hqτ⟩ hfq
      subst hqτ
      obtain ⟨hlo0, hhi0, h1, h2⟩ := hseg_coords (Z (ν τ).1) (hν_tube τ)
      have h0_ge : -33 * B / 10 ≤ Z (ν τ).1 0 := by
        have h := hcoord_le (Z (ν τ).1 - c_right) 0
        dsimp only [f] at hfq; rw [hfq] at h
        change |Z (ν τ).1 0 - 3 * B| ≤ 63 * B / 10 at h
        linarith [(abs_le.mp h).1]
      have hdist_back : ‖coordinateToEuclidean (Z (ν τ).1 - backwardBridgeCenter B)‖ < 4 * B / 10 := by
        have hsq : ‖coordinateToEuclidean (Z (ν τ).1 - backwardBridgeCenter B)‖ ^ 2 < (4 * B / 10) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (Z (ν τ).1 0 - -3 * B) ^ 2 + (Z (ν τ).1 1 - 0) ^ 2 + (Z (ν τ).1 2 - 0) ^ 2 < (4 * B / 10) ^ 2
          rw [sub_zero, sub_zero]
          have h0_sq : (Z (ν τ).1 0 + 3 * B) ^ 2 ≤ (3 * B / 10) ^ 2 := by
            nlinarith [h0_ge, hhi0]
          have h1_sq : (Z (ν τ).1 1) ^ 2 ≤ (B / 8) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have h2_sq : (Z (ν τ).1 2) ^ 2 ≤ (B / 8) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          nlinarith
        nlinarith [norm_nonneg (coordinateToEuclidean (Z (ν τ).1 - backwardBridgeCenter B))]
      have hdist_a : dist (coordinateToEuclidean (Z (ν τ).1)) (coordinateToEuclidean (Z a_pt.1)) < 42 * B / 100 := by
        rw [dist_eq_norm, ← map_sub]
        have htri : ‖coordinateToEuclidean (Z (ν τ).1 - Z a_pt.1)‖ ≤
            ‖coordinateToEuclidean (Z (ν τ).1 - backwardBridgeCenter B)‖ +
              ‖coordinateToEuclidean (Z a_pt.1 - backwardBridgeCenter B)‖ := by
          rw [show Z (ν τ).1 - Z a_pt.1 =
            (Z (ν τ).1 - backwardBridgeCenter B) - (Z a_pt.1 - backwardBridgeCenter B) by abel, map_sub]
          exact norm_sub_le _ _
        linarith
      have htight := hν_tight a_pt ⟨0, ν.source⟩ (ν τ) (mem_range_self τ)
      refine connectedComponentIn_mono a_pt ?_ htight
      intro w ⟨_, hwball⟩
      show ‖coordinateToEuclidean (Z w.1 - backwardBridgeCenter B)‖ < B
      have hwb : dist (coordinateToEuclidean (Z w.1)) (coordinateToEuclidean (Z a_pt.1)) <
          2 * (B / 8) + dist (coordinateToEuclidean (Z (ν τ).1)) (coordinateToEuclidean (Z a_pt.1)) := hwball
      rw [dist_eq_norm, ← map_sub] at hwb
      have htri : ‖coordinateToEuclidean (Z w.1 - backwardBridgeCenter B)‖ ≤
          ‖coordinateToEuclidean (Z w.1 - Z a_pt.1)‖ +
            ‖coordinateToEuclidean (Z a_pt.1 - backwardBridgeCenter B)‖ := by
        rw [show Z w.1 - backwardBridgeCenter B =
          (Z w.1 - Z a_pt.1) + (Z a_pt.1 - backwardBridgeCenter B) by abel, map_add]
        exact norm_add_le _ _
      linarith
    -- Invoke `cm1_monotone_loop_sweep_contradiction` with `r_sw = r`, `B_sw = B / 32`, `ρ = 63 * B / 10`.
    refine cm1_monotone_loop_sweep_contradiction continuousZ regular minimal hUopen Φ hf_cont
      (ρ := 63 * B / 10) (cm1Loop4_continuous ν₁.symm γ₀V ν₂ η.symm)
      (t₀ := 0) (t₁ := 1) (t₂ := 2) (t₃ := 3) (t₄ := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (cm1Loop4_closes ν₁.symm γ₀V ν₂ η.symm) ?_ ?_ hdist_O ?_ ?_
      (r_sw := r) (B_sw := B / 32) hr (by linarith) ?_ ?_
    · intro t ht
      obtain ⟨s, hs⟩ := cm1Loop4_seg2 ν₁.symm γ₀V ν₂ η.symm ht
      rw [← hs]; exact (hγ₀_props s).1.trans (by linarith)
    · intro t ht
      obtain ⟨s, hs⟩ := cm1Loop4_seg4 ν₁.symm γ₀V ν₂ η.symm ht
      rw [← hs]
      have hlt : Z (η.symm s).1 0 < -35 * B / 10 := hη (unitInterval.symm s)
      have h0 := hcoord_le (Z (η.symm s).1 - c_right) 0
      change |Z (η.symm s).1 0 - 3 * B| ≤ f (η.symm s) at h0
      linarith [(abs_le.mp h0).1]
    · intro t ht hft
      have hmem : ℓ t ∈ range ν₁ := by
        obtain ⟨s, hs⟩ := cm1Loop4_seg1 ν₁.symm γ₀V ν₂ η.symm ht
        exact ⟨unitInterval.symm s, hs⟩
      exact hlevel_in_O ν₁ hx_near hν₁_tube hν₁_tight (ℓ t) hmem hft
    · intro t ht hft
      exact hlevel_in_O ν₂ hy_near hν₂_tube hν₂_tight (ℓ t)
        (cm1Loop4_seg3 ν₁.symm γ₀V ν₂ η.symm ht) hft
    · intro q w
      change |Z q.1 2 - Z w.1 2| ≤ r / 100
      have htri := abs_sub (Z q.1 2) (Z w.1 2)
      linarith [thinZ q.1 q.2, thinZ w.1 w.2]
    · -- Horizontal ray `v` avoiding the entire loop `ℓ` by `5 * (B / 32) < 0.2 * B`!
      intro w hfw hwNotO
      obtain ⟨v, hv2, hv1, havoid⟩ := cm1_backward_bridge_ray_avoid hB hfw (not_lt.mp hwNotO)
        ((thinZ w.1 w.2).trans (by linarith))
      refine ⟨v, hv2, hv1, fun t ht τ hτ => ?_⟩
      obtain ⟨h_tube, h_cr, h_left⟩ := havoid τ hτ
      rcases cm1Loop4_mem_union ν₁.symm γ₀V ν₂ η.symm ht with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
      · rw [← hs]
        obtain ⟨_, hhi0, h1, _⟩ := hseg_coords (Z (ν₁ (unitInterval.symm s)).1) (hν₁_tube (unitInterval.symm s))
        exact (h_tube _ hhi0 h1).le
      · rw [← hs]; exact (h_cr _ (hγ₀_props s).1).le
      · rw [← hs]
        obtain ⟨_, hhi0, h1, _⟩ := hseg_coords (Z (ν₂ s).1) (hν₂_tube s)
        exact (h_tube _ hhi0 h1).le
      · rw [← hs]; exact (h_left _ (hη (unitInterval.symm s))).le
  have hdist_H : connectedComponentIn H_left x₁ ≠ connectedComponentIn H_left y₁ :=
    cm1_distinct_components_of_not_joinedIn hUopen Φ hHleft_open hx₁_H hy₁_H hnot_joined
  have hdist_B : connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - ![-8 * B, 0, 0])‖ < B} x₁ ≠
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - ![-8 * B, 0, 0])‖ < B} y₁ := by
    have hsub : {q : V | ‖coordinateToEuclidean (Z q.1 - ![-8 * B, 0, 0])‖ < B} ⊆ H_left := fun q hq => by
      have h0 := (hcoord_le _ 0).trans hq.le
      change |Z q.1 0 - -8 * B| ≤ B at h0; show Z q.1 0 < -35 * B / 10; linarith [(abs_le.mp h0).2]
    intro heq
    have hy_in : y₁ ∈ connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - ![-8 * B, 0, 0])‖ < B} x₁ := by
      rw [heq]; exact mem_connectedComponentIn (hy₁_near.trans (by linarith))
    exact hdist_H (connectedComponentIn_eq (connectedComponentIn_mono x₁ hsub hy_in))
  refine ⟨x₁, y₁, ν₁.symm.trans (γ₀V.trans ν₂), hx₁_near, hy₁_near, fun t => ?_, hdist_H, hdist_B⟩
  have hmem : (ν₁.symm.trans (γ₀V.trans ν₂)) t ∈ range ν₁.symm ∪ (range γ₀V ∪ range ν₂) := by
    have htr : ∀ {a b c : V} (p : Path a b) (q : Path b c) (s : Icc (0 : ℝ) 1),
        (p.trans q) s ∈ range p ∪ range q := by
      intro a b c p q s
      show (if (s : ℝ) ≤ 1 / 2 then p (projIcc 0 1 zero_le_one (2 * s.1))
        else q (projIcc 0 1 zero_le_one (2 * s.1 - 1))) ∈ range p ∪ range q
      split_ifs
      · exact Or.inl (mem_range_self _)
      · exact Or.inr (mem_range_self _)
    rcases htr ν₁.symm (γ₀V.trans ν₂) t with h | ⟨s, hs⟩
    · exact Or.inl h
    · rw [← hs]; exact Or.inr (htr γ₀V ν₂ s)
  rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · right; rw [← hs]
    obtain ⟨h1, h2, h3, _⟩ := hseg_coords (Z (ν₁ (unitInterval.symm s)).1) (hν₁_tube (unitInterval.symm s))
    exact ⟨h1, h2, h3⟩
  · left; rw [← hs]; exact (hγ₀_props s).2
  · right; rw [← hs]
    obtain ⟨h1, h2, h3, _⟩ := hseg_coords (Z (ν₂ s).1) (hν₂_tube s)
    exact ⟨h1, h2, h3⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_backward_bridge_halfspace_separation
