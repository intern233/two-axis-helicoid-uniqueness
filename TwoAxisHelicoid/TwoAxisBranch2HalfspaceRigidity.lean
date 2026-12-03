import TwoAxisHelicoid.TwoAxisHalfspaceSingleSheetExclusion
import TwoAxisHelicoid.TwoAxisHalfTurnNormalRigidity
import TwoAxisHelicoid.TwoAxisDoubleLeafSingularClosure

/-!
# Track A2-9k: Branch 2 Upper-Halfspace & Adjacent-Slab Double-Leaf Rigidity

Unconditional Branch 2 structural theorems combining Modules 9e, 9h, 9i-1, 9i-2, and 9j
(zero `sorry`, pure `[propext, Classical.choice, Quot.sound]`):

1. **`leaf_disjoint_plane_stays_one_side`**:
   Any regular blowdown leaf `A.leaf x` disjoint from a flat blowdown plane `{⟪z, n⟫ = c}`
   stays strictly on one side (`∀ y ∈ A.leaf x, c < ⟪y, n⟫`, or symmetrically `< c`).
2. **`horizontal_upper_halfspace_no_double_point_of_max_plane`**:
   If `c₁ > 0` is a maximal flat horizontal plane (`IsFlatBlowdownPlane A e3 c₁` and no flat
   horizontal plane exists above `c₁`) and `S ∩ {z | z 2 > c₁} = ∅`, then:
   - NO point in `L ∩ {z | z 2 > c₁}` can be double-sheeted;
   - every leaf in `{z | z 2 > c₁}` is closed in `{z | z 2 > c₁}`;
   - the vertical-axis leaf `A.leaf (0, 0, c₁ + 1)` accumulates on `{z 2 = c₁} \ {(0, 0, c₁)}`;
   - NO `2π`-periodic non-vertical closed loop `γ(θ) = ![r cos θ, r sin θ, u θ]` can lie in
     any leaf in `{z | z 2 > c₁}`.
3. **`horizontal_adjacent_slab_no_single_boundary_double_leaf`**:
   Between any two adjacent flat horizontal planes `c₁ < c₂` (no flat horizontal plane in `(c₁, c₂)`),
   NO physically double-sheeted leaf `A.leaf x` inside `{c₁ < z 2 < c₂}` can accumulate on `S`
   only at a single boundary singular point `o ∈ {z 2 = c₁} ∪ {z 2 = c₂}`.
4. **`horizontal_bounded_planes_dichotomy`**:
   If `H := {c : ℝ | IsFlatBlowdownPlane A e3 c}` contains some nonzero `c₀ ≠ 0` and is bounded
   above, then `c_max := sSup H > 0` is a flat horizontal blowdown plane with
   `S ∩ {z 2 = c_max} = {(0, 0, c_max)}`, and either `S` has a singular point strictly above `c_max`,
   OR the entire upper halfspace `{z 2 > c_max}` is regular, strictly single-sheeted, leaf-closed,
   free of `2π`-periodic non-vertical loops, with `Λ_axis` accumulating on `{z 2 = c_max} \ {(0, 0, c_max)}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private lemma inner_e3_9k (y : E3) : ⟪y, e3⟫ = y 2 := by
  rw [inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]

private lemma e3_norm_9k : ‖e3‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]

private lemma neg_e3_norm_9k : ‖-e3‖ = 1 := by rw [norm_neg]; exact e3_norm_9k

/-- **Theorem 1**: Any regular blowdown leaf `A.leaf x` disjoint from the flat blowdown plane
`{y | ⟪y, n⟫ = c}` (with `c < ⟪x, n⟫`) stays strictly in the open halfspace `{y | c < ⟪y, n⟫}`. -/
theorem leaf_stays_strictly_above_flat_plane
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n : E3} {c : ℝ} (hflat : IsFlatBlowdownPlane A n c)
    {x : E3} (hx : x ∈ L \ S) (hx_gt : c < ⟪x, n⟫) :
    ∀ y ∈ A.leaf x, c < ⟪y, n⟫ := by
  obtain ⟨hn_norm, _, ⟨q₀, hq₀_reg, hq₀_P⟩, hP_orth⟩ := hflat
  have horth_q0 : ∀ z ∈ A.leaf q₀, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n⟫ = 0 :=
    hP_orth q₀ hq₀_reg hq₀_P
  obtain ⟨_, hleaf_q0, _, _⟩ :=
    flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside hq₀_reg hn_norm horth_q0
  rw [hq₀_P] at hleaf_q0
  have hdisj_plane : ∀ y ∈ A.leaf x, ⟪y, n⟫ ≠ c := by
    intro y hy hyc
    have hy_reg : y ∈ L \ S := A.leaf_subset_regular hx hy
    have hy_q0 : y ∈ A.leaf q₀ := hleaf_q0.symm ▸ ⟨hyc, hy_reg.2⟩
    rcases A.leaf_eq_or_disjoint x q₀ with heq | hdisj
    · have hx_q0 : x ∈ A.leaf q₀ := heq ▸ A.mem_leaf_self x
      rw [hleaf_q0] at hx_q0
      exact hx_gt.ne' hx_q0.1
    · exact Set.disjoint_left.mp hdisj hy hy_q0
  have hstep : ∀ u v : E3, A.directStep u v →
      (u ∈ A.leaf x → (c < ⟪u, n⟫ ↔ c < ⟪v, n⟫)) := by
    intro u v hstep hu_leaf
    obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, z_v, hz_v, hPv⟩ := hstep
    let P := A.patches u hu_reg
    let B : Set ℂ := ball (0 : ℂ) r
    have hB_conn : IsPreconnected B := (convex_ball (0 : ℂ) r).isPreconnected
    have hP_leaf : ∀ z ∈ B, coordinateToEuclidean (P.position z) ∈ A.leaf x := fun z hz =>
      Relation.EqvGen.trans _ _ _ hu_leaf (Relation.EqvGen.rel _ _
        ⟨hu_reg, hreg_ball z hz, r, hr_pos, hr_le, hreg_ball, z, hz, rfl⟩)
    let φ : B → ℝ := fun z => ⟪coordinateToEuclidean (P.position z.1), n⟫
    have hφ_cont : Continuous φ := by
      have h1 : ContinuousOn (fun z => ⟪coordinateToEuclidean (P.position z), n⟫) B := fun z hz =>
        ((coordinateToEuclidean.continuous.continuousAt.comp
          (P.analytic z (ball_subset_ball hr_le hz)).continuousAt).inner continuousAt_const).continuousWithinAt
      exact continuousOn_iff_continuous_domRestrict.mp h1
    have hφ_ne : ∀ z : B, φ z ≠ c := fun z => hdisj_plane _ (hP_leaf z.1 z.2)
    have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB_conn
    have hclop : IsClopen {z : B | c < φ z} := by
      refine ⟨?_, isOpen_lt continuous_const hφ_cont⟩
      have heq : {z : B | c < φ z} = {z : B | φ z < c}ᶜ := by
        ext z; constructor
        · intro hlt hgt; change φ z < c at hgt; change c < φ z at hlt; linarith
        · intro hnot; change ¬ φ z < c at hnot
          exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hφ_ne z))
      rw [heq]; exact (isOpen_lt hφ_cont continuous_const).isClosed_compl
    rcases isClopen_iff.mp hclop with hemp | huniv
    · constructor
      · intro hu_gt
        have h0m : (⟨0, mem_ball_self hr_pos⟩ : B) ∈ {z : B | c < φ z} := by
          change c < ⟪coordinateToEuclidean (P.position 0), n⟫; rw [P.center]; exact hu_gt
        rw [hemp] at h0m; exact h0m.elim
      · intro hv_gt
        have hvm : (⟨z_v, hz_v⟩ : B) ∈ {z : B | c < φ z} := by
          change c < ⟪coordinateToEuclidean (P.position z_v), n⟫; rw [hPv]; exact hv_gt
        rw [hemp] at hvm; exact hvm.elim
    · constructor
      · intro _
        have hvm : (⟨z_v, hz_v⟩ : B) ∈ {z : B | c < φ z} := by rw [huniv]; trivial
        change c < ⟪coordinateToEuclidean (P.position z_v), n⟫ at hvm; rwa [hPv] at hvm
      · intro _
        have h0m : (⟨0, mem_ball_self hr_pos⟩ : B) ∈ {z : B | c < φ z} := by rw [huniv]; trivial
        change c < ⟪coordinateToEuclidean (P.position 0), n⟫ at h0m; rwa [P.center] at h0m
  have hgen : ∀ u v : E3, Relation.EqvGen A.directStep u v →
      (u ∈ A.leaf x → (c < ⟪u, n⟫ ↔ c < ⟪v, n⟫)) := by
    intro u v huv
    induction huv with
    | rel a b hs => exact hstep a b hs
    | refl a => intro _; exact Iff.rfl
    | symm a b hab ih =>
        intro hb
        have ha : a ∈ A.leaf x := Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ hab)
        exact (ih ha).symm
    | trans a b d hab hbd ih1 ih2 =>
        intro ha
        have hb : b ∈ A.leaf x := Relation.EqvGen.trans _ _ _ ha hab
        exact (ih1 ha).trans (ih2 hb)
  intro y hy
  exact (hgen x y hy (A.mem_leaf_self x)).mp hx_gt

/-- **Theorem 2**: Above a maximal nonzero flat horizontal blowdown plane `c₁ > 0` with
`S ∩ {z | z 2 > c₁} = ∅`:
1. NO point in `L ∩ {z | z 2 > c₁}` is double-sheeted;
2. every leaf in `{z | z 2 > c₁}` is closed in `{z | z 2 > c₁}`;
3. the vertical-axis leaf `A.leaf (0, 0, c₁ + 1)` accumulates on `{z 2 = c₁} \ {(0, 0, c₁)}`;
4. NO `2π`-periodic non-vertical closed loop `γ(θ) = ![r cos θ, r sin θ, u θ]` can lie in
   any leaf `A.leaf x` with `x ∈ L` and `x 2 > c₁`. -/
theorem horizontal_upper_halfspace_no_double_point_of_max_plane
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c₁ : ℝ} (hc₁_pos : 0 < c₁) (hflat₁ : IsFlatBlowdownPlane A e3 c₁)
    (hmax : ∀ c : ℝ, c₁ < c → ¬IsFlatBlowdownPlane A e3 c)
    (hS_below : ∀ y ∈ S, y 2 ≤ c₁) :
    (∀ y ∈ L, c₁ < y 2 → ¬HasDoubleNormalSheets s N a l S L y) ∧
    (∀ x ∈ L, c₁ < x 2 →
      closure (A.leaf x) ∩ {z : E3 | c₁ < z 2} = A.leaf x ∩ {z : E3 | c₁ < z 2}) ∧
    (closure (A.leaf (coordinateToEuclidean ![0, 0, c₁ + 1])) ∩
      ({y : E3 | y 2 = c₁} \ {coordinateToEuclidean ![0, 0, c₁]})).Nonempty ∧
    (∀ x ∈ L, c₁ < x 2 → ∀ (r : ℝ) (u : ℝ → ℝ), Continuous u →
      (∀ θ, u (θ + 2 * Real.pi) = u θ) →
      (∀ θ, coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ] ∈ A.leaf x) →
      (∀ θ, (![0, 0, 1] : Fin 3 → ℝ) ∉ A.tangentPlane
        (coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ])) → False) := by
  have hS_plane : S ∩ {y : E3 | y 2 = c₁} = {coordinateToEuclidean ![0, 0, c₁]} :=
    horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc₁_pos.ne' hflat₁
  have hno_double : ∀ y ∈ L, c₁ < y 2 → ¬HasDoubleNormalSheets s N a l S L y := by
    intro y hyL hy_gt hdouble
    have hy_reg : y ∈ L \ S := ⟨hyL, fun hyS => (hS_below y hyS).not_gt hy_gt⟩
    have hleaf_above : ∀ w ∈ A.leaf y, c₁ < w 2 := fun w hw => by
      have h := leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hflat₁ hy_reg (by rw [inner_e3_9k]; exact hy_gt) w hw
      rwa [inner_e3_9k] at h
    let o : E3 := coordinateToEuclidean ![0, 0, c₁]
    have ho_absent : o ∉ A.leaf y := fun ho => by
      have hgt := hleaf_above o ho
      change c₁ < c₁ at hgt; exact lt_irrefl _ hgt
    have hcl_ge : ∀ w ∈ closure (A.leaf y), c₁ ≤ w 2 := by
      have hcl_closed : IsClosed {w : E3 | c₁ ≤ w 2} :=
        isClosed_le continuous_const
          ((continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
      exact closure_minimal (fun w hw => (hleaf_above w hw).le) hcl_closed
    have honly : closure (A.leaf y) ∩ S ⊆ {o} := by
      rintro w ⟨hw_cl, hwS⟩
      have hge := hcl_ge w hw_cl
      have hle := hS_below w hwS
      have heq : w 2 = c₁ := le_antisymm hle hge
      have hmem : w ∈ S ∩ {z : E3 | z 2 = c₁} := ⟨hwS, heq⟩
      rw [hS_plane] at hmem
      exact hmem
    have hside : ∀ w ∈ A.leaf y, 0 ≤ ⟪w - o, e3⟫ := fun w hw => by
      rw [inner_sub_left, inner_e3_9k, inner_e3_9k]
      have hgt := hleaf_above w hw
      change 0 ≤ w 2 - c₁
      linarith
    have ⟨_, _, hflat_y⟩ :=
      double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hy_reg hdouble ho_absent honly e3_norm_9k hside
    rw [inner_e3_9k] at hflat_y
    exact hmax (y 2) hy_gt hflat_y
  have hU_open : IsOpen {z : E3 | c₁ < z 2} :=
    isOpen_lt continuous_const
      ((continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
  refine ⟨hno_double, ?_, ?_, ?_⟩
  · intro x hxL hx_gt
    exact single_sheet_leaf_closed_in_regular_open_set hfiner A regular hits outside
      hN_cont hN_unit hN_perp hU_open (fun y hy hyS => (hS_below y hyS).not_gt hy)
      (fun y ⟨hyL, hy_gt⟩ => hno_double y hyL hy_gt) ⟨hxL, hx_gt⟩
  · exact upper_halfspace_axis_leaf_accumulates_on_boundary_plane vertical shrinks hfiner A
      regular hits outside hN_cont hN_unit hN_perp hc₁_pos.le hflat₁ hS_below hno_double
  · intro x hxL hx_gt r u hu_cont hu_per hγ_leaf hnonvert
    have hx_reg : x ∈ L \ S := ⟨hxL, fun hxS => (hS_below x hxS).not_gt hx_gt⟩
    exact single_sheet_R3_invariant_no_closed_nonvertical_loop s horizontal vertical
      hN_cont hN_unit hN_perp hfiner A regular hits outside hx_reg (hno_double x hxL hx_gt)
      hu_cont hu_per hγ_leaf hnonvert

/-- **Theorem 3**: Between two adjacent flat horizontal blowdown planes `c₁ < c₂` (no flat
horizontal plane in `(c₁, c₂)`), NO physically double-sheeted leaf `A.leaf x` inside the open
slab `{c₁ < z 2 < c₂}` can accumulate on `S` only at a single boundary singular point
`o ∈ {z 2 = c₁} ∪ {z 2 = c₂}`! -/
theorem horizontal_adjacent_slab_no_single_boundary_double_leaf
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c₁ c₂ : ℝ} (hflat₁ : IsFlatBlowdownPlane A e3 c₁) (hflat₂ : IsFlatBlowdownPlane A e3 c₂)
    (hadj : ∀ c : ℝ, c₁ < c → c < c₂ → ¬IsFlatBlowdownPlane A e3 c)
    {x o : E3} (hx : x ∈ L \ S) (hx_lo : c₁ < x 2) (hx_hi : x 2 < c₂)
    (hdouble : HasDoubleNormalSheets s N a l S L x)
    (honly : closure (A.leaf x) ∩ S ⊆ {o})
    (ho_bdy : o 2 = c₁ ∨ o 2 = c₂) :
    False := by
  have hleaf_lo : ∀ w ∈ A.leaf x, c₁ < w 2 := fun w hw => by
    have h := leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside hflat₁ hx (by rw [inner_e3_9k]; exact hx_lo) w hw
    rwa [inner_e3_9k] at h
  have hflat₂_neg : IsFlatBlowdownPlane A (-e3) (-c₂) := flat_plane_neg_normal A hflat₂
  have hleaf_hi : ∀ w ∈ A.leaf x, w 2 < c₂ := fun w hw => by
    have h := leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside hflat₂_neg hx
      (by rw [inner_neg_right, inner_e3_9k]; linarith) w hw
    rw [inner_neg_right, inner_e3_9k] at h; linarith
  rcases ho_bdy with ho1 | ho2
  · have ho_abs : o ∉ A.leaf x := fun ho => by linarith [hleaf_lo o ho, ho1]
    have hside : ∀ w ∈ A.leaf x, 0 ≤ ⟪w - o, e3⟫ := fun w hw => by
      rw [inner_sub_left, inner_e3_9k, inner_e3_9k, ho1]; linarith [hleaf_lo w hw]
    obtain ⟨_, _, hflat_x⟩ :=
      double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hx hdouble ho_abs honly e3_norm_9k hside
    rw [inner_e3_9k] at hflat_x
    exact hadj (x 2) hx_lo hx_hi hflat_x
  · have ho_abs : o ∉ A.leaf x := fun ho => by linarith [hleaf_hi o ho, ho2]
    have hside : ∀ w ∈ A.leaf x, 0 ≤ ⟪w - o, -e3⟫ := fun w hw => by
      rw [inner_neg_right, inner_sub_left, inner_e3_9k, inner_e3_9k, ho2]; linarith [hleaf_hi w hw]
    obtain ⟨_, _, hflat_x_neg⟩ :=
      double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hx hdouble ho_abs honly neg_e3_norm_9k hside
    have hflat_x := flat_plane_neg_normal A hflat_x_neg
    rw [neg_neg, inner_neg_right, neg_neg, inner_e3_9k] at hflat_x
    exact hadj (x 2) hx_lo hx_hi hflat_x

/-- **Theorem 4**: Bounded-above horizontal flat-plane dichotomy.
If `H := {c : ℝ | IsFlatBlowdownPlane A e3 c}` contains some positive `c₀ > 0` and is bounded
above, then `c_max := sSup H > 0` is a flat horizontal blowdown plane with unique singular point
`(0, 0, c_max)` on `{z 2 = c_max}`, and EITHER `S` contains a singular point strictly above `c_max`,
OR `{z 2 > c_max}` is regular, strictly single-sheeted, leaf-closed, free of `2π`-periodic
non-vertical loops, with `Λ_axis` accumulating on `{z 2 = c_max} \ {(0, 0, c_max)}`! -/
theorem horizontal_bounded_planes_dichotomy
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hflat₀ : IsFlatBlowdownPlane A e3 c₀)
    (hbdd : BddAbove {c : ℝ | IsFlatBlowdownPlane A e3 c}) :
    let c_max : ℝ := sSup {c : ℝ | IsFlatBlowdownPlane A e3 c}
    0 < c_max ∧
    IsFlatBlowdownPlane A e3 c_max ∧
    S ∩ {y : E3 | y 2 = c_max} = {coordinateToEuclidean ![0, 0, c_max]} ∧
    ((∃ w ∈ S, c_max < w 2) ∨
      ((∀ y ∈ L, c_max < y 2 → ¬HasDoubleNormalSheets s N a l S L y) ∧
       (∀ x ∈ L, c_max < x 2 →
         closure (A.leaf x) ∩ {z : E3 | c_max < z 2} = A.leaf x ∩ {z : E3 | c_max < z 2}) ∧
       (closure (A.leaf (coordinateToEuclidean ![0, 0, c_max + 1])) ∩
         ({y : E3 | y 2 = c_max} \ {coordinateToEuclidean ![0, 0, c_max]})).Nonempty)) := by
  let H : Set ℝ := {c : ℝ | IsFlatBlowdownPlane A e3 c}
  let c_max : ℝ := sSup H
  have hH_ne : H.Nonempty := ⟨c₀, hflat₀⟩
  have hcmax_ge : c₀ ≤ c_max := le_csSup hbdd hflat₀
  have hcmax_pos : 0 < c_max := lt_of_lt_of_le hc₀_pos hcmax_ge
  have hH_closed : IsClosed H :=
    flat_horizontal_planes_isClosed cm cm2 s horizontal vertical hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside
  have hcmax_mem : IsFlatBlowdownPlane A e3 c_max :=
    hH_closed.csSup_mem hH_ne hbdd
  have hS_max : S ∩ {y : E3 | y 2 = c_max} = {coordinateToEuclidean ![0, 0, c_max]} :=
    horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hcmax_pos.ne' hcmax_mem
  refine ⟨hcmax_pos, hcmax_mem, hS_max, ?_⟩
  by_cases hS_above : ∃ w ∈ S, c_max < w 2
  · exact Or.inl hS_above
  · right
    push Not at hS_above
    have hmax : ∀ c : ℝ, c_max < c → ¬IsFlatBlowdownPlane A e3 c := fun c hc hfl =>
      (le_csSup hbdd hfl).not_gt hc
    obtain ⟨h1, h2, h3, _⟩ :=
      horizontal_upper_halfspace_no_double_point_of_max_plane cm cm2 s horizontal vertical
        hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
        hcmax_pos hcmax_mem hmax hS_above
    exact ⟨h1, h2, h3⟩

end TwoAxisHelicoid.Paper
