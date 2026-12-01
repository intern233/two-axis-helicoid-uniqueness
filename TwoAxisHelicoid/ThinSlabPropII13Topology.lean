import TwoAxisHelicoid.PStarDiskCrosscut
import TwoAxisHelicoid.ThinSlabPropII13SphereSep

/-!
# Thin-slab CM IV Prop II.1.3 planar disk-splitting topology helpers

Purely planar/topological lemmas on `ℂ` and `closedBall (0 : ℂ) 1` used by
`ThinSlabPropII13DiskSplit` to split a minimal disk component `D ≃ₜ ball 0 1` along a double
spiral `E = S₁_inner ∪ S₂_inner` attached to `Core = Σ_{y, 2 * s}`:

* `thinSlab_open_connected_simple_arc`: any two distinct points in an open connected subset
  `U ⊆ ℂ` are joined by an injective continuous arc `α : [0, 1] → U`.
* `thinSlab_disk_two_rays_crosscut`: splices two disjoint radial rays `R₁, R₂` from `sphere 0 1`
  into an open connected core `U_core ⊆ ball 0 1` into a single simple crosscut `β` inside
  `R₁ ∪ U_core ∪ R₂`, ready for `pstar_T4_crosscut_two_components`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function
open scoped Topology

/-! ## 1. Simple arc inside any open connected subset of `ℂ` -/

/-- Auxiliary: given an injective continuous arc `β : [0, 1] → U` starting at `a ∉ closedBall z δ`
and ending in `closedBall z δ ⊆ U`, truncates `β` at its first entry into `closedBall z δ` and
connects by a straight segment inside `closedBall z δ` to any `w ∈ ball z δ`. -/
private theorem simple_arc_extend_in_ball {U : Set ℂ} {a z w : ℂ} {δ : ℝ}
    (hball : closedBall z δ ⊆ U)
    (ha_out : a ∉ closedBall z δ) (hw_in : w ∈ ball z δ)
    {β : ℝ → ℂ} (hβ_cont : ContinuousOn β (Icc 0 1)) (hβ_inj : InjOn β (Icc 0 1))
    (hβ0 : β 0 = a) (hβ1 : β 1 ∈ closedBall z δ) (hβ_sub : β '' Icc 0 1 ⊆ U) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ 0 = a ∧ γ 1 = w ∧ γ '' Icc 0 1 ⊆ U := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | β t ∈ closedBall z δ}
  have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, hβ1⟩
  have hS_cl : IsClosed S :=
    hβ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 (fun h0 => ?_)
    have hmem := ht₀_mem.2
    rw [← h0, hβ0] at hmem
    exact ha_out hmem
  have hlt_out : ∀ t ∈ Ico (0 : ℝ) t₀, δ < dist (β t) z := by
    intro t ht
    by_contra hle; push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, mem_closedBall.mpr hle⟩
    exact not_le.mpr ht.2 (csInf_le hS_bdd htS)
  have hdist_t₀ : dist (β t₀) z = δ := by
    refine le_antisymm (mem_closedBall.mp ht₀_mem.2) ?_
    have ht₀_cl : t₀ ∈ closure (Ico 0 t₀) := by
      rw [closure_Ico ht₀_pos.ne]; exact right_mem_Icc.mpr ht₀_pos.le
    have hcont_d : ContinuousOn (fun t => dist (β t) z) (Icc 0 t₀) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        (hβ_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2))
    have hlim : Tendsto (fun t => dist (β t) z) (𝓝[Ico 0 t₀] t₀) (𝓝 (dist (β t₀) z)) :=
      (hcont_d t₀ (right_mem_Icc.mpr ht₀_pos.le)).mono_left (nhdsWithin_mono t₀ Ico_subset_Icc_self)
    have hne : (𝓝[Ico 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => (hlt_out t ht).le)
  let p₀ : ℂ := β t₀
  have hp₀_ne_w : p₀ ≠ w := fun hEq => by
    have h1 := mem_ball.mp hw_in
    rw [← hEq] at h1
    linarith only [h1, hdist_t₀]
  let g₁ : ℝ → ℂ := fun s => β (2 * t₀ * s)
  let g₂ : ℝ → ℂ := fun s => ((2 - 2 * s : ℝ) : ℂ) * p₀ + ((2 * s - 1 : ℝ) : ℂ) * w
  let γ : ℝ → ℂ := fun s => if s ≤ 1 / 2 then g₁ s else g₂ s
  have hγ_le : ∀ {s : ℝ}, s ≤ 1 / 2 → γ s = g₁ s := fun hs => by
    dsimp only [γ]; split_ifs; rfl
  have hγ_gt : ∀ {s : ℝ}, ¬ s ≤ 1 / 2 → γ s = g₂ s := fun hs => by
    dsimp only [γ]; split_ifs; rfl
  have hγ_half : g₁ (1 / 2) = g₂ (1 / 2) := by
    dsimp only [g₁, g₂]
    rw [show 2 * t₀ * (1 / 2) = t₀ by ring]; norm_num [p₀]
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hc1 : ContinuousOn g₁ (Icc 0 (1 / 2)) :=
      hβ_cont.comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs => ⟨by nlinarith only [ht₀_pos, hs.1], by nlinarith only [ht₀_mem.1.2, hs.2, ht₀_pos]⟩)
    have hc2 : ContinuousOn g₂ (Icc (1 / 2) 1) :=
      (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        continuous_const).add
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
          continuous_const)).continuousOn
    have hp1 : ContinuousOn γ (Icc 0 (1 / 2)) := hc1.congr fun s hs => hγ_le hs.2
    have hp2 : ContinuousOn γ (Icc (1 / 2) 1) := hc2.congr fun s hs => by
      by_cases hle : s ≤ 1 / 2
      · have heq : s = 1 / 2 := le_antisymm hle hs.1
        subst heq; rw [hγ_le le_rfl, hγ_half]
      · exact hγ_gt hle
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hp1.union_of_isClosed hp2 isClosed_Icc isClosed_Icc
  have hseg_dist : ∀ s ∈ Ioc (1 / 2 : ℝ) 1, dist (γ s) z < δ := by
    intro s hs
    rw [hγ_gt (not_le.mpr hs.1)]
    dsimp only [g₂]
    have hsub : ((2 - 2 * s : ℝ) : ℂ) * p₀ + ((2 * s - 1 : ℝ) : ℂ) * w - z =
        ((2 - 2 * s : ℝ) : ℂ) * (p₀ - z) + ((2 * s - 1 : ℝ) : ℂ) * (w - z) := by
      push_cast; ring
    rw [dist_eq_norm, hsub]
    have h1 := norm_add_le (((2 - 2 * s : ℝ) : ℂ) * (p₀ - z)) (((2 * s - 1 : ℝ) : ℂ) * (w - z))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hs.2]), Real.norm_of_nonneg (by linarith only [hs.1]),
      ← dist_eq_norm p₀ z, ← dist_eq_norm w z, hdist_t₀] at h1
    have hw_lt : dist w z < δ := mem_ball.mp hw_in
    nlinarith only [h1, hw_lt, hs.1, hs.2]
  have hγ_inj : InjOn γ (Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    by_cases h1 : s₁ ≤ 1 / 2 <;> by_cases h2 : s₂ ≤ 1 / 2
    · rw [hγ_le h1, hγ_le h2] at hEq
      have harg := hβ_inj
        ⟨by nlinarith only [ht₀_pos, hs₁.1], by nlinarith only [ht₀_mem.1.2, h1, ht₀_pos]⟩
        ⟨by nlinarith only [ht₀_pos, hs₂.1], by nlinarith only [ht₀_mem.1.2, h2, ht₀_pos]⟩ hEq
      exact mul_left_cancel₀ (by linarith only [ht₀_pos] : 2 * t₀ ≠ 0) harg
    · have hd2 : dist (γ s₂) z < δ := hseg_dist s₂ ⟨not_le.mp h2, hs₂.2⟩
      have hd1 : δ ≤ dist (γ s₁) z := by
        rw [hγ_le h1]; dsimp only [g₁]
        rcases lt_or_eq_of_le h1 with hlt1 | rfl
        · exact (hlt_out (2 * t₀ * s₁) ⟨by nlinarith only [ht₀_pos, hs₁.1], by nlinarith only [ht₀_pos, hlt1]⟩).le
        · rw [show 2 * t₀ * (1 / 2) = t₀ by ring]; exact hdist_t₀.ge
      rw [hEq] at hd1; linarith only [hd1, hd2]
    · have hd1 : dist (γ s₁) z < δ := hseg_dist s₁ ⟨not_le.mp h1, hs₁.2⟩
      have hd2 : δ ≤ dist (γ s₂) z := by
        rw [hγ_le h2]; dsimp only [g₁]
        rcases lt_or_eq_of_le h2 with hlt2 | rfl
        · exact (hlt_out (2 * t₀ * s₂) ⟨by nlinarith only [ht₀_pos, hs₂.1], by nlinarith only [ht₀_pos, hlt2]⟩).le
        · rw [show 2 * t₀ * (1 / 2) = t₀ by ring]; exact hdist_t₀.ge
      rw [← hEq] at hd2; linarith only [hd1, hd2]
    · rw [hγ_gt h1, hγ_gt h2] at hEq
      dsimp only [g₂] at hEq
      have hdiff : ((2 * (s₁ - s₂) : ℝ) : ℂ) * (w - p₀) = 0 := by
        push_cast at hEq ⊢; linear_combination hEq
      have hcoef : ((2 * (s₁ - s₂) : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hp₀_ne_w.symm)
      have hr : 2 * (s₁ - s₂) = 0 := Complex.ofReal_eq_zero.mp hcoef
      linarith only [hr]
  have hγ_sub : γ '' Icc 0 1 ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h1 : s ≤ 1 / 2
    · rw [hγ_le h1]
      exact hβ_sub ⟨2 * t₀ * s, ⟨by nlinarith only [ht₀_pos, hs.1], by nlinarith only [ht₀_mem.1.2, h1, ht₀_pos]⟩, rfl⟩
    · exact hball (mem_closedBall.mpr (hseg_dist s ⟨not_le.mp h1, hs.2⟩).le)
  refine ⟨γ, hγ_cont, hγ_inj, ?_, ?_, hγ_sub⟩
  · rw [hγ_le (by norm_num)]; simp [g₁, hβ0]
  · rw [hγ_gt (by norm_num)]; dsimp only [g₂]; norm_num

/-- **Simple arc in an open connected planar set**: any two distinct points `a ≠ b` in an open
connected subset `U ⊆ ℂ` are joined by an injective continuous arc `α : [0, 1] → U`. -/
theorem thinSlab_open_connected_simple_arc {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧
      α 0 = a ∧ α 1 = b ∧ α '' Icc 0 1 ⊆ U := by
  let S : Set ℂ := {z ∈ U | z = a ∨ ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧
    β 0 = a ∧ β 1 = z ∧ β '' Icc 0 1 ⊆ U}
  have hseg_in_ball : ∀ {z w : ℂ} {δ : ℝ}, closedBall z δ ⊆ U → a ∈ ball z δ → w ∈ ball z δ → a ≠ w →
      ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ β 0 = a ∧ β 1 = w ∧ β '' Icc 0 1 ⊆ U := by
    intro z w δ hcb ha_b hw_b haw
    let β : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * w
    refine ⟨β, ?_, ?_, by simp [β], by simp [β], ?_⟩
    · exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    · intro t₁ _ t₂ _ hEq
      dsimp only [β] at hEq
      have hdiff : ((t₁ - t₂ : ℝ) : ℂ) * (w - a) = 0 := by push_cast at hEq ⊢; linear_combination hEq
      have hr : t₁ - t₂ = 0 := Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr haw.symm))
      linarith only [hr]
    · rintro _ ⟨t, ht, rfl⟩
      have hconv : (1 - t) • a + t • w ∈ ball z δ :=
        (convex_ball z δ) ha_b hw_b (by linarith only [ht.2]) ht.1 (by ring)
      exact hcb (ball_subset_closedBall (by simpa only [β, Complex.real_smul] using hconv))
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z hz.1
    by_cases hza : z = a
    · subst hza
      refine ⟨r₁ / 2, half_pos hr₁, fun w hw => ⟨hr₁_sub (ball_subset_ball (by linarith only [hr₁]) hw), ?_⟩⟩
      by_cases hwa : w = z
      · exact Or.inl hwa
      · exact Or.inr (hseg_in_ball ((closedBall_subset_ball (by linarith only [hr₁])).trans hr₁_sub)
          (mem_ball_self (half_pos hr₁)) hw (Ne.symm hwa))
    · rcases hz.2 with rfl | ⟨β, hβ_cont, hβ_inj, hβ0, hβ1, hβ_sub⟩
      · exact absurd rfl hza
      · set δ : ℝ := min (r₁ / 2) (dist a z / 2)
        have hδ : 0 < δ := lt_min (half_pos hr₁) (half_pos (dist_pos.mpr (Ne.symm hza)))
        have hcb : closedBall z δ ⊆ U :=
          (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr₁]))).trans hr₁_sub
        have ha_out : a ∉ closedBall z δ := by
          intro hm; have h1 := mem_closedBall.mp hm
          have h2 : δ ≤ dist a z / 2 := min_le_right _ _
          have h3 : 0 < dist a z := dist_pos.mpr (Ne.symm hza)
          linarith only [h1, h2, h3]
        refine ⟨δ, hδ, fun w hw => ⟨hcb (ball_subset_closedBall hw),
          Or.inr (simple_arc_extend_in_ball hcb ha_out hw hβ_cont hβ_inj hβ0
            (hβ1.symm ▸ mem_closedBall_self hδ.le) hβ_sub)⟩⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hzNotS⟩
    have hza : z ≠ a := fun h => hzNotS ⟨hzU, Or.inl h⟩
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z hzU
    set δ : ℝ := min (r₁ / 2) (dist a z / 2)
    have hδ : 0 < δ := lt_min (half_pos hr₁) (half_pos (dist_pos.mpr (Ne.symm hza)))
    have hcb : closedBall z δ ⊆ U :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr₁]))).trans hr₁_sub
    have ha_out : a ∉ closedBall z δ := by
      intro hm; have h1 := mem_closedBall.mp hm
      have h2 : δ ≤ dist a z / 2 := min_le_right _ _
      have h3 : 0 < dist a z := dist_pos.mpr (Ne.symm hza)
      linarith only [h1, h2, h3]
    refine ⟨δ, hδ, fun w hw => ⟨hcb (ball_subset_closedBall hw), fun hwS => ?_⟩⟩
    rcases hwS.2 with hwa | ⟨β, hβ_cont, hβ_inj, hβ0, hβ1, hβ_sub⟩
    · exact ha_out (hwa ▸ ball_subset_closedBall hw)
    · exact hzNotS ⟨hzU, Or.inr (simple_arc_extend_in_ball hcb ha_out (mem_ball_self hδ)
        hβ_cont hβ_inj hβ0 (hβ1.symm ▸ ball_subset_closedBall hw) hβ_sub)⟩
  have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hdisj : U ∩ (S ∩ (U \ S)) = ∅ := by ext z; simp
  rcases isPreconnected_iff_subset_of_disjoint.mp hU_conn S (U \ S) hS_open hUS_open hcov hdisj with hU_S | hU_compl
  · rcases (hU_S hb).2 with rfl | hex
    · exact absurd rfl hab
    · exact hex
  · exact absurd ⟨ha, Or.inl rfl⟩ (hU_compl ha).2

/-! ## 2. Splicing two disjoint boundary rays across an open connected core into a crosscut -/

/-- Given two disjoint simple rays `R₁, R₂ : [0, 1] → closedBall 0 1` entering an open connected
core `U_core ⊆ ball 0 1` from boundary angles `a, b`, builds a simple crosscut
`β : [0, 1] → closedBall 0 1` inside `R₁([0, 1]) ∪ U_core ∪ R₂([0, 1])` joining
`circleMap 0 1 a` to `circleMap 0 1 b`, ready for `pstar_T4_crosscut_two_components`. -/
theorem thinSlab_disk_two_rays_crosscut
    {U_core : Set ℂ} (hU_open : IsOpen U_core) (hU_conn : IsPreconnected U_core)
    (hU_sub : U_core ⊆ ball (0 : ℂ) 1)
    {R₁ R₂ : ℝ → ℂ} {a b : ℝ}
    (hR₁_cont : ContinuousOn R₁ (Icc 0 1)) (hR₁_inj : InjOn R₁ (Icc 0 1))
    (hR₁_0 : R₁ 0 = circleMap 0 1 a) (hR₁_int : ∀ t ∈ Ioc (0 : ℝ) 1, R₁ t ∈ ball (0 : ℂ) 1)
    (hR₁_1 : R₁ 1 ∈ U_core)
    (hR₂_cont : ContinuousOn R₂ (Icc 0 1)) (hR₂_inj : InjOn R₂ (Icc 0 1))
    (hR₂_1 : R₂ 1 = circleMap 0 1 b) (hR₂_int : ∀ t ∈ Ico (0 : ℝ) 1, R₂ t ∈ ball (0 : ℂ) 1)
    (hR₂_0 : R₂ 0 ∈ U_core)
    (hDisj : Disjoint (R₁ '' Icc 0 1) (R₂ '' Icc 0 1)) :
    ∃ β : ℝ → ℂ,
      ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧
      β 0 = circleMap 0 1 a ∧ β 1 = circleMap 0 1 b ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, β t ∈ ball (0 : ℂ) 1) ∧
      β '' Ioo 0 1 ⊆ R₁ '' Ioc 0 1 ∪ U_core ∪ R₂ '' Ico 0 1 := by
  have hne : R₁ 1 ≠ R₂ 0 := fun hEq =>
    disjoint_left.mp hDisj ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
      ⟨0, left_mem_Icc.mpr zero_le_one, hEq.symm⟩
  obtain ⟨α, hα_cont, hα_inj, hα0, hα1, hα_sub⟩ :=
    thinSlab_open_connected_simple_arc hU_open hU_conn hR₁_1 hR₂_0 hne
  have hR₁_comp : IsCompact (R₁ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hR₁_cont
  have hR₂_comp : IsCompact (R₂ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hR₂_cont
  -- Last hit `u₁` of `α` on `R₁ '' Icc 0 1`, then first hit `u₂` of `α|[u₁, 1]` on `R₂ '' Icc 0 1`.
  let S₁ : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | α u ∈ R₁ '' Icc 0 1}
  have hS₁_ne : S₁.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, hα0.symm ▸ ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩⟩
  have hS₁_cl : IsClosed S₁ := hα_cont.preimage_isClosed_of_isClosed isClosed_Icc hR₁_comp.isClosed
  have hS₁_bdd : BddAbove S₁ := ⟨1, fun _ h => h.1.2⟩
  set u₁ : ℝ := sSup S₁
  have hu₁_mem : u₁ ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
  obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := hu₁_mem.2
  have hs₁_pos : 0 < s₁ := by
    refine lt_of_le_of_ne hs₁_Icc.1 (fun h0 => ?_)
    have h1 : α u₁ ∈ U_core := hα_sub ⟨u₁, hu₁_mem.1, rfl⟩
    have h2 : α u₁ = circleMap 0 1 a := by rw [← hs₁_eq, ← h0, hR₁_0]
    have h3 : ‖circleMap 0 1 a‖ < 1 := mem_ball_zero_iff.mp (hU_sub (h2 ▸ h1))
    have h4 : ‖circleMap 0 1 a‖ = 1 := mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one a)
    linarith only [h3, h4]
  let S₂ : Set ℝ := {u ∈ Icc u₁ 1 | α u ∈ R₂ '' Icc 0 1}
  have hS₂_ne : S₂.Nonempty := ⟨1, right_mem_Icc.mpr hu₁_mem.1.2, hα1.symm ▸ ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩
  have hS₂_cl : IsClosed S₂ :=
    (hα_cont.mono (Icc_subset_Icc_left hu₁_mem.1.1)).preimage_isClosed_of_isClosed isClosed_Icc hR₂_comp.isClosed
  have hS₂_bdd : BddBelow S₂ := ⟨u₁, fun _ h => h.1.1⟩
  set u₂ : ℝ := sInf S₂
  have hu₂_mem : u₂ ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
  obtain ⟨s₂, hs₂_Icc, hs₂_eq⟩ := hu₂_mem.2
  have hs₂_lt : s₂ < 1 := by
    refine lt_of_le_of_ne hs₂_Icc.2 (fun h1 => ?_)
    have h_in : α u₂ ∈ U_core := hα_sub ⟨u₂, ⟨hu₁_mem.1.1.trans hu₂_mem.1.1, hu₂_mem.1.2⟩, rfl⟩
    have h2 : α u₂ = circleMap 0 1 b := by rw [← hs₂_eq, h1, hR₂_1]
    have h3 : ‖circleMap 0 1 b‖ < 1 := mem_ball_zero_iff.mp (hU_sub (h2 ▸ h_in))
    have h4 : ‖circleMap 0 1 b‖ = 1 := mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one b)
    linarith only [h3, h4]
  have hu₁₂ : u₁ < u₂ := by
    refine lt_of_le_of_ne hu₂_mem.1.1 (fun hEq => ?_)
    have h1 : α u₁ ∈ R₁ '' Icc 0 1 := ⟨s₁, hs₁_Icc, hs₁_eq⟩
    have h2 : α u₁ ∈ R₂ '' Icc 0 1 := hEq ▸ ⟨s₂, hs₂_Icc, hs₂_eq⟩
    exact disjoint_left.mp hDisj h1 h2
  have hmid_avoid₁ : ∀ u ∈ Ioc u₁ 1, α u ∉ R₁ '' Icc 0 1 := fun u hu hm =>
    not_le.mpr hu.1 (le_csSup hS₁_bdd ⟨⟨hu₁_mem.1.1.trans hu.1.le, hu.2⟩, hm⟩)
  have hmid_avoid₂ : ∀ u ∈ Ico u₁ u₂, α u ∉ R₂ '' Icc 0 1 := fun u hu hm =>
    not_le.mpr hu.2 (csInf_le hS₂_bdd ⟨⟨hu.1, hu.2.le.trans hu₂_mem.1.2⟩, hm⟩)
  -- Splice `R₁|[0, s₁]` on `[0, 1/3]`, `α|[u₁, u₂]` on `[1/3, 2/3]`, and `R₂|[s₂, 1]` on `[2/3, 1]`.
  let f₁ : ℝ → ℂ := fun t => R₁ (3 * s₁ * t)
  let f₂ : ℝ → ℂ := fun t => α (u₁ + (u₂ - u₁) * (3 * t - 1))
  let f₃ : ℝ → ℂ := fun t => R₂ (s₂ + (1 - s₂) * (3 * t - 2))
  let β : ℝ → ℂ := fun t => if t ≤ 1 / 3 then f₁ t else if t ≤ 2 / 3 then f₂ t else f₃ t
  have hβ_p1 : ∀ {t : ℝ}, t ≤ 1 / 3 → β t = f₁ t := fun h => by dsimp only [β]; split_ifs; rfl
  have hβ_p2 : ∀ {t : ℝ}, ¬ t ≤ 1 / 3 → t ≤ 2 / 3 → β t = f₂ t := fun h1 h2 => by
    dsimp only [β]; split_ifs; rfl
  have hβ_p3 : ∀ {t : ℝ}, ¬ t ≤ 2 / 3 → β t = f₃ t := fun h2 => by
    dsimp only [β]; split_ifs with ha
    · linarith only [ha, h2]
    · rfl
  have hf12 : f₁ (1 / 3) = f₂ (1 / 3) := by
    dsimp [f₁, f₂]
    rw [show 3 * s₁ * (1 / 3) = s₁ by ring, show u₁ + (u₂ - u₁) * (3 * (1 / 3) - 1) = u₁ by ring]
    exact hs₁_eq
  have hf23 : f₂ (2 / 3) = f₃ (2 / 3) := by
    dsimp [f₂, f₃]
    rw [show u₁ + (u₂ - u₁) * (3 * (2 / 3) - 1) = u₂ by ring, show s₂ + (1 - s₂) * (3 * (2 / 3) - 2) = s₂ by ring]
    exact hs₂_eq.symm
  have hc₁ : ContinuousOn f₁ (Icc 0 (1 / 3)) :=
    hR₁_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith only [hs₁_pos, ht.1], by nlinarith only [hs₁_Icc.2, ht.2, hs₁_pos]⟩)
  have hc₂ : ContinuousOn f₂ (Icc (1 / 3) (2 / 3)) :=
    hα_cont.comp (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
      (fun t ht => ⟨by nlinarith only [hu₁_mem.1.1, hu₁₂, ht.1], by nlinarith only [hu₂_mem.1.2, hu₁₂, ht.2]⟩)
  have hc₃ : ContinuousOn f₃ (Icc (2 / 3) 1) :=
    hR₂_cont.comp (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
      (fun t ht => ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, ht.1], by nlinarith only [hs₂_lt, ht.2]⟩)
  have hβ_cont : ContinuousOn β (Icc 0 1) := by
    have hpart1 : ContinuousOn β (Icc 0 (1 / 3)) := hc₁.congr fun t ht => hβ_p1 ht.2
    have hpart2 : ContinuousOn β (Icc (1 / 3) (2 / 3)) :=
      hc₂.congr fun t ht => by
        by_cases h1 : t ≤ 1 / 3
        · have heq : t = 1 / 3 := le_antisymm h1 ht.1
          subst heq; rw [hβ_p1 le_rfl, hf12]
        · exact hβ_p2 h1 ht.2
    have hpart3 : ContinuousOn β (Icc (2 / 3) 1) :=
      hc₃.congr fun t ht => by
        by_cases h2 : t ≤ 2 / 3
        · have heq : t = 2 / 3 := le_antisymm h2 ht.1
          subst heq; rw [hβ_p2 (by norm_num) le_rfl, hf23]
        · exact hβ_p3 h2
    have h12 : ContinuousOn β (Icc 0 (2 / 3)) := by
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
      exact hpart1.union_of_isClosed hpart2 isClosed_Icc isClosed_Icc
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
    exact h12.union_of_isClosed hpart3 isClosed_Icc isClosed_Icc
  have hβ_inj : InjOn β (Icc 0 1) := by
    have hinj_aux : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc 0 1 → t₂ ∈ Icc 0 1 → t₁ < t₂ → β t₁ ≠ β t₂ := by
      intro t₁ t₂ ht₁ ht₂ hlt hEq
      by_cases h1a : t₁ ≤ 1 / 3
      · by_cases h2a : t₂ ≤ 1 / 3
        · rw [hβ_p1 h1a, hβ_p1 h2a] at hEq
          have harg := hR₁_inj ⟨by nlinarith only [hs₁_pos, ht₁.1], by nlinarith only [hs₁_Icc.2, h1a, hs₁_pos]⟩
            ⟨by nlinarith only [hs₁_pos, ht₂.1], by nlinarith only [hs₁_Icc.2, h2a, hs₁_pos]⟩ hEq
          have : t₁ = t₂ := mul_left_cancel₀ (by linarith only [hs₁_pos] : 3 * s₁ ≠ 0) harg
          linarith only [this, hlt]
        · by_cases h2b : t₂ ≤ 2 / 3
          · rw [hβ_p1 h1a, hβ_p2 h2a h2b] at hEq
            have h2gt : 1 / 3 < t₂ := not_le.mp h2a
            exact hmid_avoid₁ (u₁ + (u₂ - u₁) * (3 * t₂ - 1))
              ⟨by nlinarith only [hu₁₂, h2gt], by nlinarith only [hu₂_mem.1.2, hu₁₂, h2b]⟩
              ⟨3 * s₁ * t₁, ⟨by nlinarith only [hs₁_pos, ht₁.1], by nlinarith only [hs₁_Icc.2, h1a, hs₁_pos]⟩, hEq⟩
          · rw [hβ_p1 h1a, hβ_p3 h2b] at hEq
            exact disjoint_left.mp hDisj
              ⟨3 * s₁ * t₁, ⟨by nlinarith only [hs₁_pos, ht₁.1], by nlinarith only [hs₁_Icc.2, h1a, hs₁_pos]⟩, rfl⟩
              ⟨s₂ + (1 - s₂) * (3 * t₂ - 2),
               ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, not_le.mp h2b], by nlinarith only [hs₂_lt, ht₂.2]⟩, hEq.symm⟩
      · have h1gt : 1 / 3 < t₁ := not_le.mp h1a
        by_cases h1b : t₁ ≤ 2 / 3
        · by_cases h2b : t₂ ≤ 2 / 3
          · rw [hβ_p2 h1a h1b, hβ_p2 (by linarith only [h1gt, hlt]) h2b] at hEq
            have harg := hα_inj
              ⟨by nlinarith only [hu₁_mem.1.1, hu₁₂, h1gt], by nlinarith only [hu₂_mem.1.2, hu₁₂, h1b]⟩
              ⟨by nlinarith only [hu₁_mem.1.1, hu₁₂, h1gt, hlt], by nlinarith only [hu₂_mem.1.2, hu₁₂, h2b]⟩ hEq
            nlinarith only [harg, hu₁₂, hlt]
          · rw [hβ_p2 h1a h1b, hβ_p3 h2b] at hEq
            have h2gt : 2 / 3 < t₂ := not_le.mp h2b
            rcases lt_or_eq_of_le h1b with h1lt | rfl
            · exact hmid_avoid₂ (u₁ + (u₂ - u₁) * (3 * t₁ - 1))
                ⟨by nlinarith only [hu₁₂, h1gt], by nlinarith only [hu₁₂, h1lt]⟩
                ⟨s₂ + (1 - s₂) * (3 * t₂ - 2),
                 ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, h2gt], by nlinarith only [hs₂_lt, ht₂.2]⟩, hEq.symm⟩
            · dsimp only [f₂, f₃] at hEq
              rw [show u₁ + (u₂ - u₁) * (3 * (2 / 3) - 1) = u₂ by ring, ← hs₂_eq] at hEq
              have harg := hR₂_inj hs₂_Icc
                ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, h2gt], by nlinarith only [hs₂_lt, ht₂.2]⟩ hEq
              nlinarith only [harg, hs₂_lt, h2gt]
        · have h1gt2 : 2 / 3 < t₁ := not_le.mp h1b
          rw [hβ_p3 h1b, hβ_p3 (by linarith only [h1gt2, hlt])] at hEq
          have harg := hR₂_inj
            ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, h1gt2], by nlinarith only [hs₂_lt, ht₁.2]⟩
            ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, h1gt2, hlt], by nlinarith only [hs₂_lt, ht₂.2]⟩ hEq
          nlinarith only [harg, hs₂_lt, hlt]
    intro t₁ ht₁ t₂ ht₂ hEq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd hEq (hinj_aux ht₁ ht₂ hlt)
    · rfl
    · exact absurd hEq.symm (hinj_aux ht₂ ht₁ hgt)
  have hβ_mem_int : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∈ R₁ '' Ioc 0 1 ∪ U_core ∪ R₂ '' Ico 0 1 := by
    intro t ht
    by_cases h1 : t ≤ 1 / 3
    · rw [hβ_p1 h1]
      exact Or.inl (Or.inl ⟨3 * s₁ * t, ⟨by nlinarith only [hs₁_pos, ht.1], by nlinarith only [hs₁_Icc.2, h1, hs₁_pos]⟩, rfl⟩)
    · by_cases h2 : t ≤ 2 / 3
      · rw [hβ_p2 h1 h2]
        exact Or.inl (Or.inr (hα_sub ⟨u₁ + (u₂ - u₁) * (3 * t - 1),
          ⟨by nlinarith only [hu₁_mem.1.1, hu₁₂, not_le.mp h1], by nlinarith only [hu₂_mem.1.2, hu₁₂, h2]⟩, rfl⟩))
      · rw [hβ_p3 h2]
        exact Or.inr ⟨s₂ + (1 - s₂) * (3 * t - 2),
          ⟨by nlinarith only [hs₂_Icc.1, hs₂_lt, not_le.mp h2], by nlinarith only [hs₂_lt, ht.2]⟩, rfl⟩
  have hβ_int : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rcases hβ_mem_int t ht with (⟨s, hs, hEq⟩ | hU) | ⟨s, hs, hEq⟩
    · exact hEq ▸ hR₁_int s hs
    · exact hU_sub hU
    · exact hEq ▸ hR₂_int s hs
  refine ⟨β, hβ_cont, hβ_inj, ?_, ?_, hβ_int, fun _ ⟨t, ht, hEq⟩ => hEq ▸ hβ_mem_int t ht⟩
  · rw [hβ_p1 (by norm_num)]; simp [f₁, hR₁_0]
  · rw [hβ_p3 (by norm_num)]; dsimp only [f₃]
    rw [show s₂ + (1 - s₂) * (3 * (1 : ℝ) - 2) = 1 by ring]; exact hR₂_1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_open_connected_simple_arc
#print axioms TwoAxisHelicoid.thinSlab_disk_two_rays_crosscut
