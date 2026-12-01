import TwoAxisHelicoid.ParamDiskSheetSeparationSigma
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Far arcs, the crosscut exit lemma, and the crosscut regions of Lemma II.3.8

Facts T9 and T10 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` (§2) and
the crosscut curve `λ_{ij} = κ_{ij} ∪ α_{ij}` of Props 4.5–4.6 (§4), which replace CM's regions
`Σ(i, j)` in the proof of CM I Lemma II.3.8 (1) and of the recovery distance.

* `param_disk_recov_far_arc` (T9): two distinct points of the unit circle are joined by an arc
  of the circle avoiding a preconnected subset `B` of the circle that misses both points; the
  arc minus its ends is relatively open in the circle.
* `param_disk_recov_crosscut_jordan`, `param_disk_recov_crosscut_exit` (T10): for an arc `κ`
  of the closed disk meeting the circle only at its ends `z₁, z₂` and a circle arc `α` from
  `z₁` to `z₂`, `κ ∪ α` is a Jordan curve and every path in the closed disk from its inside to
  its outside meets `κ`.
* `param_disk_recov_escape`: the escape continuum `η` of (E) whose circle points are near
  boundary points (η avoids `Far = sphere ∖ Near`).
* `param_disk_recov_arm`: from an arc `σ_k` (start `y_k = φ (2s, kπ)`, inside `{x₁ < -7s/4}`)
  an arm from `φ (3s/2, kπ)` to its end, made of the radial segment and the part of `σ_k` after
  its last visit to the radial segment `rad_k` (T5).
* `param_disk_recov_crosscut_arc`: the crosscut `κ_{ij} = A_i ∪ Γ_{ij} ∪ A_j`, with
  `Γ_{ij} = φ ({3s/2} × [iπ, jπ])`, is an arc from `z_i` to `z_j`.
* `param_disk_recov_crosscut_region`: the inside `W` of `κ_{ij} ∪ α_{ij}` contains the outer side
  `φ ((3s/2, 3s/2 + ε) × {θ})` for every `θ ∈ (iπ, jπ)`, absorbs every preconnected set of the open
  disk that meets it and misses `κ_{ij}`, and every path of the closed disk from `W` to the near
  boundary meets `κ_{ij}`.

The near boundary `Near ⊆ sphere 0 1` (preconnected) and the escape continuum are explicit
hypotheses: they are the F6 inputs (B1) and (E) of the spec (P8).
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Arcs from maps injective on an interval -/

theorem param_disk_recov_arc_interval {e : ℝ → ℂ} {c d : ℝ} (ec : ContinuousOn e (uIcc c d))
    (ei : InjOn e (uIcc c d)) (hcd : c ≠ d) :
    param_disk_sep_arc (e '' uIcc c d) (e c) (e d) := by
  refine ⟨fun t => e (Schoenflies.reparam c d t),
    ec.comp Schoenflies.continuous_reparam.continuousOn Schoenflies.mapsTo_reparam, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact Schoenflies.reparam_injective hcd
      (ei (Schoenflies.mapsTo_reparam hs) (Schoenflies.mapsTo_reparam ht) hst)
  · have image : (fun t => e (Schoenflies.reparam c d t)) '' unitInterval =
        e '' (Schoenflies.reparam c d '' unitInterval) := (image_image _ _ _).symm
    rw [image, Schoenflies.image_reparam_I]
  · show e (Schoenflies.reparam c d 0) = e c
    rw [Schoenflies.reparam_zero]
  · show e (Schoenflies.reparam c d 1) = e d
    rw [Schoenflies.reparam_one]

/-! ### T9: far arcs on the unit circle -/

/-- **T9 (far arc).** Two distinct points `z₁, z₂` of the unit circle are the ends of an arc
`α` of the circle that misses a given preconnected set `B` of the circle avoiding `z₁, z₂`;
around each point of `α` other than its ends, the circle is locally contained in `α`. -/
theorem param_disk_recov_far_arc {z₁ z₂ : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (h₂ : z₂ ∈ sphere (0:ℂ) 1) (ne : z₁ ≠ z₂) {B : Set ℂ} (subB : B ⊆ sphere (0:ℂ) 1)
    (connB : IsPreconnected B) (miss₁ : z₁ ∉ B) (miss₂ : z₂ ∉ B) :
    ∃ α : Set ℂ, param_disk_sep_arc α z₁ z₂ ∧ α ⊆ sphere (0:ℂ) 1 ∧ Disjoint α B ∧
      ∀ w ∈ α, w ≠ z₁ → w ≠ z₂ → ∃ r > 0, ball w r ∩ sphere (0:ℂ) 1 ⊆ α := by
  have πpos := Real.pi_pos
  have per := periodic_circleMap (0:ℂ) 1
  have cont := continuous_circleMap (0:ℂ) 1
  have onCircle : ∀ θ, circleMap 0 1 θ ∈ sphere (0:ℂ) 1 := fun θ => by
    simp
  have unitArg : ∀ z ∈ sphere (0:ℂ) 1, circleMap 0 1 (Complex.arg z) = z := by
    intro z hz
    rw [circleMap_zero]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.mp hz] at h
    exact h
  obtain ⟨a, ha⟩ : ∃ a : ℝ, circleMap 0 1 a = z₁ := ⟨_, unitArg z₁ h₁⟩
  obtain ⟨b, hbIoc, hb⟩ : ∃ b ∈ Ioc a (a + 2 * Real.pi), circleMap 0 1 b = z₂ := by
    refine ⟨toIocMod Real.two_pi_pos a (Complex.arg z₂), toIocMod_mem_Ioc _ _ _, ?_⟩
    rw [← self_sub_toIocDiv_zsmul, per.sub_zsmul_eq, unitArg z₂ h₂]
  have bne : b ≠ a + 2 * Real.pi := by
    intro h
    apply ne
    rw [← ha, ← hb, h, per a]
  have alb : a < b := hbIoc.1
  have blt : b < a + 2 * Real.pi := lt_of_le_of_ne hbIoc.2 bne
  have injIco : InjOn (circleMap 0 1) (Ico a (a + 2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
  have injIoc : InjOn (circleMap 0 1) (Ioc a (a + 2 * Real.pi)) := by
    have h := injOn_circleMap_of_abs_sub_le (c := (0:ℂ)) (a := a) (b := a + 2 * Real.pi)
      one_ne_zero (le_of_eq (by
        rw [show a - (a + 2 * Real.pi) = -(2 * Real.pi) by ring, abs_neg,
          abs_of_pos (by linarith)]))
    rwa [uIoc_of_le (by linarith)] at h
  have closedArc : ∀ c d : ℝ, IsClosed (circleMap 0 1 '' Icc c d) := fun c d =>
    (isCompact_Icc.image cont).isClosed
  have cover : circleMap 0 1 '' Icc a b ∪ circleMap 0 1 '' Icc b (a + 2 * Real.pi) =
      sphere (0:ℂ) 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc alb.le blt.le, per.image_Icc (by linarith) a,
      range_circleMap, abs_one]
  have meetArcs : ∀ v ∈ circleMap 0 1 '' Icc a b,
      v ∈ circleMap 0 1 '' Icc b (a + 2 * Real.pi) → v = z₁ ∨ v = z₂ := by
    rintro _ ⟨θ, hθ, rfl⟩ ⟨θ', hθ', heq⟩
    rcases hθ'.2.lt_or_eq with h | h
    · have e1 : θ' = θ :=
        injIco ⟨le_trans alb.le hθ'.1, h⟩ ⟨hθ.1, lt_of_le_of_lt hθ.2 blt⟩ heq
      have e2 : θ = b := le_antisymm hθ.2 (by rw [← e1]; exact hθ'.1)
      right
      rw [e2, hb]
    · left
      rw [← heq, h, per a, ha]
  have Bsplit : B ⊆ (circleMap 0 1 '' Icc b (a + 2 * Real.pi))ᶜ ∨
      B ⊆ (circleMap 0 1 '' Icc a b)ᶜ := by
    refine isPreconnected_iff_subset_of_disjoint.mp connB
      (circleMap 0 1 '' Icc b (a + 2 * Real.pi))ᶜ (circleMap 0 1 '' Icc a b)ᶜ
      (closedArc _ _).isOpen_compl
      (closedArc _ _).isOpen_compl ?_ ?_
    · intro w hw
      by_cases h2 : w ∈ circleMap 0 1 '' Icc b (a + 2 * Real.pi)
      · by_cases h1 : w ∈ circleMap 0 1 '' Icc a b
        · rcases meetArcs w h1 h2 with h | h
          · exact absurd (h ▸ hw) miss₁
          · exact absurd (h ▸ hw) miss₂
        · exact Or.inr h1
      · exact Or.inl h2
    · apply subset_empty_iff.mp
      rintro w ⟨hw, h2, h1⟩
      have hw' := subB hw
      rw [← cover] at hw'
      rcases hw' with h | h
      · exact absurd h h1
      · exact absurd h h2
  rcases Bsplit with away2 | away1
  · refine ⟨circleMap 0 1 '' Icc b (a + 2 * Real.pi), ?_, ?_, ?_, ?_⟩
    · have sub : uIcc (a + 2 * Real.pi) b ⊆ Ioc a (a + 2 * Real.pi) := by
        rw [uIcc_of_ge blt.le]
        exact fun θ hθ => ⟨alb.trans_le hθ.1, hθ.2⟩
      have arc := param_disk_recov_arc_interval cont.continuousOn (injIoc.mono sub)
        (ne_of_gt blt)
      rw [uIcc_of_ge blt.le, per a, ha, hb] at arc
      exact arc
    · rintro _ ⟨θ, -, rfl⟩
      exact onCircle θ
    · rw [Set.disjoint_left]
      intro w hw hB
      exact away2 hB hw
    · intro w hw hw1 hw2
      have notArc1 : w ∉ circleMap 0 1 '' Icc a b := fun h => by
        rcases meetArcs w h hw with h' | h'
        · exact hw1 h'
        · exact hw2 h'
      obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.mp (closedArc a b).isOpen_compl w notArc1
      refine ⟨r, rpos, fun v hv => ?_⟩
      have hvS := hv.2
      rw [← cover] at hvS
      rcases hvS with h | h
      · exact absurd h (hr hv.1)
      · exact h
  · refine ⟨circleMap 0 1 '' Icc a b, ?_, ?_, ?_, ?_⟩
    · have sub : uIcc a b ⊆ Ico a (a + 2 * Real.pi) := by
        rw [uIcc_of_le alb.le]
        exact fun θ hθ => ⟨hθ.1, hθ.2.trans_lt blt⟩
      have arc := param_disk_recov_arc_interval cont.continuousOn (injIco.mono sub)
        (ne_of_lt alb)
      rw [uIcc_of_le alb.le, ha, hb] at arc
      exact arc
    · rintro _ ⟨θ, -, rfl⟩
      exact onCircle θ
    · rw [Set.disjoint_left]
      intro w hw hB
      exact away1 hB hw
    · intro w hw hw1 hw2
      have notArc2 : w ∉ circleMap 0 1 '' Icc b (a + 2 * Real.pi) := fun h => by
        rcases meetArcs w hw h with h' | h'
        · exact hw1 h'
        · exact hw2 h'
      obtain ⟨r, rpos, hr⟩ :=
        Metric.isOpen_iff.mp (closedArc b (a + 2 * Real.pi)).isOpen_compl w notArc2
      refine ⟨r, rpos, fun v hv => ?_⟩
      have hvS := hv.2
      rw [← cover] at hvS
      rcases hvS with h | h
      · exact h
      · exact absurd h (hr hv.1)

/-! ### T10: the exit lemma for a crosscut closed by a circle arc -/

/-- A crosscut `κ` closed by a circle arc `α` with the same ends is a Jordan curve. -/
theorem param_disk_recov_crosscut_jordan {κ α : Set ℂ} {z₁ z₂ : ℂ}
    (arcκ : param_disk_sep_arc κ z₁ z₂) (rimκ : κ ∩ sphere (0:ℂ) 1 ⊆ {z₁, z₂})
    (arcα : param_disk_sep_arc α z₁ z₂) (subα : α ⊆ sphere (0:ℂ) 1) :
    param_disk_minp_jordan (κ ∪ α) :=
  param_disk_sep_jordan_of_arcs arcκ arcα.symm (fun _ vκ vα => rimκ ⟨vκ, subα vα⟩)

/-- **T10 (exit through a crosscut).** Let `κ ⊆ closedBall 0 1` be an arc from `z₁` to `z₂`
meeting the unit circle only at its ends, and `α` a circle arc from `z₁` to `z₂` whose interior
is relatively open in the circle. Every path in the closed disk from the inside of `κ ∪ α` to
its outside meets `κ`. -/
theorem param_disk_recov_crosscut_exit {κ α : Set ℂ} {z₁ z₂ : ℂ}
    (arcκ : param_disk_sep_arc κ z₁ z₂) (subκ : κ ⊆ closedBall (0:ℂ) 1)
    (rimκ : κ ∩ sphere (0:ℂ) 1 ⊆ {z₁, z₂})
    (arcα : param_disk_sep_arc α z₁ z₂) (subα : α ⊆ sphere (0:ℂ) 1)
    (openα : ∀ w ∈ α, w ≠ z₁ → w ≠ z₂ → ∃ r > 0, ball w r ∩ sphere (0:ℂ) 1 ⊆ α)
    {p q : ℂ} (γ : Path p q) (inDisk : ∀ t, γ t ∈ closedBall (0:ℂ) 1)
    (start : p ∈ param_disk_minp_inside (κ ∪ α))
    (finish : q ∈ param_disk_minp_outside (κ ∪ α)) : ∃ t, γ t ∈ κ := by
  by_contra hmiss
  have miss : ∀ t, γ t ∉ κ := fun t ht => hmiss ⟨t, ht⟩
  have curve := param_disk_recov_crosscut_jordan arcκ rimκ arcα subα
  have subL : κ ∪ α ⊆ closedBall (0:ℂ) 1 :=
    union_subset subκ (subα.trans sphere_subset_closedBall)
  have openIn := param_disk_minp_inside_isOpen curve
  have openOut := param_disk_minp_outside_isOpen curve
  have frontierIn := param_disk_minp_frontier_inside curve
  have inBall := param_disk_minp_inside_subset_ball subL
  -- `inside ∪ α` is relatively open in the closed disk
  have nbhdW : ∀ w ∈ α, w ∉ κ → ∃ r > 0,
      ball w r ∩ closedBall (0:ℂ) 1 ⊆ param_disk_minp_inside (κ ∪ α) ∪ α := by
    intro w hwα hwκ
    have hw1 : w ≠ z₁ := fun h => hwκ (h ▸ arcκ.left_mem)
    have hw2 : w ≠ z₂ := fun h => hwκ (h ▸ arcκ.right_mem)
    obtain ⟨r₁, r₁pos, hr₁⟩ := openα w hwα hw1 hw2
    obtain ⟨r₂, r₂pos, hr₂⟩ := Metric.isOpen_iff.mp arcκ.isCompact.isClosed.isOpen_compl w hwκ
    have rpos : 0 < min r₁ r₂ := lt_min r₁pos r₂pos
    refine ⟨min r₁ r₂, rpos, ?_⟩
    have Gin : ball w (min r₁ r₂) ∩ ball (0:ℂ) 1 ⊆ param_disk_minp_inside (κ ∪ α) := by
      have wFront : w ∈ frontier (param_disk_minp_inside (κ ∪ α)) := by
        rw [frontierIn]
        exact Or.inr hwα
      obtain ⟨u, uBall, uIn⟩ :=
        mem_closure_iff_nhds.mp (frontier_subset_closure wFront) _ (ball_mem_nhds w rpos)
      have offG : Disjoint (ball w (min r₁ r₂) ∩ ball (0:ℂ) 1) (κ ∪ α) := by
        rw [Set.disjoint_left]
        rintro v ⟨hv, hv0⟩ (vκ | vα)
        · exact hr₂ (ball_subset_ball (min_le_right _ _) hv) vκ
        · have h1 := mem_sphere_zero_iff_norm.mp (subα vα)
          have h2 := mem_ball_zero_iff.mp hv0
          linarith
      exact param_disk_minp_subset_inside
        ((convex_ball w _).inter (convex_ball (0:ℂ) 1)).isPreconnected offG ⟨uBall, inBall uIn⟩
        uIn
    intro v hv
    rcases (mem_closedBall_zero_iff.mp hv.2).lt_or_eq with hlt | heq
    · exact Or.inl (Gin ⟨hv.1, mem_ball_zero_iff.mpr hlt⟩)
    · exact Or.inr (hr₁ ⟨ball_subset_ball (min_le_left _ _) hv.1,
        mem_sphere_zero_iff_norm.mpr heq⟩)
  obtain ⟨T, hT⟩ : ∃ T : Set unitInterval,
      T = {t | γ t ∈ param_disk_minp_inside (κ ∪ α) ∪ α} := ⟨_, rfl⟩
  have openT : IsOpen T := by
    rw [hT, isOpen_iff_mem_nhds]
    intro t ht
    rcases ht with hin | hα
    · exact mem_of_superset (γ.continuous.continuousAt.preimage_mem_nhds (openIn.mem_nhds hin))
        (fun t' ht' => Or.inl ht')
    · obtain ⟨r, rpos, hr⟩ := nbhdW (γ t) hα (miss t)
      exact mem_of_superset (γ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ rpos))
        (fun t' ht' => hr ⟨ht', inDisk t'⟩)
  have complT : Tᶜ = {t | γ t ∈ param_disk_minp_outside (κ ∪ α)} := by
    ext t
    rw [hT]
    show ¬ (γ t ∈ param_disk_minp_inside (κ ∪ α) ∪ α) ↔ γ t ∈ param_disk_minp_outside (κ ∪ α)
    constructor
    · intro h
      have notL : γ t ∉ κ ∪ α := by
        rintro (h1 | h2)
        · exact miss t h1
        · exact h (Or.inr h2)
      rcases param_disk_minp_inside_or_outside notL with h1 | h2
      · exact absurd (Or.inl h1) h
      · exact h2
    · intro hout h
      rcases h with h1 | h2
      · exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside _) h1 hout
      · exact param_disk_minp_outside_not_mem hout (Or.inr h2)
  have closedT : IsClosed T := by
    rw [← isOpen_compl_iff, complT]
    exact openOut.preimage γ.continuous
  rcases isClopen_iff.mp ⟨closedT, openT⟩ with h | h
  · have zeroT : (0 : unitInterval) ∈ T := by
      rw [hT]
      show γ 0 ∈ param_disk_minp_inside (κ ∪ α) ∪ α
      rw [γ.source]
      exact Or.inl start
    rw [h] at zeroT
    exact zeroT
  · have oneT : (1 : unitInterval) ∈ Tᶜ := by
      rw [complT]
      show γ 1 ∈ param_disk_minp_outside (κ ∪ α)
      rw [γ.target]
      exact finish
    rw [h, compl_univ] at oneT
    exact oneT

/-! ### The escape continuum avoiding the far boundary -/

/-- **(E) avoiding the far boundary.** CM's `η` from `y` to the unit circle inside `{|Π| ≤ r}`,
as a preconnected set whose points on the unit circle are near-boundary points. -/
def param_disk_recov_escape (F : ℂ → Fin 3 → ℝ) (Near : Set ℂ) (r : ℝ) (y : ℂ) : Prop :=
  ∃ K : Set ℂ, IsPreconnected K ∧ y ∈ K ∧ (K ∩ sphere (0:ℂ) 1).Nonempty ∧
    K ∩ sphere (0:ℂ) 1 ⊆ Near ∧ ∀ z ∈ K, ‖spatialGraphProjection 0 1 (F z)‖ ≤ r

theorem param_disk_recov_escape.toSep {F : ℂ → Fin 3 → ℝ} {Near : Set ℂ} {r : ℝ} {y : ℂ}
    (h : param_disk_recov_escape F Near r y) : param_disk_sep_escape F r y := by
  obtain ⟨K, connK, yK, meet, -, low⟩ := h
  exact ⟨K, connK, yK, meet, low⟩

/-! ### The arms and the crosscut `κ_{ij}` -/

/-- **An arm of the crosscut.** From an arc `σ` that starts at `y_k = φ (2s, kπ)` (odd `k`),
lies in `{x₁ < -7s/4}` and ends on the unit circle, the radial segment
`φ ([3s/2, ρ_k] × {kπ})` followed by the part of `σ` after its last visit to
`rad_k = φ ([3s/2, 2s] × {kπ})` is an arc from `φ (3s/2, kπ)` to the end of `σ`. -/
theorem param_disk_recov_arm {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {k : ℤ} (oddK : Odd k)
    (hk : (k:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {σ : Set ℂ} {z : ℂ} (arcσ : param_disk_sep_arc σ (φ (2 * s, (k:ℝ) * Real.pi)) z)
    (levelσ : σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)})
    (sphereZ : z ∈ sphere (0:ℂ) 1) :
    ∃ A ⊆ σ ∪ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi}),
      param_disk_sep_arc A (φ (3 * s / 2, (k:ℝ) * Real.pi)) z := by
  have spos : 0 < s := strip.pos
  have radSub : Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi} ⊆
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    prod_mono (Icc_subset_Icc (by linarith) le_rfl) (singleton_subset_iff.mpr hk)
  have radClosed : IsClosed (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi})) :=
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      (strip.cont.mono radSub)).isClosed
  have yRad : φ (2 * s, (k:ℝ) * Real.pi) ∈ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi}) :=
    mem_image_of_mem φ ⟨⟨by linarith, le_rfl⟩, mem_singleton _⟩
  have zRad : z ∉ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi}) := by
    rintro ⟨x, hx, rfl⟩
    have h1 := mem_ball_zero_iff.mp (strip.disk (radSub hx))
    have h2 := mem_sphere_zero_iff_norm.mp sphereZ
    linarith
  obtain ⟨w, wσ, ⟨x, ⟨x1, x2⟩, rfl⟩, B, Bσ, arcB, onlyW⟩ :=
    param_disk_sep_arc_last_visit arcσ radClosed yRad zRad
  rw [mem_singleton_iff] at x2
  have xD := radSub ⟨x1, x2⟩
  have value := (levelσ wσ).2
  rw [param_disk_minp_strip_coord0 strip xD, x2, param_disk_sep_cos_odd oddK] at value
  have far : 7 * s / 4 < x.1 := by linarith
  have xEq : x = (x.1, (k:ℝ) * Real.pi) := Prod.ext rfl x2
  have radArc := param_disk_sep_strip_radial_arc strip hk (a := 3 * s / 2) (b := x.1)
    ⟨by linarith, by linarith⟩ ⟨by linarith [x1.1], x1.2⟩ (fun h => by linarith)
  rw [← xEq] at radArc
  have radIn : φ '' (uIcc (3 * s / 2) x.1 ×ˢ {(k:ℝ) * Real.pi}) ⊆
      φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi}) := by
    rw [uIcc_of_le (show 3 * s / 2 ≤ x.1 by linarith)]
    exact image_mono (prod_mono (Icc_subset_Icc le_rfl x1.2) subset_rfl)
  refine ⟨φ '' (uIcc (3 * s / 2) x.1 ×ˢ {(k:ℝ) * Real.pi}) ∪ B, ?_,
    radArc.trans arcB (fun v vR vB => onlyW v vB (radIn vR))⟩
  rintro v (vR | vB)
  · exact Or.inr (radIn vR)
  · exact Or.inl (Bσ vB)

/-- **The crosscut `κ_{ij}` is an arc** from `z_i` to `z_j`: arm `A_i` (reversed), the circle
arc `Γ_{ij} = φ ({3s/2} × [iπ, jπ])`, arm `A_j`. The disjointness hypotheses are the content of
Lemma II.3.8 (2) for the pair `(i, j)` (`param_disk_sep_lemmaII38_two`). -/
theorem param_disk_recov_crosscut_arc {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {i j : ℤ} (lt : i < j)
    (hi : (i:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (hj : (j:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {σi σj Ai Aj : Set ℂ} {zi zj : ℂ}
    (levelI : σi ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)})
    (levelJ : σj ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)})
    (rimI : σi \ {zi} ⊆ ball (0:ℂ) 1) (rimJ : σj \ {zj} ⊆ ball (0:ℂ) 1)
    (disjIJ : Disjoint σi σj)
    (disjIradJ : Disjoint σi (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(j:ℝ) * Real.pi})))
    (disjJradI : Disjoint σj (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi})))
    (subI : Ai ⊆ σi ∪ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi}))
    (subJ : Aj ⊆ σj ∪ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(j:ℝ) * Real.pi}))
    (arcI : param_disk_sep_arc Ai (φ (3 * s / 2, (i:ℝ) * Real.pi)) zi)
    (arcJ : param_disk_sep_arc Aj (φ (3 * s / 2, (j:ℝ) * Real.pi)) zj) :
    param_disk_sep_arc
        ((Ai ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi))) ∪ Aj) zi zj ∧
      (Ai ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi))) ∪ Aj ⊆
        closedBall (0:ℂ) 1 ∧
      ((Ai ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi))) ∪ Aj) ∩
        sphere (0:ℂ) 1 ⊆ {zi, zj} ∧
      (Ai ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi))) ∪ Aj ⊆
        (σi ∪ σj) ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ∪
          Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi, (j:ℝ) * Real.pi}) := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  have ijR : (i:ℝ) < j := by exact_mod_cast lt
  have ijπ : (i:ℝ) * Real.pi < (j:ℝ) * Real.pi := mul_lt_mul_of_pos_right ijR πpos
  have h32 : (3 * s / 2) ∈ Icc s (2 * s) := ⟨by linarith, by linarith⟩
  have ΓSub : {3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ⊆
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    prod_mono (singleton_subset_iff.mpr h32) (uIcc_subset_Icc hi hj)
  have radSubK : ∀ θ ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi),
      Icc (3 * s / 2) (2 * s) ×ˢ {θ} ⊆
        Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    fun θ hθ => prod_mono (Icc_subset_Icc (by linarith) le_rfl) (singleton_subset_iff.mpr hθ)
  have Γarc := param_disk_sep_strip_angular_arc strip h32 hi hj (ne_of_lt ijπ)
  -- values on `Γ`
  have Γvalue : ∀ v ∈ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)),
      -(3 * s / 2) ≤ F v 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [param_disk_minp_strip_coord0 strip (ΓSub hx), mem_singleton_iff.mp hx.1]
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x.2) (by linarith : (0:ℝ) ≤ 3 * s / 2)
    linarith
  have Γσ : ∀ {σ : Set ℂ}, σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)} →
      ∀ v ∈ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)), v ∉ σ := by
    intro σ level v hv vσ
    have h1 := Γvalue v hv
    have h2 := (level vσ).2
    linarith
  -- strip coincidences
  have Γrad : ∀ θ ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi),
      ∀ v ∈ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)),
      v ∈ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {θ}) → v = φ (3 * s / 2, θ) := by
    intro θ hθ v hΓ hR
    have both : v ∈ φ '' (({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)) ∩
        Icc (3 * s / 2) (2 * s) ×ˢ {θ}) := by
      rw [strip.inj.image_inter ΓSub (radSubK θ hθ)]
      exact ⟨hΓ, hR⟩
    obtain ⟨x, ⟨⟨x1, -⟩, ⟨-, x2⟩⟩, rfl⟩ := both
    rw [mem_singleton_iff] at x1 x2
    rw [show x = (3 * s / 2, θ) from Prod.ext x1 x2]
  have radRad : Disjoint (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi}))
      (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(j:ℝ) * Real.pi})) := by
    rw [Set.disjoint_left]
    intro v hI hJ
    have both : v ∈ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi} ∩
        Icc (3 * s / 2) (2 * s) ×ˢ {(j:ℝ) * Real.pi}) := by
      rw [strip.inj.image_inter (radSubK _ hi) (radSubK _ hj)]
      exact ⟨hI, hJ⟩
    obtain ⟨x, ⟨⟨-, x2⟩, ⟨-, x3⟩⟩, -⟩ := both
    rw [mem_singleton_iff] at x2 x3
    linarith
  -- the gluing
  have meet1 : ∀ v ∈ Ai,
      v ∈ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)) →
      v = φ (3 * s / 2, (i:ℝ) * Real.pi) := by
    intro v vA vΓ
    rcases subI vA with vσ | vR
    · exact absurd vσ (Γσ levelI v vΓ)
    · exact Γrad _ hi v vΓ vR
  have meet2 : ∀ v ∈ Ai ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)),
      v ∈ Aj → v = φ (3 * s / 2, (j:ℝ) * Real.pi) := by
    intro v vL vA
    rcases vL with vAi | vΓ
    · exfalso
      rcases subI vAi with vσi | vRi <;> rcases subJ vA with vσj | vRj
      · exact Set.disjoint_left.mp disjIJ vσi vσj
      · exact Set.disjoint_left.mp disjIradJ vσi vRj
      · exact Set.disjoint_left.mp disjJradI vσj vRi
      · exact Set.disjoint_left.mp radRad vRi vRj
    · rcases subJ vA with vσ | vR
      · exact absurd vσ (Γσ levelJ v vΓ)
      · exact Γrad _ hj v vΓ vR
  refine ⟨(arcI.symm.trans Γarc meet1).trans arcJ meet2, ?_, ?_, ?_⟩
  · rintro v ((vA | vΓ) | vA)
    · rcases subI vA with vσ | ⟨x, hx, rfl⟩
      · exact (levelI vσ).1
      · exact ball_subset_closedBall (strip.disk (radSubK _ hi hx))
    · obtain ⟨x, hx, rfl⟩ := vΓ
      exact ball_subset_closedBall (strip.disk (ΓSub hx))
    · rcases subJ vA with vσ | ⟨x, hx, rfl⟩
      · exact (levelJ vσ).1
      · exact ball_subset_closedBall (strip.disk (radSubK _ hj hx))
  · rintro v ⟨((vA | vΓ) | vA), vS⟩
    · rcases subI vA with vσ | ⟨x, hx, rfl⟩
      · by_contra hne
        have hne' : v ≠ zi := fun h => hne (Or.inl h)
        have h1 := mem_ball_zero_iff.mp (rimI ⟨vσ, hne'⟩)
        have h2 := mem_sphere_zero_iff_norm.mp vS
        linarith
      · have h1 := mem_ball_zero_iff.mp (strip.disk (radSubK _ hi hx))
        have h2 := mem_sphere_zero_iff_norm.mp vS
        linarith
    · obtain ⟨x, hx, rfl⟩ := vΓ
      have h1 := mem_ball_zero_iff.mp (strip.disk (ΓSub hx))
      have h2 := mem_sphere_zero_iff_norm.mp vS
      linarith
    · rcases subJ vA with vσ | ⟨x, hx, rfl⟩
      · by_contra hne
        have hne' : v ≠ zj := fun h => hne (Or.inr h)
        have h1 := mem_ball_zero_iff.mp (rimJ ⟨vσ, hne'⟩)
        have h2 := mem_sphere_zero_iff_norm.mp vS
        linarith
      · have h1 := mem_ball_zero_iff.mp (strip.disk (radSubK _ hj hx))
        have h2 := mem_sphere_zero_iff_norm.mp vS
        linarith
  · rintro v ((vA | vΓ) | vA)
    · rcases subI vA with vσ | ⟨x, ⟨x1, x2⟩, rfl⟩
      · exact Or.inl (Or.inl vσ)
      · exact Or.inr ⟨x, Or.inr ⟨x1, Or.inl (mem_singleton_iff.mp x2)⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := vΓ
      exact Or.inr ⟨x, Or.inl hx, rfl⟩
    · rcases subJ vA with vσ | ⟨x, ⟨x1, x2⟩, rfl⟩
      · exact Or.inl (Or.inr vσ)
      · exact Or.inr ⟨x, Or.inr ⟨x1, Or.inr (mem_singleton_iff.mp x2)⟩, rfl⟩

/-! ### The crosscut region -/

/-- **The crosscut region of `λ_{ij} = κ_{ij} ∪ α_{ij}`** (Props 4.5–4.6, steps 1–3). Let `κ` be
an arc of the closed disk from `z_i` to `z_j` (two distinct circle points off `Near`) meeting the
circle only at its ends, containing `Γ_{ij} = φ ({3s/2} × [iπ, jπ])` and contained in
`{x₁ < -7s/4} ∪ φ (Γ-domain ∪ [3s/2, 2s] × {iπ, jπ})`. With the near boundary `Near`
(preconnected, on the circle) and the escape continuum `η` avoiding the far boundary, there is a
set `W` (the inside of `λ_{ij}`) such that
* the outer side `φ ((3s/2, 3s/2 + ε) × {θ})` lies in `W` for every `θ ∈ (iπ, jπ)`;
* every preconnected subset of the open disk missing `κ` and meeting `W` lies in `W`;
* every path in the closed disk from `W` to `Near` meets `κ`. -/
theorem param_disk_recov_crosscut_region {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {i j : ℤ} (lt : i < j)
    (hi : (i:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (hj : (j:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {κ : Set ℂ} {zi zj : ℂ} (arcκ : param_disk_sep_arc κ zi zj)
    (subκ : κ ⊆ closedBall (0:ℂ) 1) (rimκ : κ ∩ sphere (0:ℂ) 1 ⊆ {zi, zj})
    (Γκ : φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi)) ⊆ κ)
    (κstrip : κ ⊆ {q | F q 0 < -(7 * s / 4)} ∪
      φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ∪
        Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi, (j:ℝ) * Real.pi}))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    (ziSphere : zi ∈ sphere (0:ℂ) 1) (zjSphere : zj ∈ sphere (0:ℂ) 1) (zne : zi ≠ zj)
    (ziFar : zi ∉ Near) (zjFar : zj ∉ Near)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη))) :
    ∃ W : Set ℂ,
      (∀ θ ∈ Ioo ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi), ∃ ε > 0,
        ∀ ρ ∈ Ioo (3 * s / 2) (3 * s / 2 + ε), φ (ρ, θ) ∈ W) ∧
      (∀ S : Set ℂ, IsPreconnected S → S ⊆ ball (0:ℂ) 1 → Disjoint S κ →
        ∀ w ∈ S, w ∈ W → S ⊆ W) ∧
      (∀ (p q : ℂ) (ν : Path p q), (∀ t, ν t ∈ closedBall (0:ℂ) 1) → p ∈ W → q ∈ Near →
        ∃ t, ν t ∈ κ) := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  have ijπle : (i:ℝ) * Real.pi ≤ (j:ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast lt.le) πpos.le
  obtain ⟨α, arcα, subα, offα, openα⟩ :=
    param_disk_recov_far_arc ziSphere zjSphere zne nearSphere connNear ziFar zjFar
  have curve := param_disk_recov_crosscut_jordan arcκ rimκ arcα subα
  have subL : κ ∪ α ⊆ closedBall (0:ℂ) 1 :=
    union_subset subκ (subα.trans sphere_subset_closedBall)
  have nearOut : Near ⊆ param_disk_minp_outside (κ ∪ α) := by
    intro v hv
    refine param_disk_minp_sphere_outside subL (nearSphere hv) ?_
    rintro (vκ | vα)
    · rcases rimκ ⟨vκ, nearSphere hv⟩ with h | h
      · exact ziFar (h ▸ hv)
      · exact zjFar ((mem_singleton_iff.mp h) ▸ hv)
    · exact Set.disjoint_left.mp offα vα hv
  have ballOffα : ∀ v ∈ ball (0:ℂ) 1, v ∉ α := by
    intro v hv vα
    have h1 := mem_sphere_zero_iff_norm.mp (subα vα)
    have h2 := mem_ball_zero_iff.mp hv
    linarith
  -- points of the strip part of `κ` have `|Π| ≥ 3s/2`
  have DSub : {3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ∪
      Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi, (j:ℝ) * Real.pi} ⊆
        Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    rintro x (⟨x1, x2⟩ | ⟨x1, x2⟩)
    · rw [mem_singleton_iff] at x1
      exact ⟨⟨by linarith, by linarith⟩, uIcc_subset_Icc hi hj x2⟩
    · refine ⟨⟨by linarith [x1.1], x1.2⟩, ?_⟩
      rcases x2 with h | h
      · rw [h]
        exact hi
      · rw [mem_singleton_iff.mp h]
        exact hj
  have κradius : ∀ v ∈ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ∪
      Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi, (j:ℝ) * Real.pi}),
      3 * s / 2 ≤ ‖spatialGraphProjection 0 1 (F v)‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [param_disk_minp_strip_radius strip (DSub hx)]
    rcases hx with ⟨x1, -⟩ | ⟨x1, -⟩
    · exact (mem_singleton_iff.mp x1).symm.le
    · exact x1.1
  -- the escape continuum misses `κ ∪ α` once `|Π| < 3s/2` and `x₁ ≥ -7s/4`
  have offL : ∀ v, ‖spatialGraphProjection 0 1 (F v)‖ < 3 * s / 2 → -(7 * s / 4) ≤ F v 0 →
      v ∉ κ := by
    intro v hr hf vκ
    rcases κstrip vκ with h | h
    · exact (lt_irrefl _ (lt_of_le_of_lt hf h))
    · exact absurd (κradius v h) (not_le.mpr hr)
  obtain ⟨K, connK, startK, ⟨e, eK, sphereE⟩, nearK, lowK⟩ := eta
  refine ⟨param_disk_minp_inside (κ ∪ α), ?_, ?_, ?_⟩
  · -- the outer side is inside
    intro θ hθ
    obtain ⟨ε, εpos, εi, εj, εs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < θ - (i:ℝ) * Real.pi ∧
        ε < (j:ℝ) * Real.pi - θ ∧ ε ≤ s / 8 :=
      ⟨min ((θ - (i:ℝ) * Real.pi) / 2) (min (((j:ℝ) * Real.pi - θ) / 2) (s / 8)),
        lt_min (by linarith [hθ.1]) (lt_min (by linarith [hθ.2]) (by linarith)),
        (min_le_left _ _).trans_lt (by linarith [hθ.1]),
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [hθ.2]),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have box : Icc (3 * s / 2 - ε) (3 * s / 2 + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆
        Ioo s (2 * s) ×ˢ Ioo (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
      rintro x ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hi.1], by linarith [hj.2]⟩⟩
    obtain ⟨domain, cont, openAt⟩ := param_disk_minp_strip_local strip box εpos
    have crossing : ∀ x ∈ Ioo (3 * s / 2 - ε) (3 * s / 2 + ε) ×ˢ Ioo (θ - ε) (θ + ε),
        φ x ∈ κ ∪ α ↔ x.1 = 3 * s / 2 := by
      intro x hx
      have xD := domain hx
      obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := hx
      constructor
      · rintro (xκ | xα)
        · rcases κstrip xκ with h | h
          · exfalso
            have hval : F (φ x) 0 < -(7 * s / 4) := h
            rw [param_disk_minp_strip_coord0 strip xD] at hval
            have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x.2)
              (by linarith : (0:ℝ) ≤ x.1)
            linarith
          · rw [strip.inj.mem_image_iff DSub xD] at h
            rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact mem_singleton_iff.mp h1
            · exfalso
              rcases h2 with h | h
              · rw [h] at x3
                linarith
              · rw [mem_singleton_iff.mp h] at x4
                linarith
        · exact absurd xα (ballOffα _ (strip.disk xD))
      · intro h1
        refine Or.inl (Γκ (mem_image_of_mem φ ⟨mem_singleton_iff.mpr h1, ?_⟩))
        rw [uIcc_of_le ijπle]
        exact ⟨by linarith, by linarith⟩
    -- the escape set
    have θI : θ ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
      ⟨by linarith [hi.1, hθ.1], by linarith [hj.2, hθ.2]⟩
    have radSub : uIcc s (3 * s / 2 - ε / 2) ×ˢ {θ} ⊆
        Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
      prod_mono (uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
        (singleton_subset_iff.mpr θI)
    have edgeSub : {s} ×ˢ uIcc θ θη ⊆
        Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
      prod_mono (singleton_subset_iff.mpr ⟨le_rfl, by linarith⟩) (uIcc_subset_Icc θI hθη)
    have connRad : IsPreconnected (φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {θ})) :=
      param_disk_sep_strip_image_preconnected strip
        ((convex_uIcc _ _).prod (convex_singleton _)) radSub
    have connEdge : IsPreconnected (φ '' ({s} ×ˢ uIcc θ θη)) :=
      param_disk_sep_strip_image_preconnected strip
        ((convex_singleton _).prod (convex_uIcc _ _)) edgeSub
    have corner1 : φ (s, θ) ∈ φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {θ}) :=
      mem_image_of_mem φ ⟨left_mem_uIcc, mem_singleton θ⟩
    have corner2 : φ (s, θ) ∈ φ '' ({s} ×ˢ uIcc θ θη) :=
      mem_image_of_mem φ ⟨mem_singleton s, left_mem_uIcc⟩
    have corner3 : φ (s, θη) ∈ φ '' ({s} ×ˢ uIcc θ θη) :=
      mem_image_of_mem φ ⟨mem_singleton s, right_mem_uIcc⟩
    have connS : IsPreconnected
        ((φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {θ}) ∪ φ '' ({s} ×ˢ uIcc θ θη)) ∪ K) :=
      (connRad.union (φ (s, θ)) corner1 corner2 connEdge).union (φ (s, θη))
        (Or.inr corner3) startK connK
    have offS : Disjoint ((φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {θ}) ∪
        φ '' ({s} ×ˢ uIcc θ θη)) ∪ K) (κ ∪ α) := by
      rw [Set.disjoint_left]
      rintro v ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | vK) vL
      · have xD := radSub hx
        rcases vL with vκ | vα
        · obtain ⟨x1, -⟩ := hx
          rw [uIcc_of_le (show s ≤ 3 * s / 2 - ε / 2 by linarith)] at x1
          refine offL _ ?_ ?_ vκ
          · rw [param_disk_minp_strip_radius strip xD]
            linarith [x1.2]
          · rw [param_disk_minp_strip_coord0 strip xD]
            have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x.2)
              (by linarith [x1.1] : (0:ℝ) ≤ x.1)
            linarith [x1.2]
        · exact ballOffα _ (strip.disk xD) vα
      · have xD := edgeSub hx
        rcases vL with vκ | vα
        · obtain ⟨x1, -⟩ := hx
          rw [mem_singleton_iff] at x1
          refine offL _ ?_ ?_ vκ
          · rw [param_disk_minp_strip_radius strip xD, x1]
            linarith
          · rw [param_disk_minp_strip_coord0 strip xD, x1]
            have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x.2) spos.le
            linarith
        · exact ballOffα _ (strip.disk xD) vα
      · rcases vL with vκ | vα
        · have hr := lowK v vK
          have ha := param_disk_sep_abs_coord0_le (F v)
          exact offL v (by linarith) (by linarith [neg_abs_le (F v 0)]) vκ
        · have vNear := nearK ⟨vK, subα vα⟩
          exact Set.disjoint_left.mp offα vα vNear
    have innerMem : ((3 * s / 2 - ε / 2, θ) : ℝ × ℝ) ∈
        Ioo (3 * s / 2 - ε) (3 * s / 2) ×ˢ Ioo (θ - ε) (θ + ε) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have escaped : φ (3 * s / 2 - ε / 2, θ) ∈ param_disk_minp_outside (κ ∪ α) :=
      param_disk_sep_outside_of_preconnected subL connS offS
        (Or.inl (Or.inl (mem_image_of_mem φ ⟨right_mem_uIcc, mem_singleton θ⟩))) (Or.inr eK)
        sphereE
    have outerInside := param_disk_minp_escape_side_inside curve cont openAt crossing innerMem
      escaped
    refine ⟨ε, εpos, fun ρ hρ => outerInside (mem_image_of_mem φ ⟨hρ, ?_⟩)⟩
    exact ⟨by linarith, by linarith⟩
  · -- absorption
    intro S connS subS offS w wS wW
    have offL' : Disjoint S (κ ∪ α) := by
      rw [Set.disjoint_left]
      rintro v vS (vκ | vα)
      · exact Set.disjoint_left.mp offS vS vκ
      · exact ballOffα v (subS vS) vα
    exact param_disk_minp_subset_inside connS offL' wS wW
  · -- exit
    intro p q ν inDisk pW qNear
    exact param_disk_recov_crosscut_exit arcκ subκ rimκ arcα subα openα ν inDisk pW
      (nearOut qNear)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_recov_arc_interval
#print axioms TwoAxisHelicoid.param_disk_recov_far_arc
#print axioms TwoAxisHelicoid.param_disk_recov_crosscut_jordan
#print axioms TwoAxisHelicoid.param_disk_recov_crosscut_exit
#print axioms TwoAxisHelicoid.param_disk_recov_escape.toSep
#print axioms TwoAxisHelicoid.param_disk_recov_arm
#print axioms TwoAxisHelicoid.param_disk_recov_crosscut_arc
#print axioms TwoAxisHelicoid.param_disk_recov_crosscut_region
