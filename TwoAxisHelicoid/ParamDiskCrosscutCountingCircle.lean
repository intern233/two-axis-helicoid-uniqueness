import TwoAxisHelicoid.ParamDiskCrosscutCountingArcs

/-!
# Far arcs of the unit circle and the crosscut exit lemma (facts T9, T10)

Facts T9 and T10 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §2, used by
the crosscut regions `Σ(a, b)` of Prop 5.3 (CM I l. 1446–1452).

* `param_disk_cross_circ θ = e^{iθ}` and `param_disk_cross_angle z₁ w`, a continuous angle of
  `w ∈ S¹ ∖ {z₁}` with values in `(arg z₁, arg z₁ + 2π)` (through `Complex.arg` of `-w/z₁`).
* `param_disk_cross_far_arc` (T9): for distinct `z₁, z₂ ∈ S¹` and a preconnected `B ⊆ S¹` missing
  both, there is an arc `α ⊆ S¹` from `z₁` to `z₂` missing `B`, relatively open in `S¹` away from
  its ends.
* `param_disk_cross_exit` (T10): let `κ ∪ α` be a Jordan curve of the closed disk with `κ` closed
  and containing `z₁, z₂`, and `α ⊆ S¹` relatively open away from `z₁, z₂`. Every path in the
  closed disk from the inside of `κ ∪ α` to its outside meets `κ`. (The path cannot leave through
  the open arc `α`: near a point of `α ∖ κ` the closed disk lies in `inside ∪ α`.)
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology

/-! ### The circle map and a continuous angle -/

/-- `e^{iθ}`. -/
noncomputable def param_disk_cross_circ (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The angle of `w` seen from `z₁`: `arg z₁ + π + arg (-w / z₁)`. On `S¹ ∖ {z₁}` it is continuous
with values in `(arg z₁, arg z₁ + 2π)`. -/
noncomputable def param_disk_cross_angle (z₁ w : ℂ) : ℝ :=
  Complex.arg z₁ + Real.pi + Complex.arg (-w / z₁)

theorem param_disk_cross_circ_sphere (θ : ℝ) : param_disk_cross_circ θ ∈ sphere (0:ℂ) 1 :=
  mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)

theorem param_disk_cross_circ_continuous : Continuous param_disk_cross_circ :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem param_disk_cross_circ_add_two_pi (θ : ℝ) :
    param_disk_cross_circ (θ + 2 * Real.pi) = param_disk_cross_circ θ := by
  unfold param_disk_cross_circ
  rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I +
    2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
    mul_one]

theorem param_disk_cross_circ_injOn (x : ℝ) :
    InjOn param_disk_cross_circ (Ico x (x + 2 * Real.pi)) := by
  intro a ha b hb hab
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
  have him := congrArg Complex.im hn
  simp at him
  have pipos := Real.pi_pos
  have h1 : -1 < (n:ℝ) := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h2 : (n:ℝ) < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have n0 : n = 0 := by
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  rw [n0] at him
  simpa using him

theorem param_disk_cross_circ_arg {z₁ : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1) :
    param_disk_cross_circ (Complex.arg z₁) = z₁ := by
  have key := Complex.norm_mul_exp_arg_mul_I z₁
  rw [mem_sphere_zero_iff_norm.mp h₁, Complex.ofReal_one, one_mul] at key
  exact key

theorem param_disk_cross_ne_zero {z₁ : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1) : z₁ ≠ 0 := by
  intro h
  rw [h, mem_sphere_zero_iff_norm, norm_zero] at h₁
  exact zero_ne_one h₁

theorem param_disk_cross_quotient_norm {z₁ w : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (hw : w ∈ sphere (0:ℂ) 1) : ‖-w / z₁‖ = 1 := by
  rw [norm_div, norm_neg, mem_sphere_zero_iff_norm.mp hw, mem_sphere_zero_iff_norm.mp h₁, div_one]

theorem param_disk_cross_circ_angle {z₁ w : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (hw : w ∈ sphere (0:ℂ) 1) : param_disk_cross_circ (param_disk_cross_angle z₁ w) = w := by
  have z₁ne := param_disk_cross_ne_zero h₁
  have key := Complex.norm_mul_exp_arg_mul_I (-w / z₁)
  rw [param_disk_cross_quotient_norm h₁ hw, Complex.ofReal_one, one_mul] at key
  have Ea := param_disk_cross_circ_arg h₁
  unfold param_disk_cross_circ at Ea ⊢
  unfold param_disk_cross_angle
  rw [show ((Complex.arg z₁ + Real.pi + Complex.arg (-w / z₁) : ℝ) : ℂ) * Complex.I =
      (Complex.arg z₁ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I +
        (Complex.arg (-w / z₁) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Ea, Complex.exp_pi_mul_I, key]
  field_simp

theorem param_disk_cross_angle_circ {z₁ : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1) {θ : ℝ}
    (hθ : θ ∈ Ioo (Complex.arg z₁) (Complex.arg z₁ + 2 * Real.pi)) :
    param_disk_cross_angle z₁ (param_disk_cross_circ θ) = θ := by
  have Ea := param_disk_cross_circ_arg h₁
  have h1 : Complex.exp (((θ - Complex.arg z₁ - Real.pi : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I)) := by
    rw [show ((θ - Complex.arg z₁ - Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I - (Complex.arg z₁ : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have eq : -param_disk_cross_circ θ / z₁ =
      Complex.exp (((θ - Complex.arg z₁ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [h1]
    calc -param_disk_cross_circ θ / z₁
        = -param_disk_cross_circ θ / param_disk_cross_circ (Complex.arg z₁) := by rw [Ea]
      _ = -(Complex.exp ((θ : ℂ) * Complex.I) /
          Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I)) := by
        unfold param_disk_cross_circ
        ring
  unfold param_disk_cross_angle
  rw [eq, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
  · ring
  · constructor <;> linarith [hθ.1, hθ.2]

theorem param_disk_cross_slit {z₁ w : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (hw : w ∈ sphere (0:ℂ) 1) (hne : w ≠ z₁) : -w / z₁ ∈ Complex.slitPlane := by
  have z₁ne := param_disk_cross_ne_zero h₁
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hsq : (-w / z₁).re * (-w / z₁).re + (-w / z₁).im * (-w / z₁).im = 1 := by
    have := Complex.sq_norm (-w / z₁)
    rw [param_disk_cross_quotient_norm h₁ hw, Complex.normSq_apply] at this
    linarith
  rw [h.2] at hsq
  have hre : (-w / z₁).re = -1 := by nlinarith [h.1]
  have hu : -w / z₁ = -1 := Complex.ext (by simpa using hre) (by simpa using h.2)
  rw [div_eq_iff z₁ne] at hu
  exact hne (by linear_combination -hu)

theorem param_disk_cross_angle_mem {z₁ w : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (hw : w ∈ sphere (0:ℂ) 1) (hne : w ≠ z₁) :
    param_disk_cross_angle z₁ w ∈ Ioo (Complex.arg z₁) (Complex.arg z₁ + 2 * Real.pi) := by
  have slit := param_disk_cross_slit h₁ hw hne
  have argNe : Complex.arg (-w / z₁) ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp slit).1
  have lo := Complex.neg_pi_lt_arg (-w / z₁)
  have hi := lt_of_le_of_ne (Complex.arg_le_pi (-w / z₁)) argNe
  unfold param_disk_cross_angle
  constructor <;> linarith

theorem param_disk_cross_angle_continuousAt {z₁ w : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (hw : w ∈ sphere (0:ℂ) 1) (hne : w ≠ z₁) :
    ContinuousAt (param_disk_cross_angle z₁) w := by
  have h1 : ContinuousAt (fun v : ℂ => -v / z₁) w := (continuous_neg.div_const z₁).continuousAt
  have h2 : ContinuousAt (fun v : ℂ => Complex.arg (-v / z₁)) w :=
    (Complex.continuousAt_arg (param_disk_cross_slit h₁ hw hne)).comp
      (f := fun v : ℂ => -v / z₁) (x := w) h1
  exact continuousAt_const.add h2

/-! ### T9: the far arc -/

/-- **T9.** For distinct points `z₁, z₂` of the unit circle and a preconnected set `B` of the circle
missing both, one of the two arcs of the circle from `z₁` to `z₂` misses `B`; it is relatively open
in the circle away from its ends. -/
theorem param_disk_cross_far_arc {z₁ z₂ : ℂ} (h₁ : z₁ ∈ sphere (0:ℂ) 1)
    (h₂ : z₂ ∈ sphere (0:ℂ) 1) (ne : z₁ ≠ z₂) {B : Set ℂ} (subB : B ⊆ sphere (0:ℂ) 1)
    (connB : IsPreconnected B) (miss₁ : z₁ ∉ B) (miss₂ : z₂ ∉ B) :
    ∃ α : Set ℂ, param_disk_cross_arc α z₁ z₂ ∧ α ⊆ sphere (0:ℂ) 1 ∧ Disjoint α B ∧
      ∀ w ∈ α, w ≠ z₁ → w ≠ z₂ → ∃ r > 0, ball w r ∩ sphere (0:ℂ) 1 ⊆ α := by
  have pipos := Real.pi_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Complex.arg z₁ := ⟨_, rfl⟩
  have hb := param_disk_cross_angle_mem h₁ h₂ ne.symm
  rw [← ha] at hb
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = param_disk_cross_angle z₁ z₂ := ⟨_, rfl⟩
  rw [← hbdef] at hb
  have Ea : param_disk_cross_circ a = z₁ := by rw [ha]; exact param_disk_cross_circ_arg h₁
  have Eb : param_disk_cross_circ b = z₂ := by rw [hbdef]; exact param_disk_cross_circ_angle h₁ h₂
  have Ea2 : param_disk_cross_circ (a + 2 * Real.pi) = z₁ := by
    rw [param_disk_cross_circ_add_two_pi, Ea]
  have angleCirc : ∀ θ ∈ Ioo a (a + 2 * Real.pi),
      param_disk_cross_angle z₁ (param_disk_cross_circ θ) = θ := by
    intro θ hθ
    rw [ha] at hθ
    exact param_disk_cross_angle_circ h₁ hθ
  have GB : ∀ w ∈ B, param_disk_cross_angle z₁ w ≠ b := by
    intro w hw heq
    have := param_disk_cross_circ_angle h₁ (subB hw)
    rw [heq, Eb] at this
    exact miss₂ (this ▸ hw)
  have Bne : ∀ w ∈ B, w ≠ z₁ := fun w hw heq => miss₁ (heq ▸ hw)
  have connGB : IsPreconnected (param_disk_cross_angle z₁ '' B) :=
    connB.image _ (fun w hw =>
      (param_disk_cross_angle_continuousAt h₁ (subB hw) (Bne w hw)).continuousWithinAt)
  have side : (∀ w ∈ B, b < param_disk_cross_angle z₁ w) ∨
      (∀ w ∈ B, param_disk_cross_angle z₁ w < b) := by
    by_cases h : ∃ w ∈ B, param_disk_cross_angle z₁ w < b
    · right
      obtain ⟨w₁, hw₁, lt₁⟩ := h
      intro w hw
      by_contra hge
      push Not at hge
      have gt : b < param_disk_cross_angle z₁ w := lt_of_le_of_ne hge (GB w hw).symm
      obtain ⟨v, hv, hveq⟩ := connGB.Icc_subset (mem_image_of_mem _ hw₁) (mem_image_of_mem _ hw)
        ⟨lt₁.le, gt.le⟩
      exact GB v hv hveq
    · left
      push Not at h
      intro w hw
      exact lt_of_le_of_ne (h w hw) (GB w hw).symm
  -- relative openness of an arc `circ '' Icc c d` at interior points
  have relOpen : ∀ c d : ℝ, a ≤ c → d ≤ a + 2 * Real.pi → ∀ θ ∈ Ioo c d,
      ∃ r > 0, ball (param_disk_cross_circ θ) r ∩ sphere (0:ℂ) 1 ⊆
        param_disk_cross_circ '' Icc c d := by
    intro c d hc hd θ hθ
    have hθ' : θ ∈ Ioo a (a + 2 * Real.pi) := ⟨lt_of_le_of_lt hc hθ.1, lt_of_lt_of_le hθ.2 hd⟩
    have wS := param_disk_cross_circ_sphere θ
    have wne : param_disk_cross_circ θ ≠ z₁ := by
      intro heq
      have eqa : θ = a := param_disk_cross_circ_injOn a ⟨hθ'.1.le, hθ'.2⟩ ⟨le_rfl, by linarith⟩
        (heq.trans Ea.symm)
      linarith [hθ'.1]
    have cont := param_disk_cross_angle_continuousAt h₁ wS wne
    have pre : param_disk_cross_angle z₁ ⁻¹' Ioo c d ∈ 𝓝 (param_disk_cross_circ θ) := by
      apply cont.preimage_mem_nhds
      rw [angleCirc θ hθ']
      exact isOpen_Ioo.mem_nhds hθ
    have ne₁ : {v : ℂ | v ≠ z₁} ∈ 𝓝 (param_disk_cross_circ θ) := isOpen_ne.mem_nhds wne
    obtain ⟨r, rpos, hr⟩ := Metric.mem_nhds_iff.mp (inter_mem pre ne₁)
    refine ⟨r, rpos, ?_⟩
    rintro v ⟨hv, vS⟩
    obtain ⟨hv1, hv2⟩ := hr hv
    exact ⟨_, Ioo_subset_Icc_self hv1, param_disk_cross_circ_angle h₁ vS⟩
  rcases side with hside | hside
  · -- `B` lies on the far side of `b`: take `α = circ '' [a, b]`.
    refine ⟨param_disk_cross_circ '' Icc a b, ?_, ?_, ?_, ?_⟩
    · have arc := param_disk_cross_arc_of_Icc hb.1 param_disk_cross_circ_continuous.continuousOn
        ((param_disk_cross_circ_injOn a).mono (Icc_subset_Ico_right hb.2))
      rwa [Ea, Eb] at arc
    · rintro _ ⟨θ, -, rfl⟩
      exact param_disk_cross_circ_sphere θ
    · rw [Set.disjoint_left]
      rintro _ ⟨θ, hθ, rfl⟩ hB
      have θa : θ ≠ a := by
        rintro rfl
        exact miss₁ (Ea ▸ hB)
      have hθ' : θ ∈ Ioo a (a + 2 * Real.pi) :=
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm θa), by linarith [hθ.2, hb.2]⟩
      have := hside _ hB
      rw [angleCirc θ hθ'] at this
      linarith [hθ.2]
    · rintro _ ⟨θ, hθ, rfl⟩ hw₁ hw₂
      have θa : θ ≠ a := fun h => hw₁ (by rw [h, Ea])
      have θb : θ ≠ b := fun h => hw₂ (by rw [h, Eb])
      exact relOpen a b le_rfl hb.2.le θ
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm θa), lt_of_le_of_ne hθ.2 θb⟩
  · -- `B` lies before `b`: take `α = circ '' [b, a + 2π]`, run backwards.
    refine ⟨param_disk_cross_circ '' Icc b (a + 2 * Real.pi), ?_, ?_, ?_, ?_⟩
    · have arc := param_disk_cross_arc_of_Icc hb.2
        param_disk_cross_circ_continuous.continuousOn
        ((param_disk_cross_circ_injOn b).mono (Icc_subset_Ico_right (by linarith [hb.1])))
      rw [Eb, Ea2] at arc
      exact arc.symm
    · rintro _ ⟨θ, -, rfl⟩
      exact param_disk_cross_circ_sphere θ
    · rw [Set.disjoint_left]
      rintro _ ⟨θ, hθ, rfl⟩ hB
      have θa : θ ≠ a + 2 * Real.pi := by
        rintro rfl
        exact miss₁ (Ea2 ▸ hB)
      have hθ' : θ ∈ Ioo a (a + 2 * Real.pi) :=
        ⟨by linarith [hθ.1, hb.1], lt_of_le_of_ne hθ.2 θa⟩
      have := hside _ hB
      rw [angleCirc θ hθ'] at this
      linarith [hθ.1]
    · rintro _ ⟨θ, hθ, rfl⟩ hw₁ hw₂
      have θa : θ ≠ a + 2 * Real.pi := fun h => hw₁ (by rw [h, Ea2])
      have θb : θ ≠ b := fun h => hw₂ (by rw [h, Eb])
      exact relOpen b (a + 2 * Real.pi) hb.1.le le_rfl θ
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm θb), lt_of_le_of_ne hθ.2 θa⟩

/-! ### T10: exit through the crosscut -/

/-- **T10.** Let `κ ∪ α ⊆ closedBall 0 1` be a Jordan curve, `κ` closed with `z₁, z₂ ∈ κ`, and
`α ⊆ S¹` relatively open in `S¹` away from `z₁, z₂`. A path `u` on `[s, t]` in the closed disk from
the inside of `κ ∪ α` to its outside meets `κ`. -/
theorem param_disk_cross_exit {κ α : Set ℂ} {z₁ z₂ : ℂ}
    (closedκ : IsClosed κ) (ends₁ : z₁ ∈ κ) (ends₂ : z₂ ∈ κ) (subα : α ⊆ sphere (0:ℂ) 1)
    (openα : ∀ w ∈ α, w ≠ z₁ → w ≠ z₂ → ∃ r > 0, ball w r ∩ sphere (0:ℂ) 1 ⊆ α)
    (curve : param_disk_minp_jordan (κ ∪ α)) (sub : κ ∪ α ⊆ closedBall (0:ℂ) 1)
    {u : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t) (cont : ContinuousOn u (Icc s t))
    (inDisk : MapsTo u (Icc s t) (closedBall (0:ℂ) 1))
    (start : u s ∈ param_disk_minp_inside (κ ∪ α))
    (finish : u t ∈ param_disk_minp_outside (κ ∪ α)) :
    ∃ τ ∈ Icc s t, u τ ∈ κ := by
  by_contra none
  push Not at none
  have nearArc : ∀ w ∈ α, w ∉ κ → ∃ r > 0,
      ball w r ∩ closedBall (0:ℂ) 1 ⊆ param_disk_minp_inside (κ ∪ α) ∪ α := by
    intro w wα wκ
    obtain ⟨r₁, r₁pos, hr₁⟩ := openα w wα (fun h => wκ (h ▸ ends₁)) (fun h => wκ (h ▸ ends₂))
    obtain ⟨r₂, r₂pos, hr₂⟩ := Metric.isOpen_iff.mp closedκ.isOpen_compl w wκ
    refine ⟨min r₁ r₂, lt_min r₁pos r₂pos, ?_⟩
    have ballIn : ball w (min r₁ r₂) ∩ ball (0:ℂ) 1 ⊆ param_disk_minp_inside (κ ∪ α) := by
      have wfr : w ∈ frontier (param_disk_minp_inside (κ ∪ α)) := by
        rw [param_disk_minp_frontier_inside curve]
        exact Or.inr wα
      obtain ⟨q, qin, hq⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure wfr)
        (min r₁ r₂) (lt_min r₁pos r₂pos)
      refine param_disk_minp_subset_inside
        ((convex_ball w _).inter (convex_ball 0 1)).isPreconnected ?_
        ⟨mem_ball'.mpr hq, param_disk_minp_inside_subset_ball sub qin⟩ qin
      rw [Set.disjoint_left]
      rintro v ⟨hv1, hv2⟩ (vκ | vα)
      · exact hr₂ (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hv1) (min_le_right _ _))) vκ
      · have h1 := mem_sphere_zero_iff_norm.mp (subα vα)
        have h2 := mem_ball_zero_iff.mp hv2
        linarith
    rintro v ⟨hv1, hv2⟩
    rcases (mem_closedBall_zero_iff.mp hv2).lt_or_eq with hlt | heq
    · exact Or.inl (ballIn ⟨hv1, mem_ball_zero_iff.mpr hlt⟩)
    · exact Or.inr (hr₁ ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hv1) (min_le_left _ _)),
        mem_sphere_zero_iff_norm.mpr heq⟩)
  choose! r rpos hr using nearArc
  have openW₁ : IsOpen (param_disk_minp_inside (κ ∪ α) ∪ ⋃ w ∈ α \ κ, ball w (r w)) :=
    (param_disk_minp_inside_isOpen curve).union (isOpen_biUnion fun w _ => isOpen_ball)
  have openW₂ : IsOpen (param_disk_minp_outside (κ ∪ α)) := param_disk_minp_outside_isOpen curve
  have connI : IsPreconnected (u '' Icc s t) := isPreconnected_Icc.image u cont
  have cover : u '' Icc s t ⊆ (param_disk_minp_inside (κ ∪ α) ∪ ⋃ w ∈ α \ κ, ball w (r w)) ∪
      param_disk_minp_outside (κ ∪ α) := by
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases hα : u τ ∈ α
    · exact Or.inl (Or.inr (mem_biUnion ⟨hα, none τ hτ⟩
        (mem_ball_self (rpos _ hα (none τ hτ)))))
    · have notC : u τ ∉ κ ∪ α := by
        rintro (h | h)
        · exact none τ hτ h
        · exact hα h
      rcases param_disk_minp_inside_or_outside notC with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  obtain ⟨v, ⟨τ, hτ, rfl⟩, hv1, hv2⟩ := connI _ _ openW₁ openW₂ cover
    ⟨u s, mem_image_of_mem u (left_mem_Icc.mpr hst), Or.inl start⟩
    ⟨u t, mem_image_of_mem u (right_mem_Icc.mpr hst), finish⟩
  rcases hv1 with hin | hball
  · exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside _) hin hv2
  · obtain ⟨w, ⟨wα, wκ⟩, hw⟩ := mem_iUnion₂.mp hball
    rcases hr w wα wκ ⟨hw, inDisk hτ⟩ with hin | hα
    · exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside _) hin hv2
    · exact param_disk_minp_outside_not_mem hv2 (Or.inr hα)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_circ_injOn
#print axioms TwoAxisHelicoid.param_disk_cross_circ_angle
#print axioms TwoAxisHelicoid.param_disk_cross_angle_circ
#print axioms TwoAxisHelicoid.param_disk_cross_angle_continuousAt
#print axioms TwoAxisHelicoid.param_disk_cross_far_arc
#print axioms TwoAxisHelicoid.param_disk_cross_exit
