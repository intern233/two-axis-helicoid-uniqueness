import TwoAxisHelicoid.ParamDiskCrosscutCountingSeparation
import TwoAxisHelicoid.ParamDiskCrosscutCountingLength

/-!
# Cor II.3.1: the σ-arcs and (II.3.3) (Prop 5.2)

Prop 5.2 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §5, which replaces
CM's nodal curves `σ_i ⊂ {x₁ = R₂/Ω₁}` (CM I l. 1405–1411) by superlevel arcs, with no nodal-set
structure and no I.

* `param_disk_cross_superlevel_arc` (fact T11, maximum-principle form): for `f` continuous on the
  closed disk and harmonic on the open disk, a point `y` of the open disk with `c < f y` is joined
  to a point `z` of the unit circle by an arc in `{c < f}` that meets the circle only at `z`.
* `param_disk_cross_sigma_one`: the arc from `φ (ρ, θ₀)`, truncated at its last point on the
  circle `ρ` of the strip (Prop 5.2 (d)).
* `param_disk_cross_polygon`: a strip point with `x₁ > c ≥ 0` is joined inside `{x₁ > c}` to
  `y_l = φ (ρ, 2πl)`, where `2πl` is the multiple of `2π` within `π/2` of its angle.
* `param_disk_cross_sigma` (structure): the output of Prop 5.2 for a strip on
  `[r₂, R₂] × [-π, (2 m₀ - 1) π]` — arcs `σ k` from `φ (ρ, θ' k)` to `z k ∈ S¹` with
  `|θ' k - 2πk| < π/2`, inside `{x₁ > 3ρ/4}`, meeting the circle `ρ` only at their start and the
  unit circle only at `z k`, localized in the strip within angle `π/2` of `2πk` (5.2 (a)),
  pairwise disjoint (5.2 (b)), and pairwise at Euclidean length distance `≥ ρ` (5.2 (c), i.e.
  (II.3.3)).
* `param_disk_cross_sigma_exists` (Prop 5.2, the spec's `corII31_sigma_exists_paramDisk`): such a
  family exists for `4 r₂ < ρ < R₂`, given (F), (H), (G) and the escape continuum `η`.

All separation statements come from Prop 5.1 (`param_disk_cross_separation_ne`) at the levels
`3ρ/4` and `ρ/4`, both `> r₂`.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### T11: superlevel arcs reach the unit circle -/

/-- **T11.** Let `f` be continuous on the closed unit disk and harmonic on the open disk, and let
`y` lie in the open disk with `c < f y`. Then there are a point `z` of the unit circle and an arc
from `y` to `z` on which `c < f`, lying in the open disk except for `z`. -/
theorem param_disk_cross_superlevel_arc {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {y : ℂ} (hy : y ∈ ball (0:ℂ) 1) {c : ℝ} (hyc : c < f y) :
    ∃ σ : Set ℂ, ∃ z ∈ sphere (0:ℂ) 1, param_disk_cross_arc σ y z ∧
      σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ c < f q} ∧ σ \ {z} ⊆ ball (0:ℂ) 1 := by
  have openO := param_disk_cross_isOpen_above continuousF c
  have yO : y ∈ {q : ℂ | q ∈ ball (0:ℂ) 1 ∧ c < f q} := ⟨hy, hyc⟩
  set Ω := connectedComponentIn {q : ℂ | q ∈ ball (0:ℂ) 1 ∧ c < f q} y with hΩ
  have openΩ : IsOpen Ω := openO.connectedComponentIn
  have ΩO : Ω ⊆ {q : ℂ | q ∈ ball (0:ℂ) 1 ∧ c < f q} := connectedComponentIn_subset _ _
  have Ωball : Ω ⊆ ball (0:ℂ) 1 := fun w hw => (ΩO hw).1
  have yΩ : y ∈ Ω := mem_connectedComponentIn yO
  have absorb : ∀ T : Set ℂ, IsPreconnected T → T ⊆ {q : ℂ | q ∈ ball (0:ℂ) 1 ∧ c < f q} →
      (T ∩ Ω).Nonempty → T ⊆ Ω := by
    rintro T connT TO ⟨q, qT, qΩ⟩
    have h := connT.subset_connectedComponentIn qT TO
    rwa [← connectedComponentIn_eq qΩ] at h
  have closureΩ : closure Ω ⊆ closedBall (0:ℂ) 1 :=
    (closure_mono Ωball).trans (closure_ball (0:ℂ) one_ne_zero).subset
  -- a frontier point of `Ω` on the unit circle with `c < f`
  obtain ⟨z, zfr, zS, zc⟩ : ∃ z ∈ frontier Ω, z ∈ sphere (0:ℂ) 1 ∧ c < f z := by
    by_contra none
    push Not at none
    have edge : ∀ q ∈ frontier Ω, f q ≤ c := by
      intro q hq
      have qcl : q ∈ closedBall (0:ℂ) 1 := closureΩ (frontier_subset_closure hq)
      by_cases qS : q ∈ sphere (0:ℂ) 1
      · exact none q hq qS
      · have qB : q ∈ ball (0:ℂ) 1 := by
          rw [mem_closedBall_zero_iff] at qcl
          rw [mem_sphere_zero_iff_norm] at qS
          exact mem_ball_zero_iff.mpr (lt_of_le_of_ne qcl qS)
        by_contra big
        push Not at big
        obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.mp openO q ⟨qB, big⟩
        obtain ⟨w, wΩ, hw⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hq) r rpos
        have sub := absorb (ball q r) (convex_ball q r).isPreconnected hr
          ⟨w, mem_ball'.mpr hw, wΩ⟩
        rw [openΩ.frontier_eq] at hq
        exact hq.2 (sub (mem_ball_self rpos))
    have := param_disk_minp_le_of_frontier continuousF harmonicF openΩ Ωball edge y yΩ
    linarith
  have zcl : z ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall zS
  obtain ⟨δ, δpos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousF z zcl) (f z - c) (by linarith)
  have above : ∀ w ∈ closedBall (0:ℂ) 1, dist w z < δ → c < f w := by
    intro w hw hwz
    have h1 := hδ hw hwz
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have ynorm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have znorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp zS
  obtain ⟨r, rpos, rδ, rle, ry⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ 1 ∧ r ≤ (1 - ‖y‖) / 2 :=
    ⟨min δ (min 1 ((1 - ‖y‖) / 2)), lt_min δpos (lt_min one_pos (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the radial segment `s z`, `s ∈ [1 - r/2, 1]`
  have rayNorm : ∀ s : ℝ, 0 ≤ s → ‖(s : ℂ) * z‖ = s := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, znorm, mul_one]
  have rayDist : ∀ s : ℝ, s ≤ 1 → dist ((s : ℂ) * z) z = 1 - s := by
    intro s hs
    rw [dist_eq_norm, show (s : ℂ) * z - z = ((s - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), znorm]
    ring
  have rayGood : ∀ s ∈ Icc (1 - r / 2) 1, (s : ℂ) * z ∈ closedBall (0:ℂ) 1 ∧
      c < f ((s : ℂ) * z) ∧ dist ((s : ℂ) * z) z ≤ r / 2 := by
    intro s hs
    have s0 : 0 ≤ s := by linarith [hs.1]
    have hd := rayDist s hs.2
    have inBall : (s : ℂ) * z ∈ closedBall (0:ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (by rw [rayNorm s s0]; exact hs.2)
    exact ⟨inBall, above _ inBall (by rw [hd]; linarith [hs.1]), by rw [hd]; linarith [hs.1]⟩
  have z'Ω : ((1 - r / 2 : ℝ) : ℂ) * z ∈ Ω := by
    have sub : ball z r ∩ ball (0:ℂ) 1 ⊆ Ω := by
      refine absorb _ ((convex_ball z r).inter (convex_ball 0 1)).isPreconnected ?_ ?_
      · rintro w ⟨hw1, hw2⟩
        exact ⟨hw2, above w (ball_subset_closedBall hw2) (lt_of_lt_of_le (mem_ball.mp hw1) rδ)⟩
      · obtain ⟨w, wΩ, hw⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure zfr) r rpos
        exact ⟨w, ⟨mem_ball'.mpr hw, Ωball wΩ⟩, wΩ⟩
    apply sub
    refine ⟨mem_ball.mpr ?_, mem_ball_zero_iff.mpr ?_⟩
    · rw [rayDist _ (by linarith)]
      linarith
    · rw [rayNorm _ (by linarith)]
      linarith
  have yOff : ∀ s ∈ Icc (1 - r / 2) 1, (s : ℂ) * z ≠ y := by
    intro s hs hsy
    have hd := (rayGood s hs).2.2
    rw [hsy] at hd
    have far : 1 - ‖y‖ ≤ dist y z := by
      rw [dist_comm, dist_eq_norm]
      have := norm_sub_norm_le z y
      rw [znorm] at this
      linarith
    linarith
  have yz' : y ≠ ((1 - r / 2 : ℝ) : ℂ) * z :=
    fun h => yOff (1 - r / 2) ⟨le_rfl, by linarith⟩ h.symm
  obtain ⟨P, PΩ, arcP⟩ :=
    param_disk_cross_exists_arc openΩ isPreconnected_connectedComponentIn yΩ z'Ω yz'
  obtain ⟨p, pc, pinj, pim, p0, p1⟩ := param_disk_cross_arc_iff.mp arcP
  -- the first time `p` reaches the radial segment
  have rayCont : Continuous fun s : ℝ => (s : ℂ) * z := Complex.continuous_ofReal.mul continuous_const
  have rayClosed : IsClosed ((fun s : ℝ => (s : ℂ) * z) '' Icc (1 - r / 2) 1) :=
    (isCompact_Icc.image rayCont).isClosed
  have Hclosed : IsClosed (unitInterval ∩ p ⁻¹' ((fun s : ℝ => (s : ℂ) * z) '' Icc (1 - r / 2) 1)) :=
    pc.preimage_isClosed_of_isClosed isClosed_Icc rayClosed
  have Hne : (unitInterval ∩ p ⁻¹' ((fun s : ℝ => (s : ℂ) * z) '' Icc (1 - r / 2) 1)).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      rw [mem_preimage, p1]
      exact ⟨1 - r / 2, ⟨le_rfl, by linarith⟩, rfl⟩⟩
  have Hbdd : BddBelow (unitInterval ∩ p ⁻¹' ((fun s : ℝ => (s : ℂ) * z) '' Icc (1 - r / 2) 1)) :=
    ⟨0, fun t ht => ht.1.1⟩
  have t₀mem := Hclosed.csInf_mem Hne Hbdd
  set t₀ := sInf (unitInterval ∩ p ⁻¹' ((fun s : ℝ => (s : ℂ) * z) '' Icc (1 - r / 2) 1))
    with ht₀
  obtain ⟨s₀, hs₀, hs₀eq⟩ := t₀mem.2
  have t₀pos : 0 < t₀ := by
    rcases t₀mem.1.1.eq_or_lt with h | h
    · exfalso
      rw [← h, p0] at hs₀eq
      exact yOff s₀ hs₀ hs₀eq
    · exact h
  have t₀I : t₀ ∈ unitInterval := t₀mem.1
  have pt₀P : p t₀ ∈ P := pim ▸ mem_image_of_mem p t₀I
  have pt₀ball : p t₀ ∈ ball (0:ℂ) 1 := Ωball (PΩ pt₀P)
  have s₀lt : s₀ < 1 := by
    have h1 := mem_ball_zero_iff.mp pt₀ball
    rw [← hs₀eq, rayNorm s₀ (by linarith [hs₀.1])] at h1
    exact h1
  have sub0 : Icc 0 t₀ ⊆ unitInterval := Icc_subset_Icc le_rfl t₀I.2
  have arc1 : param_disk_cross_arc (p '' Icc 0 t₀) (p 0) (p t₀) :=
    param_disk_cross_arc_of_Icc t₀pos (pc.mono sub0) (pinj.mono sub0)
  have zne : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at znorm
    exact zero_ne_one znorm
  have arc2 : param_disk_cross_arc ((fun s : ℝ => (s : ℂ) * z) '' Icc s₀ 1)
      ((fun s : ℝ => (s : ℂ) * z) s₀) ((fun s : ℝ => (s : ℂ) * z) 1) :=
    param_disk_cross_arc_of_Icc s₀lt rayCont.continuousOn (fun a _ b _ hab =>
      Complex.ofReal_injective (mul_right_cancel₀ zne hab))
  have end2 : (fun s : ℝ => (s : ℂ) * z) 1 = z := by simp
  rw [end2] at arc2
  have start2 : (fun s : ℝ => (s : ℂ) * z) s₀ = p t₀ := hs₀eq
  rw [start2] at arc2
  have meet : ∀ w ∈ p '' Icc 0 t₀, w ∈ (fun s : ℝ => (s : ℂ) * z) '' Icc s₀ 1 → w = p t₀ := by
    rintro w ⟨t, ht, rfl⟩ ⟨s, hs, hseq⟩
    have tH : t ∈ unitInterval ∩ p ⁻¹' ((fun s : ℝ => (s : ℂ) * z) '' Icc (1 - r / 2) 1) :=
      ⟨sub0 ht, ⟨s, ⟨hs₀.1.trans hs.1, hs.2⟩, hseq⟩⟩
    have le := csInf_le Hbdd tH
    rw [← ht₀] at le
    rw [le_antisymm ht.2 le]
  have arcσ := arc1.trans arc2 meet
  rw [p0] at arcσ
  refine ⟨_, z, zS, arcσ, ?_, ?_⟩
  · rintro w (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
    · have wΩ : p t ∈ Ω := PΩ (pim ▸ mem_image_of_mem p (sub0 ht))
      exact ⟨ball_subset_closedBall (ΩO wΩ).1, (ΩO wΩ).2⟩
    · obtain ⟨h1, h2, -⟩ := rayGood s ⟨hs₀.1.trans hs.1, hs.2⟩
      exact ⟨h1, h2⟩
  · rintro w ⟨(⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩), hwz⟩
    · exact Ωball (PΩ (pim ▸ mem_image_of_mem p (sub0 ht)))
    · have s1 : s ≠ 1 := by
        rintro rfl
        exact hwz (by simp)
      refine mem_ball_zero_iff.mpr ?_
      rw [rayNorm s (by linarith [hs₀.1, hs.1])]
      exact lt_of_le_of_ne hs.2 s1

/-! ### One σ-arc of the strip, truncated at the circle `ρ` -/

/-- **Prop 5.2 for one index, with the truncation (d).** From `φ (ρ, θ₀)` with `c < x₁` there is
an arc of `{x₁ > c}` to the unit circle; its piece after the last visit to the circle `ρ` of the
strip is an arc `σ` from `φ (ρ, θ')` to `z ∈ S¹` meeting that circle only at its start. `G` is the
full arc (a preconnected set through `φ (ρ, θ₀)` in `{x₁ > c}` containing `σ`). -/
theorem param_disk_cross_sigma_one {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₂ R₂ θ₁ θ₂)
    {ρ : ℝ} (hρ : ρ ∈ Icc r₂ R₂) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc θ₁ θ₂) {c : ℝ}
    (hc : c < F (φ (ρ, θ₀)) 0) :
    ∃ (σ G : Set ℂ) (z : ℂ) (θ' : ℝ), IsPreconnected G ∧ φ (ρ, θ₀) ∈ G ∧
      G ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ c < F q 0} ∧ σ ⊆ G ∧ θ' ∈ Icc θ₁ θ₂ ∧
      param_disk_cross_arc σ (φ (ρ, θ')) z ∧ z ∈ sphere (0:ℂ) 1 ∧ σ \ {z} ⊆ ball (0:ℂ) 1 ∧
      ∀ θ ∈ Icc θ₁ θ₂, φ (ρ, θ) ∈ σ → θ = θ' := by
  have y0 : (ρ, θ₀) ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ := ⟨hρ, hθ₀⟩
  obtain ⟨σ₀, z, zS, arc₀, sub₀, rim₀⟩ := param_disk_cross_superlevel_arc (f := fun w => F w 0)
    ((continuous_apply 0).comp_continuousOn continuousF) harmonic₁ (strip.disk y0) hc
  obtain ⟨p, pc, pinj, pim, p0, p1⟩ := param_disk_cross_arc_iff.mp arc₀
  have maps : MapsTo (fun t : ℝ => (ρ, t)) (Icc θ₁ θ₂) (Icc r₂ R₂ ×ˢ Icc θ₁ θ₂) :=
    fun t ht => ⟨hρ, ht⟩
  have Γcompact : IsCompact ((fun t : ℝ => φ (ρ, t)) '' Icc θ₁ θ₂) :=
    isCompact_Icc.image_of_continuousOn
      (strip.cont.comp (continuous_const.prodMk continuous_id).continuousOn maps)
  have Hclosed : IsClosed (unitInterval ∩ p ⁻¹' ((fun t : ℝ => φ (ρ, t)) '' Icc θ₁ θ₂)) :=
    pc.preimage_isClosed_of_isClosed isClosed_Icc Γcompact.isClosed
  have zeroMem : (0:ℝ) ∈ unitInterval ∩ p ⁻¹' ((fun t : ℝ => φ (ρ, t)) '' Icc θ₁ θ₂) :=
    ⟨⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, p0]; exact ⟨θ₀, hθ₀, rfl⟩⟩
  have Hbdd : BddAbove (unitInterval ∩ p ⁻¹' ((fun t : ℝ => φ (ρ, t)) '' Icc θ₁ θ₂)) :=
    ⟨1, fun t ht => ht.1.2⟩
  have t₀mem := Hclosed.csSup_mem ⟨0, zeroMem⟩ Hbdd
  set t₀ := sSup (unitInterval ∩ p ⁻¹' ((fun t : ℝ => φ (ρ, t)) '' Icc θ₁ θ₂)) with ht₀
  obtain ⟨θ', hθ', hθ'eq⟩ := t₀mem.2
  have t₀I : t₀ ∈ unitInterval := t₀mem.1
  have t₀lt : t₀ < 1 := by
    rcases t₀I.2.eq_or_lt with h | h
    · exfalso
      have inBall : p t₀ ∈ ball (0:ℂ) 1 := by
        rw [← hθ'eq]
        exact strip.disk (maps hθ')
      rw [h, p1] at inBall
      have h1 := mem_ball_zero_iff.mp inBall
      rw [mem_sphere_zero_iff_norm.mp zS] at h1
      exact lt_irrefl _ h1
    · exact h
  have sub1 : Icc t₀ 1 ⊆ unitInterval := Icc_subset_Icc t₀I.1 le_rfl
  have arcσ := param_disk_cross_arc_of_Icc t₀lt (pc.mono sub1) (pinj.mono sub1)
  have start : p t₀ = φ (ρ, θ') := hθ'eq.symm
  rw [start, p1] at arcσ
  have σsub : p '' Icc t₀ 1 ⊆ σ₀ := pim ▸ image_mono sub1
  refine ⟨p '' Icc t₀ 1, σ₀, z, θ', arc₀.isPreconnected, arc₀.left_mem, sub₀, σsub, hθ', arcσ,
    zS, fun w hw => rim₀ ⟨σsub hw.1, hw.2⟩, ?_⟩
  rintro θ hθ ⟨t, ht, hteq⟩
  have tH : t ∈ unitInterval ∩ p ⁻¹' ((fun t : ℝ => φ (ρ, t)) '' Icc θ₁ θ₂) :=
    ⟨sub1 ht, ⟨θ, hθ, hteq.symm⟩⟩
  have le := le_csSup Hbdd tH
  rw [← ht₀] at le
  have tt : t = t₀ := le_antisymm le ht.1
  rw [tt, start] at hteq
  exact (Prod.ext_iff.mp (strip.inj (maps hθ) (maps hθ') hteq.symm)).2

/-! ### The polygon to `y_l` -/

/-- A point of the strip `[r₂, R₂] × [-π, (2m₀ - 1)π]` with `x₁ > c ≥ 0` lies within angle `π/2`
of `2πl` for some `0 ≤ l ≤ m₀ - 1`, and is joined to `y_l = φ (ρ, 2πl)` (for any `ρ > c` of the
strip) inside `{x₁ > c}`: radially out to `R₂`, along the outer edge, radially in to `ρ`. -/
theorem param_disk_cross_polygon {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₂ R₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip F φ r₂ R₂ (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    {ρ : ℝ} (hρ : ρ ∈ Icc r₂ R₂) {c : ℝ} (c0 : 0 ≤ c) (cρ : c < ρ)
    {x : ℝ × ℝ} (hx : x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    (above : c < F (φ x) 0) :
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ (m₀:ℤ) - 1 ∧ |x.2 - 2 * Real.pi * l| < Real.pi / 2 ∧
      ∃ Q : Set ℂ, IsPreconnected Q ∧ φ x ∈ Q ∧ φ (ρ, 2 * Real.pi * l) ∈ Q ∧
        Q ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ c < F q 0} := by
  have pipos := Real.pi_pos
  have x1pos : 0 < x.1 := strip.pos.trans_le hx.1.1
  have above' := above
  rw [param_disk_minp_strip_coord0 strip hx] at above'
  have cosPos : 0 < Real.cos x.2 := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = round (x.2 / (2 * Real.pi)) := ⟨_, rfl⟩
  have hround := abs_sub_round (x.2 / (2 * Real.pi))
  rw [← hl] at hround
  have hdist : |x.2 - 2 * Real.pi * l| ≤ Real.pi := by
    have eq : x.2 - 2 * Real.pi * l = (2 * Real.pi) * (x.2 / (2 * Real.pi) - l) := by
      field_simp
    rw [eq, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have cosEq : Real.cos (x.2 - 2 * Real.pi * l) = Real.cos x.2 := by
    rw [show x.2 - 2 * Real.pi * l = x.2 - (l:ℝ) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  have hclose : |x.2 - 2 * Real.pi * l| < Real.pi / 2 := by
    by_contra h
    push Not at h
    have h2 : Real.cos |x.2 - 2 * Real.pi * l| ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    rw [Real.cos_abs, cosEq] at h2
    linarith
  have habs := abs_lt.mp hclose
  have l0 : 0 ≤ l := by
    by_contra h
    push Not at h
    have h1 : (l:ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
    nlinarith [hx.2.1]
  have l1 : l ≤ (m₀:ℤ) - 1 := by
    by_contra h
    push Not at h
    have h1 : (m₀:ℝ) ≤ l := by exact_mod_cast (show (m₀:ℤ) ≤ l by omega)
    nlinarith [hx.2.2]
  have l0R : (0:ℝ) ≤ l := by exact_mod_cast l0
  have l1R : (l:ℝ) ≤ (m₀:ℝ) - 1 := by exact_mod_cast l1
  have lθ₁ : -Real.pi ≤ 2 * Real.pi * l := by nlinarith
  have lθ₂ : 2 * Real.pi * l ≤ (2 * (m₀:ℝ) - 1) * Real.pi := by nlinarith
  have x2dom := hx.2
  have R₂dom : R₂ ∈ Icc r₂ R₂ := ⟨strip.radii.le, le_rfl⟩
  have maps1 : MapsTo (fun s : ℝ => (s, x.2)) (Icc x.1 R₂)
      (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) :=
    fun s hs => ⟨⟨hx.1.1.trans hs.1, hs.2⟩, x2dom⟩
  have maps2 : MapsTo (fun t : ℝ => (R₂, t)) (uIcc x.2 (2 * Real.pi * l))
      (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) :=
    fun t ht => ⟨R₂dom, uIcc_subset_Icc x2dom ⟨lθ₁, lθ₂⟩ ht⟩
  have maps3 : MapsTo (fun s : ℝ => (s, 2 * Real.pi * l)) (Icc ρ R₂)
      (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) :=
    fun s hs => ⟨⟨hρ.1.trans hs.1, hs.2⟩, lθ₁, lθ₂⟩
  have conn1 : IsPreconnected ((fun s : ℝ => φ (s, x.2)) '' Icc x.1 R₂) :=
    isPreconnected_Icc.image _
      (strip.cont.comp (continuous_id.prodMk continuous_const).continuousOn maps1)
  have conn2 : IsPreconnected ((fun t : ℝ => φ (R₂, t)) '' uIcc x.2 (2 * Real.pi * l)) :=
    isPreconnected_uIcc.image _
      (strip.cont.comp (continuous_const.prodMk continuous_id).continuousOn maps2)
  have conn3 : IsPreconnected ((fun s : ℝ => φ (s, 2 * Real.pi * l)) '' Icc ρ R₂) :=
    isPreconnected_Icc.image _
      (strip.cont.comp (continuous_id.prodMk continuous_const).continuousOn maps3)
  have c12 : φ (R₂, x.2) ∈ (fun s : ℝ => φ (s, x.2)) '' Icc x.1 R₂ := ⟨R₂, ⟨hx.1.2, le_rfl⟩, rfl⟩
  have c21 : φ (R₂, x.2) ∈ (fun t : ℝ => φ (R₂, t)) '' uIcc x.2 (2 * Real.pi * l) :=
    ⟨x.2, left_mem_uIcc, rfl⟩
  have c23 : φ (R₂, 2 * Real.pi * l) ∈ (fun t : ℝ => φ (R₂, t)) '' uIcc x.2 (2 * Real.pi * l) :=
    ⟨2 * Real.pi * l, right_mem_uIcc, rfl⟩
  have c32 : φ (R₂, 2 * Real.pi * l) ∈ (fun s : ℝ => φ (s, 2 * Real.pi * l)) '' Icc ρ R₂ :=
    ⟨R₂, ⟨hρ.2, le_rfl⟩, rfl⟩
  have conn12 := IsPreconnected.union _ c12 c21 conn1 conn2
  have conn := IsPreconnected.union _ (mem_union_right _ c23) c32 conn12 conn3
  refine ⟨l, l0, l1, hclose, _, conn, Or.inl (Or.inl ⟨x.1, ⟨le_rfl, hx.1.2⟩, rfl⟩),
    Or.inr ⟨ρ, ⟨le_rfl, hρ.2⟩, rfl⟩, ?_⟩
  rintro q ((⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨s, hs, rfl⟩)
  · refine ⟨ball_subset_closedBall (strip.disk (maps1 hs)), ?_⟩
    show c < F (φ (s, x.2)) 0
    rw [param_disk_minp_strip_coord0 strip (maps1 hs)]
    show c < s * Real.cos x.2
    nlinarith [hs.1]
  · refine ⟨ball_subset_closedBall (strip.disk (maps2 ht)), ?_⟩
    show c < F (φ (R₂, t)) 0
    rw [param_disk_minp_strip_coord0 strip (maps2 ht)]
    show c < R₂ * Real.cos t
    have hle : |2 * Real.pi * l - t| ≤ |2 * Real.pi * l - x.2| := abs_sub_right_of_mem_uIcc ht
    rw [abs_sub_comm, abs_sub_comm (2 * Real.pi * l)] at hle
    have cosT : Real.cos x.2 ≤ Real.cos t := by
      have h1 : Real.cos |x.2 - 2 * Real.pi * l| ≤ Real.cos |t - 2 * Real.pi * l| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hdist hle
      rw [Real.cos_abs, Real.cos_abs, cosEq,
        show t - 2 * Real.pi * l = t - (l:ℝ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi] at h1
      exact h1
    nlinarith [hx.1.2]
  · refine ⟨ball_subset_closedBall (strip.disk (maps3 hs)), ?_⟩
    show c < F (φ (s, 2 * Real.pi * l)) 0
    rw [param_disk_minp_strip_coord0 strip (maps3 hs)]
    show c < s * Real.cos (2 * Real.pi * l)
    rw [param_disk_cross_cos_even, mul_one]
    linarith [hs.1]

/-! ### The σ-family (Prop 5.2) -/

/-- **The output of Prop 5.2** for a strip on `[r₂, R₂] × [-π, (2 m₀ - 1) π]` and the circle `ρ`:
arcs `σ k`, `0 ≤ k ≤ m₀ - 1`, replacing CM's nodal curves. -/
structure param_disk_cross_sigma (F : ℂ → Fin 3 → ℝ) (φ : ℝ × ℝ → ℂ) (r₂ R₂ ρ : ℝ) (m₀ : ℕ)
    (σ : ℤ → Set ℂ) (z : ℤ → ℂ) (θ' : ℤ → ℝ) : Prop where
  /-- `σ k` is an arc from `y'_k = φ (ρ, θ' k)` to `z k`. -/
  arc : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → param_disk_cross_arc (σ k) (φ (ρ, θ' k)) (z k)
  /-- `y'_k` lies within angle `π/2` of `y_k`. -/
  angle : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → |θ' k - 2 * Real.pi * k| < Real.pi / 2
  /-- `σ k ⊆ {x₁ > 3ρ/4}`. -/
  level : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 →
    σ k ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ 3 * ρ / 4 < F q 0}
  /-- `σ k` meets the unit circle only at its end `z k`. -/
  rim : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → z k ∈ sphere (0:ℂ) 1 ∧ σ k \ {z k} ⊆ ball (0:ℂ) 1
  /-- Prop 5.2 (a): `σ k` meets the strip only within angle `π/2` of `2πk`. -/
  located : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 →
    ∀ x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi), φ x ∈ σ k →
      |x.2 - 2 * Real.pi * k| < Real.pi / 2
  /-- Prop 5.2 (d): `σ k` meets the circle `ρ` of the strip only at `y'_k`. -/
  cut : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 →
    ∀ θ ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi), φ (ρ, θ) ∈ σ k → θ = θ' k
  /-- Prop 5.2 (b): the arcs are pairwise disjoint. -/
  disjoint : ∀ k l : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → 0 ≤ l → l ≤ (m₀:ℤ) - 1 → k ≠ l →
    Disjoint (σ k) (σ l)
  /-- Prop 5.2 (c), CM's (II.3.3): a piece of path in the closed disk from `σ k` to `σ l`,
  `k ≠ l`, has Euclidean length at least `ρ = R₂/Ω₁`. -/
  apart : ∀ k l : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → 0 ≤ l → l ≤ (m₀:ℤ) - 1 → k ≠ l →
    ∀ (u : ℝ → ℂ) (s t : ℝ), s ≤ t → ContinuousOn u (Icc s t) →
      MapsTo u (Icc s t) (closedBall (0:ℂ) 1) → u s ∈ σ k → u t ∈ σ l →
        ENNReal.ofReal ρ ≤ eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc s t)

/-- **Prop 5.2 (the σ-arcs and (II.3.3), spec `corII31_sigma_exists_paramDisk`).** For a strip
`φ` on `[r₂, R₂] × [-π, (2 m₀ - 1) π]` of the parameter disk of `F` (x₁ harmonic), CM's escape
continuum `K` and `4 r₂ < ρ < R₂`, a σ-family exists. -/
theorem param_disk_cross_sigma_exists {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip F φ r₂ R₂ (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) {K : Set ℂ}
    (connK : IsPreconnected K) (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K)
    (sphereE : e ∈ sphere (0:ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂})
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂) :
    ∃ (σ : ℤ → Set ℂ) (z : ℤ → ℂ) (θ' : ℤ → ℝ), param_disk_cross_sigma F φ r₂ R₂ ρ m₀ σ z θ' := by
  have pipos := Real.pi_pos
  have r₂pos : 0 < r₂ := strip.pos
  have hρ : ρ ∈ Ioo r₂ R₂ := ⟨by linarith, outer⟩
  have ρdom : ρ ∈ Icc r₂ R₂ := Ioo_subset_Icc_self hρ
  have angleDom : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 →
      2 * Real.pi * k ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) := by
    intro k h0 h1
    have h0' : (0:ℝ) ≤ k := by exact_mod_cast h0
    have h1' : (k:ℝ) ≤ (m₀:ℝ) - 1 := by exact_mod_cast h1
    constructor <;> nlinarith
  have yval : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → F (φ (ρ, 2 * Real.pi * k)) 0 = ρ := by
    intro k h0 h1
    rw [param_disk_minp_strip_coord0 strip
      (param_disk_cross_mem_box ρdom.1 ρdom.2 (angleDom k h0 h1).1 (angleDom k h0 h1).2)]
    show ρ * Real.cos (2 * Real.pi * k) = ρ
    rw [param_disk_cross_cos_even, mul_one]
  have choice : ∀ k : ℤ, ∃ (σ G : Set ℂ) (z : ℂ) (θ' : ℝ), 0 ≤ k → k ≤ (m₀:ℤ) - 1 →
      IsPreconnected G ∧ φ (ρ, 2 * Real.pi * k) ∈ G ∧
      G ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ 3 * ρ / 4 < F q 0} ∧ σ ⊆ G ∧
      θ' ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) ∧
      param_disk_cross_arc σ (φ (ρ, θ')) z ∧ z ∈ sphere (0:ℂ) 1 ∧ σ \ {z} ⊆ ball (0:ℂ) 1 ∧
      ∀ θ ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi), φ (ρ, θ) ∈ σ → θ = θ' := by
    intro k
    by_cases hk : 0 ≤ k ∧ k ≤ (m₀:ℤ) - 1
    · obtain ⟨σ, G, z, θ', rest⟩ := param_disk_cross_sigma_one continuousF harmonic₁ strip ρdom
        (angleDom k hk.1 hk.2) (c := 3 * ρ / 4) (by rw [yval k hk.1 hk.2]; linarith)
      exact ⟨σ, G, z, θ', fun _ _ => rest⟩
    · exact ⟨∅, ∅, 0, 0, fun h0 h1 => absurd ⟨h0, h1⟩ hk⟩
  choose σ G z θ' spec using choice
  have sepNe : ∀ k l : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → 0 ≤ l → l ≤ (m₀:ℤ) - 1 → k ≠ l →
      ∀ c : ℝ, r₂ < c → ∀ S : Set ℂ, IsPreconnected S →
        S ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ c < F q 0} →
        φ (ρ, 2 * Real.pi * k) ∈ S → φ (ρ, 2 * Real.pi * l) ∈ S → False :=
    fun k l hk0 hk1 hl0 hl1 hkl c hc S connS subS kS lS =>
      param_disk_cross_separation_ne continuousF harmonic₁ strip hθη connK startK eK sphereE subK
        hρ hkl (angleDom k hk0 hk1) (angleDom l hl0 hl1) hc connS subS kS lS
  have locatedG : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 →
      ∀ x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi), φ x ∈ G k →
        |x.2 - 2 * Real.pi * k| < Real.pi / 2 := by
    intro k hk0 hk1 x hx hxG
    obtain ⟨connG, yG, subG, -⟩ := spec k hk0 hk1
    obtain ⟨l, hl0, hl1, hclose, Q, connQ, xQ, yQ, subQ⟩ :=
      param_disk_cross_polygon strip ρdom (c := 3 * ρ / 4) (by linarith) (by linarith) hx
        (subG hxG).2
    by_cases hkl : k = l
    · rw [hkl]
      exact hclose
    · exfalso
      exact sepNe k l hk0 hk1 hl0 hl1 hkl (3 * ρ / 4) (by linarith) _
        (IsPreconnected.union (φ x) hxG xQ connG connQ) (union_subset subG subQ)
        (Or.inl yG) (Or.inr yQ)
  have disjG : ∀ k l : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → 0 ≤ l → l ≤ (m₀:ℤ) - 1 → k ≠ l →
      Disjoint (G k) (G l) := by
    intro k l hk0 hk1 hl0 hl1 hkl
    rw [Set.disjoint_left]
    intro q qk ql
    obtain ⟨connGk, yGk, subGk, -⟩ := spec k hk0 hk1
    obtain ⟨connGl, yGl, subGl, -⟩ := spec l hl0 hl1
    exact sepNe k l hk0 hk1 hl0 hl1 hkl (3 * ρ / 4) (by linarith) _
      (IsPreconnected.union q qk ql connGk connGl) (union_subset subGk subGl)
      (Or.inl yGk) (Or.inr yGl)
  have apartG : ∀ k l : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → 0 ≤ l → l ≤ (m₀:ℤ) - 1 → k ≠ l →
      ∀ (u : ℝ → ℂ) (s t : ℝ), s ≤ t → ContinuousOn u (Icc s t) →
        MapsTo u (Icc s t) (closedBall (0:ℂ) 1) → u s ∈ G k → u t ∈ G l →
          ENNReal.ofReal ρ ≤
            eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc s t) := by
    intro k l hk0 hk1 hl0 hl1 hkl u s t hst uc umaps us ut
    obtain ⟨connGk, yGk, subGk, -⟩ := spec k hk0 hk1
    obtain ⟨connGl, yGl, subGl, -⟩ := spec l hl0 hl1
    obtain ⟨τ, hτ, low⟩ : ∃ τ ∈ Icc s t, F (u τ) 0 ≤ ρ / 4 := by
      by_contra none
      push Not at none
      have connU : IsPreconnected (u '' Icc s t) := isPreconnected_Icc.image u uc
      have conn1 := IsPreconnected.union (u s) us (mem_image_of_mem u (left_mem_Icc.mpr hst))
        connGk connU
      have conn2 := IsPreconnected.union (u t)
        (mem_union_right _ (mem_image_of_mem u (right_mem_Icc.mpr hst))) ut conn1 connGl
      refine sepNe k l hk0 hk1 hl0 hl1 hkl (ρ / 4) (by linarith) _ conn2 ?_
        (Or.inl (Or.inl yGk)) (Or.inr yGl)
      rintro q ((qG | ⟨τ, hτ, rfl⟩) | qG)
      · exact ⟨(subGk qG).1, by linarith [(subGk qG).2]⟩
      · exact ⟨umaps hτ, none τ hτ⟩
      · exact ⟨(subGl qG).1, by linarith [(subGl qG).2]⟩
    have b1 : ENNReal.ofReal (ρ / 2) ≤
        eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc s τ) := by
      apply param_disk_cross_ofReal_le_eVariationOn _ (left_mem_Icc.mpr hτ.1)
        (right_mem_Icc.mpr hτ.1)
      have h1 := param_disk_cross_coord_sub_le_dist (F (u s)) (F (u τ)) 0
      have h2 := (subGk us).2
      linarith [le_abs_self (F (u s) 0 - F (u τ) 0)]
    have b2 : ENNReal.ofReal (ρ / 2) ≤
        eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc τ t) := by
      apply param_disk_cross_ofReal_le_eVariationOn _ (left_mem_Icc.mpr hτ.2)
        (right_mem_Icc.mpr hτ.2)
      have h1 := param_disk_cross_coord_sub_le_dist (F (u τ)) (F (u t)) 0
      have h2 := (subGl ut).2
      linarith [neg_le_abs (F (u τ) 0 - F (u t) 0)]
    calc ENNReal.ofReal ρ = ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring
      _ ≤ eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc s τ) +
          eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc τ t) := add_le_add b1 b2
      _ = eVariationOn (fun τ => coordinateToEuclidean (F (u τ))) (Icc s t) :=
          param_disk_cross_eVariationOn_split _ hτ.1 hτ.2
  refine ⟨σ, z, θ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk0 hk1
    exact (spec k hk0 hk1).2.2.2.2.2.1
  · intro k hk0 hk1
    obtain ⟨-, -, -, σG, θ'mem, arcσ, -⟩ := spec k hk0 hk1
    exact locatedG k hk0 hk1 _ (param_disk_cross_mem_box ρdom.1 ρdom.2 θ'mem.1 θ'mem.2)
      (σG arcσ.left_mem)
  · intro k hk0 hk1
    obtain ⟨-, -, subG, σG, -⟩ := spec k hk0 hk1
    exact σG.trans subG
  · intro k hk0 hk1
    obtain ⟨-, -, -, -, -, -, zS, rimσ, -⟩ := spec k hk0 hk1
    exact ⟨zS, rimσ⟩
  · intro k hk0 hk1 x hx hxσ
    exact locatedG k hk0 hk1 x hx ((spec k hk0 hk1).2.2.2.1 hxσ)
  · intro k hk0 hk1
    exact (spec k hk0 hk1).2.2.2.2.2.2.2.2
  · intro k l hk0 hk1 hl0 hl1 hkl
    exact (disjG k l hk0 hk1 hl0 hl1 hkl).mono (spec k hk0 hk1).2.2.2.1
      (spec l hl0 hl1).2.2.2.1
  · intro k l hk0 hk1 hl0 hl1 hkl u s t hst uc umaps us ut
    exact apartG k l hk0 hk1 hl0 hl1 hkl u s t hst uc umaps ((spec k hk0 hk1).2.2.2.1 us)
      ((spec l hl0 hl1).2.2.2.1 ut)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_superlevel_arc
#print axioms TwoAxisHelicoid.param_disk_cross_sigma_one
#print axioms TwoAxisHelicoid.param_disk_cross_polygon
#print axioms TwoAxisHelicoid.param_disk_cross_sigma_exists
