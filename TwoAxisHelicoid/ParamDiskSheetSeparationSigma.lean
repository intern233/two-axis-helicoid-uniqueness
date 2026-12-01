import TwoAxisHelicoid.ParamDiskSheetSeparation
import TwoAxisHelicoid.NullEuclideanMetric
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Sublevel arcs replacing CM's nodal curves, and CM I Lemma II.3.8 (3)

Facts T11 and T12 and Props 4.3–4.4 of
`audit/independent-annals-20261127/spacer-route-maxprinciple.md` (§2, §4).

* `param_disk_sep_sublevel_arc` (T11, minimum principle): for `f` continuous on the closed unit
  disk and harmonic on the open disk, every `y` of the open disk with `f y < c` is joined to a
  point `z` of the unit circle by a simple arc on which `f < c` and which lies in the open disk
  except for `z`. No nodal-set structure, generic level or strict monotonicity of the boundary
  trace is used.
* `param_disk_sep_lemmaII38_sigma` (Prop 4.3, target `lemmaII38_sigma_exists_paramDisk`): the
  arcs `σ_k` (`k` odd, `|k| ≤ N`) from `y_k = φ (2s, kπ)` to the unit circle in
  `{x₁ < -7s/4}`, ending off the near boundary, pairwise disjoint, and meeting the strip only
  in the angular sector `|θ - kπ| < π/2` (CM l. 1550–1552 without nodal curves).
* T12: `param_disk_sep_length_coord0`, `param_disk_sep_length_radius`: the Euclidean length
  `eVariationOn (coordinateToEuclidean ∘ F ∘ ν)` of the image of a path bounds the growth of
  `x₁` and of `|Π|` along the path.
* `param_disk_sep_lemmaII38_three` (Prop 4.4, CM I Lemma II.3.8 (3), purely extrinsic): every
  path from a point with `x₁ ≤ c` to the near boundary `Near` (on which `|x₁| ≤ a`) has
  Euclidean length `≥ -c - a`; `param_disk_sep_lemmaII38_three_sigma` is the form for the arcs
  `σ_k` (length `≥ 7s/4 - a`).

The near boundary is given data (`Near : Set ℂ` with `|x₁| ≤ a` on it): this is the
F6 near-boundary placement (P8), kept as an explicit hypothesis.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### T4 for open preconnected sets -/

/-- **T4.** Two distinct points of an open preconnected set of `ℂ` are joined in it by a simple
arc. -/
theorem param_disk_sep_simple_arc_of_preconnected {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (connΩ : IsPreconnected Ω) {a b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b) :
    ∃ P ⊆ Ω, param_disk_sep_arc P a b := by
  obtain ⟨A, sub, -, arc⟩ := Schoenflies.exists_simple_arc_of_isPreconnected
    (param_disk_minp_plane.isOpenMap _ openΩ)
    (connΩ.image _ param_disk_minp_plane.continuous.continuousOn)
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    (fun h => hab (param_disk_minp_plane.injective h))
  refine ⟨param_disk_minp_plane ⁻¹' A, ?_, param_disk_sep_arc_of_plane ?_⟩
  · intro z hz
    obtain ⟨w, wΩ, hw⟩ := sub hz
    rwa [param_disk_minp_plane.injective hw] at wΩ
  · rwa [param_disk_minp_plane.image_preimage]

/-! ### T11: sublevel arcs reach the unit circle -/

/-- **T11 (sublevel arcs reach the circle).** Let `f` be continuous on the closed unit disk and
harmonic on the open unit disk, `y` a point of the open disk with `f y < c`. There is a simple
arc `σ` from `y` to a point `z` of the unit circle with `f < c` on `σ` and `σ ∖ {z}` in the open
disk. Proof: by the minimum principle (T7) the component `Ω` of `ball 0 1 ∩ {f < c}` containing
`y` has a frontier point `z` on the unit circle with `f z < c`; join `y` inside `Ω` to a point of
the radial segment ending at `z` and follow the segment. -/
theorem param_disk_sep_sublevel_arc {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {y : ℂ} (hy : y ∈ ball (0:ℂ) 1) {c : ℝ} (hyc : f y < c) :
    ∃ σ : Set ℂ, ∃ z ∈ sphere (0:ℂ) 1, param_disk_sep_arc σ y z ∧
      σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ f q < c} ∧ σ \ {z} ⊆ ball (0:ℂ) 1 := by
  obtain ⟨O, hO⟩ : ∃ O : Set ℂ, O = {q | q ∈ ball (0:ℂ) 1 ∧ f q < c} := ⟨_, rfl⟩
  have openO : IsOpen O := by
    rw [hO]
    exact (continuousF.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      (isOpen_Iio (a := c))
  have yO : y ∈ O := by rw [hO]; exact ⟨hy, hyc⟩
  have openΩ : IsOpen (connectedComponentIn O y) := openO.connectedComponentIn
  have yΩ : y ∈ connectedComponentIn O y := mem_connectedComponentIn yO
  have ΩO : connectedComponentIn O y ⊆ O := connectedComponentIn_subset O y
  have Oball : O ⊆ ball (0:ℂ) 1 := by rw [hO]; exact fun q hq => hq.1
  have Ωball : connectedComponentIn O y ⊆ ball (0:ℂ) 1 := ΩO.trans Oball
  -- frontier points in the open disk have `c ≤ f`
  have frontierInner : ∀ w ∈ frontier (connectedComponentIn O y), w ∈ ball (0:ℂ) 1 →
      c ≤ f w := by
    intro w hw wball
    by_contra hlt
    have wO : w ∈ O := by rw [hO]; exact ⟨wball, lt_of_not_ge hlt⟩
    have nbhd : connectedComponentIn O w ∈ 𝓝 w :=
      openO.connectedComponentIn.mem_nhds (mem_connectedComponentIn wO)
    obtain ⟨u, uw, uy⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hw) _ nbhd
    have wΩ : w ∈ connectedComponentIn O y := by
      rw [connectedComponentIn_eq uy, ← connectedComponentIn_eq uw]
      exact mem_connectedComponentIn wO
    rw [openΩ.frontier_eq] at hw
    exact hw.2 wΩ
  -- some frontier point has `f < c`; it lies on the unit circle
  obtain ⟨w, hw, fw⟩ : ∃ w ∈ frontier (connectedComponentIn O y), f w < c := by
    by_contra none
    have edge : ∀ w ∈ frontier (connectedComponentIn O y), c ≤ f w := by
      intro w hw
      by_contra hlt
      exact none ⟨w, hw, lt_of_not_ge hlt⟩
    have := param_disk_minp_ge_of_frontier continuousF harmonicF openΩ Ωball edge y yΩ
    linarith
  have wClosure : w ∈ closure (connectedComponentIn O y) := frontier_subset_closure hw
  have wcb : w ∈ closedBall (0:ℂ) 1 :=
    (closure_mono Ωball).trans (closure_ball (0:ℂ) one_ne_zero).subset wClosure
  have wNotBall : w ∉ ball (0:ℂ) 1 := fun h => (frontierInner w hw h).not_gt fw
  have wNorm : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp wcb)
    (not_lt.mp (fun h => wNotBall (mem_ball_zero_iff.mpr h)))
  -- a neighbourhood of `w` in the closed disk on which `f < c`
  obtain ⟨δ, δpos, close⟩ := Metric.continuousWithinAt_iff.mp (continuousF w wcb) (c - f w)
    (by linarith)
  obtain ⟨r, rpos, rδ, r1⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ 1 :=
    ⟨min δ 1, lt_min δpos one_pos, min_le_left _ _, min_le_right _ _⟩
  have lowNear : ∀ v ∈ closedBall (0:ℂ) 1, dist v w < r → f v < c := by
    intro v hv hvw
    have := close hv (hvw.trans_le rδ)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  -- the convex set `ball w r ∩ ball 0 1` lies in `Ω`
  have Gsub : ball w r ∩ ball (0:ℂ) 1 ⊆ connectedComponentIn O y := by
    obtain ⟨u, uball, uΩ⟩ := mem_closure_iff_nhds.mp wClosure _ (ball_mem_nhds w rpos)
    have uG : u ∈ ball w r ∩ ball (0:ℂ) 1 := ⟨uball, Ωball uΩ⟩
    have GO : ball w r ∩ ball (0:ℂ) 1 ⊆ O := by
      intro v hv
      rw [hO]
      exact ⟨hv.2, lowNear v (ball_subset_closedBall hv.2) hv.1⟩
    have sub := ((convex_ball w r).inter (convex_ball (0:ℂ) 1)).isPreconnected
      |>.subset_connectedComponentIn uG GO
    rwa [← connectedComponentIn_eq uΩ] at sub
  -- the radial segment `[z', w]`, `z' = (1 - r/2) w`
  have normZ' : ‖(1 - r / 2) • w‖ = 1 - r / 2 := by
    rw [norm_smul, wNorm, mul_one, Real.norm_of_nonneg (by linarith)]
  have distZ' : dist ((1 - r / 2) • w) w = r / 2 := by
    rw [dist_eq_norm, show (1 - r / 2) • w - w = (-(r / 2)) • w by
      rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, wNorm, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by linarith)]
  have z'Ball : (1 - r / 2) • w ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, normZ']
    linarith
  have z'Ω : (1 - r / 2) • w ∈ connectedComponentIn O y :=
    Gsub ⟨by rw [mem_ball, distZ']; linarith, z'Ball⟩
  have z'w : (1 - r / 2) • w ≠ w := fun h => by
    have := distZ'
    rw [h, dist_self] at this
    linarith
  have segClosed : IsClosed (segment ℝ ((1 - r / 2) • w) w) :=
    (param_disk_sep_arc_segment z'w).isCompact.isClosed
  have segDisk : segment ℝ ((1 - r / 2) • w) w ⊆ closedBall (0:ℂ) 1 ∩ closedBall w (r / 2) :=
    ((convex_closedBall (0:ℂ) 1).inter (convex_closedBall w (r / 2))).segment_subset
      ⟨ball_subset_closedBall z'Ball, by rw [mem_closedBall, distZ']⟩
      ⟨wcb, mem_closedBall_self (by linarith)⟩
  have segLow : ∀ v ∈ segment ℝ ((1 - r / 2) • w) w, f v < c := by
    intro v hv
    have hv' := segDisk hv
    exact lowNear v hv'.1 ((mem_closedBall.mp hv'.2).trans_lt (by linarith))
  have segOpen : ∀ v ∈ segment ℝ ((1 - r / 2) • w) w, v ≠ w → v ∈ ball (0:ℂ) 1 := by
    rintro v ⟨a, b, ha, hb, hab, rfl⟩ hne
    have apos : 0 < a := by
      rcases ha.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        rw [← h, zero_smul, zero_add, show b = 1 by linarith, one_smul]
    rw [mem_ball_zero_iff]
    calc ‖a • (1 - r / 2) • w + b • w‖ ≤ ‖a • (1 - r / 2) • w‖ + ‖b • w‖ := norm_add_le _ _
      _ = a * (1 - r / 2) + b := by
          rw [norm_smul, normZ', norm_smul, wNorm, mul_one, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb]
      _ < 1 := by nlinarith
  have wSphere : w ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.mpr wNorm
  have yw : y ≠ w := fun h => wNotBall (h ▸ hy)
  by_cases ySeg : y ∈ segment ℝ ((1 - r / 2) • w) w
  · -- the straight case
    have sub : segment ℝ y w ⊆ segment ℝ ((1 - r / 2) • w) w :=
      (convex_segment _ _).segment_subset ySeg (right_mem_segment ℝ _ _)
    refine ⟨segment ℝ y w, w, wSphere, param_disk_sep_arc_segment yw, ?_, ?_⟩
    · intro v hv
      exact ⟨(segDisk (sub hv)).1, segLow v (sub hv)⟩
    · rintro v ⟨hv, hne⟩
      exact segOpen v (sub hv) hne
  · -- join `y` to `z'` inside `Ω`, stop at the first point of the segment
    have yz' : y ≠ (1 - r / 2) • w := fun h => ySeg (h ▸ left_mem_segment ℝ _ _)
    obtain ⟨P, PΩ, arcP⟩ := param_disk_sep_simple_arc_of_preconnected openΩ
      isPreconnected_connectedComponentIn yΩ z'Ω yz'
    obtain ⟨q, qP, qSeg, B, BP, arcB, onlyQ⟩ := param_disk_sep_arc_first_visit arcP segClosed
      ySeg (left_mem_segment ℝ _ _)
    have qBall : q ∈ ball (0:ℂ) 1 := Ωball (PΩ qP)
    have qw : q ≠ w := fun h => wNotBall (h ▸ qBall)
    have sub : segment ℝ q w ⊆ segment ℝ ((1 - r / 2) • w) w :=
      (convex_segment _ _).segment_subset qSeg (right_mem_segment ℝ _ _)
    refine ⟨B ∪ segment ℝ q w, w, wSphere,
      arcB.trans (param_disk_sep_arc_segment qw) (fun v vB vS => onlyQ v vB (sub vS)), ?_, ?_⟩
    · rintro v (vB | vS)
      · have vO := ΩO (PΩ (BP vB))
        rw [hO] at vO
        exact ⟨ball_subset_closedBall vO.1, vO.2⟩
      · exact ⟨(segDisk (sub vS)).1, segLow v (sub vS)⟩
    · rintro v ⟨vB | vS, hne⟩
      · exact Ωball (PΩ (BP vB))
      · exact segOpen v (sub vS) hne

/-! ### Angular localization on the strip -/

/-- If `cos θ < 0`, then `θ` lies within `π/2` of an odd multiple of `π`. -/
theorem param_disk_sep_odd_near {θ : ℝ} (hcos : Real.cos θ < 0) :
    ∃ l : ℤ, Odd l ∧ |θ - (l:ℝ) * Real.pi| < Real.pi / 2 := by
  have πpos := Real.pi_pos
  have twoπpos : 0 < 2 * Real.pi := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(θ - Real.pi / 2) / (2 * Real.pi)⌋ := ⟨_, rfl⟩
  have h1 : (m:ℝ) * (2 * Real.pi) ≤ θ - Real.pi / 2 :=
    (le_div_iff₀ twoπpos).mp (hm ▸ Int.floor_le _)
  have h2 : θ - Real.pi / 2 < ((m:ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ twoπpos).mp (hm ▸ Int.lt_floor_add_one _)
  refine ⟨2 * m + 1, ⟨m, rfl⟩, ?_⟩
  push_cast
  rw [abs_lt]
  constructor
  · rcases lt_or_ge (-(Real.pi / 2)) (θ - (2 * (m:ℝ) + 1) * Real.pi) with h | h
    · exact h
    · exfalso
      have heq : θ = Real.pi / 2 + (m:ℝ) * (2 * Real.pi) := by linarith
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two] at hcos
      exact lt_irrefl _ hcos
  · rcases lt_or_ge (θ - (2 * (m:ℝ) + 1) * Real.pi) (Real.pi / 2) with h | h
    · exact h
    · exfalso
      have nonneg : 0 ≤ Real.cos (θ - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
        apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        · push_cast
          linarith
        · push_cast
          linarith
      rw [Real.cos_sub_int_mul_two_pi] at nonneg
      linarith

/-- For odd `l`, `cos (θ - lπ) = - cos θ`. -/
theorem param_disk_sep_cos_sub_odd {l : ℤ} (oddL : Odd l) (θ : ℝ) :
    Real.cos (θ - (l:ℝ) * Real.pi) = -Real.cos θ := by
  rw [Real.cos_sub, param_disk_sep_cos_odd oddL, Real.sin_int_mul_pi]
  ring

/-- **Joining inside a sublevel sector of the strip.** If `x` is a strip point with
`x₁ (φ x) < c` and `|x.2 - lπ| < π/2` for an odd `l`, then `φ x` is joined to `φ (2s, lπ)` in
`closedBall 0 1 ∩ {x₁ < c}` (radially out to `ρ = 2s`, then along the outer edge). -/
theorem param_disk_sep_strip_join_corner {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {s : ℝ}
    {θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ s (2 * s) θ₁ θ₂) {x : ℝ × ℝ}
    (hx : x ∈ Icc s (2 * s) ×ˢ Icc θ₁ θ₂) {c : ℝ} (low : x.1 * Real.cos x.2 < c) {l : ℤ}
    (oddL : Odd l) (near : |x.2 - (l:ℝ) * Real.pi| < Real.pi / 2)
    (hl : (l:ℝ) * Real.pi ∈ Icc θ₁ θ₂) :
    JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < c} (φ x) (φ (2 * s, (l:ℝ) * Real.pi)) := by
  have πpos := Real.pi_pos
  have cosPos : 0 < Real.cos (x.2 - (l:ℝ) * Real.pi) := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [(abs_lt.mp near).1], (abs_lt.mp near).2⟩
  have cosNeg : Real.cos x.2 < 0 := by
    rw [param_disk_sep_cos_sub_odd oddL] at cosPos
    linarith
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := hx
  have radSub : Icc x.1 (2 * s) ×ˢ {x.2} ⊆ Icc s (2 * s) ×ˢ Icc θ₁ θ₂ :=
    prod_mono (Icc_subset_Icc x1 le_rfl) (singleton_subset_iff.mpr ⟨x3, x4⟩)
  have edgeSub : {2 * s} ×ˢ uIcc x.2 ((l:ℝ) * Real.pi) ⊆ Icc s (2 * s) ×ˢ Icc θ₁ θ₂ :=
    prod_mono (singleton_subset_iff.mpr ⟨by linarith [strip.pos], le_rfl⟩)
      (uIcc_subset_Icc ⟨x3, x4⟩ hl)
  have pathT : IsPathConnected (Icc x.1 (2 * s) ×ˢ {x.2} ∪ {2 * s} ×ˢ uIcc x.2 ((l:ℝ) * Real.pi)) :=
    (((convex_Icc x.1 (2 * s)).prod (convex_singleton x.2)).isPathConnected
      ⟨(x.1, x.2), ⟨left_mem_Icc.mpr x2, mem_singleton _⟩⟩).union
      (((convex_singleton (2 * s)).prod (convex_uIcc x.2 ((l:ℝ) * Real.pi))).isPathConnected
        ⟨(2 * s, x.2), ⟨mem_singleton _, left_mem_uIcc⟩⟩)
      ⟨(2 * s, x.2), ⟨right_mem_Icc.mpr x2, mem_singleton _⟩, ⟨mem_singleton _, left_mem_uIcc⟩⟩
  have imagePath := pathT.image' (strip.cont.mono (union_subset radSub edgeSub))
  have start : φ x ∈ φ '' (Icc x.1 (2 * s) ×ˢ {x.2} ∪ {2 * s} ×ˢ uIcc x.2 ((l:ℝ) * Real.pi)) :=
    mem_image_of_mem φ (Or.inl ⟨left_mem_Icc.mpr x2, mem_singleton _⟩)
  have finish : φ (2 * s, (l:ℝ) * Real.pi) ∈
      φ '' (Icc x.1 (2 * s) ×ˢ {x.2} ∪ {2 * s} ×ˢ uIcc x.2 ((l:ℝ) * Real.pi)) :=
    mem_image_of_mem φ (Or.inr ⟨mem_singleton _, right_mem_uIcc⟩)
  refine (imagePath.joinedIn _ start _ finish).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  have yD := union_subset radSub edgeSub hy
  refine ⟨ball_subset_closedBall (strip.disk yD), ?_⟩
  rw [param_disk_minp_strip_coord0 strip yD]
  rcases hy with ⟨y1, y2⟩ | ⟨y1, y2⟩
  · rw [mem_singleton_iff] at y2
    rw [y2]
    have := mul_le_mul_of_nonpos_right y1.1 cosNeg.le
    linarith
  · rw [mem_singleton_iff] at y1
    rw [y1]
    -- `cos y.2 ≤ cos x.2`, since `y.2` is between `x.2` and `lπ`
    have closer : |y.2 - (l:ℝ) * Real.pi| ≤ |x.2 - (l:ℝ) * Real.pi| := by
      rw [abs_sub_comm y.2, abs_sub_comm x.2]
      exact abs_sub_right_of_mem_uIcc y2
    have cosLe : Real.cos (x.2 - (l:ℝ) * Real.pi) ≤ Real.cos (y.2 - (l:ℝ) * Real.pi) := by
      rw [← Real.cos_abs (x.2 - _), ← Real.cos_abs (y.2 - _)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) closer
    rw [param_disk_sep_cos_sub_odd oddL, param_disk_sep_cos_sub_odd oddL] at cosLe
    have h1 : 2 * s * Real.cos y.2 ≤ 2 * s * Real.cos x.2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [strip.pos])
    have h2 := mul_le_mul_of_nonpos_right x2 cosNeg.le
    linarith

/-! ### Prop 4.3: the arcs `σ_k` -/

/-- **The arcs `σ_k` of Lemma II.3.8 without nodal curves (Prop 4.3).** Assume the strip data,
harmonicity of `x₁`, the escape continuum `η`, and the near-boundary slab `|x₁| ≤ a` on `Near`
with `a < 7s/4`. For every odd `k` with `-N ≤ k ≤ N` there is a simple arc `σ k` from
`y_k = φ (2s, kπ)` to a point `z k` of the unit circle off `Near` (CM: `z_k ∈ ∂B_{R₀}`) with
`x₁ < -7s/4` on `σ k`, `σ k ∖ {z k}` in the open disk; the arcs are pairwise disjoint and meet
the strip only where `|θ - kπ| < π/2`. -/
theorem param_disk_sep_lemmaII38_sigma {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_sep_escape F s (φ (s, θη)))
    {Near : Set ℂ} {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) (ha : a < 7 * s / 4) :
    ∃ (σ : ℤ → Set ℂ) (z : ℤ → ℂ), ∀ k : ℤ, Odd k → -(N:ℤ) ≤ k → k ≤ N →
      param_disk_sep_arc (σ k) (φ (2 * s, (k:ℝ) * Real.pi)) (z k) ∧
      σ k ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)} ∧
      σ k \ {z k} ⊆ ball (0:ℂ) 1 ∧ z k ∈ sphere (0:ℂ) 1 ∧ z k ∉ Near ∧
      (∀ l : ℤ, Odd l → -(N:ℤ) ≤ l → l ≤ N → l ≠ k → Disjoint (σ k) (σ l)) ∧
      ∀ x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi), φ x ∈ σ k →
        |x.2 - (k:ℝ) * Real.pi| < Real.pi / 2 := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  have inRange : ∀ k : ℤ, -(N:ℤ) ≤ k → k ≤ N →
      (k:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    intro k lo hi
    have lo' : -(N:ℝ) ≤ k := by exact_mod_cast lo
    have hi' : (k:ℝ) ≤ N := by exact_mod_cast hi
    have h1 := mul_le_mul_of_nonneg_right lo' πpos.le
    have h2 := mul_le_mul_of_nonneg_right hi' πpos.le
    exact ⟨by linarith, h2⟩
  have cornerD : ∀ k : ℤ, -(N:ℤ) ≤ k → k ≤ N → ((2 * s, (k:ℝ) * Real.pi) : ℝ × ℝ) ∈
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    fun k lo hi => ⟨⟨by linarith, le_rfl⟩, inRange k lo hi⟩
  -- choose the arcs
  have exists_arc : ∀ k : ℤ, ∃ σ : Set ℂ, ∃ z : ℂ, Odd k → -(N:ℤ) ≤ k → k ≤ N →
      param_disk_sep_arc σ (φ (2 * s, (k:ℝ) * Real.pi)) z ∧
      σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)} ∧
      σ \ {z} ⊆ ball (0:ℂ) 1 ∧ z ∈ sphere (0:ℂ) 1 := by
    intro k
    by_cases hk : Odd k ∧ -(N:ℤ) ≤ k ∧ k ≤ N
    · obtain ⟨oddK, lo, hi⟩ := hk
      have value : F (φ (2 * s, (k:ℝ) * Real.pi)) 0 < -(7 * s / 4) := by
        rw [param_disk_minp_strip_coord0 strip (cornerD k lo hi)]
        simp only
        rw [param_disk_sep_cos_odd oddK]
        linarith
      obtain ⟨σ, z, zS, arc, level, rim⟩ := param_disk_sep_sublevel_arc
        ((continuous_apply 0).comp_continuousOn continuousF) harmonic₁
        (strip.disk (cornerD k lo hi)) value
      exact ⟨σ, z, fun _ _ _ => ⟨arc, level, rim, zS⟩⟩
    · exact ⟨∅, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hk⟩
  choose σ z hσ using exists_arc
  -- distinct indices give non-joined corners
  have separated : ∀ k l : ℤ, Odd k → -(N:ℤ) ≤ k → k ≤ N → Odd l → -(N:ℤ) ≤ l → l ≤ N →
      JoinedIn {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)}
        (φ (2 * s, (k:ℝ) * Real.pi)) (φ (2 * s, (l:ℝ) * Real.pi)) → k = l := by
    intro k l oddK loK hiK oddL loL hiL joined
    rcases lt_trichotomy k l with h | h | h
    · exact absurd joined (param_disk_sep_lemmaII38_two continuousF harmonic₁ strip hθη eta
        oddK oddL h loK hiL (by linarith))
    · exact h
    · exact absurd joined.symm (param_disk_sep_lemmaII38_two continuousF harmonic₁ strip hθη eta
        oddL oddK h loL hiK (by linarith))
  refine ⟨σ, z, fun k oddK loK hiK => ?_⟩
  obtain ⟨arc, level, rim, zS⟩ := hσ k oddK loK hiK
  refine ⟨arc, level, rim, zS, ?_, ?_, ?_⟩
  · intro zNear
    have v := (level arc.right_mem).2
    have b := nearSlab _ zNear
    linarith [neg_abs_le (F (z k) 0)]
  · intro l oddL loL hiL hlk
    rw [Set.disjoint_left]
    intro v vk vl
    obtain ⟨arcL, levelL, -, -⟩ := hσ l oddL loL hiL
    have joinK := (arc.joinedIn arc.left_mem vk).mono level
    have joinL := (arcL.joinedIn vl arcL.left_mem).mono levelL
    exact hlk (separated k l oddK loK hiK oddL loL hiL (joinK.trans joinL)).symm
  · intro x hx hxσ
    have low : x.1 * Real.cos x.2 < -(7 * s / 4) := by
      rw [← param_disk_minp_strip_coord0 strip hx]
      exact (level hxσ).2
    have cosNeg : Real.cos x.2 < 0 := by
      by_contra h
      have := mul_nonneg (by linarith [hx.1.1] : (0:ℝ) ≤ x.1) (not_lt.mp h)
      linarith
    obtain ⟨l, oddL, nearL⟩ := param_disk_sep_odd_near cosNeg
    -- `l` is in range
    have bounds : -(N:ℤ) ≤ l ∧ l ≤ N := by
      have lo : -((N:ℝ) * Real.pi) ≤ x.2 := hx.2.1
      have hi : x.2 ≤ (N:ℝ) * Real.pi := hx.2.2
      have nl := (abs_lt.mp nearL)
      constructor
      · by_contra h
        have h' : l ≤ -(N:ℤ) - 1 := by omega
        have h'' : (l:ℝ) ≤ -(N:ℝ) - 1 := by exact_mod_cast h'
        have := mul_le_mul_of_nonneg_right h'' πpos.le
        linarith
      · by_contra h
        have h' : (N:ℤ) + 1 ≤ l := by omega
        have h'' : (N:ℝ) + 1 ≤ l := by exact_mod_cast h'
        have := mul_le_mul_of_nonneg_right h'' πpos.le
        linarith
    have joinCorner := param_disk_sep_strip_join_corner strip hx low oddL nearL
      (inRange l bounds.1 bounds.2)
    have joinK := (arc.joinedIn arc.left_mem hxσ).mono level
    have same := separated k l oddK loK hiK oddL bounds.1 bounds.2 (joinK.trans joinCorner)
    rw [same]
    exact nearL

/-! ### T12: Euclidean lengths of image curves -/

/-- `‖Π u‖ ≤ ‖u‖` (Euclidean norm of the Cartesian vector). -/
theorem param_disk_sep_projection_norm_le (u : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 u‖ ≤ ‖coordinateToEuclidean u‖ := by
  have h1 : ‖spatialGraphProjection 0 1 u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, param_disk_minp_projection_re,
      param_disk_minp_projection_im]
    ring
  have h2 : ‖coordinateToEuclidean u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  have h3 : ‖spatialGraphProjection 0 1 u‖ ^ 2 ≤ ‖coordinateToEuclidean u‖ ^ 2 := by
    rw [h1, h2]
    nlinarith [sq_nonneg (u 2)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (norm_nonneg _))

/-- `x₁` is `1`-Lipschitz for the Euclidean distance. -/
theorem param_disk_sep_coord0_sub_le (v w : Fin 3 → ℝ) :
    v 0 - w 0 ≤ dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
  have coordinate := PiLp.dist_apply_le (coordinateToEuclidean v) (coordinateToEuclidean w)
    (0 : Fin 3)
  have h : |v 0 - w 0| ≤ dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
    simpa only [coordinateToEuclidean_apply, Real.dist_eq] using coordinate
  exact (le_abs_self _).trans h

/-- `|Π|` is `1`-Lipschitz for the Euclidean distance. -/
theorem param_disk_sep_radius_sub_le (v w : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 v‖ - ‖spatialGraphProjection 0 1 w‖ ≤
      dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
  calc ‖spatialGraphProjection 0 1 v‖ - ‖spatialGraphProjection 0 1 w‖
      ≤ ‖spatialGraphProjection 0 1 v - spatialGraphProjection 0 1 w‖ := norm_sub_norm_le _ _
    _ = ‖spatialGraphProjection 0 1 (v - w)‖ := by rw [map_sub]
    _ ≤ ‖coordinateToEuclidean (v - w)‖ := param_disk_sep_projection_norm_le _
    _ = dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
        rw [dist_eq_norm, map_sub]

/-- **T12 (a), abstract form.** For `g` with `g v - g w ≤ |v - w|` (Euclidean), the Euclidean
length of the image of a path bounds the growth of `g` between any two times. -/
theorem param_disk_sep_length_ge {F : ℂ → Fin 3 → ℝ} {p q : ℂ} (ν : Path p q)
    {g : (Fin 3 → ℝ) → ℝ}
    (lip : ∀ v w, g v - g w ≤ dist (coordinateToEuclidean v) (coordinateToEuclidean w))
    (t₁ t₂ : unitInterval) :
    ENNReal.ofReal (g (F (ν t₂)) - g (F (ν t₁))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ :=
  calc ENNReal.ofReal (g (F (ν t₂)) - g (F (ν t₁)))
      ≤ ENNReal.ofReal (dist (coordinateToEuclidean (F (ν t₂)))
          (coordinateToEuclidean (F (ν t₁)))) := ENNReal.ofReal_le_ofReal (lip _ _)
    _ = edist (coordinateToEuclidean (F (ν t₂))) (coordinateToEuclidean (F (ν t₁))) :=
        (edist_dist _ _).symm
    _ ≤ eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ :=
        eVariationOn.edist_le (fun t => coordinateToEuclidean (F (ν t))) (mem_univ t₂)
          (mem_univ t₁)

/-- **T12 (a) for `x₁`.** -/
theorem param_disk_sep_length_coord0 {F : ℂ → Fin 3 → ℝ} {p q : ℂ} (ν : Path p q)
    (t₁ t₂ : unitInterval) :
    ENNReal.ofReal (F (ν t₂) 0 - F (ν t₁) 0) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ :=
  param_disk_sep_length_ge (g := fun v => v 0) ν param_disk_sep_coord0_sub_le t₁ t₂

/-- **T12 (a) for `|Π|`.** -/
theorem param_disk_sep_length_radius {F : ℂ → Fin 3 → ℝ} {p q : ℂ} (ν : Path p q)
    (t₁ t₂ : unitInterval) :
    ENNReal.ofReal (‖spatialGraphProjection 0 1 (F (ν t₂))‖ -
        ‖spatialGraphProjection 0 1 (F (ν t₁))‖) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ :=
  param_disk_sep_length_ge (g := fun v => ‖spatialGraphProjection 0 1 v‖) ν
    param_disk_sep_radius_sub_le t₁ t₂

/-! ### Prop 4.4: CM I Lemma II.3.8 (3) -/

/-- **CM I Lemma II.3.8 (3), extrinsic form (Prop 4.4).** If the near boundary `Near` lies in
the slab `|x₁| ≤ a`, every path from a point with `x₁ ≤ c` to `Near` has Euclidean length
`≥ -c - a`. No topology, harmonicity, E or I is used. -/
theorem param_disk_sep_lemmaII38_three {F : ℂ → Fin 3 → ℝ} {Near : Set ℂ} {a c : ℝ}
    (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) {p q : ℂ} (start : F p 0 ≤ c) (finish : q ∈ Near)
    (ν : Path p q) :
    ENNReal.ofReal (-c - a) ≤ eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  have bound := param_disk_sep_length_coord0 (F := F) ν 0 1
  rw [ν.source, ν.target] at bound
  have qa := nearSlab q finish
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) bound
  linarith [neg_abs_le (F q 0)]

/-- **Lemma II.3.8 (3) for the arcs `σ_k`.** Every path from a point of an arc lying in
`{x₁ < -7s/4}` to the near boundary (with `|x₁| ≤ a` there) has length `≥ 7s/4 - a`. -/
theorem param_disk_sep_lemmaII38_three_sigma {F : ℂ → Fin 3 → ℝ} {Near : Set ℂ} {a s : ℝ}
    (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) {σ : Set ℂ}
    (level : σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)}) {p q : ℂ} (pσ : p ∈ σ)
    (finish : q ∈ Near) (ν : Path p q) :
    ENNReal.ofReal (7 * s / 4 - a) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  have h := param_disk_sep_lemmaII38_three nearSlab (c := -(7 * s / 4)) (level pσ).2.le finish ν
  rwa [neg_neg] at h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_sep_simple_arc_of_preconnected
#print axioms TwoAxisHelicoid.param_disk_sep_sublevel_arc
#print axioms TwoAxisHelicoid.param_disk_sep_odd_near
#print axioms TwoAxisHelicoid.param_disk_sep_strip_join_corner
#print axioms TwoAxisHelicoid.param_disk_sep_lemmaII38_sigma
#print axioms TwoAxisHelicoid.param_disk_sep_projection_norm_le
#print axioms TwoAxisHelicoid.param_disk_sep_length_ge
#print axioms TwoAxisHelicoid.param_disk_sep_length_coord0
#print axioms TwoAxisHelicoid.param_disk_sep_length_radius
#print axioms TwoAxisHelicoid.param_disk_sep_lemmaII38_three
#print axioms TwoAxisHelicoid.param_disk_sep_lemmaII38_three_sigma
