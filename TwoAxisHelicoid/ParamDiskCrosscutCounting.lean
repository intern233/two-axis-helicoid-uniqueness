import TwoAxisHelicoid.ParamDiskCrosscutCountingNest

/-!
# Cor II.3.1 on the parameter disk: the distance bound (D) (Prop 5.5)

Prop 5.5 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §5, the (D) input
of the one-sided R1′ in Cor II.3.1, with the exits through `γ` included. It is assembled from
Props 5.1–5.4 (modules `ParamDiskCrosscutCountingSeparation`, `…Sigma`, `…Regions`, `…Nest`).

Standing data (all F6-specific inputs are explicit hypotheses):
* (F), (H): `F : ℂ → Fin 3 → ℝ` continuous on the closed unit disk, `x₁ = F · 0` harmonic on the
  open disk (branch points allowed).
* (G): a strip `φ` on `[r₂, R₂] × [-π, (2 m₀ - 1) π]` (`param_disk_minp_strip`).
* (B), in the data form requested by the skeptic of the repair round: a set `Near ⊆ S¹` (the part
  of `∂Σ` away from `∂B_{R₀}`), preconnected (B1), with `x₁ ≤ a` on it (B2), and `R_f ≤ ‖F‖` on
  `S¹ ∖ Near` (the far part).
* (E), continuum form: a preconnected `K ⊆ closedBall 0 1 ∩ {|Π| ≤ r₂}` through the inner-edge
  point `φ (r₂, θη)` and a point `e` of the unit circle, with `K ∩ S¹ ⊆ Near` (η avoids `Far`).
* `4 r₂ < ρ < R₂` (`ρ = R₂/Ω₁`), `a < 3ρ/4`, and CM's (II.3.4) for the middle pair `(i₂, i₃)`
  and the angular range `[2π kM, 2π kP]` of `γ₂`.

Main results.
* `param_disk_cross_setting_exists`: the σ-family (Prop 5.2) and the far arcs exist, i.e. the
  crosscut regions `Σ(a, b)` of Prop 5.3 are defined.
* `param_disk_cross_D` (Prop 5.5, the spec's `corII31_D_paramDisk`): let `π_p` be a path in the
  open disk from `x = φ (ρ, θp) ∈ γ₂` to `p` with `|Π| > ρ` after its start and length
  `L < (M - 1) ρ`. Every path `ν` in the closed disk from `p` to the unit circle has length
  `≥ min ((M - 1) ρ - L, R_f - ‖F p‖, |Π (F p)| - ρ)`.

Proof (spec Prop 5.5): `π_p` followed by `ν` starts into `Σ(i₂, i₃)` (5.3 (b) and `|Π| > ρ`); at
its first return to `λ_{i₂i₃}` it is on `γ` (then `ν` covers `|Π(F p)| - ρ`), on the far part
(then `ν` covers `R_f - ‖F p‖`), or on `σ' ∖ {z}`, where the corrected (II.3.6) (Prop 5.4)
forces length `≥ (M - 1) ρ`; since `π_p` is shorter, the return happens on `ν`.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- **The crosscut regions exist.** From (F), (H), (G), (B1), (B2) with `a < 3ρ/4` and the escape
continuum (E), there are a σ-family (Prop 5.2) and far arcs (T9), i.e. a crosscut setting. -/
theorem param_disk_cross_setting_exists {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip F φ r₂ R₂ (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    {Near : Set ℂ} (nearSub : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (near : ∀ w ∈ Near, F w 0 ≤ a)
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) {K : Set ℂ}
    (connK : IsPreconnected K) (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K)
    (sphereE : e ∈ sphere (0:ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂})
    (etaNear : K ∩ sphere (0:ℂ) 1 ⊆ Near)
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂) (ha : a < 3 * ρ / 4) :
    ∃ (σ : ℤ → Set ℂ) (z : ℤ → ℂ) (θ' : ℤ → ℝ) (α : ℤ → ℤ → Set ℂ),
      param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α := by
  obtain ⟨σ, z, θ', sig⟩ := param_disk_cross_sigma_exists continuousF harmonic₁ strip hθη connK
    startK eK sphereE subK inner outer
  have zFar : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → z k ∉ Near := by
    intro k hk0 hk1 hz
    have h1 := (sig.level k hk0 hk1 (sig.arc k hk0 hk1).right_mem).2
    have h2 := near _ hz
    linarith
  have zInj : ∀ i j : ℤ, 0 ≤ i → i < j → j ≤ (m₀:ℤ) - 1 → z i ≠ z j := by
    intro i j hi hij hj heq
    refine Set.disjoint_left.mp (sig.disjoint i j hi (by omega) (by omega) hj (ne_of_lt hij))
      (sig.arc i hi (by omega)).right_mem ?_
    rw [heq]
    exact (sig.arc j (by omega) hj).right_mem
  obtain ⟨α, far⟩ := param_disk_cross_far_arcs_exist nearSub connNear
    (fun k hk0 hk1 => (sig.rim k hk0 hk1).1) zFar zInj
  exact ⟨σ, z, θ', α, ⟨strip, inner, outer, hθη, connK, startK, eK, sphereE, subK, etaNear, sig,
    far⟩⟩

/-- **Prop 5.5 ((D) for Cor II.3.1, exits through `γ` included).** -/
theorem param_disk_cross_D {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip F φ r₂ R₂ (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi))
    {Near : Set ℂ} (nearSub : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (near : ∀ w ∈ Near, F w 0 ≤ a)
    {Rf : ℝ} (farBound : ∀ w ∈ sphere (0:ℂ) 1, w ∉ Near → Rf ≤ ‖coordinateToEuclidean (F w)‖)
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi)) {K : Set ℂ}
    (connK : IsPreconnected K) (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K)
    (sphereE : e ∈ sphere (0:ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂})
    (etaNear : K ∩ sphere (0:ℂ) 1 ⊆ Near)
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂) (ha : a < 3 * ρ / 4)
    {i₂ i₃ kM kP : ℤ} {M : ℕ} (hM : 1 ≤ M) (low : 0 ≤ i₂) (gap₁ : i₂ + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ i₃) (high : i₃ ≤ (m₀:ℤ) - 1)
    {θp : ℝ} (hθp : θp ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    {p : ℂ} (πp : Path (φ (ρ, θp)) p) (diskπ : ∀ t, πp t ∈ ball (0:ℂ) 1)
    (outπ : ∀ t, t ≠ 0 → ρ < ‖spatialGraphProjection 0 1 (F (πp t))‖)
    {L : ℝ} (lengthπ : eVariationOn (fun t => coordinateToEuclidean (F (πp t))) univ ≤
      ENNReal.ofReal L) (shortπ : L < ((M:ℝ) - 1) * ρ)
    {q : ℂ} (sphereQ : q ∈ sphere (0:ℂ) 1) (ν : Path p q)
    (inDisk : ∀ t, ν t ∈ closedBall (0:ℂ) 1) :
    ENNReal.ofReal (min (((M:ℝ) - 1) * ρ - L)
        (min (Rf - ‖coordinateToEuclidean (F p)‖) (‖spatialGraphProjection 0 1 (F p)‖ - ρ))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  obtain ⟨σ, z, θ', α, H⟩ := param_disk_cross_setting_exists continuousF harmonic₁ strip nearSub
    connNear near hθη connK startK eK sphereE subK etaNear inner outer ha
  have pipos := Real.pi_pos
  have ρpos : 0 < ρ := by linarith [H.strip.pos]
  have hLR : i₂ < i₃ := by omega
  have hR0 : (0:ℤ) ≤ i₃ := by omega
  have hL1 : i₂ ≤ (m₀:ℤ) - 1 := by omega
  have M1 : (1:ℤ) ≤ M := by exact_mod_cast hM
  have θlo : 2 * Real.pi * i₂ + Real.pi ≤ θp := by
    have h : (i₂:ℝ) + 1 ≤ kM := by exact_mod_cast (show i₂ + 1 ≤ kM by omega)
    nlinarith [hθp.1]
  have θhi : θp ≤ 2 * Real.pi * i₃ - Real.pi := by
    have h : (kP:ℝ) + 1 ≤ i₃ := by exact_mod_cast (show kP + 1 ≤ i₃ by omega)
    nlinarith [hθp.2]
  have i₂R : (0:ℝ) ≤ i₂ := by exact_mod_cast low
  have i₃R : (i₃:ℝ) ≤ (m₀:ℝ) - 1 := by exact_mod_cast high
  have xdom : (ρ, θp) ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
    param_disk_cross_mem_box H.ρdom.1 H.ρdom.2 (by nlinarith) (by nlinarith)
  -- the two paths as functions on `ℝ`
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℂ, U = πp.extend := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℂ, V = ν.extend := ⟨_, rfl⟩
  have Ucont : Continuous U := by rw [hU]; exact πp.continuous_extend
  have Vcont : Continuous V := by rw [hV]; exact ν.continuous_extend
  have U0 : U 0 = φ (ρ, θp) := by rw [hU]; exact πp.extend_zero
  have U1 : U 1 = p := by rw [hU]; exact πp.extend_one
  have V0 : V 0 = p := by rw [hV]; exact ν.extend_zero
  have V1 : V 1 = q := by rw [hV]; exact ν.extend_one
  have Uval : ∀ t (ht : t ∈ Icc (0:ℝ) 1), U t = πp ⟨t, ht⟩ := by
    intro t ht
    rw [hU]
    exact πp.extend_extends' ⟨t, ht⟩
  have Vval : ∀ t (ht : t ∈ Icc (0:ℝ) 1), V t = ν ⟨t, ht⟩ := by
    intro t ht
    rw [hV]
    exact ν.extend_extends' ⟨t, ht⟩
  have LU : eVariationOn (fun t => coordinateToEuclidean (F (πp t))) univ =
      eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 1) := by
    rw [hU]
    exact param_disk_cross_path_eVariationOn πp (fun w => coordinateToEuclidean (F w))
  have LV : eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ =
      eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 1) := by
    rw [hV]
    exact param_disk_cross_path_eVariationOn ν (fun w => coordinateToEuclidean (F w))
  have lengthU : eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 1) ≤
      ENNReal.ofReal L := by
    rw [← LU]
    exact lengthπ
  -- a negative `L` makes `π_p` constant in `F`, so the third term vanishes
  by_cases hL : L < 0
  · have zeroVar : eVariationOn (fun t => coordinateToEuclidean (F (πp t))) univ = 0 :=
      le_antisymm (lengthπ.trans (by rw [ENNReal.ofReal_of_nonpos hL.le])) zero_le
    have ed := eVariationOn.edist_le (fun t => coordinateToEuclidean (F (πp t)))
      (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))
    rw [zeroVar, Path.source, Path.target, edist_dist, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at ed
    have rad := param_disk_cross_radius_sub_le_dist (F (φ (ρ, θp))) (F p)
    rw [param_disk_minp_strip_radius H.strip xdom] at rad
    have third : ‖spatialGraphProjection 0 1 (F p)‖ - ρ ≤ 0 := by
      linarith [neg_abs_le (ρ - ‖spatialGraphProjection 0 1 (F p)‖)]
    rw [ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans ((min_le_right _ _).trans third))]
    exact zero_le
  push Not at hL
  -- the concatenation `Ψ = π_p * ν` on `[0, 2]`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℂ, Ψ = fun t => if t ≤ 1 then U t else V (t - 1) := ⟨_, rfl⟩
  have Ψcont : Continuous Ψ := by
    rw [hΨ]
    exact Continuous.if_le (f := fun t : ℝ => t) (g := fun _ : ℝ => (1:ℝ)) (f' := U)
      (g' := fun t => V (t - 1)) Ucont (Vcont.comp (continuous_sub_right 1)) continuous_id
      continuous_const (fun t ht => by
        have ht' : t = 1 := ht
        rw [ht', U1, sub_self, V0])
  have ΨU : ∀ t, t ≤ 1 → Ψ t = U t := by
    intro t ht
    rw [hΨ]
    simp [ht]
  have ΨV : ∀ t, 1 ≤ t → Ψ t = V (t - 1) := by
    intro t ht
    rcases ht.eq_or_lt with h | h
    · rw [← h, ΨU 1 le_rfl, U1, sub_self, V0]
    · rw [hΨ]
      simp [not_le.mpr h]
  have Ψ0 : Ψ 0 = φ (ρ, θp) := by rw [ΨU 0 zero_le_one, U0]
  have Ψ2 : Ψ 2 = q := by rw [ΨV 2 (by norm_num), show (2:ℝ) - 1 = 1 by norm_num, V1]
  have Ψmaps : MapsTo Ψ (Icc 0 2) (closedBall (0:ℂ) 1) := by
    intro t ht
    by_cases h : t ≤ 1
    · rw [ΨU t h, Uval t ⟨ht.1, h⟩]
      exact ball_subset_closedBall (diskπ _)
    · push Not at h
      have hI : t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [ΨV t h.le, Vval (t - 1) hI]
      exact inDisk _
  -- `Ψ` starts into `Σ(i₂, i₃)`
  obtain ⟨ε, hε, hεπ, hεin, hεout⟩ := H.epsilon
  obtain ⟨box, -, -, outerIn⟩ :=
    param_disk_cross_region_sides H low hLR high θlo θhi hε hεπ hεin hεout
  have center : (ρ, θp) ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θp - ε) (θp + ε) :=
    param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith)
  have centerDom := box (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self center)
  have nbhd : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θp - ε) (θp + ε)) ∈ 𝓝 (φ (ρ, θp)) :=
    H.strip.isOpenAt (ρ, θp) centerDom _ ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds center)
  have ev : Ψ ⁻¹' (φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θp - ε) (θp + ε))) ∈ 𝓝 (0:ℝ) :=
    Ψcont.continuousAt.preimage_mem_nhds (by rw [Ψ0]; exact nbhd)
  obtain ⟨δ₀, δ₀pos, hδ₀⟩ := Metric.mem_nhds_iff.mp ev
  obtain ⟨δ, δpos, δhalf, δδ₀⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < δ₀ :=
    ⟨min (δ₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have loopIn := param_disk_cross_loop_jordan H low hLR high
  have early : ∀ t ∈ Ioc 0 δ,
      Ψ t ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α i₂ i₃) := by
    intro t ht
    have t1 : t ≤ 1 := by linarith [ht.2]
    have hI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, t1⟩
    obtain ⟨x', hx', hx'eq⟩ := hδ₀ (mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]))
    have radius : ρ < ‖spatialGraphProjection 0 1 (F (Ψ t))‖ := by
      rw [ΨU t t1, Uval t hI]
      exact outπ _ (by
        intro h
        have h' : t = 0 := congrArg Subtype.val h
        linarith [ht.1])
    have x'dom := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      (box (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hx'))
    rw [← hx'eq, param_disk_minp_strip_radius H.strip x'dom] at radius
    rw [← hx'eq]
    exact outerIn (mem_image_of_mem φ ⟨⟨radius, hx'.1.2⟩, hx'.2⟩)
  -- the first return to `λ_{i₂ i₃}` after time `δ`
  have loopClosed : IsClosed (param_disk_cross_loop φ ρ σ θ' α i₂ i₃) :=
    param_disk_minp_isClosed loopIn
  have δ2 : δ ≤ 2 := by linarith
  have Hclosed : IsClosed (Icc δ 2 ∩ Ψ ⁻¹' param_disk_cross_loop φ ρ σ θ' α i₂ i₃) :=
    isClosed_Icc.inter (loopClosed.preimage Ψcont)
  have Hbdd : BddBelow (Icc δ 2 ∩ Ψ ⁻¹' param_disk_cross_loop φ ρ σ θ' α i₂ i₃) :=
    ⟨δ, fun t ht => ht.1.1⟩
  have Hne : (Icc δ 2 ∩ Ψ ⁻¹' param_disk_cross_loop φ ρ σ θ' α i₂ i₃).Nonempty := by
    by_contra hempty
    have off : Disjoint (Ψ '' Icc δ 2) (param_disk_cross_loop φ ρ σ θ' α i₂ i₃) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hl
      exact hempty ⟨t, ht, hl⟩
    have sub := param_disk_minp_subset_inside (isPreconnected_Icc.image Ψ Ψcont.continuousOn) off
      (mem_image_of_mem Ψ (left_mem_Icc.mpr δ2)) (early δ ⟨δpos, le_rfl⟩)
    have qIn := sub (mem_image_of_mem Ψ (right_mem_Icc.mpr δ2))
    rw [Ψ2] at qIn
    have h1 := mem_ball_zero_iff.mp
      (param_disk_minp_inside_subset_ball (param_disk_cross_loop_subset H low hLR high) qIn)
    rw [mem_sphere_zero_iff_norm.mp sphereQ] at h1
    exact lt_irrefl _ h1
  have Tmem := Hclosed.csInf_mem Hne Hbdd
  obtain ⟨Tst, hTst⟩ : ∃ T : ℝ, T = sInf (Icc δ 2 ∩ Ψ ⁻¹' param_disk_cross_loop φ ρ σ θ' α i₂ i₃) :=
    ⟨_, rfl⟩
  rw [← hTst] at Tmem
  have Tle : ∀ s ∈ Icc δ 2, Ψ s ∈ param_disk_cross_loop φ ρ σ θ' α i₂ i₃ → Tst ≤ s := by
    intro s hs hl
    rw [hTst]
    exact csInf_le Hbdd ⟨hs, hl⟩
  have Tgtδ : δ < Tst := by
    rcases Tmem.1.1.eq_or_lt with h | h
    · exfalso
      have hl := Tmem.2
      rw [← h] at hl
      exact param_disk_minp_inside_not_mem (early δ ⟨δpos, le_rfl⟩) hl
    · exact h
  have Tpos : 0 < Tst := δpos.trans Tgtδ
  have T2 : Tst ≤ 2 := Tmem.1.2
  have Ψin : ∀ t ∈ Ioo 0 Tst,
      Ψ t ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α i₂ i₃) := by
    intro t ht
    by_cases htδ : t ≤ δ
    · exact early t ⟨ht.1, htδ⟩
    · push Not at htδ
      have off : Disjoint (Ψ '' Icc δ t) (param_disk_cross_loop φ ρ σ θ' α i₂ i₃) := by
        rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ hl
        have := Tle s ⟨hs.1, by linarith [hs.2, ht.2]⟩ hl
        linarith [hs.2, ht.2]
      exact param_disk_minp_subset_inside (isPreconnected_Icc.image Ψ Ψcont.continuousOn) off
        (mem_image_of_mem Ψ (left_mem_Icc.mpr htδ.le)) (early δ ⟨δpos, le_rfl⟩)
        (mem_image_of_mem Ψ (right_mem_Icc.mpr htδ.le))
  have ΨmapsT : MapsTo Ψ (Icc 0 Tst) (closedBall (0:ℂ) 1) :=
    Ψmaps.mono_left (Icc_subset_Icc le_rfl T2)
  -- before time `1` the path is on `π_p`: in the open disk with `|Π| > ρ`
  have onπ : Tst ≤ 1 → Ψ Tst ∈ ball (0:ℂ) 1 ∧ ρ < ‖spatialGraphProjection 0 1 (F (Ψ Tst))‖ := by
    intro hle
    have hI : Tst ∈ Icc (0:ℝ) 1 := ⟨Tpos.le, hle⟩
    rw [ΨU Tst hle, Uval Tst hI]
    exact ⟨diskπ _, outπ _ (by
      intro h
      have h' : Tst = 0 := congrArg Subtype.val h
      linarith)⟩
  have sI : 1 < Tst → Tst - 1 ∈ Icc (0:ℝ) 1 := fun h => ⟨by linarith, by linarith⟩
  have hvV : 1 < Tst → V (Tst - 1) = Ψ Tst := fun h => (ΨV Tst h.le).symm
  -- the three exits
  have zNear : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → z k ∉ Near := fun k hk0 hk1 hz =>
    H.not_mem_sigma_of_low hk0 hk1 ((near _ hz).trans ha.le) (H.sigma.arc k hk0 hk1).right_mem
  have exitFar : Ψ Tst ∈ sphere (0:ℂ) 1 → Ψ Tst ∉ Near →
      ENNReal.ofReal (min (((M:ℝ) - 1) * ρ - L)
        (min (Rf - ‖coordinateToEuclidean (F p)‖) (‖spatialGraphProjection 0 1 (F p)‖ - ρ))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
    intro hS hN
    have T1 : 1 < Tst := by
      by_contra hle
      push Not at hle
      have h1 := mem_ball_zero_iff.mp (onπ hle).1
      rw [mem_sphere_zero_iff_norm.mp hS] at h1
      exact lt_irrefl _ h1
    have bound := param_disk_cross_ofReal_le_eVariationOn
      (fun t => coordinateToEuclidean (F (V t))) (left_mem_Icc.mpr zero_le_one) (sI T1)
      (d := Rf - ‖coordinateToEuclidean (F p)‖) (by
        show Rf - ‖coordinateToEuclidean (F p)‖ ≤
          dist (coordinateToEuclidean (F (V 0))) (coordinateToEuclidean (F (V (Tst - 1))))
        have h1 := farBound _ hS hN
        have h2 := param_disk_cross_norm_sub_le_dist (F (V 0)) (F (V (Tst - 1)))
        rw [V0, hvV T1] at h2
        rw [V0, hvV T1]
        linarith [neg_abs_le (‖coordinateToEuclidean (F p)‖ -
          ‖coordinateToEuclidean (F (Ψ Tst))‖)])
    rw [LV]
    exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _))).trans bound
  have exitγ : ‖spatialGraphProjection 0 1 (F (Ψ Tst))‖ = ρ →
      ENNReal.ofReal (min (((M:ℝ) - 1) * ρ - L)
        (min (Rf - ‖coordinateToEuclidean (F p)‖) (‖spatialGraphProjection 0 1 (F p)‖ - ρ))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
    intro hrad
    have T1 : 1 < Tst := by
      by_contra hle
      push Not at hle
      have h1 := (onπ hle).2
      rw [hrad] at h1
      exact lt_irrefl _ h1
    have bound := param_disk_cross_ofReal_le_eVariationOn
      (fun t => coordinateToEuclidean (F (V t))) (left_mem_Icc.mpr zero_le_one) (sI T1)
      (d := ‖spatialGraphProjection 0 1 (F p)‖ - ρ) (by
        show ‖spatialGraphProjection 0 1 (F p)‖ - ρ ≤
          dist (coordinateToEuclidean (F (V 0))) (coordinateToEuclidean (F (V (Tst - 1))))
        have h2 := param_disk_cross_radius_sub_le_dist (F (V 0)) (F (V (Tst - 1)))
        rw [V0, hvV T1, hrad] at h2
        rw [V0, hvV T1]
        linarith [le_abs_self (‖spatialGraphProjection 0 1 (F p)‖ - ρ)])
    rw [LV]
    exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))).trans bound
  have exitσ : Ψ Tst ∈ (σ i₂ \ {z i₂}) ∪ (σ i₃ \ {z i₃}) →
      ENNReal.ofReal (min (((M:ℝ) - 1) * ρ - L)
        (min (Rf - ‖coordinateToEuclidean (F p)‖) (‖spatialGraphProjection 0 1 (F p)‖ - ρ))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
    intro hfin
    have count := param_disk_cross_counting H hM low gap₁ order gap₂ high hθp Tpos
      Ψcont.continuousOn ΨmapsT Ψ0 Ψin hfin
    have posM : 0 < ((M:ℝ) - 1) * ρ := by linarith
    by_cases hle : Tst ≤ 1
    · exfalso
      have e1 : eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 0 Tst) =
          eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 Tst) :=
        param_disk_cross_eVariationOn_congr (fun t ht => by rw [ΨU t (ht.2.trans hle)])
      have e2 : eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 Tst) ≤
          eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 1) :=
        eVariationOn.mono _ (Icc_subset_Icc_right hle)
      have lt : ENNReal.ofReal L < ENNReal.ofReal (((M:ℝ) - 1) * ρ) :=
        (ENNReal.ofReal_lt_ofReal_iff posM).mpr shortπ
      exact absurd (count.trans (e1.le.trans (e2.trans lengthU))) (not_le.mpr lt)
    · push Not at hle
      have split := param_disk_cross_eVariationOn_split
        (fun t => coordinateToEuclidean (F (Ψ t))) zero_le_one hle.le
      have p1 : eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 0 1) =
          eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 1) :=
        param_disk_cross_eVariationOn_congr (fun t ht => by rw [ΨU t ht.2])
      have c1 : eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 1 Tst) =
          eVariationOn (fun t => coordinateToEuclidean (F (V (t - 1)))) (Icc 1 Tst) :=
        param_disk_cross_eVariationOn_congr (fun t ht => by rw [ΨV t ht.1])
      have sh := param_disk_cross_eVariationOn_shift (fun t => coordinateToEuclidean (F (V t)))
        1 1 Tst
      rw [sub_self] at sh
      have p2 : eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 1 Tst) =
          eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 (Tst - 1)) :=
        c1.trans sh
      have p3 : eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 (Tst - 1)) ≤
          eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 1) :=
        eVariationOn.mono _ (Icc_subset_Icc_right (by linarith))
      have chain : ENNReal.ofReal (((M:ℝ) - 1) * ρ) ≤
          ENNReal.ofReal L + eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 1) :=
        calc ENNReal.ofReal (((M:ℝ) - 1) * ρ)
            ≤ eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 0 Tst) := count
          _ = eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 0 1) +
              eVariationOn (fun t => coordinateToEuclidean (F (Ψ t))) (Icc 1 Tst) := split.symm
          _ = eVariationOn (fun t => coordinateToEuclidean (F (U t))) (Icc 0 1) +
              eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 (Tst - 1)) := by
              rw [p1, p2]
          _ ≤ ENNReal.ofReal L +
              eVariationOn (fun t => coordinateToEuclidean (F (V t))) (Icc 0 1) :=
              add_le_add lengthU p3
      rw [LV]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        (param_disk_cross_ofReal_sub_le hL chain)
  -- `Ψ Tst` lies on `λ_{i₂ i₃}`: sort the three exits
  by_cases hfar : Ψ Tst ∈ sphere (0:ℂ) 1 ∧ Ψ Tst ∉ Near
  · exact exitFar hfar.1 hfar.2
  · rcases param_disk_cross_mem_loop.mp Tmem.2 with hσ | ⟨x, ⟨hx1, hx2⟩, hxeq⟩ | hσ | hα
    · refine exitσ (Or.inl ⟨hσ, fun hz => hfar ⟨?_, ?_⟩⟩)
      · rw [mem_singleton_iff.mp hz]
        exact (H.sigma.rim i₂ low hL1).1
      · rw [mem_singleton_iff.mp hz]
        exact zNear i₂ low hL1
    · refine exitγ ?_
      have hxdom : x ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
        ⟨by rw [mem_singleton_iff.mp hx1]; exact H.ρdom,
          (H.thetaDom low hL1).1.trans hx2.1, hx2.2.trans (H.thetaDom hR0 high).2⟩
      rw [← hxeq, param_disk_minp_strip_radius H.strip hxdom, mem_singleton_iff.mp hx1]
    · refine exitσ (Or.inr ⟨hσ, fun hz => hfar ⟨?_, ?_⟩⟩)
      · rw [mem_singleton_iff.mp hz]
        exact (H.sigma.rim i₃ hR0 high).1
      · rw [mem_singleton_iff.mp hz]
        exact zNear i₃ hR0 high
    · exact absurd ⟨H.far.onCircle i₂ i₃ low hLR high hα,
        fun hn => Set.disjoint_left.mp (H.far.awayNear i₂ i₃ low hLR high) hα hn⟩ hfar

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_setting_exists
#print axioms TwoAxisHelicoid.param_disk_cross_D
