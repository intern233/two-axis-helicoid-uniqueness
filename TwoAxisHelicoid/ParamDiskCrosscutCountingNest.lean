import TwoAxisHelicoid.ParamDiskCrosscutCountingRegions

/-!
# Cor II.3.1: nested crosscuts and the corrected (II.3.6) (Prop 5.4)

Prop 5.4 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §5. As printed, CM's
(II.3.6) (CM I l. 1457–1464) is false: `γ ∖ γ_j ⊆ ∂Σ(i_j, i_{j+1})` touches `γ_j`. The correct
statement bounds the length of paths that start on `γ_j`, run inside `Σ(i_j, i_{j+1})` and end on
`σ'_{i_j} ∪ σ'_{i_{j+1}} ∪ α`.

* `param_disk_cross_visits_at` (T12 (b), predicate form): visit counting for a path on `[T₀, T₁]`.
* `param_disk_cross_starts_inside`: a path starting at `φ (ρ, θx)` into `Σ(a, b)` immediately
  enters every `Σ(a', b')` whose angular range contains `θx` with margin `π` (5.3 (b) twice).
* `param_disk_cross_nest`: a path inside `Σ(big)` going from `Σ(a', b')` to its outside meets the
  part of `κ_{a'b'}` not on `∂Σ(big)` (T10).
* `param_disk_cross_counting` (Prop 5.4, σ end): with CM's (II.3.4)
  (`iL + M ≤ kM ≤ kP`, `kP + M ≤ iR`), a path from `γ_j = φ ({ρ} × [2π kM, 2π kP])` through
  `Σ(iL, iR)` to `σ iL ∖ {z iL}` or `σ iR ∖ {z iR}` visits at least `M` different arcs `σ k`, so
  its length is at least `(M - 1) ρ` by (II.3.3).
* `param_disk_cross_II36` (the corrected (II.3.6)): ending anywhere on `σ iL ∪ σ iR ∪ α iL iR`, the
  length is at least `min ((M - 1) ρ, R_f - ‖F x‖)`, where `R_f ≤ ‖F‖` on `S¹ ∖ Near`.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Visit counting, predicate form -/

/-- **T12 (b), predicate form.** If `P i (time i)` holds with `time i ∈ [T₀, T₁]` for `i ∈ s`, and
every piece `[a, b] ⊆ [T₀, T₁]` with `P i a`, `P j b`, `i ≠ j` has variation `≥ d`, then
`card s * d ≤ var f [T₀, T₁] + d`. -/
theorem param_disk_cross_visits_at {E : Type*} [PseudoMetricSpace E] (f : ℝ → E) {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ → Prop) (time : ι → ℝ) {d : ENNReal} {T₀ T₁ : ℝ} (s : Finset ι)
    (visit : ∀ i ∈ s, time i ∈ Icc T₀ T₁ ∧ P i (time i))
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b : ℝ, T₀ ≤ a → a ≤ b → b ≤ T₁ → P i a → P j b →
      d ≤ eVariationOn f (Icc a b)) :
    (s.card : ENNReal) * d ≤ eVariationOn f (Icc T₀ T₁) + d := by
  have key : ∀ s' : Finset ι, s' ⊆ s → ∀ T : ℝ, T ≤ T₁ → (∀ i ∈ s', time i ≤ T) →
      (s'.card : ENNReal) * d ≤ eVariationOn f (Icc T₀ T) + d := by
    intro s'
    refine Finset.induction_on_max_value (motive := fun s' : Finset ι => s' ⊆ s → ∀ T : ℝ,
      T ≤ T₁ → (∀ i ∈ s', time i ≤ T) →
        (s'.card : ENNReal) * d ≤ eVariationOn f (Icc T₀ T) + d) time s' ?_ ?_
    · intro _ T _ _
      simp
    · intro a s' notMem maxa ih sub T hT hle
      have aS : a ∈ s := sub (Finset.mem_insert_self a s')
      have sub' : s' ⊆ s := (Finset.subset_insert a s').trans sub
      have aT : time a ≤ T := hle a (Finset.mem_insert_self a s')
      rw [Finset.card_insert_of_notMem notMem]
      rcases s'.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨b, hb, bmax⟩ := s'.exists_max_image time hne
        have bS : b ∈ s := sub' hb
        have ba : time b ≤ time a := maxa b hb
        have ih' := ih sub' (time b) (ba.trans (aT.trans hT)) bmax
        have hab : b ≠ a := fun h => notMem (h ▸ hb)
        have sepba := sep b bS a aS hab (time b) (time a) (visit b bS).1.1 ba (visit a aS).1.2
          (visit b bS).2 (visit a aS).2
        have split := param_disk_cross_eVariationOn_split f (visit b bS).1.1 ba
        have mono := eVariationOn.mono f (Icc_subset_Icc_right aT : Icc T₀ (time a) ⊆ Icc T₀ T)
        calc ((s'.card + 1 : ℕ) : ENNReal) * d = (s'.card : ENNReal) * d + d := by
              push_cast; ring
          _ ≤ (eVariationOn f (Icc T₀ (time b)) + d) + d := by gcongr
          _ ≤ (eVariationOn f (Icc T₀ (time b)) + eVariationOn f (Icc (time b) (time a))) + d := by
              gcongr
          _ = eVariationOn f (Icc T₀ (time a)) + d := by rw [split]
          _ ≤ eVariationOn f (Icc T₀ T) + d := by gcongr
  exact key s subset_rfl T₁ le_rfl (fun i hi => (visit i hi).1.2)

variable {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} {θη : ℝ} {K Near : Set ℂ}
  {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α : ℤ → ℤ → Set ℂ}

/-- An admissible box size for Prop 5.3 (b). -/
theorem param_disk_cross_setting.epsilon
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧ ε < ρ - r₂ ∧ ε < R₂ - ρ := by
  have hρ := H.inner
  have hR := H.outer
  have r₂pos := H.strip.pos
  have pipos := Real.pi_pos
  exact ⟨min (Real.pi / 4) (min ((ρ - r₂) / 2) ((R₂ - ρ) / 2)),
    lt_min (by linarith) (lt_min (by linarith) (by linarith)),
    lt_of_le_of_lt (min_le_left _ _) (by linarith),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)⟩

/-! ### Entering the nested regions -/

/-- A path that starts at `φ (ρ, θx)` and runs inside `Σ(a, b)` enters `Σ(a', b')` at once, when
both angular ranges contain `θx` with margin `π`. -/
theorem param_disk_cross_starts_inside
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b a' b' : ℤ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) (ha' : 0 ≤ a') (hab' : a' < b')
    (hb' : b' ≤ (m₀:ℤ) - 1) {θx : ℝ} (h₁ : 2 * Real.pi * a + Real.pi ≤ θx)
    (h₂ : θx ≤ 2 * Real.pi * b - Real.pi) (h₁' : 2 * Real.pi * a' + Real.pi ≤ θx)
    (h₂' : θx ≤ 2 * Real.pi * b' - Real.pi) {u : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (cont : ContinuousOn u (Icc 0 T)) (start : u 0 = φ (ρ, θx))
    (inside : ∀ t ∈ Ioo 0 T, u t ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α a b)) :
    ∃ t₀ ∈ Ioo 0 T, u t₀ ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α a' b') := by
  obtain ⟨ε, hε, hεπ, hεin, hεout⟩ := H.epsilon
  obtain ⟨box, crossing, innerOut, -⟩ :=
    param_disk_cross_region_sides H ha hab hb h₁ h₂ hε hεπ hεin hεout
  obtain ⟨-, -, -, outerIn⟩ := param_disk_cross_region_sides H ha' hab' hb' h₁' h₂' hε hεπ hεin hεout
  have center : (ρ, θx) ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θx - ε) (θx + ε) :=
    param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith)
  have centerDom := box (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self center)
  have nbhd : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θx - ε) (θx + ε)) ∈ 𝓝 (φ (ρ, θx)) :=
    H.strip.isOpenAt (ρ, θx) centerDom _ ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds center)
  have ev : u ⁻¹' (φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θx - ε) (θx + ε))) ∈ 𝓝[Icc 0 T] 0 :=
    (cont 0 (left_mem_Icc.mpr hT.le)).tendsto (by rw [start]; exact nbhd)
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ev
  obtain ⟨t₀, t₀pos, t₀T, t₀δ⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < T ∧ t₀ < δ :=
    ⟨min (δ / 2) (T / 2), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hu : u t₀ ∈ φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θx - ε) (θx + ε)) :=
    hδ ⟨mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos t₀pos]; exact t₀δ),
      ⟨t₀pos.le, t₀T.le⟩⟩
  obtain ⟨x', hx', hx'eq⟩ := hu
  refine ⟨t₀, ⟨t₀pos, t₀T⟩, ?_⟩
  have uin := inside t₀ ⟨t₀pos, t₀T⟩
  rw [← hx'eq] at uin ⊢
  rcases lt_trichotomy x'.1 ρ with hlt | heq | hgt
  · exact absurd (innerOut (mem_image_of_mem φ ⟨⟨hx'.1.1, hlt⟩, hx'.2⟩))
      (Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside _) uin)
  · exact absurd ((crossing x' hx').mpr heq) (param_disk_minp_inside_not_mem uin)
  · exact outerIn (mem_image_of_mem φ ⟨⟨hgt, hx'.1.2⟩, hx'.2⟩)

/-- **The nesting step (T10).** If a path stays inside `big` on `(0, T)`, is inside `Σ(a, b)` at
`t₀ ∈ (0, T)` and outside it at `T`, it meets `target` at some time in `(0, T)`, as soon as the
crosscut `κ_{ab}` lies in `big ∪ target`. -/
theorem param_disk_cross_nest
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ (m₀:ℤ) - 1) {big target : Set ℂ}
    (rest : param_disk_cross_kappa φ ρ σ θ' a b ⊆ big ∪ target)
    {u : ℝ → ℂ} {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (cont : ContinuousOn u (Icc 0 T))
    (inDisk : MapsTo u (Icc 0 T) (closedBall (0:ℂ) 1))
    (startIn : u t₀ ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α a b))
    (finishOut : u T ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b))
    (inside : ∀ t ∈ Ioo 0 T, u t ∈ param_disk_minp_inside big) :
    ∃ t ∈ Ioo 0 T, u t ∈ target := by
  have arcκ := param_disk_cross_kappa_arc H ha hab hb
  have sub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc ht₀.1.le le_rfl
  obtain ⟨τ, hτ, hκ⟩ := param_disk_cross_exit (κ := param_disk_cross_kappa φ ρ σ θ' a b)
    (α := α a b) arcκ.isClosed arcκ.left_mem arcκ.right_mem (H.far.onCircle a b ha hab hb)
    (H.far.relOpen a b ha hab hb) (param_disk_cross_loop_jordan H ha hab hb)
    (param_disk_cross_loop_subset H ha hab hb) ht₀.2.le (cont.mono sub) (inDisk.mono_left sub)
    startIn finishOut
  have τT : τ ≠ T := by
    rintro rfl
    exact param_disk_minp_outside_not_mem finishOut (Or.inl hκ)
  have hτ' : τ ∈ Ioo 0 T := ⟨lt_of_lt_of_le ht₀.1 hτ.1, lt_of_le_of_ne hτ.2 τT⟩
  rcases rest hκ with hbig | htarget
  · exact absurd hbig (param_disk_minp_inside_not_mem (inside τ hτ'))
  · exact ⟨τ, hτ', htarget⟩

/-! ### Prop 5.3 (d): disjoint regions -/

/-- **Prop 5.3 (d)** ((II.3.5) in the form used at CM I l. 1469–1470): for `a < b ≤ c < d`, the
regions `Σ(a, b)` and `Σ(c, d)` are disjoint. -/
theorem param_disk_cross_region_disjoint
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {a b c d : ℤ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ (m₀:ℤ) - 1) :
    Disjoint (param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α a b))
      (param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α c d)) := by
  have pipos := Real.pi_pos
  have hb : b ≤ (m₀:ℤ) - 1 := by omega
  have hc0 : (0:ℤ) ≤ c := by omega
  have ha1 : a ≤ (m₀:ℤ) - 1 := by omega
  have hb0 : (0:ℤ) ≤ b := by omega
  have hc1 : c ≤ (m₀:ℤ) - 1 := by omega
  have curveCD := param_disk_cross_loop_jordan H hc0 hcd hd
  have subCD := param_disk_cross_loop_subset H hc0 hcd hd
  have bc : θ' b ≤ θ' c := by
    rcases hbc.lt_or_eq with h | h
    · linarith [H.thetaLt hb0 h hc1]
    · rw [h]
  have cd : θ' c ≤ θ' d := by linarith [H.thetaLt hc0 hcd hd]
  have db := H.thetaDom hb0 hb
  have da := H.thetaDom ha ha1
  have sphereOff : ∀ w ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α c d),
      w ∉ sphere (0:ℂ) 1 := by
    intro w hin hS
    have h1 := mem_ball_zero_iff.mp (param_disk_minp_inside_subset_ball subCD hin)
    rw [mem_sphere_zero_iff_norm.mp hS] at h1
    exact lt_irrefl _ h1
  -- `Σ(c, d)` misses `λ_{ab}`
  have off : Disjoint (param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α c d))
      (param_disk_cross_loop φ ρ σ θ' α a b) := by
    rw [Set.disjoint_left]
    intro w hin hw
    have notOut : w ∉ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α c d) :=
      Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside _) hin
    have notOn := param_disk_minp_inside_not_mem hin
    rcases param_disk_cross_mem_loop.mp hw with h | ⟨x, ⟨hx1, hx2⟩, rfl⟩ | h | h
    · have wz : w ≠ z a := fun heq => sphereOff w hin (heq ▸ (H.sigma.rim a ha ha1).1)
      exact notOut (param_disk_cross_region_others H hc0 hcd hd ha ha1 (Or.inl (by omega))
        ⟨h, wz⟩)
    · have xeq : x = (ρ, x.2) := Prod.ext (mem_singleton_iff.mp hx1) rfl
      have x2dom : x.2 ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
        ⟨da.1.trans hx2.1, hx2.2.trans db.2⟩
      rcases (hx2.2.trans bc).lt_or_eq with hlt | heq
      · refine notOut ?_
        rw [xeq]
        refine param_disk_cross_circle_outside H hc0 hcd hd (θe := -Real.pi) x2dom
          ⟨le_rfl, by linarith [x2dom.1, x2dom.2]⟩ (by rw [Real.cos_neg, Real.cos_pi]) ?_
        rw [Set.disjoint_left]
        intro s hs hs'
        rw [uIcc_of_ge x2dom.1] at hs
        linarith [hs.2, hs'.1]
      · refine notOn ?_
        rw [xeq, heq]
        exact param_disk_cross_mem_loop.mpr (Or.inr (Or.inl
          ⟨(ρ, θ' c), ⟨mem_singleton ρ, le_rfl, cd⟩, rfl⟩))
    · rcases hbc.lt_or_eq with hlt | heq
      · have wz : w ≠ z b := fun hz => sphereOff w hin (hz ▸ (H.sigma.rim b hb0 hb).1)
        exact notOut (param_disk_cross_region_others H hc0 hcd hd hb0 hb (Or.inl hlt) ⟨h, wz⟩)
      · refine notOn (param_disk_cross_mem_loop.mpr (Or.inl ?_))
        rw [← heq]
        exact h
    · exact sphereOff w hin (H.far.onCircle a b ha hab hb h)
  -- one point of `Σ(c, d)` lies outside `λ_{ab}`
  obtain ⟨ε, hε, hεπ, hεin, hεout⟩ := H.epsilon
  have cR : (c:ℝ) + 1 ≤ d := by exact_mod_cast (show c + 1 ≤ d by omega)
  have bR : (b:ℝ) ≤ c := by exact_mod_cast hbc
  have aR : (a:ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  have dR : (d:ℝ) ≤ (m₀:ℝ) - 1 := by exact_mod_cast hd
  have c0R : (0:ℝ) ≤ c := by exact_mod_cast hc0
  obtain ⟨-, -, -, outerIn⟩ := param_disk_cross_region_sides H hc0 hcd hd
    (θ := 2 * Real.pi * c + Real.pi) le_rfl (by nlinarith) hε hεπ hεin hεout
  have pIn : φ (ρ + ε / 2, 2 * Real.pi * c + Real.pi) ∈
      param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α c d) :=
    outerIn (mem_image_of_mem φ
      (param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith)))
  have tb := H.thetaBounds hb0 hb
  have θdom : 2 * Real.pi * c + Real.pi ∈ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
    ⟨by nlinarith, by nlinarith⟩
  have pOut : φ (ρ + ε / 2, 2 * Real.pi * c + Real.pi) ∈
      param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α a b) := by
    refine param_disk_cross_radial_outside H ha hab hb ⟨by linarith [H.ρdom.1], by linarith⟩ θdom ?_
    intro s hs
    have sdom : (s, 2 * Real.pi * c + Real.pi) ∈
        Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀:ℝ) - 1) * Real.pi) :=
      ⟨⟨hs.1, by linarith [hs.2]⟩, θdom⟩
    refine param_disk_cross_off_loop H ha hab hb sdom (fun _ hmem => ?_) ?_ ?_
    · have h2 : (2 * Real.pi * c + Real.pi) ≤ θ' b := hmem.2
      nlinarith [tb.2.1]
    · refine H.not_mem_sigma_of_angle ha ha1 sdom ?_
      show Real.pi / 2 ≤ |2 * Real.pi * c + Real.pi - 2 * Real.pi * a|
      rw [abs_of_pos (by nlinarith)]
      nlinarith
    · refine H.not_mem_sigma_of_angle hb0 hb sdom ?_
      show Real.pi / 2 ≤ |2 * Real.pi * c + Real.pi - 2 * Real.pi * b|
      rw [abs_of_pos (by nlinarith)]
      nlinarith
  have allOut := param_disk_minp_subset_outside
    (param_disk_minp_inside_isConnected curveCD).isPreconnected off pIn pOut
  exact (param_disk_minp_disjoint_inside_outside _).mono_right allOut

/-! ### Prop 5.4 -/

/-- **Prop 5.4, σ end (the counting).** Let `iL + M ≤ kM ≤ kP` and `kP + M ≤ iR` (CM's (II.3.4)),
`θx ∈ [2π kM, 2π kP]`, and let `u` run from `φ (ρ, θx)` inside `Σ(iL, iR)` on `(0, T)` to a
point of `σ iL ∖ {z iL}` or of `σ iR ∖ {z iR}`. Then its length is at least `(M - 1) ρ`. -/
theorem param_disk_cross_counting
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {iL iR kM kP : ℤ}
    {M : ℕ} (hM : 1 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM) (order : kM ≤ kP)
    (gap₂ : kP + M ≤ iR) (high : iR ≤ (m₀:ℤ) - 1)
    {θx : ℝ} (hθx : θx ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    {u : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (cont : ContinuousOn u (Icc 0 T))
    (inDisk : MapsTo u (Icc 0 T) (closedBall (0:ℂ) 1)) (start : u 0 = φ (ρ, θx))
    (inside : ∀ t ∈ Ioo 0 T,
      u t ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (finish : u T ∈ (σ iL \ {z iL}) ∪ (σ iR \ {z iR})) :
    ENNReal.ofReal (((M:ℝ) - 1) * ρ) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (u t))) (Icc 0 T) := by
  have pipos := Real.pi_pos
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have M1 : (1:ℤ) ≤ M := by exact_mod_cast hM
  have hLR : iL < iR := by omega
  have hR0 : (0:ℤ) ≤ iR := by omega
  have θlo : 2 * Real.pi * iL + Real.pi ≤ θx := by
    have h : (iL:ℝ) + 1 ≤ kM := by exact_mod_cast (show iL + 1 ≤ kM by omega)
    nlinarith [hθx.1]
  have θhi : θx ≤ 2 * Real.pi * iR - Real.pi := by
    have h : (kP:ℝ) + 1 ≤ iR := by exact_mod_cast (show kP + 1 ≤ iR by omega)
    nlinarith [hθx.2]
  have sepAt : ∀ i j : ℤ, 0 ≤ i → i ≤ (m₀:ℤ) - 1 → 0 ≤ j → j ≤ (m₀:ℤ) - 1 → i ≠ j →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → u a ∈ σ i → u b ∈ σ j →
        ENNReal.ofReal ρ ≤ eVariationOn (fun t => coordinateToEuclidean (F (u t))) (Icc a b) := by
    intro i j hi0 hi1 hj0 hj1 hij a b ha hab hb hua hub
    have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
    exact H.sigma.apart i j hi0 hi1 hj0 hj1 hij u a b hab (cont.mono sub) (inDisk.mono_left sub)
      hua hub
  rcases finish with ⟨fσ, fz⟩ | ⟨fσ, fz⟩
  · -- the path ends on `σ iL`: it crosses `σ k` for every `iL < k < kM`
    have visit : ∀ k ∈ Finset.Ico iL kM, ∃ t ∈ Icc 0 T, u t ∈ σ k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rcases hk.1.eq_or_lt with h | h
      · exact ⟨T, right_mem_Icc.mpr hT.le, by rw [← h]; exact fσ⟩
      · have hk0 : 0 ≤ k := by omega
        have hkR : k < iR := by omega
        have kθ : 2 * Real.pi * k + Real.pi ≤ θx := by
          have h' : (k:ℝ) + 1 ≤ kM := by exact_mod_cast (show k + 1 ≤ kM by omega)
          nlinarith [hθx.1]
        obtain ⟨t₀, ht₀, in₀⟩ := param_disk_cross_starts_inside H low hLR high hk0 hkR high
          θlo θhi kθ θhi hT cont start inside
        have out := param_disk_cross_region_others H hk0 hkR high low (by omega) (Or.inl h)
          ⟨fσ, fz⟩
        have rest : param_disk_cross_kappa φ ρ σ θ' k iR ⊆
            param_disk_cross_loop φ ρ σ θ' α iL iR ∪ σ k := by
          have le := (H.thetaLt low h (by omega)).le
          rintro w ((hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hw)
          · exact Or.inr hw
          · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inr (Or.inl
              ⟨x, ⟨hx1, by linarith [hx2.1, Real.pi_pos], hx2.2⟩, rfl⟩)))
          · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inr (Or.inr (Or.inl hw))))
        obtain ⟨t, ht, hut⟩ :=
          param_disk_cross_nest H hk0 hkR high rest ht₀ cont inDisk in₀ out inside
        exact ⟨t, Ioo_subset_Icc_self ht, hut⟩
    choose! time htime using visit
    have count := param_disk_cross_visits_at (fun t => coordinateToEuclidean (F (u t)))
      (fun k t => u t ∈ σ k) time (d := ENNReal.ofReal ρ) (Finset.Ico iL kM) htime
      (fun i hi j hj hij a b ha hab hb hua hub => by
        rw [Finset.mem_Ico] at hi hj
        exact sepAt i j (by omega) (by omega) (by omega) (by omega) hij a b ha hab hb hua hub)
    have hcard : M ≤ (Finset.Ico iL kM).card := by
      rw [Int.card_Ico]
      have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ kM - iL by omega)
      omega
    exact param_disk_cross_count_bound ρpos.le hcard count
  · -- the path ends on `σ iR`: it crosses `σ k` for every `kP < k < iR`
    have visit : ∀ k ∈ Finset.Ioc kP iR, ∃ t ∈ Icc 0 T, u t ∈ σ k := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      rcases hk.2.eq_or_lt with h | h
      · exact ⟨T, right_mem_Icc.mpr hT.le, by rw [h]; exact fσ⟩
      · have hk1 : k ≤ (m₀:ℤ) - 1 := by omega
        have hLk : iL < k := by omega
        have kθ : θx ≤ 2 * Real.pi * k - Real.pi := by
          have h' : (kP:ℝ) + 1 ≤ k := by exact_mod_cast (show kP + 1 ≤ k by omega)
          nlinarith [hθx.2]
        obtain ⟨t₀, ht₀, in₀⟩ := param_disk_cross_starts_inside H low hLR high low hLk hk1
          θlo θhi θlo kθ hT cont start inside
        have out := param_disk_cross_region_others H low hLk hk1 hR0 high (Or.inr h) ⟨fσ, fz⟩
        have rest : param_disk_cross_kappa φ ρ σ θ' iL k ⊆
            param_disk_cross_loop φ ρ σ θ' α iL iR ∪ σ k := by
          have le := (H.thetaLt (by omega) h high).le
          rintro w ((hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hw)
          · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inl hw))
          · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inr (Or.inl
              ⟨x, ⟨hx1, hx2.1, by linarith [hx2.2, Real.pi_pos]⟩, rfl⟩)))
          · exact Or.inr hw
        obtain ⟨t, ht, hut⟩ :=
          param_disk_cross_nest H low hLk hk1 rest ht₀ cont inDisk in₀ out inside
        exact ⟨t, Ioo_subset_Icc_self ht, hut⟩
    choose! time htime using visit
    have count := param_disk_cross_visits_at (fun t => coordinateToEuclidean (F (u t)))
      (fun k t => u t ∈ σ k) time (d := ENNReal.ofReal ρ) (Finset.Ioc kP iR) htime
      (fun i hi j hj hij a b ha hab hb hua hub => by
        rw [Finset.mem_Ioc] at hi hj
        exact sepAt i j (by omega) (by omega) (by omega) (by omega) hij a b ha hab hb hua hub)
    have hcard : M ≤ (Finset.Ioc kP iR).card := by
      rw [Int.card_Ioc]
      have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ iR - kP by omega)
      omega
    exact param_disk_cross_count_bound ρpos.le hcard count

/-- **The corrected (II.3.6) (Prop 5.4).** Under the hypotheses of `param_disk_cross_counting`,
for a path from `x = φ (ρ, θx) ∈ γ_j` inside `Σ(iL, iR)` to any point of
`σ iL ∪ σ iR ∪ α iL iR`, its length is at least `min ((M - 1) ρ, R_f - ‖F x‖)`, where
`R_f ≤ ‖F‖` on `S¹ ∖ Near` and `x₁ ≤ 3ρ/4` on `Near`. -/
theorem param_disk_cross_II36
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α) {Rf : ℝ}
    (farBound : ∀ w ∈ sphere (0:ℂ) 1, w ∉ Near → Rf ≤ ‖coordinateToEuclidean (F w)‖)
    (nearLow : ∀ w ∈ Near, F w 0 ≤ 3 * ρ / 4)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 1 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m₀:ℤ) - 1)
    {θx : ℝ} (hθx : θx ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    {u : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (cont : ContinuousOn u (Icc 0 T))
    (inDisk : MapsTo u (Icc 0 T) (closedBall (0:ℂ) 1)) (start : u 0 = φ (ρ, θx))
    (inside : ∀ t ∈ Ioo 0 T,
      u t ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (finish : u T ∈ σ iL ∪ σ iR ∪ α iL iR) :
    ENNReal.ofReal (min (((M:ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θx)))‖)) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (u t))) (Icc 0 T) := by
  have hLR : iL < iR := by omega
  have hR0 : (0:ℤ) ≤ iR := by omega
  have hL1 : iL ≤ (m₀:ℤ) - 1 := by omega
  by_cases hfar : u T ∈ sphere (0:ℂ) 1 ∧ u T ∉ Near
  · have b1 := param_disk_cross_ofReal_le_eVariationOn (fun t => coordinateToEuclidean (F (u t)))
      (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)
      (d := Rf - ‖coordinateToEuclidean (F (φ (ρ, θx)))‖) (by
        show Rf - ‖coordinateToEuclidean (F (φ (ρ, θx)))‖ ≤
          dist (coordinateToEuclidean (F (u 0))) (coordinateToEuclidean (F (u T)))
        have h1 := farBound _ hfar.1 hfar.2
        have h2 := param_disk_cross_norm_sub_le_dist (F (u 0)) (F (u T))
        rw [start] at h2 ⊢
        linarith [neg_abs_le (‖coordinateToEuclidean (F (φ (ρ, θx)))‖ -
          ‖coordinateToEuclidean (F (u T))‖)])
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans b1
  · have zNear : ∀ k : ℤ, 0 ≤ k → k ≤ (m₀:ℤ) - 1 → z k ∉ Near := fun k hk0 hk1 hz =>
      H.not_mem_sigma_of_low hk0 hk1 (nearLow _ hz) (H.sigma.arc k hk0 hk1).right_mem
    have hσ : u T ∈ (σ iL \ {z iL}) ∪ (σ iR \ {z iR}) := by
      rcases finish with (h | h) | h
      · refine Or.inl ⟨h, fun hz => hfar ⟨?_, ?_⟩⟩
        · rw [mem_singleton_iff.mp hz]; exact (H.sigma.rim iL low hL1).1
        · rw [mem_singleton_iff.mp hz]; exact zNear iL low hL1
      · refine Or.inr ⟨h, fun hz => hfar ⟨?_, ?_⟩⟩
        · rw [mem_singleton_iff.mp hz]; exact (H.sigma.rim iR hR0 high).1
        · rw [mem_singleton_iff.mp hz]; exact zNear iR hR0 high
      · exact absurd ⟨H.far.onCircle iL iR low hLR high h,
          fun hn => Set.disjoint_left.mp (H.far.awayNear iL iR low hLR high) h hn⟩ hfar
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      (param_disk_cross_counting H hM low gap₁ order gap₂ high hθx hT cont inDisk start inside hσ)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_visits_at
#print axioms TwoAxisHelicoid.param_disk_cross_starts_inside
#print axioms TwoAxisHelicoid.param_disk_cross_nest
#print axioms TwoAxisHelicoid.param_disk_cross_counting
#print axioms TwoAxisHelicoid.param_disk_cross_II36
#print axioms TwoAxisHelicoid.param_disk_cross_region_disjoint
