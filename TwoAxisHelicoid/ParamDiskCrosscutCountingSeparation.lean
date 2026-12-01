import TwoAxisHelicoid.ParamDiskCrosscutCountingArcs

/-!
# Cor II.3.1: the arcs `γ ∩ {x₁ ≥ ρ/2}` lie in distinct components (Prop 5.1)

Prop 5.1 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §5 (CM I
l. 1401–1404), on the parameter disk, without E and without I.

Setting. `F : ℂ → Fin 3 → ℝ` is continuous on the closed unit disk with `x₁ = F · 0` harmonic on
the open disk (for an F6 disk: `surfaceCartesianEquiv ∘ Q`; branch points are allowed). `φ` is a
multivalued-graph strip `param_disk_minp_strip F φ r₂ R₂ θ₁ θ₂` ((G1)–(G5); (G2), injectivity,
is the F6 input "the sheets are strictly ordered"). CM's escape curve `η` (l. 1385–1386) is a
preconnected set `K ⊆ closedBall 0 1 ∩ {|Π| ≤ r₂}` containing the inner-edge point
`φ (r₂, θη)` and a point `e` of the unit circle (continuum form; a path gives one).

* `param_disk_cross_separation` (Prop 5.1, set form): for integers `k < l` with
  `θ₁ ≤ 2πk`, `2πl ≤ θ₂`, a radius `ρ ∈ (r₂, R₂)` and any level `c > r₂`, no preconnected subset
  of `closedBall 0 1 ∩ {x₁ > c}` contains both `y_k = φ (ρ, 2πk)` and `y_l = φ (ρ, 2πl)`.
* `param_disk_cross_separation_ne`: the same for `k ≠ l` in either order.
* `param_disk_cross_distinct_components` (the spec's `corII31_distinct_components_paramDisk`):
  the path form, with `η` a path as in the spec.
* `param_disk_cross_arcs_distinct_components` (CM's wording, the spec's
  `corII31_arcs_distinct_components_paramDisk`): for `ρ > 2 r₂` the points `y_k`, `y_l` lie in
  different connected components of `closedBall 0 1 ∩ {x₁ ≥ ρ/2}`.

Proof (spec Prop 5.1): push the joining set into the open disk at a lower level `c' ∈ (r₂, c)`
(T13, `param_disk_cross_push`), extract a simple arc `P` (T4), close it with the two arms along
the circle `ρ` meeting at the witness centre `w = φ (ρ, 2πk + π)` (T3), check `x₁ ≥ -ρ` on the
loop, let the inner side of `w` escape through the radial segment, the inner edge and `η`
(`param_disk_cross_escape`), put the outer side inside the loop (Lemma 3.1) and contradict the
minimum principle there (Lemma 3.2): `x₁ = -(ρ + ε/2) < -ρ` just outside `w`.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Boxes of the parameter domain -/

theorem param_disk_cross_mem_box {r₁ r₂ θ₁ θ₂ a b : ℝ} (h₁ : r₁ ≤ a) (h₂ : a ≤ r₂)
    (h₃ : θ₁ ≤ b) (h₄ : b ≤ θ₂) : (a, b) ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
  ⟨⟨h₁, h₂⟩, h₃, h₄⟩

theorem param_disk_cross_mem_obox {r₁ r₂ θ₁ θ₂ a b : ℝ} (h₁ : r₁ < a) (h₂ : a < r₂)
    (h₃ : θ₁ < b) (h₄ : b < θ₂) : (a, b) ∈ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ :=
  ⟨⟨h₁, h₂⟩, h₃, h₄⟩

/-! ### T13: pushing a connected set into the open disk -/

/-- The superlevel set `{z ∈ ball 0 1 | c < f z}` is open. -/
theorem param_disk_cross_isOpen_above {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1)) (c : ℝ) :
    IsOpen {z : ℂ | z ∈ ball (0:ℂ) 1 ∧ c < f z} :=
  (continuousF.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Ioi

/-- **T13 (set form).** A preconnected subset of `closedBall 0 1 ∩ {c < f}` through two points of
the open disk is replaced by a preconnected subset of `ball 0 1 ∩ {c' < f}` through the same two
points, for any `c' < c` (radial shrink plus uniform continuity). -/
theorem param_disk_cross_push {f : ℂ → ℝ} (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    {S : Set ℂ} (connS : IsPreconnected S) {c c' : ℝ} (hcc : c' < c)
    (subS : S ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ c < f z})
    {a b : ℂ} (aS : a ∈ S) (bS : b ∈ S) (aD : a ∈ ball (0:ℂ) 1) (bD : b ∈ ball (0:ℂ) 1) :
    ∃ T : Set ℂ, IsPreconnected T ∧ a ∈ T ∧ b ∈ T ∧
      T ⊆ {z | z ∈ ball (0:ℂ) 1 ∧ c' < f z} := by
  obtain ⟨δ, δpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous continuousF) (c - c')
    (by linarith)
  have near : ∀ z ∈ S, ∀ w ∈ closedBall (0:ℂ) 1, dist w z < δ → c' < f w := by
    intro z hz w hw hwz
    have h1 := hδ w hw z (subS hz).1 hwz
    rw [Real.dist_eq, abs_lt] at h1
    linarith [(subS hz).2, h1.1]
  obtain ⟨t, tpos, tδ, tlt⟩ : ∃ t : ℝ, 0 < t ∧ t < δ ∧ t < 1 :=
    ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have scaleNorm : ∀ (s : ℝ) (z : ℂ), 0 ≤ 1 - s → ‖((1 - s : ℝ) : ℂ) * z‖ = (1 - s) * ‖z‖ := by
    intro s z hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  have scaleDist : ∀ (s : ℝ) (z : ℂ), 0 ≤ s → dist (((1 - s : ℝ) : ℂ) * z) z = s * ‖z‖ := by
    intro s z hs
    rw [dist_eq_norm, show ((1 - s : ℝ) : ℂ) * z - z = ((-s : ℝ) : ℂ) * z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
  have good : ∀ z ∈ S, ∀ s ∈ Icc (0:ℝ) t, ‖z‖ ≤ 1 → (s = t ∨ ‖z‖ < 1) →
      ((1 - s : ℝ) : ℂ) * z ∈ {w | w ∈ ball (0:ℂ) 1 ∧ c' < f w} := by
    intro z zS s hs zn alt
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have hn : ‖((1 - s : ℝ) : ℂ) * z‖ < 1 := by
      rw [scaleNorm s z h1]
      rcases alt with rfl | lt1
      · nlinarith [norm_nonneg z]
      · nlinarith [norm_nonneg z, hs.1]
    refine ⟨mem_ball_zero_iff.mpr hn, near z zS _ (mem_closedBall_zero_iff.mpr hn.le) ?_⟩
    rw [scaleDist s z hs.1]
    nlinarith [norm_nonneg z, hs.1, hs.2]
  have contSeg : ∀ z : ℂ, Continuous fun s : ℝ => ((1 - s : ℝ) : ℂ) * z := fun z =>
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
  have contShrink : Continuous fun z : ℂ => ((1 - t : ℝ) : ℂ) * z :=
    continuous_const.mul continuous_id
  have connA : IsPreconnected ((fun s : ℝ => ((1 - s : ℝ) : ℂ) * a) '' Icc 0 t) :=
    isPreconnected_Icc.image _ (contSeg a).continuousOn
  have connB : IsPreconnected ((fun s : ℝ => ((1 - s : ℝ) : ℂ) * b) '' Icc 0 t) :=
    isPreconnected_Icc.image _ (contSeg b).continuousOn
  have connH : IsPreconnected ((fun z : ℂ => ((1 - t : ℝ) : ℂ) * z) '' S) :=
    connS.image _ contShrink.continuousOn
  have tmem : t ∈ Icc (0:ℝ) t := ⟨tpos.le, le_rfl⟩
  have zmem : (0:ℝ) ∈ Icc (0:ℝ) t := ⟨le_rfl, tpos.le⟩
  have tA : ((1 - t : ℝ) : ℂ) * a ∈ (fun s : ℝ => ((1 - s : ℝ) : ℂ) * a) '' Icc 0 t :=
    ⟨t, tmem, rfl⟩
  have tB : ((1 - t : ℝ) : ℂ) * b ∈ (fun s : ℝ => ((1 - s : ℝ) : ℂ) * b) '' Icc 0 t :=
    ⟨t, tmem, rfl⟩
  have connAH := IsPreconnected.union (((1 - t : ℝ) : ℂ) * a) tA
    (mem_image_of_mem _ aS) connA connH
  have conn := IsPreconnected.union (((1 - t : ℝ) : ℂ) * b)
    (mem_union_right _ (mem_image_of_mem _ bS)) tB connAH connB
  refine ⟨_, conn, Or.inl (Or.inl ⟨0, zmem, by simp⟩), Or.inr ⟨0, zmem, by simp⟩, ?_⟩
  rintro w ((⟨s, hs, rfl⟩ | ⟨z, zS, rfl⟩) | ⟨s, hs, rfl⟩)
  · exact good a aS s hs (mem_closedBall_zero_iff.mp (subS aS).1)
      (Or.inr (mem_ball_zero_iff.mp aD))
  · exact good z zS t tmem (mem_closedBall_zero_iff.mp (subS zS).1) (Or.inl rfl)
  · exact good b bS s hs (mem_closedBall_zero_iff.mp (subS bS).1)
      (Or.inr (mem_ball_zero_iff.mp bD))

/-- **T13 + T4.** Two distinct points of the open disk joined by a preconnected set in
`closedBall 0 1 ∩ {c < f}` are joined by an arc in `ball 0 1 ∩ {c' < f}`, for any `c' < c`. -/
theorem param_disk_cross_arc_above {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    {S : Set ℂ} (connS : IsPreconnected S) {c c' : ℝ} (hcc : c' < c)
    (subS : S ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ c < f z})
    {a b : ℂ} (aS : a ∈ S) (bS : b ∈ S) (aD : a ∈ ball (0:ℂ) 1) (bD : b ∈ ball (0:ℂ) 1)
    (ab : a ≠ b) :
    ∃ P : Set ℂ, param_disk_cross_arc P a b ∧ P ⊆ {z | z ∈ ball (0:ℂ) 1 ∧ c' < f z} := by
  obtain ⟨T, connT, aT, bT, subT⟩ :=
    param_disk_cross_push continuousF connS hcc subS aS bS aD bD
  have openO := param_disk_cross_isOpen_above continuousF c'
  have TΩ := connT.subset_connectedComponentIn aT subT
  obtain ⟨P, PΩ, arcP⟩ := param_disk_cross_exists_arc openO.connectedComponentIn
    isPreconnected_connectedComponentIn (TΩ aT) (TΩ bT) ab
  exact ⟨P, arcP, PΩ.trans (connectedComponentIn_subset _ _)⟩

/-! ### Prop 5.1 -/

/-- **Prop 5.1 (CM I l. 1401–1404, set form).** In a strip `φ` of the parameter disk of `F`,
with `x₁` harmonic and CM's escape continuum `K`, for integers `k < l` inside the angular range,
`ρ ∈ (r₂, R₂)` and every level `c > r₂`, no preconnected subset of
`closedBall 0 1 ∩ {x₁ > c}` contains both `φ (ρ, 2πk)` and `φ (ρ, 2πl)`. -/
theorem param_disk_cross_separation {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₂ R₂ θ₁ θ₂)
    {θη : ℝ} (hθη : θη ∈ Icc θ₁ θ₂) {K : Set ℂ} (connK : IsPreconnected K)
    (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K) (sphereE : e ∈ sphere (0:ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂})
    {ρ : ℝ} (hρ : ρ ∈ Ioo r₂ R₂) {k l : ℤ} (lt : k < l)
    (lowK : θ₁ ≤ 2 * Real.pi * k) (highL : 2 * Real.pi * l ≤ θ₂) {c : ℝ} (hc : r₂ < c)
    {S : Set ℂ} (connS : IsPreconnected S)
    (subS : S ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ c < F z 0})
    (kS : φ (ρ, 2 * Real.pi * k) ∈ S) (lS : φ (ρ, 2 * Real.pi * l) ∈ S) : False := by
  have pipos := Real.pi_pos
  have r₂pos : 0 < r₂ := strip.pos
  have ρpos : 0 < ρ := r₂pos.trans hρ.1
  have klR : (k:ℝ) + 1 ≤ l := by exact_mod_cast lt
  have gap : 2 * Real.pi * k + 2 * Real.pi ≤ 2 * Real.pi * l := by nlinarith
  have ρdom : ρ ∈ Icc r₂ R₂ := Ioo_subset_Icc_self hρ
  have r₂dom : r₂ ∈ Icc r₂ R₂ := ⟨le_rfl, strip.radii.le⟩
  have hk2 : 2 * Real.pi * k ≤ θ₂ := by linarith
  have hl1 : θ₁ ≤ 2 * Real.pi * l := by linarith
  set θs : ℝ := 2 * Real.pi * k + Real.pi with hθs
  have ykD : φ (ρ, 2 * Real.pi * k) ∈ ball (0:ℂ) 1 :=
    strip.disk (param_disk_cross_mem_box ρdom.1 ρdom.2 lowK hk2)
  have ylD : φ (ρ, 2 * Real.pi * l) ∈ ball (0:ℂ) 1 :=
    strip.disk (param_disk_cross_mem_box ρdom.1 ρdom.2 hl1 highL)
  have ykyl : φ (ρ, 2 * Real.pi * k) ≠ φ (ρ, 2 * Real.pi * l) := by
    intro h
    have h2 : 2 * Real.pi * k = 2 * Real.pi * l :=
      (Prod.ext_iff.mp (strip.inj (param_disk_cross_mem_box ρdom.1 ρdom.2 lowK hk2)
        (param_disk_cross_mem_box ρdom.1 ρdom.2 hl1 highL) h)).2
    linarith
  -- Step 1: a simple arc `P` from `y_k` to `y_l` in `ball 0 1 ∩ {x₁ > c'}`.
  obtain ⟨c', r₂c', c'c⟩ : ∃ c' : ℝ, r₂ < c' ∧ c' < c := ⟨(r₂ + c) / 2, by linarith, by linarith⟩
  obtain ⟨P, arcP, subP⟩ := param_disk_cross_arc_above (f := fun z => F z 0)
    ((continuous_apply 0).comp_continuousOn continuousF) connS c'c subS kS lS ykD ylD ykyl
  -- Step 2: the arms along the circle `ρ`, meeting at `w = φ (ρ, θs)`.
  have arcA : param_disk_cross_arc (φ '' ({ρ} ×ˢ Icc (2 * Real.pi * k) θs))
      (φ (ρ, 2 * Real.pi * k)) (φ (ρ, θs)) :=
    param_disk_cross_strip_arc strip ρdom lowK (by linarith) (by linarith)
  have arcB : param_disk_cross_arc (φ '' ({ρ} ×ˢ Icc θs (2 * Real.pi * l)))
      (φ (ρ, θs)) (φ (ρ, 2 * Real.pi * l)) :=
    param_disk_cross_strip_arc strip ρdom (by linarith) (by linarith) highL
  have memA : ∀ {x : ℝ × ℝ}, x ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ →
      φ x ∈ φ '' ({ρ} ×ˢ Icc (2 * Real.pi * k) θs) → x.1 = ρ ∧ x.2 ∈ Icc (2 * Real.pi * k) θs :=
    fun hx mem => param_disk_cross_strip_mem_circle strip ρdom lowK (by linarith) hx mem
  have memB : ∀ {x : ℝ × ℝ}, x ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ →
      φ x ∈ φ '' ({ρ} ×ˢ Icc θs (2 * Real.pi * l)) → x.1 = ρ ∧ x.2 ∈ Icc θs (2 * Real.pi * l) :=
    fun hx mem => param_disk_cross_strip_mem_circle strip ρdom (by linarith) highL hx mem
  have domA : ∀ x ∈ ({ρ} : Set ℝ) ×ˢ Icc (2 * Real.pi * k) θs, x ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨by rw [mem_singleton_iff.mp hx1]; exact ρdom, lowK.trans hx2.1,
      hx2.2.trans (by linarith)⟩
  have domB : ∀ x ∈ ({ρ} : Set ℝ) ×ˢ Icc θs (2 * Real.pi * l), x ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨by rw [mem_singleton_iff.mp hx1]; exact ρdom, (by linarith : θ₁ ≤ θs).trans hx2.1,
      hx2.2.trans highL⟩
  have meet : ∀ q ∈ φ '' ({ρ} ×ˢ Icc (2 * Real.pi * k) θs),
      q ∈ φ '' ({ρ} ×ˢ Icc θs (2 * Real.pi * l)) → q = φ (ρ, θs) := by
    rintro q ⟨x, hx, rfl⟩ qB
    obtain ⟨hx1, hx2⟩ := memA (domA x hx) (mem_image_of_mem φ hx)
    obtain ⟨-, hx2'⟩ := memB (domA x hx) qB
    rw [show x = (ρ, θs) from Prod.ext hx1 (le_antisymm hx2.2 hx2'.1)]
  have wdom : (ρ, θs) ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ :=
    param_disk_cross_mem_box ρdom.1 ρdom.2 (by linarith) (by linarith)
  have wx : F (φ (ρ, θs)) 0 = -ρ := by
    rw [param_disk_minp_strip_coord0 strip wdom]
    show ρ * Real.cos θs = -ρ
    rw [hθs, param_disk_cross_cos_odd]
    ring
  have away : φ (ρ, θs) ∉ P := by
    intro h
    have h2 : c' < F (φ (ρ, θs)) 0 := (subP h).2
    linarith
  -- Step 3: the Jordan loop.
  obtain ⟨C, curve, -, subC, U, hU, agree⟩ :=
    param_disk_cross_loop_of_arms arcA.symm arcB meet arcP away
  have subCb : C ⊆ closedBall (0:ℂ) 1 := by
    intro q hq
    rcases subC hq with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hP
    · exact ball_subset_closedBall (strip.disk (domA x hx))
    · exact ball_subset_closedBall (strip.disk (domB x hx))
    · exact ball_subset_closedBall (subP hP).1
  have circleValue : ∀ x ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂, x.1 = ρ → -ρ ≤ F (φ x) 0 := by
    intro x hx hx1
    rw [param_disk_minp_strip_coord0 strip hx, hx1]
    nlinarith [Real.neg_one_le_cos x.2]
  have edge : ∀ q ∈ C, -ρ ≤ F q 0 := by
    intro q hq
    rcases subC hq with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hP
    · exact circleValue x (domA x hx) (mem_singleton_iff.mp hx.1)
    · exact circleValue x (domB x hx) (mem_singleton_iff.mp hx.1)
    · have h2 : c' < F q 0 := (subP hP).2
      linarith
  -- Step 4: the box at `(ρ, θs)` and the crossing condition.
  have φAt : ContinuousAt φ (ρ, θs) := strip.cont.continuousAt
    (prod_mem_nhds (Icc_mem_nhds hρ.1 hρ.2) (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.mp (φAt.preimage_mem_nhds hU)
  obtain ⟨ε, εpos, εδ, επ, εin, εout⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ Real.pi / 4 ∧
      ε ≤ (ρ - r₂) / 2 ∧ ε ≤ (R₂ - ρ) / 2 :=
    ⟨min (min (δ / 2) (Real.pi / 4)) (min ((ρ - r₂) / 2) ((R₂ - ρ) / 2)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hρ.1]) (by linarith [hρ.2])),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θs - ε) (θs + ε) ⊆ Ioo r₂ R₂ ×ˢ Ioo θ₁ θ₂ := by
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have boxDom : Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θs - ε) (θs + ε) ⊆ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ := by
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have boxU : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θs - ε) (θs + ε), φ x ∈ U := by
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    apply hδ
    rw [Metric.mem_ball, Prod.dist_eq]
    show max (dist x.1 ρ) (dist x.2 θs) < δ
    rw [Real.dist_eq, Real.dist_eq]
    exact max_lt (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith)
  have crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θs - ε) (θs + ε), φ x ∈ C ↔ x.1 = ρ := by
    intro x hx
    rw [agree (φ x) (boxU x hx)]
    have xdom := boxDom hx
    constructor
    · rintro (hA | hB)
      · exact (memA xdom hA).1
      · exact (memB xdom hB).1
    · intro h1
      obtain ⟨-, h3, h4⟩ := hx
      have xeq : (ρ, x.2) = x := Prod.ext h1.symm rfl
      rcases le_total x.2 θs with h | h
      · exact Or.inl ⟨(ρ, x.2), ⟨mem_singleton ρ, by linarith, h⟩, congrArg φ xeq⟩
      · exact Or.inr ⟨(ρ, x.2), ⟨mem_singleton ρ, h, by linarith⟩, congrArg φ xeq⟩
  -- Step 5: the inner side escapes through the radial segment, the inner edge and `η`.
  have offCircle : ∀ x ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂, x.1 < ρ → F (φ x) 0 ≤ r₂ → φ x ∉ C := by
    intro x hx hlt hlow hC
    rcases subC hC with (hA | hB) | hP
    · exact absurd (memA hx hA).1 (ne_of_lt hlt)
    · exact absurd (memB hx hB).1 (ne_of_lt hlt)
    · have h2 : c' < F (φ x) 0 := (subP hP).2
      linarith
  have offK : Disjoint K C := by
    rw [Set.disjoint_left]
    intro q qK qC
    have qrad := (subK qK).2
    rcases subC qC with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hP
    · rw [param_disk_minp_strip_radius strip (domA x hx), mem_singleton_iff.mp hx.1] at qrad
      linarith [hρ.1]
    · rw [param_disk_minp_strip_radius strip (domB x hx), mem_singleton_iff.mp hx.1] at qrad
      linarith [hρ.1]
    · have h2 : c' < F q 0 := (subP hP).2
      linarith [param_disk_cross_coord_le_radius (F q)]
  have θsdom : θs ∈ Icc θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have innerOut : φ (ρ - ε / 2, θs) ∈ param_disk_minp_outside C := by
    refine param_disk_cross_escape strip subCb hθη connK startK eK sphereE offK
      ⟨by linarith, by linarith⟩ θsdom ?_ ?_
    · intro s hs
      have sdom : (s, θs) ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ :=
        param_disk_cross_mem_box hs.1 (by linarith [hs.2]) θsdom.1 θsdom.2
      refine offCircle _ sdom (show s < ρ by linarith [hs.2]) ?_
      rw [param_disk_minp_strip_coord0 strip sdom]
      show s * Real.cos θs ≤ r₂
      rw [hθs, param_disk_cross_cos_odd]
      linarith [hs.1]
    · intro t ht
      obtain ⟨h1, h2⟩ := uIcc_subset_Icc θsdom hθη ht
      have tdom : (r₂, t) ∈ Icc r₂ R₂ ×ˢ Icc θ₁ θ₂ :=
        param_disk_cross_mem_box le_rfl strip.radii.le h1 h2
      refine offCircle _ tdom (show r₂ < ρ from hρ.1) ?_
      rw [param_disk_minp_strip_coord0 strip tdom]
      show r₂ * Real.cos t ≤ r₂
      nlinarith [Real.cos_le_one t]
  -- Step 6: Lemma 3.1 and the minimum principle.
  obtain ⟨-, cont, openAt⟩ := param_disk_minp_strip_local strip box εpos
  have outerIn := param_disk_minp_escape_side_inside curve cont openAt crossing
    (x₀ := (ρ - ε / 2, θs))
    (param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith)) innerOut
  have bIn : φ (ρ + ε / 2, θs) ∈ param_disk_minp_inside C :=
    outerIn (mem_image_of_mem φ
      (param_disk_cross_mem_obox (by linarith) (by linarith) (by linarith) (by linarith)))
  have bound := param_disk_minp_coordinate_jordan_ge continuousF harmonic₁ curve subCb edge _ bIn
  rw [param_disk_minp_strip_coord0 strip
    (param_disk_cross_mem_box (by linarith) (by linarith) θsdom.1 θsdom.2)] at bound
  have bound' : -ρ ≤ (ρ + ε / 2) * Real.cos θs := bound
  rw [hθs, param_disk_cross_cos_odd] at bound'
  linarith

/-- **Prop 5.1, either order of the two indices.** -/
theorem param_disk_cross_separation_ne {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₂ R₂ θ₁ θ₂)
    {θη : ℝ} (hθη : θη ∈ Icc θ₁ θ₂) {K : Set ℂ} (connK : IsPreconnected K)
    (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K) (sphereE : e ∈ sphere (0:ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂})
    {ρ : ℝ} (hρ : ρ ∈ Ioo r₂ R₂) {k l : ℤ} (ne : k ≠ l)
    (hk : 2 * Real.pi * k ∈ Icc θ₁ θ₂) (hl : 2 * Real.pi * l ∈ Icc θ₁ θ₂) {c : ℝ} (hc : r₂ < c)
    {S : Set ℂ} (connS : IsPreconnected S)
    (subS : S ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ c < F z 0})
    (kS : φ (ρ, 2 * Real.pi * k) ∈ S) (lS : φ (ρ, 2 * Real.pi * l) ∈ S) : False := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact param_disk_cross_separation continuousF harmonic₁ strip hθη connK startK eK sphereE
      subK hρ h hk.1 hl.2 hc connS subS kS lS
  · exact param_disk_cross_separation continuousF harmonic₁ strip hθη connK startK eK sphereE
      subK hρ h hl.1 hk.2 hc connS subS lS kS

/-- **Prop 5.1 in the path form of the spec** (`corII31_distinct_components_paramDisk`): with
CM's `η` a path from the inner edge to the unit circle inside `{|Π| ≤ r₂}`, the points
`φ (ρ, 2πk)` and `φ (ρ, 2πl)` are not joined by a path in `closedBall 0 1 ∩ {x₁ > c}`. -/
theorem param_disk_cross_distinct_components {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₂ R₂ θ₁ θ₂)
    {θη : ℝ} (hθη : θη ∈ Icc θ₁ θ₂) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (eta : JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂}
      (φ (r₂, θη)) e)
    {ρ : ℝ} (hρ : ρ ∈ Ioo r₂ R₂) {k l : ℤ} (lt : k < l)
    (lowK : θ₁ ≤ 2 * Real.pi * k) (highL : 2 * Real.pi * l ≤ θ₂) {c : ℝ} (hc : r₂ < c) :
    ¬ JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ c < F z 0}
      (φ (ρ, 2 * Real.pi * k)) (φ (ρ, 2 * Real.pi * l)) := by
  intro joined
  obtain ⟨K, connK, startK, eK, subK⟩ := param_disk_cross_continuum_of_joinedIn eta
  obtain ⟨S, connS, kS, lS, subS⟩ := param_disk_cross_continuum_of_joinedIn joined
  exact param_disk_cross_separation continuousF harmonic₁ strip hθη connK startK eK sphereE subK
    hρ lt lowK highL hc connS subS kS lS

/-- **CM's wording of l. 1401–1404** (`corII31_arcs_distinct_components_paramDisk`): for
`ρ > 2 r₂`, the points `φ (ρ, 2πk)` and `φ (ρ, 2πl)` of `γ ∩ {x₁ ≥ ρ/2}` lie in different
connected components of `closedBall 0 1 ∩ {x₁ ≥ ρ/2}`. -/
theorem param_disk_cross_arcs_distinct_components {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₂ R₂ θ₁ θ₂)
    {θη : ℝ} (hθη : θη ∈ Icc θ₁ θ₂) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (eta : JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂}
      (φ (r₂, θη)) e)
    {ρ : ℝ} (hρ : ρ ∈ Ioo r₂ R₂) (twice : 2 * r₂ < ρ) {k l : ℤ} (lt : k < l)
    (lowK : θ₁ ≤ 2 * Real.pi * k) (highL : 2 * Real.pi * l ≤ θ₂) :
    connectedComponentIn {z | z ∈ closedBall (0:ℂ) 1 ∧ ρ / 2 ≤ F z 0} (φ (ρ, 2 * Real.pi * k)) ≠
      connectedComponentIn {z | z ∈ closedBall (0:ℂ) 1 ∧ ρ / 2 ≤ F z 0}
        (φ (ρ, 2 * Real.pi * l)) := by
  intro h
  obtain ⟨K, connK, startK, eK, subK⟩ := param_disk_cross_continuum_of_joinedIn eta
  have pipos := Real.pi_pos
  have klR : (k:ℝ) + 1 ≤ l := by exact_mod_cast lt
  have ρdom : ρ ∈ Icc r₂ R₂ := Ioo_subset_Icc_self hρ
  have ρpos : 0 < ρ := strip.pos.trans hρ.1
  have onSet : ∀ j : ℤ, θ₁ ≤ 2 * Real.pi * j → 2 * Real.pi * j ≤ θ₂ →
      φ (ρ, 2 * Real.pi * j) ∈ {z | z ∈ closedBall (0:ℂ) 1 ∧ ρ / 2 ≤ F z 0} := by
    intro j h1 h2
    have jdom := param_disk_cross_mem_box ρdom.1 ρdom.2 h1 h2
    refine ⟨ball_subset_closedBall (strip.disk jdom), ?_⟩
    rw [param_disk_minp_strip_coord0 strip jdom]
    show ρ / 2 ≤ ρ * Real.cos (2 * Real.pi * j)
    rw [param_disk_cross_cos_even]
    linarith
  have kOn := onSet k lowK (by nlinarith)
  have lOn := onSet l (by nlinarith) highL
  refine param_disk_cross_separation continuousF harmonic₁ strip hθη connK startK eK sphereE subK
    hρ lt lowK highL (c := (r₂ + ρ / 2) / 2) (by linarith) isPreconnected_connectedComponentIn
    ?_ (mem_connectedComponentIn kOn) (by rw [h]; exact mem_connectedComponentIn lOn)
  intro q hq
  have hq' := connectedComponentIn_subset _ _ hq
  exact ⟨hq'.1, by linarith [hq'.2]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_push
#print axioms TwoAxisHelicoid.param_disk_cross_arc_above
#print axioms TwoAxisHelicoid.param_disk_cross_separation
#print axioms TwoAxisHelicoid.param_disk_cross_separation_ne
#print axioms TwoAxisHelicoid.param_disk_cross_distinct_components
#print axioms TwoAxisHelicoid.param_disk_cross_arcs_distinct_components
