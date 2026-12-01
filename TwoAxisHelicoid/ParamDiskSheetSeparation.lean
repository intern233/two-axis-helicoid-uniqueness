import TwoAxisHelicoid.ParamDiskSheetSeparationArc
import TwoAxisHelicoid.JordanLoopFromJoinedArms
import TwoAxisHelicoid.Vendor.Schoenflies.SimpleArc

/-!
# CM I Lemma II.3.8 (2) on the parameter disk, for every odd pair, without E or I

Prop 4.2 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` (§4), together
with its CM-wording corollary (Cor 4.2′).

Setting (the parameter form of CM I l. 1535–1549).
* `F : ℂ → Fin 3 → ℝ` is continuous on the closed unit disk and its first coordinate `x₁` is
  harmonic on the open unit disk (for an F6 disk: `surfaceCartesianEquiv ∘ Q`; branch points
  are allowed, only harmonicity of `x₁` is used).
* `φ` is a multivalued-graph strip `param_disk_minp_strip F φ s (2s) (-Nπ) (Nπ)`: data
  (G1)–(G5). (G2), the injectivity of `φ`, is the F6 input "the sheets are strictly ordered"
  (R1/R1′); it is a field of the structure, i.e. an explicit hypothesis.
* (E), CM's escape curve `η` (l. 1537–1538), in the **continuum form** demanded by the skeptic
  of the previous round: `param_disk_sep_escape F s (φ (s, θη))` says that a preconnected set
  `K` contains the inner-edge point `φ (s, θη)` and a point of the unit circle, with `|Π| ≤ s`
  on `K`. A path from `φ (s, θη)` to the circle in `{|Π| ≤ s}` gives such a `K` (its range);
  so does the compact connected set produced by `jordan_level_unit_disk_joins_arcs`.

Main results.
* `param_disk_sep_lemmaII38_two` (Prop 4.2, target `lemmaII38_two_paramDisk`): for odd
  `i < j` with `-N ≤ i`, `j ≤ N` and every level `c < -s`, the points
  `y_i = φ (2s, iπ)` and `y_j = φ (2s, jπ)` are not joined by a path in
  `closedBall 0 1 ∩ {x₁ < c}`.
* `param_disk_sep_lemmaII38_two_sets` (Cor 4.2′, CM's wording): path-connected sets
  `σ_i ∋ y_i`, `σ_j ∋ y_j` of `closedBall 0 1 ∩ {x₁ ≤ -2s}` are not joined by a path in
  `closedBall 0 1 ∩ {x₁ ≤ -2s}`.

Proof: push the join into the open disk (T13), extract a simple arc (T4), close it with two arms
along the interior circle `ρ = 3s/2` from the witness angle `ϑ = (i+1)π` (`jordan_loop_of_joined_arms`,
T3), escape from the inner side of `φ (3s/2, ϑ)` through the radial segment, the inner edge and
`η` (T6), put the outer side inside the loop (Lemma 3.1) and contradict the maximum principle for
`x₁ - 3s/2` on the inside (Lemma 3.2). Not used: (B), the extended `Σ_M`, `Π⁻¹(D₄ₛ)`, E, I,
nodal curves.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- **(E), continuum form.** CM's escape curve `η` from `y` to the unit circle inside
`{|Π| ≤ r}`: a preconnected set containing `y` and a point of the unit circle, on which the
horizontal radius `‖Π (F z)‖` is at most `r`. -/
def param_disk_sep_escape (F : ℂ → Fin 3 → ℝ) (r : ℝ) (y : ℂ) : Prop :=
  ∃ K : Set ℂ, IsPreconnected K ∧ y ∈ K ∧ (K ∩ sphere (0:ℂ) 1).Nonempty ∧
    ∀ z ∈ K, ‖spatialGraphProjection 0 1 (F z)‖ ≤ r

/-- A path gives the continuum form of `η`. -/
theorem param_disk_sep_escape_of_joinedIn {F : ℂ → Fin 3 → ℝ} {r : ℝ} {y e : ℂ}
    (sphereE : e ∈ sphere (0:ℂ) 1)
    (joined : JoinedIn {z | ‖spatialGraphProjection 0 1 (F z)‖ ≤ r} y e) :
    param_disk_sep_escape F r y := by
  obtain ⟨γ, hγ⟩ := joined
  exact ⟨range γ, (isConnected_range γ.continuous).isPreconnected, ⟨0, γ.source⟩,
    ⟨e, ⟨1, γ.target⟩, sphereE⟩, by rintro _ ⟨t, rfl⟩; exact hγ t⟩

/-- **T6 with a continuum.** A point lying in a preconnected set that misses `C ⊆ closedBall 0 1`
and meets the unit circle is outside `C`. -/
theorem param_disk_sep_outside_of_preconnected {C S : Set ℂ} (sub : C ⊆ closedBall (0:ℂ) 1)
    (connS : IsPreconnected S) (off : Disjoint S C) {a e : ℂ} (aS : a ∈ S) (eS : e ∈ S)
    (sphereE : e ∈ sphere (0:ℂ) 1) : a ∈ param_disk_minp_outside C :=
  param_disk_minp_subset_outside connS off eS
    (param_disk_minp_sphere_outside sub sphereE (Set.disjoint_left.mp off eS)) aS

/-- **T4.** Two distinct points joined in an open set `O ⊆ ℂ` are joined in `O` by a simple
(polygonal) arc. -/
theorem param_disk_sep_simple_arc {O : Set ℂ} (openO : IsOpen O) {a b : ℂ} (hab : a ≠ b)
    (joined : JoinedIn O a b) : ∃ P ⊆ O, param_disk_sep_arc P a b := by
  have aO : a ∈ O := joined.source_mem
  have openΩ : IsOpen (connectedComponentIn O a) := openO.connectedComponentIn
  have bΩ : b ∈ connectedComponentIn O a := by
    obtain ⟨γ, hγ⟩ := joined
    exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
      ⟨0, γ.source⟩ (range_subset_iff.mpr hγ) ⟨1, γ.target⟩
  obtain ⟨A, sub, -, arc⟩ := Schoenflies.exists_simple_arc_of_isPreconnected
    (param_disk_minp_plane.isOpenMap _ openΩ)
    (isPreconnected_connectedComponentIn.image _ param_disk_minp_plane.continuous.continuousOn)
    (mem_image_of_mem _ (mem_connectedComponentIn aO)) (mem_image_of_mem _ bΩ)
    (fun h => hab (param_disk_minp_plane.injective h))
  refine ⟨param_disk_minp_plane ⁻¹' A, ?_, param_disk_sep_arc_of_plane ?_⟩
  · intro z hz
    obtain ⟨w, wΩ, hw⟩ := sub hz
    rw [param_disk_minp_plane.injective hw] at wΩ
    exact connectedComponentIn_subset O a wΩ
  · rwa [param_disk_minp_plane.image_preimage]

/-- An arm along a strip: the angular arc `ρ = ρ₀` from `a` to `b`, then the radial arc at angle
`b` from `ρ₀` to `ρ₁`. -/
theorem param_disk_sep_strip_arm {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {ρ₀ ρ₁ a b : ℝ}
    (hρ₀ : ρ₀ ∈ Icc r₁ r₂) (hρ₁ : ρ₁ ∈ Icc r₁ r₂) (ha : a ∈ Icc θ₁ θ₂) (hb : b ∈ Icc θ₁ θ₂)
    (hab : a ≠ b) (hρ : ρ₀ ≠ ρ₁) :
    param_disk_sep_arc (φ '' ({ρ₀} ×ˢ uIcc a b ∪ uIcc ρ₀ ρ₁ ×ˢ {b})) (φ (ρ₀, a))
      (φ (ρ₁, b)) := by
  have angSub : {ρ₀} ×ˢ uIcc a b ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
    prod_mono (singleton_subset_iff.mpr hρ₀) (uIcc_subset_Icc ha hb)
  have radSub : uIcc ρ₀ ρ₁ ×ˢ {b} ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
    prod_mono (uIcc_subset_Icc hρ₀ hρ₁) (singleton_subset_iff.mpr hb)
  rw [image_union]
  refine (param_disk_sep_strip_angular_arc strip hρ₀ ha hb hab).trans
    (param_disk_sep_strip_radial_arc strip hb hρ₀ hρ₁ hρ) ?_
  intro z zAng zRad
  have both : z ∈ φ '' ({ρ₀} ×ˢ uIcc a b ∩ uIcc ρ₀ ρ₁ ×ˢ {b}) := by
    rw [strip.inj.image_inter angSub radSub]
    exact ⟨zAng, zRad⟩
  obtain ⟨x, ⟨⟨x1, -⟩, ⟨-, x2⟩⟩, rfl⟩ := both
  rw [mem_singleton_iff] at x1 x2
  rw [show x = (ρ₀, b) from Prod.ext x1 x2]

/-- **CM I Lemma II.3.8 (2) for every odd pair, without E or I (Prop 4.2).**
For odd `i < j` with `-N ≤ i` and `j ≤ N`, and every level `c < -s`, the points
`y_i = φ (2s, iπ)` and `y_j = φ (2s, jπ)` of the strip are not joined by a path in
`closedBall 0 1 ∩ {x₁ < c}`. Only the strip data (G1)–(G5) (including the injectivity (G2)),
harmonicity of `x₁` on the open disk and the escape continuum `η` from the inner edge are used. -/
theorem param_disk_sep_lemmaII38_two {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_sep_escape F s (φ (s, θη)))
    {i j : ℤ} (oddI : Odd i) (oddJ : Odd j) (lt : i < j) (lowI : -(N:ℤ) ≤ i) (highJ : j ≤ N)
    {c : ℝ} (hc : c < -s) :
    ¬ JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < c}
      (φ (2 * s, (i:ℝ) * Real.pi)) (φ (2 * s, (j:ℝ) * Real.pi)) := by
  intro joined
  have spos : 0 < s := strip.pos
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have πpos : 0 < Real.pi := Real.pi_pos
  -- integer bookkeeping
  have gap : i + 2 ≤ j := by
    obtain ⟨m, rfl⟩ := oddI
    obtain ⟨n, rfl⟩ := oddJ
    omega
  have gapR : (i:ℝ) + 2 ≤ j := by exact_mod_cast gap
  have lowR : -(N:ℝ) ≤ i := by exact_mod_cast lowI
  have highR : (j:ℝ) ≤ N := by exact_mod_cast highJ
  have hiN : -((N:ℝ) * Real.pi) ≤ (i:ℝ) * Real.pi := by
    have := mul_le_mul_of_nonneg_right lowR πpos.le
    linarith
  have hjN : (j:ℝ) * Real.pi ≤ (N:ℝ) * Real.pi := mul_le_mul_of_nonneg_right highR πpos.le
  have hij : (i:ℝ) * Real.pi + 2 * Real.pi ≤ (j:ℝ) * Real.pi := by
    have := mul_le_mul_of_nonneg_right gapR πpos.le
    linarith
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = (i:ℝ) * Real.pi + Real.pi := ⟨_, rfl⟩
  have cosϑ : Real.cos ϑ = 1 := by
    have h := param_disk_sep_cos_even oddI.add_one
    rw [hϑ, show (i:ℝ) * Real.pi + Real.pi = ((i + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact h
  have cosI : Real.cos ((i:ℝ) * Real.pi) = -1 := param_disk_sep_cos_odd oddI
  have cosJ : Real.cos ((j:ℝ) * Real.pi) = -1 := param_disk_sep_cos_odd oddJ
  -- the strip domain and its points
  have memD : ∀ {ρ θ : ℝ}, s ≤ ρ → ρ ≤ 2 * s → -((N:ℝ) * Real.pi) ≤ θ →
      θ ≤ (N:ℝ) * Real.pi → ((ρ, θ) : ℝ × ℝ) ∈
        Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    fun h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have coord : ∀ x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi),
      F (φ x) 0 = x.1 * Real.cos x.2 := fun x hx => param_disk_minp_strip_coord0 strip hx
  have radius : ∀ x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi),
      ‖spatialGraphProjection 0 1 (F (φ x))‖ = x.1 :=
    fun x hx => param_disk_minp_strip_radius strip hx
  have yiD := memD (ρ := 2 * s) (θ := (i:ℝ) * Real.pi) (by linarith) le_rfl hiN (by linarith)
  have yjD := memD (ρ := 2 * s) (θ := (j:ℝ) * Real.pi) (by linarith) le_rfl (by linarith) hjN
  -- Step 1: push into the open disk, at a level `c' ∈ (c, -s)`
  obtain ⟨c', hcc', hc's⟩ : ∃ c' : ℝ, c < c' ∧ c' < -s := ⟨(c - s) / 2, by linarith, by linarith⟩
  have pushed := param_disk_sep_joinedIn_push (f := fun z => F z 0)
    ((continuous_apply 0).comp_continuousOn continuousF) (strip.disk yiD) (strip.disk yjD) hcc'
    joined
  have openO : IsOpen {z : ℂ | z ∈ ball (0:ℂ) 1 ∧ F z 0 < c'} :=
    ((continuous_apply 0).comp_continuousOn
      (continuousF.mono ball_subset_closedBall)).isOpen_inter_preimage isOpen_ball
      (isOpen_Iio (a := c'))
  -- Step 1': a simple arc `P` from `y_i` to `y_j` in the open sublevel set
  have yne : φ (2 * s, (i:ℝ) * Real.pi) ≠ φ (2 * s, (j:ℝ) * Real.pi) := by
    intro h
    have := congrArg Prod.snd (strip.inj yiD yjD h)
    simp only at this
    linarith
  obtain ⟨P, Psub, arcP⟩ := param_disk_sep_simple_arc openO yne pushed
  -- Step 2: the two arms along `ρ = 3s/2`
  have h32 : (3 * s / 2) ∈ Icc s (2 * s) := ⟨by linarith, by linarith⟩
  have h2s : (2 * s) ∈ Icc s (2 * s) := ⟨by linarith, le_rfl⟩
  have hϑI : ϑ ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := ⟨by linarith, by linarith⟩
  have hiI : (i:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    ⟨hiN, by linarith⟩
  have hjI : (j:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    ⟨by linarith, hjN⟩
  have arcA := param_disk_sep_strip_arm strip h32 h2s hϑI hiI (fun h => by linarith)
    (fun h => by linarith)
  have arcB := param_disk_sep_strip_arm strip h32 h2s hϑI hjI (fun h => by linarith)
    (fun h => by linarith)
  obtain ⟨DA, hDA⟩ : ∃ D : Set (ℝ × ℝ), D = {3 * s / 2} ×ˢ uIcc ϑ ((i:ℝ) * Real.pi) ∪
      uIcc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi} := ⟨_, rfl⟩
  obtain ⟨DB, hDB⟩ : ∃ D : Set (ℝ × ℝ), D = {3 * s / 2} ×ˢ uIcc ϑ ((j:ℝ) * Real.pi) ∪
      uIcc (3 * s / 2) (2 * s) ×ˢ {(j:ℝ) * Real.pi} := ⟨_, rfl⟩
  rw [← hDA] at arcA
  rw [← hDB] at arcB
  have uIccA : uIcc ϑ ((i:ℝ) * Real.pi) = Icc ((i:ℝ) * Real.pi) ϑ :=
    uIcc_of_ge (show (i:ℝ) * Real.pi ≤ ϑ by linarith)
  have uIccB : uIcc ϑ ((j:ℝ) * Real.pi) = Icc ϑ ((j:ℝ) * Real.pi) :=
    uIcc_of_le (show ϑ ≤ (j:ℝ) * Real.pi by linarith)
  have uIccR : uIcc (3 * s / 2) (2 * s) = Icc (3 * s / 2) (2 * s) :=
    uIcc_of_le (show 3 * s / 2 ≤ 2 * s by linarith)
  -- membership in the arm domains
  have memDA : ∀ x ∈ DA, (x.1 = 3 * s / 2 ∧ (i:ℝ) * Real.pi ≤ x.2 ∧ x.2 ≤ ϑ) ∨
      (3 * s / 2 ≤ x.1 ∧ x.1 ≤ 2 * s ∧ x.2 = (i:ℝ) * Real.pi) := by
    intro x hx
    rw [hDA, uIccA, uIccR] at hx
    rcases hx with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [mem_singleton_iff] at x1
      exact Or.inl ⟨x1, x2.1, x2.2⟩
    · rw [mem_singleton_iff] at x2
      exact Or.inr ⟨x1.1, x1.2, x2⟩
  have memDB : ∀ x ∈ DB, (x.1 = 3 * s / 2 ∧ ϑ ≤ x.2 ∧ x.2 ≤ (j:ℝ) * Real.pi) ∨
      (3 * s / 2 ≤ x.1 ∧ x.1 ≤ 2 * s ∧ x.2 = (j:ℝ) * Real.pi) := by
    intro x hx
    rw [hDB, uIccB, uIccR] at hx
    rcases hx with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [mem_singleton_iff] at x1
      exact Or.inl ⟨x1, x2.1, x2.2⟩
    · rw [mem_singleton_iff] at x2
      exact Or.inr ⟨x1.1, x1.2, x2⟩
  have DAsub : DA ⊆ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    intro x hx
    rcases memDA x hx with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have DBsub : DB ⊆ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    intro x hx
    rcases memDB x hx with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- values on the arms: `x₁ ≤ 3s/2` and `|Π| ≥ 3s/2`
  have armValues : ∀ x ∈ DA ∪ DB, F (φ x) 0 ≤ 3 * s / 2 ∧
      3 * s / 2 ≤ ‖spatialGraphProjection 0 1 (F (φ x))‖ := by
    intro x hx
    have xD : x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
      hx.elim (fun h => DAsub h) (fun h => DBsub h)
    rw [coord x xD, radius x xD]
    rcases hx with hx | hx
    · rcases memDA x hx with ⟨x1, -, -⟩ | ⟨x1, -, x3⟩
      · rw [x1]
        exact ⟨mul_le_of_le_one_right (by linarith) (Real.cos_le_one _), le_rfl⟩
      · rw [x3, cosI]
        exact ⟨by linarith, x1⟩
    · rcases memDB x hx with ⟨x1, -, -⟩ | ⟨x1, -, x3⟩
      · rw [x1]
        exact ⟨mul_le_of_le_one_right (by linarith) (Real.cos_le_one _), le_rfl⟩
      · rw [x3, cosJ]
        exact ⟨by linarith, x1⟩
  -- the arms meet only at the witness centre
  have meetDom : ∀ x ∈ DA, x ∈ DB → x = (3 * s / 2, ϑ) := by
    intro x hA hB
    rcases memDA x hA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases memDB x hB with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact Prod.ext a1 (le_antisymm a3 b2)
    · linarith
    · linarith
    · linarith
  have meet : ∀ q ∈ param_disk_minp_plane '' (φ '' DA),
      q ∈ param_disk_minp_plane '' (φ '' DB) → q = param_disk_minp_plane (φ (3 * s / 2, ϑ)) := by
    rintro _ ⟨z, zA, rfl⟩ zB
    have zB' := param_disk_minp_mem_image.mp zB
    have both : z ∈ φ '' (DA ∩ DB) := by
      rw [strip.inj.image_inter DAsub DBsub]
      exact ⟨zA, zB'⟩
    obtain ⟨x, ⟨xA, xB⟩, rfl⟩ := both
    rw [meetDom x xA xB]
  -- the witness centre is not on `P`
  have wD := memD (ρ := 3 * s / 2) (θ := ϑ) (by linarith) (by linarith) hϑI.1 hϑI.2
  have away : param_disk_minp_plane (φ (3 * s / 2, ϑ)) ∉ param_disk_minp_plane '' P := by
    intro h
    have wP := (Psub (param_disk_minp_mem_image.mp h)).2
    rw [coord _ wD] at wP
    simp only at wP
    rw [cosϑ] at wP
    linarith
  -- Step 3: the Jordan loop
  obtain ⟨C, curve, -, Csub, U, Unhds, Ueq⟩ :=
    jordan_loop_of_joined_arms arcA.plane arcB.plane meet arcP.plane away
  obtain ⟨C', hC'⟩ : ∃ C' : Set ℂ, C' = param_disk_minp_plane ⁻¹' C := ⟨_, rfl⟩
  have curve' : param_disk_minp_jordan C' := by
    rw [hC']
    exact param_disk_minp_jordan_preimage curve
  have C'sub : ∀ z ∈ C', z ∈ φ '' DA ∪ φ '' DB ∨ z ∈ P := by
    intro z hz
    rw [hC', mem_preimage] at hz
    rcases Csub hz with (h | h) | h
    · exact Or.inl (Or.inl (param_disk_minp_mem_image.mp h))
    · exact Or.inl (Or.inr (param_disk_minp_mem_image.mp h))
    · exact Or.inr (param_disk_minp_mem_image.mp h)
  have armBall : ∀ z ∈ φ '' DA ∪ φ '' DB, z ∈ ball (0:ℂ) 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact strip.disk (DAsub hx)
    · exact strip.disk (DBsub hx)
  have armVal : ∀ z ∈ φ '' DA ∪ φ '' DB, F z 0 ≤ 3 * s / 2 ∧
      3 * s / 2 ≤ ‖spatialGraphProjection 0 1 (F z)‖ := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact armValues x (Or.inl hx)
    · exact armValues x (Or.inr hx)
  have C'ball : C' ⊆ closedBall (0:ℂ) 1 := by
    intro z hz
    rcases C'sub z hz with h | h
    · exact ball_subset_closedBall (armBall z h)
    · exact ball_subset_closedBall (Psub h).1
  have edge : ∀ z ∈ C', F z 0 ≤ 3 * s / 2 := by
    intro z hz
    rcases C'sub z hz with h | h
    · exact (armVal z h).1
    · linarith [(Psub h).2]
  -- Step 4: the local picture at the witness centre
  have Unhds' : param_disk_minp_plane ⁻¹' U ∈ 𝓝 (φ (3 * s / 2, ϑ)) :=
    param_disk_minp_plane.continuous.continuousAt.preimage_mem_nhds Unhds
  have Dnhds : Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) ∈
      𝓝 ((3 * s / 2, ϑ) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  have φAt : ContinuousAt φ (3 * s / 2, ϑ) := strip.cont.continuousAt Dnhds
  obtain ⟨r, rpos, rball⟩ := Metric.mem_nhds_iff.mp (φAt.preimage_mem_nhds Unhds')
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at rball
  obtain ⟨ε, εpos, εr, εs, ε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε ≤ s / 4 ∧ ε ≤ 1 :=
    ⟨min (r / 2) (min (s / 4) 1), lt_min (by linarith) (lt_min (by linarith) one_pos),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have box : Icc (3 * s / 2 - ε) (3 * s / 2 + ε) ×ˢ Icc (ϑ - ε) (ϑ + ε) ⊆
      Ioo s (2 * s) ×ˢ Ioo (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    rintro x ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have openBoxD : ∀ x ∈ Ioo (3 * s / 2 - ε) (3 * s / 2 + ε) ×ˢ Ioo (ϑ - ε) (ϑ + ε),
      x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    rintro x ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have openBoxU : ∀ x ∈ Ioo (3 * s / 2 - ε) (3 * s / 2 + ε) ×ˢ Ioo (ϑ - ε) (ϑ + ε),
      φ x ∈ param_disk_minp_plane ⁻¹' U := by
    rintro x ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
    exact rball ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have crossing : ∀ x ∈ Ioo (3 * s / 2 - ε) (3 * s / 2 + ε) ×ˢ Ioo (ϑ - ε) (ϑ + ε),
      φ x ∈ C' ↔ x.1 = 3 * s / 2 := by
    intro x hx
    have xD := openBoxD x hx
    have nearW := Ueq _ (openBoxU x hx)
    have hC'x : φ x ∈ C' ↔ φ x ∈ φ '' DA ∪ φ '' DB := by
      rw [hC', mem_preimage, nearW, mem_union, mem_union, param_disk_minp_mem_image,
        param_disk_minp_mem_image]
    rw [hC'x, mem_union, strip.inj.mem_image_iff DAsub xD, strip.inj.mem_image_iff DBsub xD]
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := hx
    constructor
    · rintro (h | h)
      · rcases memDA x h with ⟨h1, -, -⟩ | ⟨-, -, h3⟩
        · exact h1
        · linarith
      · rcases memDB x h with ⟨h1, -, -⟩ | ⟨-, -, h3⟩
        · exact h1
        · linarith
    · intro h1
      rcases le_or_gt x.2 ϑ with h2 | h2
      · left
        rw [hDA, uIccA]
        left
        exact ⟨mem_singleton_iff.mpr h1, ⟨by linarith, h2⟩⟩
      · right
        rw [hDB, uIccB]
        left
        exact ⟨mem_singleton_iff.mpr h1, ⟨h2.le, by linarith⟩⟩
  -- Step 5: the inner side escapes through the radial segment, the inner edge and `η`
  obtain ⟨K, connK, startK, ⟨e, eK, sphereE⟩, lowK⟩ := eta
  have radSub : uIcc s (3 * s / 2 - ε / 2) ×ˢ {ϑ} ⊆
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    prod_mono (uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
      (singleton_subset_iff.mpr hϑI)
  have edgeSub : {s} ×ˢ uIcc ϑ θη ⊆
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    prod_mono (singleton_subset_iff.mpr ⟨le_rfl, by linarith⟩) (uIcc_subset_Icc hϑI hθη)
  have connRad : IsPreconnected (φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {ϑ})) :=
    param_disk_sep_strip_image_preconnected strip
      ((convex_uIcc _ _).prod (convex_singleton _)) radSub
  have connEdge : IsPreconnected (φ '' ({s} ×ˢ uIcc ϑ θη)) :=
    param_disk_sep_strip_image_preconnected strip
      ((convex_singleton _).prod (convex_uIcc _ _)) edgeSub
  have corner : φ (s, ϑ) ∈ φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {ϑ}) ∩ φ '' ({s} ×ˢ uIcc ϑ θη) :=
    ⟨mem_image_of_mem φ ⟨left_mem_uIcc, mem_singleton ϑ⟩,
      mem_image_of_mem φ ⟨mem_singleton s, left_mem_uIcc⟩⟩
  have connS : IsPreconnected
      ((φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {ϑ}) ∪ φ '' ({s} ×ˢ uIcc ϑ θη)) ∪ K) :=
    (connRad.union (φ (s, ϑ)) corner.1 corner.2 connEdge).union (φ (s, θη))
      (Or.inr (mem_image_of_mem φ ⟨mem_singleton s, right_mem_uIcc⟩)) startK connK
  have escapeValues : ∀ z ∈ (φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {ϑ}) ∪
      φ '' ({s} ×ˢ uIcc ϑ θη)) ∪ K,
      ‖spatialGraphProjection 0 1 (F z)‖ < 3 * s / 2 ∧ c' < F z 0 := by
    rintro z ((⟨x, ⟨x1, x2⟩, rfl⟩ | ⟨x, ⟨x1, x2⟩, rfl⟩) | zK)
    · have xD := radSub ⟨x1, x2⟩
      rw [mem_singleton_iff] at x2
      rw [uIcc_of_le (show s ≤ 3 * s / 2 - ε / 2 by linarith)] at x1
      rw [radius x xD, coord x xD, x2, cosϑ]
      exact ⟨by linarith [x1.2], by linarith [x1.1]⟩
    · have xD := edgeSub ⟨x1, x2⟩
      rw [mem_singleton_iff] at x1
      rw [radius x xD, coord x xD, x1]
      have lower := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x.2) spos.le
      exact ⟨by linarith, by linarith⟩
    · have hr := lowK z zK
      have ha := param_disk_sep_abs_coord0_le (F z)
      exact ⟨by linarith, by linarith [neg_abs_le (F z 0)]⟩
  have offS : Disjoint ((φ '' (uIcc s (3 * s / 2 - ε / 2) ×ˢ {ϑ}) ∪ φ '' ({s} ×ˢ uIcc ϑ θη)) ∪ K)
      C' := by
    rw [Set.disjoint_left]
    intro z zS zC
    have v := escapeValues z zS
    rcases C'sub z zC with h | h
    · linarith [(armVal z h).2]
    · linarith [(Psub h).2]
  have innerMem : ((3 * s / 2 - ε / 2, ϑ) : ℝ × ℝ) ∈
      Ioo (3 * s / 2 - ε) (3 * s / 2) ×ˢ Ioo (ϑ - ε) (ϑ + ε) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have escaped : φ (3 * s / 2 - ε / 2, ϑ) ∈ param_disk_minp_outside C' :=
    param_disk_sep_outside_of_preconnected C'ball connS offS
      (Or.inl (Or.inl (mem_image_of_mem φ ⟨right_mem_uIcc, mem_singleton ϑ⟩))) (Or.inr eK)
      sphereE
  -- Step 6: Lemma 3.1 puts the outer side inside, and the maximum principle fails there
  obtain ⟨-, cont, openAt⟩ := param_disk_minp_strip_local strip box εpos
  have outerInside := param_disk_minp_escape_side_inside curve' cont openAt crossing innerMem
    escaped
  have outerMem : ((3 * s / 2 + ε / 2, ϑ) : ℝ × ℝ) ∈
      Ioo (3 * s / 2) (3 * s / 2 + ε) ×ˢ Ioo (ϑ - ε) (ϑ + ε) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have bound := param_disk_minp_coordinate_jordan_le continuousF harmonic₁ curve' C'ball edge _
    (outerInside (mem_image_of_mem φ outerMem))
  have outerD := memD (ρ := 3 * s / 2 + ε / 2) (θ := ϑ) (by linarith) (by linarith) hϑI.1 hϑI.2
  rw [coord _ outerD] at bound
  simp only at bound
  rw [cosϑ] at bound
  linarith

/-- **Cor 4.2′ (CM's wording of Lemma II.3.8 (2)).** Path-connected sets `σ_i ∋ y_i` and
`σ_j ∋ y_j` of `closedBall 0 1 ∩ {x₁ ≤ -2s}` (for instance CM's nodal curves) are not joined
by a path in `closedBall 0 1 ∩ {x₁ ≤ -2s}`; in particular not in `Π⁻¹(D₄ₛ) ∩ {x₁ ≤ -2s}`. -/
theorem param_disk_sep_lemmaII38_two_sets {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_sep_escape F s (φ (s, θη)))
    {i j : ℤ} (oddI : Odd i) (oddJ : Odd j) (lt : i < j) (lowI : -(N:ℤ) ≤ i) (highJ : j ≤ N)
    {σi σj : Set ℂ} (connI : IsPathConnected σi) (connJ : IsPathConnected σj)
    (yi : φ (2 * s, (i:ℝ) * Real.pi) ∈ σi) (yj : φ (2 * s, (j:ℝ) * Real.pi) ∈ σj)
    (levelI : σi ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 ≤ -(2 * s)})
    (levelJ : σj ⊆ {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 ≤ -(2 * s)})
    {u v : ℂ} (hu : u ∈ σi) (hv : v ∈ σj) :
    ¬ JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 ≤ -(2 * s)} u v := by
  intro joined
  have spos : 0 < s := strip.pos
  have weaken : {z : ℂ | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 ≤ -(2 * s)} ⊆
      {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < -(3 * s / 2)} :=
    fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have first : JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < -(3 * s / 2)}
      (φ (2 * s, (i:ℝ) * Real.pi)) u :=
    ((connI.joinedIn _ yi u hu).mono levelI).mono weaken
  have last : JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < -(3 * s / 2)}
      v (φ (2 * s, (j:ℝ) * Real.pi)) :=
    ((connJ.joinedIn v hv _ yj).mono levelJ).mono weaken
  exact param_disk_sep_lemmaII38_two continuousF harmonic₁ strip hθη eta oddI oddJ lt lowI highJ
    (by linarith) ((first.trans (joined.mono weaken)).trans last)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_sep_escape_of_joinedIn
#print axioms TwoAxisHelicoid.param_disk_sep_outside_of_preconnected
#print axioms TwoAxisHelicoid.param_disk_sep_simple_arc
#print axioms TwoAxisHelicoid.param_disk_sep_strip_arm
#print axioms TwoAxisHelicoid.param_disk_sep_lemmaII38_two
#print axioms TwoAxisHelicoid.param_disk_sep_lemmaII38_two_sets
