import TwoAxisHelicoid.ParameterDiskMinPrincipleStrip
import TwoAxisHelicoid.Vendor.Schoenflies.Concatenate
import TwoAxisHelicoid.Vendor.Schoenflies.Subarc
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Simple arcs of the parameter disk, strip arcs, and the push into the open disk

Elementary parameter-disk facts used by the E-free proofs of CM I Lemma II.3.8 (1)–(3) and of
the recovery distance in `audit/independent-annals-20261127/spacer-route-maxprinciple.md`
(§2, facts T4, T5 and T13; §4, Props 4.2–4.7).

* `param_disk_sep_arc A p q`: `A ⊆ ℂ` is a simple arc from `p` to `q`, i.e. the image of
  `[0, 1]` under a map continuous and injective there. It is the vendor's
  `Schoenflies.IsArcBetween` read through `param_disk_minp_plane`
  (`param_disk_sep_arc.plane`, `param_disk_sep_arc_of_plane`), so the vendored arc calculus
  (reversal, concatenation, two arcs make a Jordan curve) transfers.
* T5: `param_disk_sep_arc_restrict` (sub-arcs), `param_disk_sep_arc_last_visit` and
  `param_disk_sep_arc_first_visit` (last and first visit of an arc to a closed set).
* Straight and strip arcs: `param_disk_sep_arc_segment`, `param_disk_sep_strip_segment_arc`,
  `param_disk_sep_strip_angular_arc` (`φ ({ρ} × [a, b])`), `param_disk_sep_strip_radial_arc`
  (`φ ([a, b] × {θ})`) for a strip `param_disk_minp_strip`.
* T13: `param_disk_sep_joinedIn_push`: a join in `closedBall 0 1 ∩ {f < c}` between two points
  of the open disk gives a join in `ball 0 1 ∩ {f < c'}` for every `c' > c` (radial shrink and
  uniform continuity).
* `param_disk_sep_cos_odd`, `param_disk_sep_cos_even`, `param_disk_sep_abs_coord0_le`
  (`|x₁| ≤ |Π|`).

Nothing here uses harmonicity, embeddedness or the absence of branch points.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Simple arcs of the parameter plane -/

/-- `A ⊆ ℂ` is a simple arc from `p` to `q`: the image of `[0, 1]` under a map that is
continuous and injective on `[0, 1]`, starting at `p` and ending at `q`. -/
def param_disk_sep_arc (A : Set ℂ) (p q : ℂ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g unitInterval ∧ InjOn g unitInterval ∧ g '' unitInterval = A ∧
    g 0 = p ∧ g 1 = q

/-- An arc of `ℂ` is an arc of the vendor's plane. -/
theorem param_disk_sep_arc.plane {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q) :
    Schoenflies.IsArcBetween (param_disk_minp_plane '' A) (param_disk_minp_plane p)
      (param_disk_minp_plane q) := by
  obtain ⟨g, gc, gi, rfl, rfl, rfl⟩ := h
  exact ⟨fun t => param_disk_minp_plane (g t),
    param_disk_minp_plane.continuous.comp_continuousOn gc,
    fun s hs t ht hst => gi hs ht (param_disk_minp_plane.injective hst),
    (image_image _ _ _).symm, rfl, rfl⟩

/-- An arc of the vendor's plane, pulled back, is an arc of `ℂ`. -/
theorem param_disk_sep_arc_of_plane {A : Set ℂ} {p q : ℂ}
    (h : Schoenflies.IsArcBetween (param_disk_minp_plane '' A) (param_disk_minp_plane p)
      (param_disk_minp_plane q)) : param_disk_sep_arc A p q := by
  obtain ⟨f, fc, fi, fim, f0, f1⟩ := h
  refine ⟨fun t => param_disk_minp_plane.symm (f t),
    param_disk_minp_plane.symm.continuous.comp_continuousOn fc,
    fun s hs t ht hst => fi hs ht (param_disk_minp_plane.symm.injective hst), ?_, ?_, ?_⟩
  · have image : (fun t => param_disk_minp_plane.symm (f t)) '' unitInterval =
        param_disk_minp_plane.symm '' (f '' unitInterval) := (image_image _ _ _).symm
    rw [image, fim, congrFun param_disk_minp_plane.image_symm,
      param_disk_minp_plane.preimage_image]
  · show param_disk_minp_plane.symm (f 0) = p
    rw [f0, Homeomorph.symm_apply_apply]
  · show param_disk_minp_plane.symm (f 1) = q
    rw [f1, Homeomorph.symm_apply_apply]

theorem param_disk_sep_arc.symm {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q) :
    param_disk_sep_arc A q p :=
  param_disk_sep_arc_of_plane h.plane.reverse

/-- Two arcs meeting only at their common end glue to an arc. -/
theorem param_disk_sep_arc.trans {A B : Set ℂ} {p q r : ℂ} (hA : param_disk_sep_arc A p q)
    (hB : param_disk_sep_arc B q r) (meet : ∀ z ∈ A, z ∈ B → z = q) :
    param_disk_sep_arc (A ∪ B) p r := by
  apply param_disk_sep_arc_of_plane
  rw [image_union]
  refine hA.plane.concatenate hB.plane ?_
  rintro _ ⟨z, zA, rfl⟩ zB
  rw [meet z zA (param_disk_minp_mem_image.mp zB)]

/-- Two arcs with the same two ends, meeting only there, make a Jordan curve. -/
theorem param_disk_sep_jordan_of_arcs {A B : Set ℂ} {a b : ℂ} (hA : param_disk_sep_arc A a b)
    (hB : param_disk_sep_arc B b a) (meet : ∀ z ∈ A, z ∈ B → z = a ∨ z = b) :
    param_disk_minp_jordan (A ∪ B) := by
  unfold param_disk_minp_jordan
  rw [image_union]
  refine Schoenflies.IsJordanCurve.of_two_arcs hA.plane hB.plane ?_
  rintro _ ⟨z, zA, rfl⟩ zB
  rcases meet z zA (param_disk_minp_mem_image.mp zB) with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

theorem param_disk_sep_arc.left_mem {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q) :
    p ∈ A := by
  obtain ⟨g, -, -, rfl, rfl, -⟩ := h
  exact mem_image_of_mem g Schoenflies.zero_mem_I

theorem param_disk_sep_arc.right_mem {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q) :
    q ∈ A := by
  obtain ⟨g, -, -, rfl, -, rfl⟩ := h
  exact mem_image_of_mem g Schoenflies.one_mem_I

theorem param_disk_sep_arc.isCompact {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q) :
    IsCompact A := by
  obtain ⟨g, gc, -, rfl, -, -⟩ := h
  exact isCompact_Icc.image_of_continuousOn gc

theorem param_disk_sep_arc.isPathConnected {A : Set ℂ} {p q : ℂ}
    (h : param_disk_sep_arc A p q) : IsPathConnected A := by
  obtain ⟨g, gc, -, rfl, -, -⟩ := h
  exact ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0, Schoenflies.zero_mem_I⟩).image' gc

/-- Any two points of an arc are joined inside the arc. -/
theorem param_disk_sep_arc.joinedIn {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q)
    {u v : ℂ} (hu : u ∈ A) (hv : v ∈ A) : JoinedIn A u v :=
  h.isPathConnected.joinedIn u hu v hv

/-! ### T5: sub-arcs, first and last visits -/

/-- The piece of an injective parametrization between two parameters is an arc. -/
theorem param_disk_sep_arc_restrict {g : ℝ → ℂ} (gc : ContinuousOn g unitInterval)
    (gi : InjOn g unitInterval) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
    (hab : a ≠ b) : param_disk_sep_arc (g '' uIcc a b) (g a) (g b) := by
  have sub : uIcc a b ⊆ unitInterval := Schoenflies.uIcc_subset_I ha hb
  refine ⟨fun t => g (Schoenflies.reparam a b t), ?_, ?_, ?_, ?_, ?_⟩
  · exact gc.comp Schoenflies.continuous_reparam.continuousOn
      (Schoenflies.mapsTo_reparam.mono_right sub)
  · intro s hs t ht hst
    exact Schoenflies.reparam_injective hab
      (gi (sub (Schoenflies.mapsTo_reparam hs)) (sub (Schoenflies.mapsTo_reparam ht)) hst)
  · have image : (fun t => g (Schoenflies.reparam a b t)) '' unitInterval =
        g '' (Schoenflies.reparam a b '' unitInterval) := (image_image _ _ _).symm
    rw [image, Schoenflies.image_reparam_I]
  · show g (Schoenflies.reparam a b 0) = g a
    rw [Schoenflies.reparam_zero]
  · show g (Schoenflies.reparam a b 1) = g b
    rw [Schoenflies.reparam_one]

/-- **Last visit.** An arc from a point of a closed set `S` to a point off `S` has a last point
`w` on `S`; the part of the arc after `w` is an arc from `w` that meets `S` only at `w`. -/
theorem param_disk_sep_arc_last_visit {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q)
    {S : Set ℂ} (closedS : IsClosed S) (pS : p ∈ S) (qS : q ∉ S) :
    ∃ w ∈ A, w ∈ S ∧ ∃ B ⊆ A, param_disk_sep_arc B w q ∧ ∀ v ∈ B, v ∈ S → v = w := by
  obtain ⟨g, gc, gi, rfl, rfl, rfl⟩ := h
  have closedT : IsClosed (unitInterval ∩ g ⁻¹' S) :=
    gc.preimage_isClosed_of_isClosed isClosed_Icc closedS
  have compactT : IsCompact (unitInterval ∩ g ⁻¹' S) :=
    isCompact_Icc.of_isClosed_subset closedT inter_subset_left
  obtain ⟨t₁, ⟨t₁I, t₁S⟩, last⟩ :=
    compactT.exists_isMaxOn ⟨0, Schoenflies.zero_mem_I, pS⟩ continuousOn_id
  have ne : t₁ ≠ 1 := fun e => by
    subst e
    exact qS t₁S
  refine ⟨g t₁, mem_image_of_mem g t₁I, t₁S, g '' uIcc t₁ 1,
    image_mono (Schoenflies.uIcc_subset_I t₁I Schoenflies.one_mem_I),
    param_disk_sep_arc_restrict gc gi t₁I Schoenflies.one_mem_I ne, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ tS
  have htI : t ∈ unitInterval := Schoenflies.uIcc_subset_I t₁I Schoenflies.one_mem_I ht
  have le : t ≤ t₁ := last ⟨htI, tS⟩
  rw [uIcc_of_le t₁I.2] at ht
  rw [le_antisymm le ht.1]

/-- **First visit.** An arc from a point off a closed set `S` to a point of `S` has a first point
`w` on `S`; the part of the arc before `w` is an arc to `w` that meets `S` only at `w`. -/
theorem param_disk_sep_arc_first_visit {A : Set ℂ} {p q : ℂ} (h : param_disk_sep_arc A p q)
    {S : Set ℂ} (closedS : IsClosed S) (pS : p ∉ S) (qS : q ∈ S) :
    ∃ w ∈ A, w ∈ S ∧ ∃ B ⊆ A, param_disk_sep_arc B p w ∧ ∀ v ∈ B, v ∈ S → v = w := by
  obtain ⟨w, wA, wS, B, BA, arcB, only⟩ := param_disk_sep_arc_last_visit h.symm closedS qS pS
  exact ⟨w, wA, wS, B, BA, arcB.symm, only⟩

/-! ### Straight arcs and strip arcs -/

/-- A nondegenerate segment of `ℂ` is an arc. -/
theorem param_disk_sep_arc_segment {p q : ℂ} (hpq : p ≠ q) :
    param_disk_sep_arc (segment ℝ p q) p q := by
  refine ⟨fun t : ℝ => p + t • (q - p),
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn, ?_,
    (segment_eq_image' ℝ p q).symm, by simp, by simp⟩
  intro s _ t _ hst
  have h1 : (s - t) • (q - p) = 0 := by rw [sub_smul, add_left_cancel hst, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · linarith
  · exact absurd (sub_eq_zero.mp h2) (Ne.symm hpq)

theorem param_disk_sep_segment_angular (ρ a b : ℝ) :
    segment ℝ ((ρ, a) : ℝ × ℝ) (ρ, b) = {ρ} ×ˢ uIcc a b := by
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc, singleton_prod]

theorem param_disk_sep_segment_radial (θ a b : ℝ) :
    segment ℝ ((a, θ) : ℝ × ℝ) (b, θ) = uIcc a b ×ˢ {θ} := by
  rw [← Prod.image_mk_segment_left, segment_eq_uIcc, prod_singleton]

/-- The image under a strip map of a segment of the strip domain is an arc. -/
theorem param_disk_sep_strip_segment_arc {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {x y : ℝ × ℝ}
    (hx : x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) (hy : y ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) (hxy : x ≠ y) :
    param_disk_sep_arc (φ '' segment ℝ x y) (φ x) (φ y) := by
  have convexD : Convex ℝ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) := (convex_Icc r₁ r₂).prod (convex_Icc θ₁ θ₂)
  have segD := convexD.segment_subset hx hy
  have gcont : Continuous fun t : ℝ => x + t • (y - x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have gimage : (fun t : ℝ => x + t • (y - x)) '' unitInterval = segment ℝ x y :=
    (segment_eq_image' ℝ x y).symm
  have gmaps : MapsTo (fun t : ℝ => x + t • (y - x)) unitInterval (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) := by
    intro t ht
    apply segD
    rw [← gimage]
    exact mem_image_of_mem _ ht
  refine ⟨fun t => φ (x + t • (y - x)), strip.cont.comp gcont.continuousOn gmaps, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have same := strip.inj (gmaps hs) (gmaps ht) hst
    have h1 : (s - t) • (y - x) = 0 := by rw [sub_smul, add_left_cancel same, sub_self]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd (sub_eq_zero.mp h2) (Ne.symm hxy)
  · have image : (fun t : ℝ => φ (x + t • (y - x))) '' unitInterval =
        φ '' ((fun t : ℝ => x + t • (y - x)) '' unitInterval) := (image_image _ _ _).symm
    rw [image, gimage]
  · show φ (x + (0:ℝ) • (y - x)) = φ x
    rw [zero_smul, add_zero]
  · show φ (x + (1:ℝ) • (y - x)) = φ y
    rw [one_smul, add_sub_cancel]

/-- The angular arc `φ ({ρ} × [a, b])` of a strip. -/
theorem param_disk_sep_strip_angular_arc {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {ρ a b : ℝ}
    (hρ : ρ ∈ Icc r₁ r₂) (ha : a ∈ Icc θ₁ θ₂) (hb : b ∈ Icc θ₁ θ₂) (hab : a ≠ b) :
    param_disk_sep_arc (φ '' ({ρ} ×ˢ uIcc a b)) (φ (ρ, a)) (φ (ρ, b)) := by
  rw [← param_disk_sep_segment_angular]
  exact param_disk_sep_strip_segment_arc strip ⟨hρ, ha⟩ ⟨hρ, hb⟩
    (fun h => hab (congrArg Prod.snd h))

/-- The radial arc `φ ([a, b] × {θ})` of a strip. -/
theorem param_disk_sep_strip_radial_arc {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {θ a b : ℝ}
    (hθ : θ ∈ Icc θ₁ θ₂) (ha : a ∈ Icc r₁ r₂) (hb : b ∈ Icc r₁ r₂) (hab : a ≠ b) :
    param_disk_sep_arc (φ '' (uIcc a b ×ˢ {θ})) (φ (a, θ)) (φ (b, θ)) := by
  rw [← param_disk_sep_segment_radial]
  exact param_disk_sep_strip_segment_arc strip ⟨ha, hθ⟩ ⟨hb, hθ⟩
    (fun h => hab (congrArg Prod.fst h))

/-- The image of a convex part of the strip domain is preconnected. -/
theorem param_disk_sep_strip_image_preconnected {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {S : Set (ℝ × ℝ)}
    (convexS : Convex ℝ S) (subS : S ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) : IsPreconnected (φ '' S) :=
  convexS.isPreconnected.image φ (strip.cont.mono subS)

/-! ### Small facts -/

theorem param_disk_sep_cos_odd {k : ℤ} (hk : Odd k) : Real.cos ((k:ℝ) * Real.pi) = -1 := by
  obtain ⟨m, rfl⟩ := hk
  have h : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi := by
    push_cast
    ring
  rw [h, Real.cos_int_mul_two_pi_add_pi]

theorem param_disk_sep_cos_even {k : ℤ} (hk : Even k) : Real.cos ((k:ℝ) * Real.pi) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have h : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_int_mul_two_pi]

/-- `|x₁| ≤ |Π|`. -/
theorem param_disk_sep_abs_coord0_le (v : Fin 3 → ℝ) :
    |v 0| ≤ ‖spatialGraphProjection 0 1 v‖ := by
  have h := Complex.abs_re_le_norm (spatialGraphProjection 0 1 v)
  rwa [param_disk_minp_projection_re] at h

/-! ### T13: pushing a join into the open disk -/

/-- **T13.** If two points of the open unit disk are joined in `closedBall 0 1 ∩ {f < c}`, with
`f` continuous on the closed disk, they are joined in `ball 0 1 ∩ {f < c'}` for every
`c' > c`. The join is shrunk radially by a factor `1 - τ` (uniform continuity on the compact
closed disk) and connected to its ends by radial segments. -/
theorem param_disk_sep_joinedIn_push {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    {a b : ℂ} (ha : a ∈ ball (0:ℂ) 1) (hb : b ∈ ball (0:ℂ) 1) {c c' : ℝ} (hcc : c < c')
    (joined : JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ f z < c} a b) :
    JoinedIn {z | z ∈ ball (0:ℂ) 1 ∧ f z < c'} a b := by
  obtain ⟨δ, δpos, close⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous continuousF) (c' - c)
    (by linarith)
  obtain ⟨τ, τpos, τδ, τhalf⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ τ ≤ 1 / 2 :=
    ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have shrink : ∀ z ∈ closedBall (0:ℂ) 1, f z < c → ∀ u : ℝ, 0 ≤ u → u ≤ τ →
      (0 < u ∨ z ∈ ball (0:ℂ) 1) → (1 - u) • z ∈ {z | z ∈ ball (0:ℂ) 1 ∧ f z < c'} := by
    intro z hz fz u u0 uτ pos
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have normEq : ‖(1 - u) • z‖ = (1 - u) * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have le1 : (1 - u) * ‖z‖ ≤ 1 - u := by
      have := mul_le_mul_of_nonneg_left hz' (by linarith : (0:ℝ) ≤ 1 - u)
      linarith
    have leZ : (1 - u) * ‖z‖ ≤ ‖z‖ := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 - u ≤ 1) (norm_nonneg z)
      linarith
    have mem : (1 - u) • z ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff, normEq]
      linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, normEq]
      rcases pos with upos | zball
      · linarith
      · have := mem_ball_zero_iff.mp zball
        linarith
    · have diff : (1 - u) • z - z = (-u) • z := by
        rw [sub_smul, one_smul, neg_smul]
        abel
      have dist_lt : dist ((1 - u) • z) z < δ := by
        rw [dist_eq_norm, diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg u0]
        have := mul_le_mul_of_nonneg_left hz' u0
        linarith
      have near := close _ mem _ hz dist_lt
      rw [Real.dist_eq] at near
      linarith [(abs_lt.mp near).2]
  have radial : ∀ z ∈ ball (0:ℂ) 1, f z < c →
      JoinedIn {z | z ∈ ball (0:ℂ) 1 ∧ f z < c'} z ((1 - τ) • z) := by
    intro z hz fz
    refine JoinedIn.ofLine (f := fun t : ℝ => (1 - t * τ) • z)
      ((continuous_const.sub (continuous_id.mul continuous_const)).smul
        continuous_const).continuousOn (by simp) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact shrink z (ball_subset_closedBall hz) fz (t * τ) (mul_nonneg ht.1 τpos.le)
      (mul_le_of_le_one_left τpos.le ht.2) (Or.inr hz)
  obtain ⟨γ, hγ⟩ := joined
  have middle : JoinedIn {z | z ∈ ball (0:ℂ) 1 ∧ f z < c'} ((1 - τ) • a) ((1 - τ) • b) :=
    ⟨γ.map (continuous_const_smul (1 - τ)), fun t =>
      shrink (γ t) (hγ t).1 (hγ t).2 τ τpos.le le_rfl (Or.inl τpos)⟩
  have fa : f a < c := (hγ 0).2.trans_eq' (by rw [γ.source])
  have fb : f b < c := (hγ 1).2.trans_eq' (by rw [γ.target])
  exact ((radial a ha fa).trans middle).trans (radial b hb fb).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_sep_arc_of_plane
#print axioms TwoAxisHelicoid.param_disk_sep_arc.trans
#print axioms TwoAxisHelicoid.param_disk_sep_jordan_of_arcs
#print axioms TwoAxisHelicoid.param_disk_sep_arc_last_visit
#print axioms TwoAxisHelicoid.param_disk_sep_arc_first_visit
#print axioms TwoAxisHelicoid.param_disk_sep_arc_segment
#print axioms TwoAxisHelicoid.param_disk_sep_strip_angular_arc
#print axioms TwoAxisHelicoid.param_disk_sep_strip_radial_arc
#print axioms TwoAxisHelicoid.param_disk_sep_cos_odd
#print axioms TwoAxisHelicoid.param_disk_sep_cos_even
#print axioms TwoAxisHelicoid.param_disk_sep_abs_coord0_le
#print axioms TwoAxisHelicoid.param_disk_sep_joinedIn_push
