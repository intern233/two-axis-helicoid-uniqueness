import TwoAxisHelicoid.ParameterDiskMinPrincipleStrip
import TwoAxisHelicoid.JordanLoopFromJoinedArms
import TwoAxisHelicoid.Vendor.Schoenflies.SimpleArc

/-!
# Arcs of the parameter plane and the escape chain of a strip

Infrastructure for the Cor II.3.1 consumers (Props 5.1–5.5) of
`audit/independent-annals-20261127/spacer-route-maxprinciple.md`.

* `param_disk_cross_arc A p q`: `A ⊆ ℂ` is an arc from `p` to `q`, i.e. the vendor's
  `Schoenflies.IsArcBetween` after the identification `param_disk_minp_plane`. With
  `param_disk_cross_arc_iff` it is the image of a continuous map `ℝ → ℂ` injective on `[0, 1]`.
* Gluing (`param_disk_cross_arc.trans`), reversal, closing two arcs into a Jordan curve
  (`param_disk_cross_jordan_union`), compactness, connectedness of an arc minus an end.
* `param_disk_cross_arc_of_Icc`: the image of an interval under a continuous map injective on it.
* T4 transported: `param_disk_cross_exists_arc` (simple arcs in open preconnected sets).
* T3 transported: `param_disk_cross_loop_of_arms` (`jordan_loop_of_joined_arms` in `ℂ`).
* Strip helpers: `param_disk_cross_strip_arc` (a circle `{r} × [α, β]` of a strip is an arc)
  and `param_disk_cross_escape`, the escape chain "radial segment, inner edge, `η`" used in
  Props 5.1 and 5.3: a point joined to the unit circle off a set `C` lies outside `C`. The
  escape curve `η` enters only as a preconnected set `K` meeting the unit circle (the
  continuum form requested by the skeptic of the repair round); it need not be a path.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology unitInterval
open scoped Topology

/-! ### Arcs of the parameter plane -/

/-- `A ⊆ ℂ` is an arc of the parameter plane from `p` to `q`. -/
def param_disk_cross_arc (A : Set ℂ) (p q : ℂ) : Prop :=
  Schoenflies.IsArcBetween (param_disk_minp_plane '' A) (param_disk_minp_plane p)
    (param_disk_minp_plane q)

theorem param_disk_cross_plane_symm_image (A : Set ℂ) :
    param_disk_minp_plane.symm '' (param_disk_minp_plane '' A) = A := by
  rw [congrFun param_disk_minp_plane.image_symm, param_disk_minp_plane.preimage_image]

/-- An arc is the image of `[0, 1]` under a continuous map injective there. -/
theorem param_disk_cross_arc_iff {A : Set ℂ} {p q : ℂ} :
    param_disk_cross_arc A p q ↔
      ∃ f : ℝ → ℂ, ContinuousOn f I ∧ InjOn f I ∧ f '' I = A ∧ f 0 = p ∧ f 1 = q := by
  constructor
  · rintro ⟨g, gc, gi, gim, g0, g1⟩
    refine ⟨param_disk_minp_plane.symm ∘ g,
      param_disk_minp_plane.symm.continuous.comp_continuousOn gc,
      param_disk_minp_plane.symm.injective.comp_injOn gi, ?_, ?_, ?_⟩
    · rw [image_comp, gim, param_disk_cross_plane_symm_image]
    · show param_disk_minp_plane.symm (g 0) = p
      rw [g0, Homeomorph.symm_apply_apply]
    · show param_disk_minp_plane.symm (g 1) = q
      rw [g1, Homeomorph.symm_apply_apply]
  · rintro ⟨f, fc, fi, fim, f0, f1⟩
    refine ⟨param_disk_minp_plane ∘ f,
      param_disk_minp_plane.continuous.comp_continuousOn fc,
      param_disk_minp_plane.injective.comp_injOn fi, ?_, ?_, ?_⟩
    · rw [image_comp, fim]
    · show param_disk_minp_plane (f 0) = param_disk_minp_plane p
      rw [f0]
    · show param_disk_minp_plane (f 1) = param_disk_minp_plane q
      rw [f1]

theorem param_disk_cross_arc.symm {A : Set ℂ} {p q : ℂ} (h : param_disk_cross_arc A p q) :
    param_disk_cross_arc A q p :=
  Schoenflies.IsArcBetween.reverse h

/-- Two arcs meeting only at the joining point glue to an arc. -/
theorem param_disk_cross_arc.trans {A B : Set ℂ} {a b c : ℂ} (hA : param_disk_cross_arc A a b)
    (hB : param_disk_cross_arc B b c) (meet : ∀ w ∈ A, w ∈ B → w = b) :
    param_disk_cross_arc (A ∪ B) a c := by
  unfold param_disk_cross_arc
  rw [image_union]
  refine Schoenflies.IsArcBetween.concatenate hA hB ?_
  rintro _ ⟨w, wA, rfl⟩ wB
  rw [meet w wA (param_disk_minp_mem_image.mp wB)]

/-- Two arcs from `p` to `q` meeting only at `p` and `q` form a Jordan curve. -/
theorem param_disk_cross_jordan_union {A P : Set ℂ} {p q : ℂ} (hA : param_disk_cross_arc A p q)
    (hP : param_disk_cross_arc P p q) (meet : ∀ w ∈ A, w ∈ P → w = p ∨ w = q) :
    param_disk_minp_jordan (A ∪ P) := by
  unfold param_disk_minp_jordan
  rw [image_union]
  refine Schoenflies.isJordanCurve_union hA hP ?_
  rintro _ ⟨w, wA, rfl⟩ wP
  rcases meet w wA (param_disk_minp_mem_image.mp wP) with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

theorem param_disk_cross_arc.isCompact {A : Set ℂ} {p q : ℂ} (h : param_disk_cross_arc A p q) :
    IsCompact A := by
  obtain ⟨f, fc, -, rfl, -, -⟩ := param_disk_cross_arc_iff.mp h
  exact isCompact_Icc.image_of_continuousOn fc

theorem param_disk_cross_arc.isClosed {A : Set ℂ} {p q : ℂ} (h : param_disk_cross_arc A p q) :
    IsClosed A :=
  h.isCompact.isClosed

theorem param_disk_cross_arc.left_mem {A : Set ℂ} {p q : ℂ} (h : param_disk_cross_arc A p q) :
    p ∈ A := by
  obtain ⟨f, -, -, rfl, rfl, -⟩ := param_disk_cross_arc_iff.mp h
  exact mem_image_of_mem f ⟨le_rfl, zero_le_one⟩

theorem param_disk_cross_arc.right_mem {A : Set ℂ} {p q : ℂ} (h : param_disk_cross_arc A p q) :
    q ∈ A := by
  obtain ⟨f, -, -, rfl, -, rfl⟩ := param_disk_cross_arc_iff.mp h
  exact mem_image_of_mem f ⟨zero_le_one, le_rfl⟩

theorem param_disk_cross_arc.isPreconnected {A : Set ℂ} {p q : ℂ}
    (h : param_disk_cross_arc A p q) : IsPreconnected A := by
  obtain ⟨f, fc, -, rfl, -, -⟩ := param_disk_cross_arc_iff.mp h
  exact isPreconnected_Icc.image f fc

/-- An arc minus its final point is preconnected. -/
theorem param_disk_cross_arc.isPreconnected_diff_right {A : Set ℂ} {p q : ℂ}
    (h : param_disk_cross_arc A p q) : IsPreconnected (A \ {q}) := by
  obtain ⟨f, fc, fi, rfl, -, rfl⟩ := param_disk_cross_arc_iff.mp h
  have one : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have equal : f '' I \ {f 1} = f '' Ico 0 1 := by
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      rintro rfl
      exact hne rfl
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, Ico_subset_Icc_self ht, rfl⟩, ?_⟩
      intro heq
      exact (ne_of_lt ht.2) (fi (Ico_subset_Icc_self ht) one heq)
  rw [equal]
  exact isPreconnected_Ico.image f (fc.mono Ico_subset_Icc_self)

/-- The image of an interval under a map continuous and injective on it is an arc. -/
theorem param_disk_cross_arc_of_Icc {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (gc : ContinuousOn g (Icc a b)) (gi : InjOn g (Icc a b)) :
    param_disk_cross_arc (g '' Icc a b) (g a) (g b) := by
  have pos : 0 < b - a := sub_pos.mpr hab
  have hmaps : MapsTo (fun t : ℝ => a + t * (b - a)) I (Icc a b) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have himage : (fun t : ℝ => a + t * (b - a)) '' I = Icc a b := by
    apply Subset.antisymm (image_subset_iff.mpr hmaps)
    intro θ hθ
    refine ⟨(θ - a) / (b - a),
      ⟨div_nonneg (by linarith [hθ.1]) pos.le, (div_le_one pos).mpr (by linarith [hθ.2])⟩, ?_⟩
    show a + (θ - a) / (b - a) * (b - a) = θ
    rw [div_mul_cancel₀ _ pos.ne']
    ring
  have hc : Continuous fun t : ℝ => a + t * (b - a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  refine param_disk_cross_arc_iff.mpr ⟨g ∘ fun t : ℝ => a + t * (b - a),
    gc.comp hc.continuousOn hmaps, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have key : a + s * (b - a) = a + t * (b - a) := gi (hmaps hs) (hmaps ht) hst
    have key' : s * (b - a) = t * (b - a) := by linarith
    exact mul_right_cancel₀ pos.ne' key'
  · rw [image_comp, himage]
  · show g (a + 0 * (b - a)) = g a
    rw [zero_mul, add_zero]
  · show g (a + 1 * (b - a)) = g b
    congr 1
    ring

/-! ### T4 and T3 transported to `ℂ` -/

/-- **T4.** Two distinct points of an open preconnected subset of `ℂ` are joined inside it by
an arc (the vendor's simple polygonal arc). -/
theorem param_disk_cross_exists_arc {Ω : Set ℂ} (openΩ : IsOpen Ω) (connΩ : IsPreconnected Ω)
    {x y : ℂ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    ∃ A ⊆ Ω, param_disk_cross_arc A x y := by
  obtain ⟨A', subA', -, arcA'⟩ := Schoenflies.exists_simple_arc_of_isPreconnected
    (param_disk_minp_plane.isOpenMap _ openΩ)
    (connΩ.image _ param_disk_minp_plane.continuous.continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (fun h => hxy (param_disk_minp_plane.injective h))
  refine ⟨param_disk_minp_plane ⁻¹' A', fun w hw => param_disk_minp_mem_image.mp (subA' hw), ?_⟩
  unfold param_disk_cross_arc
  rwa [param_disk_minp_plane.image_preimage]

/-- **T3 in `ℂ`.** Two arcs from `z` meeting only at `z`, joined at their far ends by an arc
missing `z`, contain a Jordan curve through `z` that agrees with the two arcs near `z`. -/
theorem param_disk_cross_loop_of_arms {A B P : Set ℂ} {z a b : ℂ}
    (armA : param_disk_cross_arc A z a) (armB : param_disk_cross_arc B z b)
    (meet : ∀ q ∈ A, q ∈ B → q = z) (joining : param_disk_cross_arc P a b) (away : z ∉ P) :
    ∃ C : Set ℂ, param_disk_minp_jordan C ∧ z ∈ C ∧ C ⊆ (A ∪ B) ∪ P ∧
      ∃ U ∈ 𝓝 z, ∀ q ∈ U, q ∈ C ↔ q ∈ A ∪ B := by
  obtain ⟨C', curve, zC, subC, U', hU', agree⟩ := jordan_loop_of_joined_arms armA armB
    (by
      rintro _ ⟨q, qA, rfl⟩ qB
      rw [meet q qA (param_disk_minp_mem_image.mp qB)])
    joining (fun h => away (param_disk_minp_mem_image.mp h))
  refine ⟨param_disk_minp_plane ⁻¹' C', param_disk_minp_jordan_preimage curve, zC, ?_,
    param_disk_minp_plane ⁻¹' U',
    param_disk_minp_plane.continuous.continuousAt.preimage_mem_nhds hU', ?_⟩
  · intro q hq
    rcases subC hq with (hA | hB) | hP
    · exact Or.inl (Or.inl (param_disk_minp_mem_image.mp hA))
    · exact Or.inl (Or.inr (param_disk_minp_mem_image.mp hB))
    · exact Or.inr (param_disk_minp_mem_image.mp hP)
  · intro q hq
    rw [mem_preimage, agree _ hq]
    constructor
    · rintro (h | h)
      · exact Or.inl (param_disk_minp_mem_image.mp h)
      · exact Or.inr (param_disk_minp_mem_image.mp h)
    · rintro (h | h)
      · exact Or.inl (mem_image_of_mem _ h)
      · exact Or.inr (mem_image_of_mem _ h)

/-! ### Elementary facts on the strip -/

theorem param_disk_cross_cos_even (k : ℤ) : Real.cos (2 * Real.pi * k) = 1 := by
  rw [show 2 * Real.pi * (k:ℝ) = (k:ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_int_mul_two_pi k

theorem param_disk_cross_cos_odd (k : ℤ) : Real.cos (2 * Real.pi * k + Real.pi) = -1 := by
  rw [show 2 * Real.pi * (k:ℝ) + Real.pi = Real.pi + (k:ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi]

/-- `x₁ ≤ |Π|`. -/
theorem param_disk_cross_coord_le_radius (v : Fin 3 → ℝ) :
    v 0 ≤ ‖spatialGraphProjection 0 1 v‖ := by
  have h := Complex.re_le_norm (spatialGraphProjection 0 1 v)
  rwa [param_disk_minp_projection_re] at h

/-- A circle piece `{r} × [α, β]` of a strip is an arc. -/
theorem param_disk_cross_strip_arc {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {r : ℝ} (hr : r ∈ Icc r₁ r₂) {α β : ℝ}
    (hα : θ₁ ≤ α) (hαβ : α < β) (hβ : β ≤ θ₂) :
    param_disk_cross_arc (φ '' ({r} ×ˢ Icc α β)) (φ (r, α)) (φ (r, β)) := by
  have maps : MapsTo (fun t : ℝ => (r, t)) (Icc α β) (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) :=
    fun t ht => ⟨hr, hα.trans ht.1, ht.2.trans hβ⟩
  have h := param_disk_cross_arc_of_Icc (g := fun t => φ (r, t)) hαβ
    (strip.cont.comp (continuous_const.prodMk continuous_id).continuousOn maps)
    (fun s hs t ht hst => (Prod.ext_iff.mp (strip.inj (maps hs) (maps ht) hst)).2)
  rwa [singleton_prod, image_image]

/-- Membership in a circle piece of a strip, through injectivity. -/
theorem param_disk_cross_strip_mem_circle {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {r α β : ℝ}
    (hr : r ∈ Icc r₁ r₂) (hα : θ₁ ≤ α) (hβ : β ≤ θ₂) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) (mem : φ x ∈ φ '' ({r} ×ˢ Icc α β)) :
    x.1 = r ∧ x.2 ∈ Icc α β := by
  obtain ⟨y, ⟨hy1, hy2⟩, eq⟩ := mem
  have dom : y ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
    ⟨by rw [mem_singleton_iff.mp hy1]; exact hr, hα.trans hy2.1, hy2.2.trans hβ⟩
  have := strip.inj dom hx eq
  subst this
  exact ⟨mem_singleton_iff.mp hy1, hy2⟩

/-- **The escape chain.** In a strip, a point `φ (r, θ)` is outside a set `C` of the closed
disk as soon as the radial segment from it down to the inner edge, the inner edge from angle
`θ` to `θη`, and the escape continuum `K` (from `φ (r₁, θη)` to a point `e` of the unit circle)
all miss `C`. This is the inner-side escape of Props 5.1 and 5.3 (`η` as a continuum). -/
theorem param_disk_cross_escape {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {C : Set ℂ} (sub : C ⊆ closedBall (0:ℂ) 1)
    {θη : ℝ} (hθη : θη ∈ Icc θ₁ θ₂) {K : Set ℂ} (connK : IsPreconnected K)
    (startK : φ (r₁, θη) ∈ K) {e : ℂ} (eK : e ∈ K) (sphereE : e ∈ sphere (0:ℂ) 1)
    (offK : Disjoint K C) {r θ : ℝ} (hr : r ∈ Icc r₁ r₂) (hθ : θ ∈ Icc θ₁ θ₂)
    (radialOff : ∀ s ∈ Icc r₁ r, φ (s, θ) ∉ C)
    (edgeOff : ∀ t ∈ uIcc θ θη, φ (r₁, t) ∉ C) :
    φ (r, θ) ∈ param_disk_minp_outside C := by
  have mapsR : MapsTo (fun s : ℝ => (s, θ)) (Icc r₁ r) (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) :=
    fun s hs => ⟨⟨hs.1, hs.2.trans hr.2⟩, hθ⟩
  have mapsE : MapsTo (fun t : ℝ => (r₁, t)) (uIcc θ θη) (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) :=
    fun t ht => ⟨⟨le_rfl, strip.radii.le⟩, uIcc_subset_Icc hθ hθη ht⟩
  have connR : IsPreconnected ((fun s : ℝ => φ (s, θ)) '' Icc r₁ r) :=
    isPreconnected_Icc.image _
      (strip.cont.comp (continuous_id.prodMk continuous_const).continuousOn mapsR)
  have connE : IsPreconnected ((fun t : ℝ => φ (r₁, t)) '' uIcc θ θη) :=
    isPreconnected_uIcc.image _
      (strip.cont.comp (continuous_const.prodMk continuous_id).continuousOn mapsE)
  have cornerR : φ (r₁, θ) ∈ (fun s : ℝ => φ (s, θ)) '' Icc r₁ r := ⟨r₁, ⟨le_rfl, hr.1⟩, rfl⟩
  have cornerE : φ (r₁, θ) ∈ (fun t : ℝ => φ (r₁, t)) '' uIcc θ θη := ⟨θ, left_mem_uIcc, rfl⟩
  have endE : φ (r₁, θη) ∈ (fun t : ℝ => φ (r₁, t)) '' uIcc θ θη := ⟨θη, right_mem_uIcc, rfl⟩
  have connRE := IsPreconnected.union _ cornerR cornerE connR connE
  have conn := IsPreconnected.union (φ (r₁, θη)) (mem_union_right _ endE) startK connRE connK
  have off : Disjoint (((fun s : ℝ => φ (s, θ)) '' Icc r₁ r ∪
      (fun t : ℝ => φ (r₁, t)) '' uIcc θ θη) ∪ K) C := by
    rw [Set.disjoint_left]
    rintro w ((⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩) | wK)
    · exact radialOff s hs
    · exact edgeOff t ht
    · exact Set.disjoint_left.mp offK wK
  have eOut : e ∈ param_disk_minp_outside C :=
    param_disk_minp_sphere_outside sub sphereE (Set.disjoint_left.mp offK eK)
  exact param_disk_minp_subset_outside conn off (Or.inr eK) eOut
    (Or.inl (Or.inl ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩))

/-- A path gives the continuum form of the escape curve. -/
theorem param_disk_cross_continuum_of_joinedIn {Z : Set ℂ} {a e : ℂ} (joined : JoinedIn Z a e) :
    ∃ K : Set ℂ, IsPreconnected K ∧ a ∈ K ∧ e ∈ K ∧ K ⊆ Z := by
  obtain ⟨γ, inZ⟩ := joined
  exact ⟨range γ, (isConnected_range γ.continuous).isPreconnected, ⟨0, γ.source⟩,
    ⟨1, γ.target⟩, by rintro _ ⟨t, rfl⟩; exact inZ t⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_arc_iff
#print axioms TwoAxisHelicoid.param_disk_cross_arc.trans
#print axioms TwoAxisHelicoid.param_disk_cross_jordan_union
#print axioms TwoAxisHelicoid.param_disk_cross_arc.isPreconnected_diff_right
#print axioms TwoAxisHelicoid.param_disk_cross_arc_of_Icc
#print axioms TwoAxisHelicoid.param_disk_cross_exists_arc
#print axioms TwoAxisHelicoid.param_disk_cross_loop_of_arms
#print axioms TwoAxisHelicoid.param_disk_cross_strip_arc
#print axioms TwoAxisHelicoid.param_disk_cross_strip_mem_circle
#print axioms TwoAxisHelicoid.param_disk_cross_escape
#print axioms TwoAxisHelicoid.param_disk_cross_continuum_of_joinedIn
