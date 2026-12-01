import TwoAxisHelicoid.ParameterDiskMinPrinciple
import TwoAxisHelicoid.JordanLocalSides

/-!
# The witness-crossing lemma on the parameter disk

Lemma 3.1 and fact T8 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md`
(§2, §3, §7), and the combination with Lemma 3.2 that §3 calls "the maximum principle with η".
This is the step used in the E-free proofs of CM I Lemma II.3.8 (2) (Prop 4.2, step 5–6),
Lemma II.3.8 (1) (Prop 4.5, step 3), the recovery distance (D) (Prop 4.6, step 1) and CM I
l. 1401–1404 for Cor II.3.1 (Prop 5.1, steps 4–6; Prop 5.3 (b)).

Setting. A Jordan curve `C` of the parameter plane crosses a map `φ : ℝ × ℝ → ℂ` (a piece of a
multivalued-graph strip in polar coordinates `(ρ, θ)`) exactly along the radial level
`x.1 = ρ` of the open box `R = (ρ - ε, ρ + ε) × (θ - ε, θ + ε)`, and `φ '' R` is a
neighbourhood of `φ (ρ, θ)`. If some point of the inner half box `R⁻ = {x.1 < ρ}` lies outside
`C` (for instance because it is joined to the unit circle by a path missing `C`: CM's escape
curve `η`), then the whole image of the outer half box `R⁺ = {x.1 > ρ}` is inside `C`. With the
maximum principle on the inside (`param_disk_minp_jordan_le`), a function `f` that is harmonic on
the open disk, `≤ m` on `C` and `> m` at one point of `φ '' R⁺` gives a contradiction.

* `param_disk_minp_local_sides`: the vendor-based local-sides lemma
  `jordan_local_sides_meet_inside` (T2) transported to `ℂ`.
* `param_disk_minp_other_side_inside`: if one local side has a point outside, the other side is
  inside.
* `param_disk_minp_strip_sides` (T8): the two half boxes are the two local sides.
* `param_disk_minp_escape_side_inside` (Lemma 3.1), its reverse-orientation twin
  `param_disk_minp_escape_outer_side_inside`, and the escape-path forms
  `param_disk_minp_escape_side_inside_of_joinedIn`, `param_disk_minp_escape_radial_inside`.
* `param_disk_minp_witness_le`, `param_disk_minp_witness_ge` and the contradiction forms
  `param_disk_minp_no_witness_above`, `param_disk_minp_no_witness_below`, with coordinate forms
  for `F : ℂ → Fin 3 → ℝ`.

Injectivity of `φ` is not used here; in the consumers it is what proves the crossing hypothesis.
Neither embeddedness nor absence of branch points of the underlying disk is used.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Local sides of a Jordan curve in the parameter plane -/

/-- **T2 in `ℂ`.** If `U` is a neighbourhood of a point `p` of the Jordan curve `C` and
`U ∖ C` is covered by two preconnected sets `A, B` missing `C`, then a point of `A` or a point
of `B` lies inside `C`. Transported from `jordan_local_sides_meet_inside`. -/
theorem param_disk_minp_local_sides {C A B U : Set ℂ} {p a b : ℂ}
    (curve : param_disk_minp_jordan C) (onCurve : p ∈ C)
    (neighborhood : U ∈ 𝓝 p) (cover : U \ C ⊆ A ∪ B)
    (connectedA : IsPreconnected A) (connectedB : IsPreconnected B)
    (offA : Disjoint A C) (offB : Disjoint B C) (aA : a ∈ A) (bB : b ∈ B) :
    a ∈ param_disk_minp_inside C ∨ b ∈ param_disk_minp_inside C := by
  have curve' : Schoenflies.IsJordanCurve (param_disk_minp_plane '' C) := curve
  have coverImage : param_disk_minp_plane '' U \ param_disk_minp_plane '' C ⊆
      param_disk_minp_plane '' A ∪ param_disk_minp_plane '' B := by
    rintro _ ⟨⟨u, uU, rfl⟩, uC⟩
    rcases cover ⟨uU, fun h => uC (mem_image_of_mem _ h)⟩ with uA | uB
    · exact Or.inl (mem_image_of_mem _ uA)
    · exact Or.inr (mem_image_of_mem _ uB)
  rcases jordan_local_sides_meet_inside curve' (mem_image_of_mem _ onCurve)
      (param_disk_minp_plane.isOpenMap.image_mem_nhds neighborhood) coverImage
      (connectedA.image _ param_disk_minp_plane.continuous.continuousOn)
      (connectedB.image _ param_disk_minp_plane.continuous.continuousOn)
      (param_disk_minp_image_subset_compl offA) (param_disk_minp_image_subset_compl offB)
      (mem_image_of_mem _ aA) (mem_image_of_mem _ bB) with aIn | bIn
  · exact Or.inl (param_disk_minp_mem_inside_iff.mpr aIn)
  · exact Or.inr (param_disk_minp_mem_inside_iff.mpr bIn)

/-- **One side escapes, so the other is inside** (abstract form of Lemma 3.1). -/
theorem param_disk_minp_other_side_inside {C A B U : Set ℂ} {p a : ℂ}
    (curve : param_disk_minp_jordan C) (onCurve : p ∈ C)
    (neighborhood : U ∈ 𝓝 p) (cover : U \ C ⊆ A ∪ B)
    (connectedA : IsPreconnected A) (connectedB : IsPreconnected B)
    (offA : Disjoint A C) (offB : Disjoint B C) (aA : a ∈ A)
    (escaped : a ∈ param_disk_minp_outside C) : B ⊆ param_disk_minp_inside C := by
  intro b bB
  rcases param_disk_minp_local_sides curve onCurve neighborhood cover connectedA connectedB
    offA offB aA bB with aIn | bIn
  · exact absurd escaped (Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C) aIn)
  · exact bIn

/-! ### T8: the two half boxes are the local sides -/

/-- **T8 (strip sides).** If `C` meets the image of the open box
`R = (ρ - ε, ρ + ε) × (θ - ε, θ + ε)` exactly over the radial level `x.1 = ρ`, then `φ (ρ, θ)`
lies on `C`, and `φ '' R ∖ C` is covered by the images of the two half boxes, which are
preconnected and miss `C`. -/
theorem param_disk_minp_strip_sides {C : Set ℂ} {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ} (positive : 0 < ε)
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ) :
    φ (ρ, θ) ∈ C ∧
      φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) \ C ⊆
        φ '' (Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε)) ∪
          φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∧
      IsPreconnected (φ '' (Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))) ∧
      IsPreconnected (φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))) ∧
      Disjoint (φ '' (Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))) C ∧
      Disjoint (φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))) C := by
  have innerSub : Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε) ⊆
      Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
    prod_mono (Ioo_subset_Ioo_right (by linarith)) subset_rfl
  have outerSub : Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) ⊆
      Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
    prod_mono (Ioo_subset_Ioo_left (by linarith)) subset_rfl
  have center : (ρ, θ) ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
    ⟨⟨(by linarith : ρ - ε < ρ), (by linarith : ρ < ρ + ε)⟩,
      ⟨(by linarith : θ - ε < θ), (by linarith : θ < θ + ε)⟩⟩
  refine ⟨(crossing (ρ, θ) center).mpr rfl, ?_,
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image φ (cont.mono innerSub),
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image φ (cont.mono outerSub),
    ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, xC⟩
    rcases lt_trichotomy x.1 ρ with lt | eq | gt
    · exact Or.inl ⟨x, ⟨⟨hx.1.1, lt⟩, hx.2⟩, rfl⟩
    · exact absurd ((crossing x hx).mpr eq) xC
    · exact Or.inr ⟨x, ⟨⟨gt, hx.1.2⟩, hx.2⟩, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ xC
    exact (ne_of_lt hx.1.2) ((crossing x (innerSub hx)).mp xC)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ xC
    exact (ne_of_gt hx.1.1) ((crossing x (outerSub hx)).mp xC)

/-! ### Lemma 3.1: one side escapes, so the other side is inside -/

/-- **Lemma 3.1 (witness crossing).** Let `C` be a Jordan curve of the parameter plane that
crosses `φ` exactly along `x.1 = ρ` in the open box `R = (ρ - ε, ρ + ε) × (θ - ε, θ + ε)`,
with `φ` continuous on `R` and `φ '' R` a neighbourhood of `φ (ρ, θ)`. If the image of one
point `x₀` of the inner half box lies outside `C`, the image of the whole outer half box lies
inside `C`. -/
theorem param_disk_minp_escape_side_inside {C : Set ℂ} (curve : param_disk_minp_jordan C)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (escaped : φ x₀ ∈ param_disk_minp_outside C) :
    φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C := by
  have positive : 0 < ε := by linarith [inner.1.1, inner.1.2]
  obtain ⟨onCurve, cover, connectedInner, connectedOuter, offInner, offOuter⟩ :=
    param_disk_minp_strip_sides positive cont crossing
  exact param_disk_minp_other_side_inside curve onCurve openAt cover connectedInner
    connectedOuter offInner offOuter (mem_image_of_mem φ inner) escaped

/-- **Lemma 3.1, reverse orientation.** If a point of the outer half box is outside `C`, the
inner half box is inside `C`. -/
theorem param_disk_minp_escape_outer_side_inside {C : Set ℂ} (curve : param_disk_minp_jordan C)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (outer : x₀ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (escaped : φ x₀ ∈ param_disk_minp_outside C) :
    φ '' (Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C := by
  have positive : 0 < ε := by linarith [outer.1.1, outer.1.2]
  obtain ⟨onCurve, cover, connectedInner, connectedOuter, offInner, offOuter⟩ :=
    param_disk_minp_strip_sides positive cont crossing
  exact param_disk_minp_other_side_inside curve onCurve openAt
    (cover.trans (union_comm _ _).subset) connectedOuter connectedInner offOuter offInner
    (mem_image_of_mem φ outer) escaped

/-- **Lemma 3.1 with an escape path.** The inner point is joined, by a path in a set `Z`
missing `C`, to a point of the unit circle; `C` lies in the closed unit disk. -/
theorem param_disk_minp_escape_side_inside_of_joinedIn {C Z : Set ℂ}
    (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e) :
    φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C :=
  param_disk_minp_escape_side_inside curve cont openAt crossing inner
    (param_disk_minp_outside_of_joinedIn_sphere sub off sphereE escape)

/-- **Lemma 3.1 in the form of the spec §7.** The radial inner point `φ (ρ - t, θ)` is joined to
the unit circle in `Cᶜ`. -/
theorem param_disk_minp_escape_radial_inside {C : Set ℂ}
    (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {t : ℝ} (ht : t ∈ Ioo 0 ε) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Cᶜ (φ (ρ - t, θ)) e) :
    φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C :=
  param_disk_minp_escape_side_inside_of_joinedIn curve sub cont openAt crossing
    (x₀ := (ρ - t, θ))
    ⟨⟨(by linarith [ht.2] : ρ - ε < ρ - t), (by linarith [ht.1] : ρ - t < ρ)⟩,
      ⟨(by linarith [ht.1, ht.2] : θ - ε < θ), (by linarith [ht.1, ht.2] : θ < θ + ε)⟩⟩
    disjoint_compl_left sphereE escape

/-! ### The maximum principle with `η` -/

/-- **Maximum principle with an escape path.** Let `f` be continuous on the closed unit disk
and harmonic on the open unit disk, and let `C ⊆ closedBall 0 1` be a Jordan curve with
`f ≤ m` on `C`. If `C` crosses `φ` along `x.1 = ρ` near `(ρ, θ)` and the inner side escapes to
the unit circle off `C`, then `f ≤ m` on the image of the outer half box. -/
theorem param_disk_minp_witness_le {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, f z ≤ m)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) : f (φ x₁) ≤ m :=
  param_disk_minp_jordan_le continuousF harmonicF curve sub edge _
    (param_disk_minp_escape_side_inside_of_joinedIn curve sub cont openAt crossing inner off
      sphereE escape (mem_image_of_mem φ outer))

/-- **Minimum principle with an escape path.** -/
theorem param_disk_minp_witness_ge {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, m ≤ f z)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) : m ≤ f (φ x₁) :=
  param_disk_minp_jordan_ge continuousF harmonicF curve sub edge _
    (param_disk_minp_escape_side_inside_of_joinedIn curve sub cont openAt crossing inner off
      sphereE escape (mem_image_of_mem φ outer))

/-- **The contradiction of Props 4.2 and 4.5–4.6 (maximum form).** No witness on the outer side
can exceed the bound that `f` has on the curve. -/
theorem param_disk_minp_no_witness_above {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, f z ≤ m)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (witness : m < f (φ x₁)) : False :=
  (param_disk_minp_witness_le continuousF harmonicF curve sub edge cont openAt crossing inner
    off sphereE escape outer).not_gt witness

/-- **The contradiction of Prop 5.1 (minimum form).** -/
theorem param_disk_minp_no_witness_below {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, m ≤ f z)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (witness : f (φ x₁) < m) : False :=
  (param_disk_minp_witness_ge continuousF harmonicF curve sub edge cont openAt crossing inner
    off sphereE escape outer).not_gt witness

/-- **Coordinate form (maximum)**, for `F : ℂ → Fin 3 → ℝ` with harmonic `i`-th coordinate
(CM's `x₁` is `i = 0`). Used in Prop 4.2 with `m = 3s/2`. -/
theorem param_disk_minp_coordinate_no_witness_above {F : ℂ → Fin 3 → ℝ} {i : Fin 3}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w i) z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, F z i ≤ m)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (witness : m < F (φ x₁) i) : False :=
  param_disk_minp_no_witness_above (f := fun w => F w i)
    ((continuous_apply i).comp_continuousOn continuousF) harmonicF curve sub edge cont openAt
    crossing inner off sphereE escape outer witness

/-- **Coordinate form (minimum).** Used in Prop 5.1 with `m = -ρ`. -/
theorem param_disk_minp_coordinate_no_witness_below {F : ℂ → Fin 3 → ℝ} {i : Fin 3}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w i) z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, m ≤ F z i)
    {φ : ℝ × ℝ → ℂ} {ρ θ ε : ℝ}
    (cont : ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)))
    (openAt : φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)))
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (witness : F (φ x₁) i < m) : False :=
  param_disk_minp_no_witness_below (f := fun w => F w i)
    ((continuous_apply i).comp_continuousOn continuousF) harmonicF curve sub edge cont openAt
    crossing inner off sphereE escape outer witness

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_minp_local_sides
#print axioms TwoAxisHelicoid.param_disk_minp_strip_sides
#print axioms TwoAxisHelicoid.param_disk_minp_escape_side_inside
#print axioms TwoAxisHelicoid.param_disk_minp_escape_outer_side_inside
#print axioms TwoAxisHelicoid.param_disk_minp_escape_side_inside_of_joinedIn
#print axioms TwoAxisHelicoid.param_disk_minp_escape_radial_inside
#print axioms TwoAxisHelicoid.param_disk_minp_witness_le
#print axioms TwoAxisHelicoid.param_disk_minp_witness_ge
#print axioms TwoAxisHelicoid.param_disk_minp_no_witness_above
#print axioms TwoAxisHelicoid.param_disk_minp_no_witness_below
#print axioms TwoAxisHelicoid.param_disk_minp_coordinate_no_witness_above
#print axioms TwoAxisHelicoid.param_disk_minp_coordinate_no_witness_below
