import TwoAxisHelicoid.SurfaceHarmonicComparison
import TwoAxisHelicoid.Vendor.Schoenflies.JordanClosed
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maximum and minimum principle on Jordan subdomains of the closed parameter disk

Parameter-disk facts T6, T7 and Lemma 3.2 of
`audit/independent-annals-20261127/spacer-route-maxprinciple.md` (§2, §3, §7). They are the
maximum-principle half of the E-free proofs of CM I Lemma II.3.8 (1)–(2), of CM I l. 1401–1404
(Cor II.3.1) and of the recovery distance (D).

Curves `C ⊆ ℂ` are transported to `Schoenflies.Plane` by `param_disk_minp_plane`, the
identification `Complex.orthonormalBasisOneI.repr.toHomeomorph` that `proved_planar_schoenflies`
already uses. The bounded and unbounded sides are the vendor's `Schoenflies.inside` and
`Schoenflies.outside`, pulled back to `ℂ`.

* `param_disk_minp_le_of_frontier` (T7): a function continuous on the closed unit disk and
  harmonic on the open unit disk is bounded on every open `W ⊆ ball 0 1` by its bound on
  `frontier W`. Reuses `compact_boundary_maximum_principle` and
  `harmonic_eventually_constant_at_local_max`. Branch points of a disk play no role: only
  harmonicity of the scalar on the open disk is used.
* T6, valid for every set `C ⊆ closedBall 0 1` (no Jordan hypothesis):
  `param_disk_minp_outside_of_one_le` (a point off `C` with `1 ≤ ‖z‖` is outside, by the ray
  `t ↦ t z`, `t ≥ 1`), `param_disk_minp_inside_subset_ball`, `param_disk_minp_sphere_outside`,
  `param_disk_minp_outside_of_joinedIn_sphere` (a point joined to the unit circle off `C` is
  outside).
* T1 transported: `param_disk_minp_inside_isOpen`, `param_disk_minp_frontier_inside`
  (`frontier (inside C) = C`, from `Schoenflies.jordan_curve_theorem`).
* Lemma 3.2: `param_disk_minp_jordan_le` (maximum principle) and `param_disk_minp_jordan_ge`
  (minimum principle) on the inside of a Jordan curve lying in the closed disk; the coordinate
  forms `param_disk_minp_coordinate_jordan_le` / `_ge` for `F : ℂ → Fin 3 → ℝ` with a harmonic
  coordinate.

No embeddedness, no absence of branch points, no nodal-set structure, no strong maximum
principle and no Hopf lemma is used.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology Bornology InnerProductSpace
open scoped Topology

/-! ### The parameter plane and the two sides of a curve -/

/-- The repo's fixed identification of the parameter plane `ℂ` with `Schoenflies.Plane`
(the one used in `proved_planar_schoenflies`). It is a linear isometry. -/
noncomputable def param_disk_minp_plane : ℂ ≃ₜ Schoenflies.Plane :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph

/-- `C ⊆ ℂ` is a Jordan curve of the parameter plane. -/
def param_disk_minp_jordan (C : Set ℂ) : Prop :=
  Schoenflies.IsJordanCurve (param_disk_minp_plane '' C)

/-- The bounded side of `C` (the union of the bounded components of `Cᶜ`). -/
def param_disk_minp_inside (C : Set ℂ) : Set ℂ :=
  param_disk_minp_plane ⁻¹' Schoenflies.inside (param_disk_minp_plane '' C)

/-- The unbounded side of `C` (the union of the unbounded components of `Cᶜ`). -/
def param_disk_minp_outside (C : Set ℂ) : Set ℂ :=
  param_disk_minp_plane ⁻¹' Schoenflies.outside (param_disk_minp_plane '' C)

theorem param_disk_minp_plane_norm (z : ℂ) : ‖param_disk_minp_plane z‖ = ‖z‖ :=
  show ‖Complex.orthonormalBasisOneI.repr z‖ = ‖z‖ from
    LinearIsometryEquiv.norm_map _ z

theorem param_disk_minp_mem_image {C : Set ℂ} {z : ℂ} :
    param_disk_minp_plane z ∈ param_disk_minp_plane '' C ↔ z ∈ C :=
  param_disk_minp_plane.injective.mem_set_image

theorem param_disk_minp_mem_inside_iff {C : Set ℂ} {z : ℂ} :
    z ∈ param_disk_minp_inside C ↔
      param_disk_minp_plane z ∈ Schoenflies.inside (param_disk_minp_plane '' C) :=
  Iff.rfl

theorem param_disk_minp_mem_outside_iff {C : Set ℂ} {z : ℂ} :
    z ∈ param_disk_minp_outside C ↔
      param_disk_minp_plane z ∈ Schoenflies.outside (param_disk_minp_plane '' C) :=
  Iff.rfl

/-- A Jordan curve of `Schoenflies.Plane`, pulled back, is a Jordan curve of `ℂ`. -/
theorem param_disk_minp_jordan_preimage {C : Set Schoenflies.Plane}
    (curve : Schoenflies.IsJordanCurve C) :
    param_disk_minp_jordan (param_disk_minp_plane ⁻¹' C) := by
  unfold param_disk_minp_jordan
  rwa [param_disk_minp_plane.image_preimage]

/-- The sides of a pulled-back curve are the pulled-back sides. -/
theorem param_disk_minp_inside_preimage (C : Set Schoenflies.Plane) :
    param_disk_minp_inside (param_disk_minp_plane ⁻¹' C) =
      param_disk_minp_plane ⁻¹' Schoenflies.inside C := by
  unfold param_disk_minp_inside
  rw [param_disk_minp_plane.image_preimage]

theorem param_disk_minp_outside_preimage (C : Set Schoenflies.Plane) :
    param_disk_minp_outside (param_disk_minp_plane ⁻¹' C) =
      param_disk_minp_plane ⁻¹' Schoenflies.outside C := by
  unfold param_disk_minp_outside
  rw [param_disk_minp_plane.image_preimage]

/-! ### Elementary facts about the two sides (no Jordan hypothesis) -/

theorem param_disk_minp_inside_not_mem {C : Set ℂ} {z : ℂ}
    (hz : z ∈ param_disk_minp_inside C) : z ∉ C := fun zC =>
  Schoenflies.inside_subset_compl (param_disk_minp_mem_inside_iff.mp hz)
    (mem_image_of_mem param_disk_minp_plane zC)

theorem param_disk_minp_outside_not_mem {C : Set ℂ} {z : ℂ}
    (hz : z ∈ param_disk_minp_outside C) : z ∉ C := fun zC =>
  Schoenflies.outside_subset_compl (param_disk_minp_mem_outside_iff.mp hz)
    (mem_image_of_mem param_disk_minp_plane zC)

theorem param_disk_minp_disjoint_inside_outside (C : Set ℂ) :
    Disjoint (param_disk_minp_inside C) (param_disk_minp_outside C) :=
  Set.disjoint_left.mpr fun _ hin hout =>
    Set.disjoint_left.mp Schoenflies.disjoint_inside_outside
      (param_disk_minp_mem_inside_iff.mp hin) (param_disk_minp_mem_outside_iff.mp hout)

/-- Every point off `C` is inside or outside. -/
theorem param_disk_minp_inside_or_outside {C : Set ℂ} {z : ℂ} (zC : z ∉ C) :
    z ∈ param_disk_minp_inside C ∨ z ∈ param_disk_minp_outside C := by
  have off : param_disk_minp_plane z ∈ (param_disk_minp_plane '' C)ᶜ :=
    fun h => zC (param_disk_minp_mem_image.mp h)
  rw [← Schoenflies.inside_union_outside] at off
  exact off

/-- The image of a set missing `C` misses the image of `C`. -/
theorem param_disk_minp_image_subset_compl {C S : Set ℂ} (off : Disjoint S C) :
    param_disk_minp_plane '' S ⊆ (param_disk_minp_plane '' C)ᶜ := by
  rintro _ ⟨w, wS, rfl⟩ wC
  exact Set.disjoint_left.mp off wS (param_disk_minp_mem_image.mp wC)

/-- A preconnected set missing `C` that has one point outside lies outside. -/
theorem param_disk_minp_subset_outside {C S : Set ℂ} (connected : IsPreconnected S)
    (off : Disjoint S C) {x : ℂ} (xS : x ∈ S) (out : x ∈ param_disk_minp_outside C) :
    S ⊆ param_disk_minp_outside C := by
  intro y yS
  have image : IsPreconnected (param_disk_minp_plane '' S) :=
    connected.image _ param_disk_minp_plane.continuous.continuousOn
  have component := image.subset_connectedComponentIn (mem_image_of_mem _ xS)
    (param_disk_minp_image_subset_compl off)
  exact param_disk_minp_mem_outside_iff.mpr
    (Schoenflies.connectedComponentIn_subset_outside (param_disk_minp_mem_outside_iff.mp out)
      (component (mem_image_of_mem _ yS)))

/-- A preconnected set missing `C` that has one point inside lies inside. -/
theorem param_disk_minp_subset_inside {C S : Set ℂ} (connected : IsPreconnected S)
    (off : Disjoint S C) {x : ℂ} (xS : x ∈ S) (ins : x ∈ param_disk_minp_inside C) :
    S ⊆ param_disk_minp_inside C := by
  intro y yS
  have image : IsPreconnected (param_disk_minp_plane '' S) :=
    connected.image _ param_disk_minp_plane.continuous.continuousOn
  have component := image.subset_connectedComponentIn (mem_image_of_mem _ xS)
    (param_disk_minp_image_subset_compl off)
  exact param_disk_minp_mem_inside_iff.mpr
    (Schoenflies.connectedComponentIn_subset_inside (param_disk_minp_mem_inside_iff.mp ins)
      (component (mem_image_of_mem _ yS)))

/-! ### T6: curves in the closed disk -/

/-- **T6, ray form.** If `C ⊆ closedBall 0 1`, every point `z ∉ C` with `1 ≤ ‖z‖` is outside
`C`: the ray `{t z : t ≥ 1}` misses `C` and is unbounded. -/
theorem param_disk_minp_outside_of_one_le {C : Set ℂ} (sub : C ⊆ closedBall (0:ℂ) 1)
    {z : ℂ} (zC : z ∉ C) (large : 1 ≤ ‖z‖) : z ∈ param_disk_minp_outside C := by
  let R : Set ℂ := (fun t : ℝ => (t:ℂ) * z) '' Ici 1
  have continuousRay : Continuous fun t : ℝ => (t:ℂ) * z :=
    Complex.continuous_ofReal.mul continuous_const
  have connectedR : IsPreconnected R :=
    isPreconnected_Ici.image _ continuousRay.continuousOn
  have zR : z ∈ R := ⟨1, mem_Ici.mpr le_rfl, by simp⟩
  have rayNorm (t : ℝ) (ht : (1:ℝ) ≤ t) : ‖(t:ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have offR : Disjoint R C := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ inC
    have ht' : (1:ℝ) ≤ t := ht
    rcases ht'.eq_or_lt with h | h
    · subst h
      exact zC (by simpa using inC)
    · have small := sub inC
      rw [mem_closedBall_zero_iff, rayNorm t ht'] at small
      have grow : t * 1 ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left large (by linarith)
      linarith
  refine param_disk_minp_mem_outside_iff.mpr
    (Schoenflies.mem_outside_iff.mpr ⟨fun h => zC (param_disk_minp_mem_image.mp h), ?_⟩)
  intro bounded
  have image : IsPreconnected (param_disk_minp_plane '' R) :=
    connectedR.image _ param_disk_minp_plane.continuous.continuousOn
  have component := image.subset_connectedComponentIn (mem_image_of_mem _ zR)
    (param_disk_minp_image_subset_compl offR)
  obtain ⟨M, hM⟩ := (bounded.subset component).exists_norm_le
  have tLarge : (1:ℝ) ≤ |M| + 2 := by linarith [abs_nonneg M]
  have member : param_disk_minp_plane (((|M| + 2 : ℝ) : ℂ) * z) ∈ param_disk_minp_plane '' R :=
    mem_image_of_mem _ ⟨|M| + 2, tLarge, rfl⟩
  have bound := hM _ member
  rw [param_disk_minp_plane_norm, rayNorm _ tLarge] at bound
  have grow : (|M| + 2) * 1 ≤ (|M| + 2) * ‖z‖ :=
    mul_le_mul_of_nonneg_left large (by linarith [abs_nonneg M])
  linarith [le_abs_self M]

/-- **T6 (a).** The inside of any set in the closed unit disk lies in the open unit disk. -/
theorem param_disk_minp_inside_subset_ball {C : Set ℂ} (sub : C ⊆ closedBall (0:ℂ) 1) :
    param_disk_minp_inside C ⊆ ball (0:ℂ) 1 := by
  intro z hz
  rw [mem_ball_zero_iff]
  by_contra large
  exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C) hz
    (param_disk_minp_outside_of_one_le sub (param_disk_minp_inside_not_mem hz) (not_lt.mp large))

/-- **T6 (b).** Points of the unit circle off `C` are outside `C`. -/
theorem param_disk_minp_sphere_outside {C : Set ℂ} (sub : C ⊆ closedBall (0:ℂ) 1)
    {z : ℂ} (sphereZ : z ∈ sphere (0:ℂ) 1) (zC : z ∉ C) : z ∈ param_disk_minp_outside C :=
  param_disk_minp_outside_of_one_le sub zC (mem_sphere_zero_iff_norm.mp sphereZ).ge

/-- **T6 (c).** A point joined to the unit circle by a path missing `C` is outside `C`. This
is how CM's escape curve `η` is used. -/
theorem param_disk_minp_outside_of_joinedIn_sphere {C Z : Set ℂ}
    (sub : C ⊆ closedBall (0:ℂ) 1) (off : Disjoint Z C) {a e : ℂ}
    (sphereE : e ∈ sphere (0:ℂ) 1) (joined : JoinedIn Z a e) :
    a ∈ param_disk_minp_outside C := by
  obtain ⟨γ, inZ⟩ := joined
  have connected : IsPreconnected (range γ) := (isConnected_range γ.continuous).isPreconnected
  have offRange : Disjoint (range γ) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact Set.disjoint_left.mp off (inZ t)
  have eRange : e ∈ range γ := ⟨1, γ.target⟩
  have eOut := param_disk_minp_sphere_outside sub sphereE (Set.disjoint_left.mp offRange eRange)
  exact param_disk_minp_subset_outside connected offRange eRange eOut ⟨0, γ.source⟩

/-! ### T1 transported to `ℂ` -/

theorem param_disk_minp_isClosed {C : Set ℂ} (curve : param_disk_minp_jordan C) : IsClosed C := by
  have closed : IsClosed (param_disk_minp_plane ⁻¹' (param_disk_minp_plane '' C)) :=
    (Schoenflies.IsJordanCurve.isClosed curve).preimage param_disk_minp_plane.continuous
  rwa [param_disk_minp_plane.preimage_image] at closed

theorem param_disk_minp_inside_isOpen {C : Set ℂ} (curve : param_disk_minp_jordan C) :
    IsOpen (param_disk_minp_inside C) :=
  (Schoenflies.isOpen_inside (Schoenflies.IsJordanCurve.isClosed curve)).preimage
    param_disk_minp_plane.continuous

theorem param_disk_minp_outside_isOpen {C : Set ℂ} (curve : param_disk_minp_jordan C) :
    IsOpen (param_disk_minp_outside C) :=
  (Schoenflies.isOpen_outside (Schoenflies.IsJordanCurve.isClosed curve)).preimage
    param_disk_minp_plane.continuous

/-- **T1.** The frontier of the inside of a Jordan curve is the curve. -/
theorem param_disk_minp_frontier_inside {C : Set ℂ} (curve : param_disk_minp_jordan C) :
    frontier (param_disk_minp_inside C) = C := by
  have separation := Schoenflies.jordan_curve_theorem curve
  calc frontier (param_disk_minp_inside C)
      = param_disk_minp_plane ⁻¹' frontier (Schoenflies.inside (param_disk_minp_plane '' C)) :=
        (param_disk_minp_plane.preimage_frontier _).symm
    _ = param_disk_minp_plane ⁻¹' (param_disk_minp_plane '' C) := by
        rw [separation.frontier_inside]
    _ = C := param_disk_minp_plane.preimage_image C

/-- **T1.** The frontier of the outside of a Jordan curve is the curve. -/
theorem param_disk_minp_frontier_outside {C : Set ℂ} (curve : param_disk_minp_jordan C) :
    frontier (param_disk_minp_outside C) = C := by
  have separation := Schoenflies.jordan_curve_theorem curve
  calc frontier (param_disk_minp_outside C)
      = param_disk_minp_plane ⁻¹' frontier (Schoenflies.outside (param_disk_minp_plane '' C)) :=
        (param_disk_minp_plane.preimage_frontier _).symm
    _ = param_disk_minp_plane ⁻¹' (param_disk_minp_plane '' C) := by
        rw [separation.frontier_outside]
    _ = C := param_disk_minp_plane.preimage_image C

/-- The inside of a Jordan curve is connected (one region). -/
theorem param_disk_minp_inside_isConnected {C : Set ℂ} (curve : param_disk_minp_jordan C) :
    IsConnected (param_disk_minp_inside C) := by
  have separation := Schoenflies.jordan_curve_theorem curve
  have image : param_disk_minp_plane.symm '' Schoenflies.inside (param_disk_minp_plane '' C) =
      param_disk_minp_inside C := congrFun param_disk_minp_plane.image_symm _
  rw [← image]
  exact separation.isConnected_inside.image _ param_disk_minp_plane.symm.continuous.continuousOn

/-- The closure of the inside of a Jordan curve in the closed disk lies in the closed disk. -/
theorem param_disk_minp_closure_inside_subset {C : Set ℂ} (sub : C ⊆ closedBall (0:ℂ) 1) :
    closure (param_disk_minp_inside C) ⊆ closedBall (0:ℂ) 1 :=
  (closure_mono (param_disk_minp_inside_subset_ball sub)).trans
    (closure_ball (0:ℂ) one_ne_zero).subset

/-! ### T7: the weak maximum principle on open subsets of the disk -/

/-- **T7 (maximum principle).** Let `f` be continuous on the closed unit disk and harmonic on
the open unit disk. On an open `W ⊆ ball 0 1`, `f` is bounded by its bound on `frontier W`. -/
theorem param_disk_minp_le_of_frontier {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {W : Set ℂ} (openW : IsOpen W) (subW : W ⊆ ball (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ frontier W, f z ≤ m) : ∀ z ∈ W, f z ≤ m := by
  have closureSub : closure W ⊆ closedBall (0:ℂ) 1 :=
    (closure_mono subW).trans (closure_ball (0:ℂ) one_ne_zero).subset
  have compact : IsCompact (closure W) :=
    (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure closureSub
  have interiorW : W ⊆ interior (closure W) := openW.subset_interior_iff.mpr subset_closure
  have bound := compact_boundary_maximum_principle compact (u := fun z => f z - m)
    ((continuousF.mono closureSub).sub continuousOn_const)
    (fun x hx border => by
      have frontierX : x ∈ frontier W := by
        rw [openW.frontier_eq]
        exact ⟨hx, fun xW => border (interiorW xW)⟩
      exact sub_nonpos.mpr (edge x frontierX))
    (fun x hx _ localMax => by
      have xBall : x ∈ ball (0:ℂ) 1 := by
        have xInt := interior_mono closureSub hx
        rwa [interior_closedBall (0:ℂ) one_ne_zero] at xInt
      exact harmonic_eventually_constant_at_local_max
        ((harmonicF x xBall).sub (harmonicAt_const m)) localMax)
  intro z hz
  exact sub_nonpos.mp (bound z (subset_closure hz))

/-- **T7 (minimum principle).** -/
theorem param_disk_minp_ge_of_frontier {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {W : Set ℂ} (openW : IsOpen W) (subW : W ⊆ ball (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ frontier W, m ≤ f z) : ∀ z ∈ W, m ≤ f z := by
  have bound := param_disk_minp_le_of_frontier (f := fun z => -f z) continuousF.neg
    (fun z hz => (harmonicF z hz).neg) openW subW (m := -m)
    (fun z hz => neg_le_neg (edge z hz))
  intro z hz
  exact neg_le_neg_iff.mp (bound z hz)

/-! ### Lemma 3.2: the maximum and minimum principle on a Jordan subdomain -/

/-- **Lemma 3.2 (maximum principle on a Jordan subdomain).** Let `f` be continuous on the
closed unit disk and harmonic on the open unit disk, and let `C ⊆ closedBall 0 1` be a Jordan
curve (it may touch the unit circle). If `f ≤ m` on `C`, then `f ≤ m` on the inside of `C`. -/
theorem param_disk_minp_jordan_le {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {C : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, f z ≤ m) : ∀ z ∈ param_disk_minp_inside C, f z ≤ m :=
  param_disk_minp_le_of_frontier continuousF harmonicF (param_disk_minp_inside_isOpen curve)
    (param_disk_minp_inside_subset_ball sub)
    (fun z hz => edge z ((param_disk_minp_frontier_inside curve).subset hz))

/-- **Lemma 3.2 (minimum principle on a Jordan subdomain).** -/
theorem param_disk_minp_jordan_ge {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt f z)
    {C : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, m ≤ f z) : ∀ z ∈ param_disk_minp_inside C, m ≤ f z :=
  param_disk_minp_ge_of_frontier continuousF harmonicF (param_disk_minp_inside_isOpen curve)
    (param_disk_minp_inside_subset_ball sub)
    (fun z hz => edge z ((param_disk_minp_frontier_inside curve).subset hz))

/-- **Lemma 3.2, coordinate form (maximum).** For a map `F : ℂ → Fin 3 → ℝ` continuous on the
closed disk whose `i`-th coordinate is harmonic on the open disk (for an F6 disk, `i = 0` and
`F = surfaceCartesianEquiv ∘ Q`). -/
theorem param_disk_minp_coordinate_jordan_le {F : ℂ → Fin 3 → ℝ} {i : Fin 3}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w i) z)
    {C : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, F z i ≤ m) : ∀ z ∈ param_disk_minp_inside C, F z i ≤ m :=
  param_disk_minp_jordan_le ((continuous_apply i).comp_continuousOn continuousF) harmonicF
    curve sub edge

/-- **Lemma 3.2, coordinate form (minimum).** -/
theorem param_disk_minp_coordinate_jordan_ge {F : ℂ → Fin 3 → ℝ} {i : Fin 3}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonicF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w i) z)
    {C : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, m ≤ F z i) : ∀ z ∈ param_disk_minp_inside C, m ≤ F z i :=
  param_disk_minp_jordan_ge ((continuous_apply i).comp_continuousOn continuousF) harmonicF
    curve sub edge

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_minp_outside_of_one_le
#print axioms TwoAxisHelicoid.param_disk_minp_inside_subset_ball
#print axioms TwoAxisHelicoid.param_disk_minp_outside_of_joinedIn_sphere
#print axioms TwoAxisHelicoid.param_disk_minp_frontier_inside
#print axioms TwoAxisHelicoid.param_disk_minp_le_of_frontier
#print axioms TwoAxisHelicoid.param_disk_minp_ge_of_frontier
#print axioms TwoAxisHelicoid.param_disk_minp_jordan_le
#print axioms TwoAxisHelicoid.param_disk_minp_jordan_ge
#print axioms TwoAxisHelicoid.param_disk_minp_coordinate_jordan_le
#print axioms TwoAxisHelicoid.param_disk_minp_coordinate_jordan_ge
