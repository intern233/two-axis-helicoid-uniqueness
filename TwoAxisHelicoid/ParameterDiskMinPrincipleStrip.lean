import TwoAxisHelicoid.ParameterDiskMinPrincipleWitness
import TwoAxisHelicoid.RegularGraphCoordinates

/-!
# Multivalued-graph strips of the parameter disk and the witness-crossing lemma on a strip

Data (G1)–(G5) of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §1 (the
parameter form of "`Σ_g ⊂ Σ` is an `N`-valued graph", CM I l. 56–61, 1382, 1537), the derivation
of the openness condition (G4) from local injectivity of the horizontal projection (§1, §7
`paramStrip_isOpenAt_of_locallyInjective`), and Lemma 3.1 / "the maximum principle with `η`" in
the strip form used by Props 4.2, 4.5, 4.6 (CM I Lemma II.3.8 (1)–(2) and (D)) and Prop 5.1
(CM I l. 1401–1404).

* `param_disk_minp_polar x = x.1 * exp (i x.2)`, with real part `x.1 cos x.2`, imaginary part
  `x.1 sin x.2` and norm `x.1`.
* `param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂` (G1)–(G5): `φ` is continuous and injective on
  `[r₁, r₂] × [θ₁, θ₂]`, maps it into the open unit disk, is open at interior points, and
  `spatialGraphProjection 0 1 (F (φ x)) = param_disk_minp_polar x`. Consequently
  `F (φ x) 0 = x.1 cos x.2` (`param_disk_minp_strip_coord0`).
* `param_disk_minp_polar_local_inverse`: a continuous local inverse of the polar map at a point
  with `x.1 > 0` (through `Complex.arg`).
* `param_disk_minp_isOpenAt_of_locallyInjective` (G4): openness at interior points follows from
  (G1), (G3), (G5), continuity of `F` on the open disk, and injectivity of the horizontal
  projection `z ↦ spatialGraphProjection 0 1 (F z)` near `φ x`. No 2-D invariance of domain is
  used. `param_disk_minp_strip_of_locallyInjective` assembles the structure.
* `param_disk_minp_strip_escape_side_inside` (Lemma 3.1 on a strip) and the contradictions
  `param_disk_minp_strip_no_witness_above` / `_below`, whose witness condition is stated through
  `x₁.1 * cos x₁.2`.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Polar coordinates -/

/-- `ρ e^{iθ}` for `x = (ρ, θ)`. -/
noncomputable def param_disk_minp_polar (x : ℝ × ℝ) : ℂ :=
  (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)

theorem param_disk_minp_polar_re (x : ℝ × ℝ) :
    (param_disk_minp_polar x).re = x.1 * Real.cos x.2 := by
  rw [param_disk_minp_polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem param_disk_minp_polar_im (x : ℝ × ℝ) :
    (param_disk_minp_polar x).im = x.1 * Real.sin x.2 := by
  rw [param_disk_minp_polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem param_disk_minp_polar_norm {x : ℝ × ℝ} (nonneg : 0 ≤ x.1) :
    ‖param_disk_minp_polar x‖ = x.1 := by
  rw [param_disk_minp_polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg nonneg]

theorem param_disk_minp_projection_re (P : Fin 3 → ℝ) :
    (spatialGraphProjection 0 1 P).re = P 0 := rfl

theorem param_disk_minp_projection_im (P : Fin 3 → ℝ) :
    (spatialGraphProjection 0 1 P).im = P 1 := rfl

/-- A continuous local inverse of the polar map at a point with positive radius:
`w ↦ (‖w‖, x.2 + arg (w e^{-i x.2}))`. It is a right inverse everywhere. -/
theorem param_disk_minp_polar_local_inverse {x : ℝ × ℝ} (positive : 0 < x.1) :
    ∃ Q : ℂ → ℝ × ℝ, ContinuousAt Q (param_disk_minp_polar x) ∧
      Q (param_disk_minp_polar x) = x ∧ ∀ w, param_disk_minp_polar (Q w) = w := by
  let rot : ℂ := Complex.exp (-((x.2 : ℂ) * Complex.I))
  have rotMul : Complex.exp ((x.2 : ℂ) * Complex.I) * rot = 1 := by
    show Complex.exp ((x.2 : ℂ) * Complex.I) * Complex.exp (-((x.2 : ℂ) * Complex.I)) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have rotNorm : ‖rot‖ = 1 := by
    show ‖Complex.exp (-((x.2 : ℂ) * Complex.I))‖ = 1
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have centerRot : param_disk_minp_polar x * rot = (x.1 : ℂ) := by
    rw [param_disk_minp_polar, mul_assoc, rotMul, mul_one]
  refine ⟨fun w => (‖w‖, x.2 + Complex.arg (w * rot)), ?_, ?_, ?_⟩
  · have slit : param_disk_minp_polar x * rot ∈ Complex.slitPlane := by
      rw [centerRot]
      exact Complex.ofReal_mem_slitPlane.mpr positive
    have argAt : ContinuousAt (fun w : ℂ => Complex.arg (w * rot)) (param_disk_minp_polar x) :=
      (Complex.continuousAt_arg slit).comp (f := fun w : ℂ => w * rot)
        (x := param_disk_minp_polar x)
        ((continuous_id.mul continuous_const : Continuous fun w : ℂ => w * rot).continuousAt)
    exact continuous_norm.continuousAt.prodMk (continuousAt_const.add argAt)
  · refine Prod.ext ?_ ?_
    · exact param_disk_minp_polar_norm positive.le
    · show x.2 + Complex.arg (param_disk_minp_polar x * rot) = x.2
      rw [centerRot, Complex.arg_ofReal_of_nonneg positive.le, add_zero]
  · intro w
    have key := Complex.norm_mul_exp_arg_mul_I (w * rot)
    rw [norm_mul, rotNorm, mul_one] at key
    show ((‖w‖ : ℝ) : ℂ) * Complex.exp (((x.2 + Complex.arg (w * rot) : ℝ) : ℂ) * Complex.I) = w
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, key, mul_left_comm, rotMul,
      mul_one]

/-! ### (G1)–(G5) -/

/-- **(G1)–(G5): a multivalued-graph strip in the parameter disk.** `φ` parametrizes, in polar
coordinates `x = (ρ, θ)` of the horizontal plane, the sheets of a multivalued graph inside the
parameter disk of `F : ℂ → Fin 3 → ℝ` (Cartesian coordinates). Heights, gradients and
separations are not part of the data. -/
structure param_disk_minp_strip (F : ℂ → Fin 3 → ℝ) (φ : ℝ × ℝ → ℂ) (r₁ r₂ θ₁ θ₂ : ℝ) :
    Prop where
  pos : 0 < r₁
  radii : r₁ < r₂
  angles : θ₁ < θ₂
  cont : ContinuousOn φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂)
  inj : InjOn φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂)
  disk : MapsTo φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) (ball (0:ℂ) 1)
  isOpenAt : ∀ x ∈ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂, ∀ N ∈ 𝓝 x, φ '' N ∈ 𝓝 (φ x)
  polar : ∀ x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂,
    spatialGraphProjection 0 1 (F (φ x)) = param_disk_minp_polar x

/-- On the strip, `x₁ = ρ cos θ`. -/
theorem param_disk_minp_strip_coord0 {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) : F (φ x) 0 = x.1 * Real.cos x.2 := by
  have h := congrArg Complex.re (strip.polar x hx)
  rw [param_disk_minp_projection_re, param_disk_minp_polar_re] at h
  exact h

/-- On the strip, `x₂ = ρ sin θ`. -/
theorem param_disk_minp_strip_coord1 {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) : F (φ x) 1 = x.1 * Real.sin x.2 := by
  have h := congrArg Complex.im (strip.polar x hx)
  rw [param_disk_minp_projection_im, param_disk_minp_polar_im] at h
  exact h

/-- On the strip, `|Π| = ρ`. -/
theorem param_disk_minp_strip_radius {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) : ‖spatialGraphProjection 0 1 (F (φ x))‖ = x.1 := by
  rw [strip.polar x hx, param_disk_minp_polar_norm (by linarith [strip.pos, hx.1.1])]

/-- The local data of Lemma 3.1 at a box whose closure lies in the open strip. -/
theorem param_disk_minp_strip_local {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂) {ρ θ ε : ℝ}
    (box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)
    (positive : 0 < ε) :
    Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ ∧
      ContinuousOn φ (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∧
      φ '' (Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ∈ 𝓝 (φ (ρ, θ)) := by
  have openSub : Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) ⊆
      Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have interiorSub : Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have center : (ρ, θ) ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
    ⟨⟨(by linarith : ρ - ε < ρ), (by linarith : ρ < ρ + ε)⟩,
      ⟨(by linarith : θ - ε < θ), (by linarith : θ < θ + ε)⟩⟩
  have sub : Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
    openSub.trans (box.trans interiorSub)
  exact ⟨sub, strip.cont.mono sub,
    strip.isOpenAt (ρ, θ) (box (openSub center)) _
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds center)⟩

/-! ### (G4) from local injectivity of the horizontal projection -/

/-- **(G4).** If `φ` is continuous on `[r₁, r₂] × [θ₁, θ₂]` with `r₁ > 0`, maps it into the open
disk, satisfies (G5), `F` is continuous on the open disk, and the horizontal projection
`z ↦ Π (F z)` is injective on a neighbourhood of each `φ x` with `x` interior, then `φ` is open
at interior points. (For an F6 disk the injectivity is
`projection_locally_injective_of_chart_tilt` at tilt `< 1`.) -/
theorem param_disk_minp_isOpenAt_of_locallyInjective {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (pos : 0 < r₁)
    (cont : ContinuousOn φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂))
    (polar : ∀ x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂,
      spatialGraphProjection 0 1 (F (φ x)) = param_disk_minp_polar x)
    (continuousF : ContinuousOn F (ball (0:ℂ) 1))
    (disk : MapsTo φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) (ball (0:ℂ) 1))
    (locInj : ∀ x ∈ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂, ∃ O ∈ 𝓝 (φ x),
      InjOn (fun z => spatialGraphProjection 0 1 (F z)) O) :
    ∀ x ∈ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂, ∀ N ∈ 𝓝 x, φ '' N ∈ 𝓝 (φ x) := by
  intro x hx N hN
  obtain ⟨O, hO, inj⟩ := locInj x hx
  have openI : IsOpen (Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂) := isOpen_Ioo.prod isOpen_Ioo
  have subI : Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ ⊆ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have xD : x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ := subI hx
  have φAt : ContinuousAt φ x := cont.continuousAt (mem_of_superset (openI.mem_nhds hx) subI)
  have smallMem : N ∩ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ ∩ φ ⁻¹' O ∈ 𝓝 x :=
    inter_mem (inter_mem hN (openI.mem_nhds hx)) (φAt.preimage_mem_nhds hO)
  obtain ⟨Q, QAt, Qx, polarQ⟩ := param_disk_minp_polar_local_inverse (x := x) (pos.trans hx.1.1)
  have GAt : ContinuousAt (fun z => spatialGraphProjection 0 1 (F z)) (φ x) :=
    (spatialGraphProjection 0 1).continuous.continuousAt.comp (f := F) (x := φ x)
      (continuousF.continuousAt (isOpen_ball.mem_nhds (disk xD)))
  have Gx : spatialGraphProjection 0 1 (F (φ x)) = param_disk_minp_polar x := polar x xD
  have QAt' : ContinuousAt Q (spatialGraphProjection 0 1 (F (φ x))) := by
    rw [Gx]
    exact QAt
  have QGAt : ContinuousAt (fun z => Q (spatialGraphProjection 0 1 (F z))) (φ x) :=
    QAt'.comp (f := fun z => spatialGraphProjection 0 1 (F z)) (x := φ x) GAt
  have smallMem' : N ∩ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ ∩ φ ⁻¹' O ∈
      𝓝 (Q (spatialGraphProjection 0 1 (F (φ x)))) := by
    rw [Gx, Qx]
    exact smallMem
  have nearMem : (fun z => Q (spatialGraphProjection 0 1 (F z))) ⁻¹'
      (N ∩ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ ∩ φ ⁻¹' O) ∈ 𝓝 (φ x) :=
    QGAt.preimage_mem_nhds smallMem'
  refine mem_of_superset (inter_mem hO nearMem) ?_
  rintro v ⟨vO, vNear⟩
  have vNear' : Q (spatialGraphProjection 0 1 (F v)) ∈
      N ∩ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂ ∩ φ ⁻¹' O := vNear
  obtain ⟨⟨vN, vI⟩, vφO⟩ := vNear'
  have vφO' : φ (Q (spatialGraphProjection 0 1 (F v))) ∈ O := vφO
  refine ⟨Q (spatialGraphProjection 0 1 (F v)), vN, ?_⟩
  apply inj vφO' vO
  show spatialGraphProjection 0 1 (F (φ (Q (spatialGraphProjection 0 1 (F v))))) =
    spatialGraphProjection 0 1 (F v)
  rw [polar _ (subI vI), polarQ]

/-- **Assembling (G1)–(G5)** with (G4) derived from local injectivity of the horizontal
projection. -/
theorem param_disk_minp_strip_of_locallyInjective {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (pos : 0 < r₁) (radii : r₁ < r₂) (angles : θ₁ < θ₂)
    (cont : ContinuousOn φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂))
    (inj : InjOn φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂))
    (disk : MapsTo φ (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) (ball (0:ℂ) 1))
    (polar : ∀ x ∈ Icc r₁ r₂ ×ˢ Icc θ₁ θ₂,
      spatialGraphProjection 0 1 (F (φ x)) = param_disk_minp_polar x)
    (continuousF : ContinuousOn F (ball (0:ℂ) 1))
    (locInj : ∀ x ∈ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂, ∃ O ∈ 𝓝 (φ x),
      InjOn (fun z => spatialGraphProjection 0 1 (F z)) O) :
    param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂ :=
  ⟨pos, radii, angles, cont, inj, disk,
    param_disk_minp_isOpenAt_of_locallyInjective pos cont polar continuousF disk locInj, polar⟩

/-! ### Lemma 3.1 and the maximum principle with `η` on a strip -/

/-- **Lemma 3.1 on a strip.** The closed box `[ρ - ε, ρ + ε] × [θ - ε, θ + ε]` lies in the open
strip, `C ⊆ closedBall 0 1` is a Jordan curve crossing the strip exactly along `x.1 = ρ` in the
open box, and a point `x₀` of the inner half box is joined to the unit circle by a path in a set
`Z` missing `C`. Then the image of the outer half box is inside `C`. -/
theorem param_disk_minp_strip_escape_side_inside {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1)
    {ρ θ ε : ℝ} (box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e) :
    φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C := by
  have positive : 0 < ε := by linarith [inner.1.1, inner.1.2]
  obtain ⟨_, cont, openAt⟩ := param_disk_minp_strip_local strip box positive
  exact param_disk_minp_escape_side_inside_of_joinedIn curve sub cont openAt crossing inner off
    sphereE escape

/-- **Lemma 3.1 on a strip, in the form of the spec §7** (`paramStrip_escape_side_inside`):
the radial inner point `φ (ρ - t, θ)` is joined to the unit circle in `Cᶜ`. -/
theorem param_disk_minp_strip_escape_radial_inside {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂)
    {C : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1)
    {ρ θ ε : ℝ} (box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {t : ℝ} (ht : t ∈ Ioo 0 ε) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Cᶜ (φ (ρ - t, θ)) e) :
    φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C := by
  obtain ⟨_, cont, openAt⟩ := param_disk_minp_strip_local strip box (ht.1.trans ht.2)
  exact param_disk_minp_escape_radial_inside curve sub cont openAt crossing ht sphereE escape

/-- **Maximum principle with `η` on a strip (Props 4.2, 4.5, 4.6).** `F` is continuous on the
closed disk with `x₁ = F · 0` harmonic on the open disk, `x₁ ≤ m` on the Jordan curve `C`, the
curve crosses the strip along `x.1 = ρ` near `(ρ, θ)`, the inner side escapes to the unit
circle off `C`. Then no point `x₁` of the outer half box has `m < x₁.1 cos x₁.2`. -/
theorem param_disk_minp_strip_no_witness_above {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂)
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, F z 0 ≤ m)
    {ρ θ ε : ℝ} (box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (witness : m < x₁.1 * Real.cos x₁.2) : False := by
  have positive : 0 < ε := by linarith [inner.1.1, inner.1.2]
  obtain ⟨domain, cont, openAt⟩ := param_disk_minp_strip_local strip box positive
  have outerBox : x₁ ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
    ⟨⟨by linarith [outer.1.1], outer.1.2⟩, outer.2⟩
  rw [← param_disk_minp_strip_coord0 strip (domain outerBox)] at witness
  exact param_disk_minp_coordinate_no_witness_above continuousF harmonic₁ curve sub edge cont
    openAt crossing inner off sphereE escape outer witness

/-- **Minimum principle with `η` on a strip (Prop 5.1).** -/
theorem param_disk_minp_strip_no_witness_below {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ}
    {r₁ r₂ θ₁ θ₂ : ℝ} (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂)
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {C Z : Set ℂ} (curve : param_disk_minp_jordan C) (sub : C ⊆ closedBall (0:ℂ) 1) {m : ℝ}
    (edge : ∀ z ∈ C, m ≤ F z 0)
    {ρ θ ε : ℝ} (box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    (off : Disjoint Z C) {e : ℂ} (sphereE : e ∈ sphere (0:ℂ) 1)
    (escape : JoinedIn Z (φ x₀) e)
    {x₁ : ℝ × ℝ} (outer : x₁ ∈ Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε))
    (witness : x₁.1 * Real.cos x₁.2 < m) : False := by
  have positive : 0 < ε := by linarith [inner.1.1, inner.1.2]
  obtain ⟨domain, cont, openAt⟩ := param_disk_minp_strip_local strip box positive
  have outerBox : x₁ ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε) :=
    ⟨⟨by linarith [outer.1.1], outer.1.2⟩, outer.2⟩
  rw [← param_disk_minp_strip_coord0 strip (domain outerBox)] at witness
  exact param_disk_minp_coordinate_no_witness_below continuousF harmonic₁ curve sub edge cont
    openAt crossing inner off sphereE escape outer witness

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_minp_polar_local_inverse
#print axioms TwoAxisHelicoid.param_disk_minp_strip_coord0
#print axioms TwoAxisHelicoid.param_disk_minp_strip_radius
#print axioms TwoAxisHelicoid.param_disk_minp_isOpenAt_of_locallyInjective
#print axioms TwoAxisHelicoid.param_disk_minp_strip_of_locallyInjective
#print axioms TwoAxisHelicoid.param_disk_minp_strip_escape_side_inside
#print axioms TwoAxisHelicoid.param_disk_minp_strip_escape_radial_inside
#print axioms TwoAxisHelicoid.param_disk_minp_strip_no_witness_above
#print axioms TwoAxisHelicoid.param_disk_minp_strip_no_witness_below
