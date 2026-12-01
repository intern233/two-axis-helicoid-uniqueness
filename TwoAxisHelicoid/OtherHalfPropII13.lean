import TwoAxisHelicoid.OtherHalfPropII13a
import TwoAxisHelicoid.OtherHalfThm14

/-!
# Nodes D4 + D5 Assembly — CM IV Proposition II.1.3(a)+(b) (`OtherHalfPropII13`)

Combines:
* **Node D6 (`OtherHalfLemmaII11`)**: `E₀ ∩ Σ ⊂ Σ_{0, C_s r₀}` unconditionally on `T_I`;
* **Node D4 (`OtherHalfPropII13a`)**: every component of `E₁ ∩ Σ` is a global graph over
  `(r_in, r_out) × (φ_a, φ_b)`, and there are finitely many strictly ordered sheets `g 0 > … > g (m-1)`;
* **Node D5 (`OtherHalfThm14` = Theorem 1.4 = Lemma A + Lemma B)**: uniqueness (`m = 1`) and
  opposite orientation (`N_V 2 < 0` on `g 0`) inside a thin tilted slab, completely E-free and
  unconditional on `T_I`;
* **Lemma A (`OtherHalfLemmaA`)**: inner-radius reduction & global orientation transfer from `r_in'`
  down to any `0 < r_in ≤ r_in'`.

Main exports:
1. `otherHalf_locallyInjectiveAt_of_nonvertical_normal`: `TubeUnitNormalAt Y q n` with `n 2 ≠ 0`
   implies `LocallyInjectiveAt (spatialGraphProjection 0 1 ∘ Y) q`.
2. `otherHalf_fr_away_of_outer_bound`: derives `otherHalf_propII13a`'s frontier-avoidance hypothesis
   from an outer sphere bound on `frontier V`.
3. `otherHalf_propII13_complete`: **Full CM IV Proposition II.1.3(a)+(b)** — whenever `E₁ ∩ Y '' V`
   is nonempty, it is a SINGLE connected, oppositely oriented multivalued graph `g` strictly
   interleaved `u(ρ, φ + 2π) < g(ρ, φ) < u(ρ, φ)` and disjoint from `Σ₁`.
4. `otherHalf_propII13_option1_double_spiral`: **Option 1 inner `(N - 2)`-sheet vs full `N`-sheet
   double-spiral decomposition** (matching `ThinSlabOtherHalfData` v3), proving non-vacuity of the
   1-turn top and bottom buffers in `(Ehat ∩ Y '' V) \ closure E_inner`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Local horizontal injectivity from non-vertical unit normal & outer-frontier helper -/

/-- Any point `q` of a regularly immersed surface with a non-vertical unit normal (`n 2 ≠ 0`)
has locally injective horizontal projection `spatialGraphProjection 0 1 ∘ Y`. -/
theorem otherHalf_locallyInjectiveAt_of_nonvertical_normal
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {q : M} {n : 𝔼}
    (hunit : TubeUnitNormalAt Y q n) (hn2 : n 2 ≠ 0) :
    LocallyInjectiveAt (fun p => spatialGraphProjection 0 1 (Y p)) q := by
  obtain ⟨_, d, hd_reg, hq_src, hd_orth⟩ := hunit
  let w₀ : ℂ := d q
  have hw₀_tgt : w₀ ∈ d.target := d.map_source hq_src
  obtain ⟨hsm, hinj⟩ := hd_reg w₀ hw₀_tgt
  let f : ℂ → Fin 3 → ℝ := Y ∘ d.symm
  let P : ℂ → ℂ := spatialGraphProjection 0 1 ∘ f
  let L : ℂ →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp (fderiv ℝ f w₀)
  have hP_strict : HasStrictFDerivAt P L w₀ :=
    (spatialGraphProjection 0 1).hasStrictFDerivAt.comp w₀ (hsm.hasStrictFDerivAt (by simp))
  have hL_inj : Injective L := by
    intro v₁ v₂ heq
    have h0 : L (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    have h00 : fderiv ℝ f w₀ (v₁ - v₂) 0 = 0 := by
      simpa [L, spatialGraphProjection] using hre
    have h01 : fderiv ℝ f w₀ (v₁ - v₂) 1 = 0 := by
      simpa [L, spatialGraphProjection] using him
    have hfc_fderiv : fderiv ℝ (coordinateToEuclidean ∘ Y ∘ d.symm) w₀ =
        coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ f w₀) :=
      (coordinateToEuclidean.hasFDerivAt.comp w₀ (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
    have horth : ⟪n, coordinateToEuclidean (fderiv ℝ f w₀ (v₁ - v₂))⟫ = 0 := by
      have h1 := hd_orth (v₁ - v₂)
      change ⟪n, fderiv ℝ (coordinateToEuclidean ∘ Y ∘ d.symm) w₀ (v₁ - v₂)⟫ = 0 at h1
      rwa [hfc_fderiv, ContinuousLinearMap.comp_apply] at h1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [star_trivial, dotProduct, Fin.sum_univ_three] at horth
    have hc0 : (coordinateToEuclidean (fderiv ℝ f w₀ (v₁ - v₂))) 0 = 0 := h00
    have hc1 : (coordinateToEuclidean (fderiv ℝ f w₀ (v₁ - v₂))) 1 = 0 := h01
    rw [hc0, hc1, zero_mul, zero_mul, add_zero, zero_add] at horth
    have h02 : fderiv ℝ f w₀ (v₁ - v₂) 2 = 0 := by
      have : n 2 * (fderiv ℝ f w₀ (v₁ - v₂) 2) = 0 := by simpa [mul_comm] using horth
      exact (mul_eq_zero.mp this).resolve_left hn2
    have hfv : fderiv ℝ f w₀ (v₁ - v₂) = 0 := by
      ext i; fin_cases i
      · exact h00
      · exact h01
      · exact h02
    have hsub0 : v₁ - v₂ = 0 := hinj (by rw [hfv, map_zero])
    exact sub_eq_zero.mp hsub0
  let E : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL_inj).toContinuousLinearEquiv
  have hEL : (E : ℂ →L[ℝ] ℂ) = L := by ext v; rfl
  have hP_strictE : HasStrictFDerivAt P (E : ℂ →L[ℝ] ℂ) w₀ := hEL.symm ▸ hP_strict
  let e := hP_strictE.toOpenPartialHomeomorph P
  have hw₀_e : w₀ ∈ e.source := hP_strictE.mem_toOpenPartialHomeomorph_source
  let O : Set M := d.source ∩ d ⁻¹' e.source
  have hO_open : IsOpen O := d.continuousOn.isOpen_inter_preimage d.open_source e.open_source
  have hqO : q ∈ O := ⟨hq_src, hw₀_e⟩
  refine ⟨O, hO_open.mem_nhds hqO, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hPeq : P (d p₁) = P (d p₂) := by
    dsimp only [P, f, Function.comp_apply]
    rw [d.left_inv hp₁.1, d.left_inv hp₂.1]
    exact hEq
  have hd_eq : d p₁ = d p₂ := e.injOn hp₁.2 hp₂.2 hPeq
  have := congrArg d.symm hd_eq
  rwa [d.left_inv hp₁.1, d.left_inv hp₂.1] at this

/-- Derives `otherHalf_propII13a`'s frontier-avoidance condition from an outer sphere bound on
`frontier V` and vertical bounds on `u` at the midpoint `((r_in + r_out)/2, (φ_a + φ_b)/2)`. -/
theorem otherHalf_fr_away_of_outer_bound
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {V : Set M}
    {r_in r_out φ_a φ_b M_z : ℝ} {u : ℝ × ℝ → ℝ}
    (hr_pos : 0 < r_in) (hr_lt : r_in < r_out) (hMz : 0 ≤ M_z)
    (hu_lo : |u ((r_in + r_out) / 2, (φ_a + φ_b) / 2 + 2 * Real.pi)| ≤ M_z)
    (hu_hi : |u ((r_in + r_out) / 2, (φ_a + φ_b) / 2)| ≤ M_z)
    (hFr : ∀ q ∈ frontier V, r_out + M_z < dist (coordinateToEuclidean (Y q)) 0) :
    ∀ q ∈ frontier V, ∀ t ∈ Icc (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2 + 2 * Real.pi))
        (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2)),
      Y q ≠ otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t) := by
  intro q hq t ht hEq
  have hdist := hFr q hq
  rw [dist_zero_right, hEq] at hdist
  have ht_abs : |t| ≤ M_z := abs_le.mpr ⟨by linarith [(abs_le.mp hu_lo).1, ht.1],
    by linarith [(abs_le.mp hu_hi).2, ht.2]⟩
  have hρ_pos : 0 < (r_in + r_out) / 2 := by linarith
  have hnorm_le : ‖coordinateToEuclidean (otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t))‖ ≤
      (r_in + r_out) / 2 + M_z := by
    have hsq : ‖coordinateToEuclidean (otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t))‖ ^ 2 =
        ((r_in + r_out) / 2) ^ 2 + t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change ((r_in + r_out) / 2 * Real.cos ((φ_a + φ_b) / 2)) ^ 2 +
          ((r_in + r_out) / 2 * Real.sin ((φ_a + φ_b) / 2)) ^ 2 + t ^ 2 = _
      have hsc := Real.cos_sq_add_sin_sq ((φ_a + φ_b) / 2)
      nlinarith
    have htsq : t ^ 2 ≤ M_z ^ 2 := by have := abs_le.mp ht_abs; nlinarith
    have hle : ‖coordinateToEuclidean (otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t))‖ ^ 2 ≤
        ((r_in + r_out) / 2 + M_z) ^ 2 := by rw [hsq]; nlinarith
    nlinarith [norm_nonneg (coordinateToEuclidean (otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t)))]
  linarith

/-! ### 2. Full CM IV Proposition II.1.3(a)+(b) (Nodes D4 + D5 + Lemma A) -/

/-- **Nodes D4 + D5 Assembly — Full CM IV Proposition II.1.3(a)+(b) (E-free, X21/X23/X24,
unconditional on `T_I`).**

Given an embedded minimal disk `V` in a thin tilted slab containing a decreasing multivalued
spiral `Σ₁ = graph(u)` over `[r_in, r_out] × [φ_a, φ_b + 2π]` with continuous unit normal `N_V`
pointing up on `Σ₁` and non-vertical on `E₁ ∩ Y '' V`, local horizontal graphicality on `E₁ ∩ Y '' V`
(CM I Thm III.2.4), and an inner scale `r_in ≤ r_in'` with `otherHalfCs * r_in' ≤ ρ*/4`,
`2 * ρ* ≤ r_out`, and `OtherHalfTwoValuedGraph r_in' ((φ_a + φ_b)/2 - π) u`:

Whenever `E₁ ∩ Y '' V` is **nonempty** (CM's first sentence), it is a **single** connected
continuous multivalued graph `Σ₂ = graph(g)` over `(r_in, r_out) × (φ_a, φ_b)` that is:
1. strictly interleaved `u(ρ, φ + 2π) < g(ρ, φ) < u(ρ, φ)`,
2. disjoint from `Σ₁`, and
3. globally **oppositely oriented** to `Σ₁` (`N_V 2 < 0` everywhere on `Σ₂`)! -/
theorem otherHalf_propII13_complete
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (hpath : ∀ a b : M, Joined a b)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {r_in r_in' r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hr_le : r_in ≤ r_in')
    {ρstar : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in' : otherHalfCs * r_in' ≤ ρstar / 4)
    (hr_out : 2 * ρstar ≤ r_out)
    (hφ_span : φ_a + 8 * Real.pi ≤ φ_b)
    (hG_2val : OtherHalfTwoValuedGraph r_in' ((φ_a + φ_b) / 2 - Real.pi) u)
    (away : ∀ q ∈ frontier V, 4 * ρstar < dist (coordinateToEuclidean (Y q)) 0)
    (hFr_away : ∀ q ∈ frontier V, ∀ t ∈ Icc (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2 + 2 * Real.pi))
        (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2)),
      Y q ≠ otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t))
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hLoc : OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u)
    {N_V : M → 𝔼} (hNV_cont : ContinuousOn N_V V)
    (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    (hNV_up_U : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x) → 0 < N_V q 2)
    (hNV_ne_E1 : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u → N_V q 2 ≠ 0)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_slab : ∀ q ∈ V, |⟪V_s, coordinateToEuclidean (Y q) - c_s⟫| ≤ H_slab)
    (hNonempty : (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V).Nonempty) :
    IsConnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) ∧
    ∃ g : ℝ × ℝ → ℝ,
      ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
      otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V =
        otherHalfStripGraph r_in r_out φ_a φ_b g ∧
      Disjoint (otherHalfStripGraph r_in r_out φ_a φ_b g)
        ((fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, u x)) ''
          (Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi))) ∧
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g x) → N_V q 2 < 0) := by
  classical
  -- Step 1 (Node D4): Apply `otherHalf_propII13a` on `(r_in, r_out) × (φ_a, φ_b)`.
  have hU_on_V : ∀ x ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      ∃ m ∈ V, Y m = otherHalfBandMap (x.1, x.2, u x) ∧
        LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) m := by
    intro x hx
    have hxIcc : x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    obtain ⟨m, hmV, hYm⟩ := hU_in_V x hxIcc
    exact ⟨m, hmV, hYm, otherHalf_locallyInjectiveAt_of_nonvertical_normal (hNV_unit m hmV)
      (hNV_up_U x hxIcc m hmV hYm).ne'⟩
  obtain ⟨_, m, g_arr, hS_full, hUnion_eq⟩ := otherHalf_propII13a embedded hB hU_on_V hLoc hFr_away
  -- Since `E₁ ∩ Y '' V` is nonempty, `1 ≤ m`!
  have hm_pos : 1 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm0 : m = 0 := by omega
    obtain ⟨P, hP⟩ := hNonempty
    rw [hUnion_eq] at hP
    obtain ⟨i, _⟩ := mem_iUnion.mp hP
    exact Nat.not_lt_zero i.1 (hm0 ▸ i.2)
  -- Step 2: Restrict `hS_full` to `(r_in', r_out)` and apply Node D5 (`otherHalf_thm14`)!
  have hStrip_sub : otherHalfBandStrip r_in' r_out φ_a φ_b ⊆ otherHalfBandStrip r_in r_out φ_a φ_b :=
    fun x hx => ⟨⟨hr_le.trans_lt hx.1.1, hx.1.2⟩, hx.2⟩
  have hDomU_sub : Icc r_in' r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) ⊆
      Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
    fun x hx => ⟨⟨hr_le.trans hx.1.1, hx.1.2⟩, hx.2⟩
  have hr_in'_pos : 0 < r_in' := hB.r_in_pos.trans_le hr_le
  have hr_in'_lt : r_in' < r_out := by
    have hCs := otherHalfCs_gt_two
    nlinarith only [hCs, hr_in'_pos, hr_in', hr_out, hρ_pos]
  have hB' : OtherHalfBand r_in' r_out φ_a φ_b u :=
    ⟨hr_in'_pos, hr_in'_lt, hB.angles, hB.continuousU.mono hDomU_sub,
      fun ρ hρ φ hφ => hB.strictSep ρ ⟨hr_le.trans hρ.1, hρ.2⟩ φ hφ⟩
  have hS' : OtherHalfOrderedSheets r_in' r_out φ_a φ_b u g_arr :=
    ⟨hB', fun l => (hS_full.continuousG l).mono hStrip_sub,
      fun l x hx => hS_full.between l x (hStrip_sub hx),
      fun i j hij x hx => hS_full.ordered i j hij x (hStrip_sub hx)⟩
  have hG_in_V_full : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g_arr l x) := fun l x hx => by
    have hmem : otherHalfBandMap (x.1, x.2, g_arr l x) ∈
        otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V := by
      rw [hUnion_eq]
      exact mem_iUnion.mpr ⟨l, ⟨x, hx, rfl⟩⟩
    obtain ⟨q, hqV, hYq⟩ := hmem.2
    exact ⟨q, hqV, hYq⟩
  have hNV_ne_G_full : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g_arr l x) → N_V q 2 ≠ 0 := fun l x hx q hqV hYq =>
    hNV_ne_E1 q hqV ⟨(x.1, x.2, g_arr l x), ⟨hx.1, hx.2, (hS_full.between l x hx).1, (hS_full.between l x hx).2⟩, hYq.symm⟩
  obtain ⟨hm1, hneg'⟩ := otherHalf_thm14 embedded hpath regular minimal openV H hH hm_pos hS'
    hρ_pos hr_in' hr_out hφ_span hG_2val away
    (fun x hx => hU_in_V x (hDomU_sub hx))
    (fun l x hx => hG_in_V_full l x (hStrip_sub hx))
    hNV_cont hNV_unit
    (fun x hx => hNV_up_U x (hDomU_sub hx))
    (fun l x hx => hNV_ne_G_full l x (hStrip_sub hx))
    hH_pos hH_le hV_unit hV_tilt hV_slab
  -- Step 3: `m = 1` gives `E₁ ∩ Y '' V = graph (g_arr 0)` globally, and Lemma A transfers `N_V 2 < 0`!
  let i0 : Fin m := ⟨0, by omega⟩
  let g : ℝ × ℝ → ℝ := g_arr i0
  have hEq_single : otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V =
      otherHalfStripGraph r_in r_out φ_a φ_b g := by
    rw [hUnion_eq]
    ext P; constructor
    · intro hP
      obtain ⟨i, hi⟩ := mem_iUnion.mp hP
      have hi0 : i = i0 := Fin.ext (by omega)
      rwa [hi0] at hi
    · intro hP
      exact mem_iUnion.mpr ⟨i0, hP⟩
  have hPreconn : IsPreconnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := by
    rw [hEq_single]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (otherHalfBandMap_continuous.comp_continuousOn
        (continuousOn_fst.prodMk (continuousOn_snd.prodMk (hS_full.continuousG i0))))
  have hConn : IsConnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) :=
    ⟨hNonempty, hPreconn⟩
  -- Disjointness from `Σ₁`: every point of `graph g` lies in `otherHalfBandSpace`, whereas `Σ₁` misses `otherHalfBandSpace`!
  have hDisj : Disjoint (otherHalfStripGraph r_in r_out φ_a φ_b g)
      ((fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, u x)) ''
        (Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    -- Compare polar radius and angle modulo `2π`!
    have hproj := congrArg (spatialGraphProjection 0 1) hEq
    rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj
    have hrx : 0 < x.1 := hB.r_in_pos.trans hx.1.1
    have hry : 0 < y.1 := hB.r_in_pos.trans hy.1.1
    have hnorm := congrArg norm hproj
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrx.le, Real.norm_of_nonneg hry.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    have hexp : Complex.exp ((y.2 : ℂ) * I) = Complex.exp ((x.2 : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hry.ne') (by simpa [hnorm] using hproj)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : y.2 - x.2 = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im (show ((y.2 - x.2 : ℝ) : ℂ) * I = ((k : ℝ) * (2 * Real.pi) : ℝ) * I by
        push_cast; linear_combination hk)
      simpa using this
    have hu_eq : u y = g x := congrArg (fun p : Fin 3 → ℝ => p 2) hEq
    have hbet := hS_full.between i0 x hx
    -- Helper: iterated strict decrease of `u` in `2π` steps!
    have hdecrN : ∀ (n : ℕ) (ρ φ : ℝ), ρ ∈ Icc r_in r_out →
        φ_a ≤ φ → φ + (n : ℝ) * (2 * Real.pi) ≤ φ_b + 2 * Real.pi →
        u (ρ, φ + (n : ℝ) * (2 * Real.pi)) ≤ u (ρ, φ) := fun n => by
      induction n with
      | zero => intro ρ φ _ _ _; simp
      | succ n ih =>
        intro ρ φ hρ hlo hhi
        have hhi' : φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi ≤ φ_b + 2 * Real.pi := by
          have : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
            push_cast; ring
          linarith
        have hstep := hB.strictSep ρ hρ (φ + (n : ℝ) * (2 * Real.pi))
          ⟨by nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith⟩
        have hprev := ih ρ φ hρ hlo (by linarith [Real.pi_pos])
        have hrew : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
          push_cast; ring
        rw [hrew]; linarith
    by_cases hk0 : k ≤ 0
    · -- `k ≤ 0`: `x.2 = y.2 + (-k) * 2π`, so `u x ≤ u (x.1, y.2) = u y = g x < u x`!
      let n : ℕ := (-k).toNat
      have hn : (n : ℝ) = -(k : ℝ) := by
        have : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hx2 : x.2 = y.2 + (n : ℝ) * (2 * Real.pi) := by rw [hn]; linarith
      have hle := hdecrN n x.1 y.2 ⟨hx.1.1.le, hx.1.2.le⟩ hy.2.1.le (by rw [← hx2]; linarith [hx.2.2, Real.pi_pos])
      have hy_eq : y = (x.1, y.2) := Prod.ext hnorm rfl
      rw [← hx2] at hle
      rw [← hy_eq, hu_eq] at hle
      linarith [hbet.2]
    · -- `k ≥ 1`: `y.2 = (x.2 + 2π) + (k - 1) * 2π`, so `g x = u y ≤ u (x.1, x.2 + 2π) < g x`!
      let n : ℕ := (k - 1).toNat
      have hn : (n : ℝ) = (k : ℝ) - 1 := by
        have : (n : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hy2 : y.2 = (x.2 + 2 * Real.pi) + (n : ℝ) * (2 * Real.pi) := by rw [hn]; linarith
      have hle := hdecrN n x.1 (x.2 + 2 * Real.pi) ⟨hx.1.1.le, hx.1.2.le⟩
        (by linarith [hx.2.1, Real.pi_pos]) (by rw [← hy2]; exact hy.2.2.le)
      have hy_eq : y = (x.1, x.2 + 2 * Real.pi + (n : ℝ) * (2 * Real.pi)) := Prod.ext hnorm hy2
      rw [← hy_eq, hu_eq] at hle
      linarith [hbet.1]
  -- Transfer `N_V 2 < 0` from `(r_in', r_out)` to ALL of `(r_in, r_out)` via `otherHalf_lemmaA_orientation_transfer`!
  let instNE : Nonempty M := by
    obtain ⟨_, _, q, _, _⟩ := hNonempty
    exact ⟨q⟩
  let ν : (Fin 3 → ℝ) → ℝ := fun P => N_V (invFun Y P) 2
  have hinv_spec : ∀ P ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V,
      invFun Y P ∈ V ∧ Y (invFun Y P) = P := fun P ⟨_, q, hqV, hYq⟩ => by
    have heq : invFun Y P = q := by rw [← hYq]; exact leftInverse_invFun embedded.injective q
    rw [heq]; exact ⟨hqV, hYq⟩
  have hν_cont : ContinuousOn ν (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := by
    have hinv_cont : ContinuousOn (invFun Y) (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous (Y ∘ fun P : ↥(otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) => invFun Y P.1) := by
        have heq : (Y ∘ fun P : ↥(otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) => invFun Y P.1) =
            Subtype.val := funext fun P => (hinv_spec P.1 P.2).2
        rw [heq]; exact continuous_subtype_val
      exact embedded.isEmbedding.continuous_iff.mpr hcomp
    exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      (hNV_cont.comp hinv_cont fun P hP => (hinv_spec P hP).1)
  have hNonempty' : (otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ Y '' V).Nonempty := by
    let x' : ℝ × ℝ := ((r_in' + r_out) / 2, (φ_a + φ_b) / 2)
    have hx' : x' ∈ otherHalfBandStrip r_in' r_out φ_a φ_b :=
      ⟨⟨by dsimp [x']; linarith, by dsimp [x']; linarith⟩,
       ⟨by dsimp [x']; linarith [hB.angles], by dsimp [x']; linarith [hB.angles]⟩⟩
    obtain ⟨q, hqV, hYq⟩ := hG_in_V_full i0 x' (hStrip_sub hx')
    exact ⟨Y q, ⟨(x'.1, x'.2, g x'), ⟨hx'.1, hx'.2, (hS'.between i0 x' hx').1, (hS'.between i0 x' hx').2⟩, hYq.symm⟩,
      ⟨q, hqV, rfl⟩⟩
  have hν_neg' : ∀ P ∈ otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ Y '' V, ν P < 0 := by
    intro P ⟨hPE', q, hqV, hYq⟩
    have hPE : P ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V := by
      obtain ⟨p, ⟨⟨h1, h2⟩, h3, h4, h5⟩, rfl⟩ := hPE'
      exact ⟨⟨p, ⟨⟨hr_le.trans_lt h1, h2⟩, h3, h4, h5⟩, rfl⟩, ⟨q, hqV, hYq⟩⟩
    rw [hEq_single] at hPE
    obtain ⟨x, hxS, hPx⟩ := hPE
    have hxS' : x ∈ otherHalfBandStrip r_in' r_out φ_a φ_b := by
      obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpEq⟩ := hPE'
      have hp_coord : p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
        ⟨⟨hr_le.trans_lt hp1.1, hp1.2⟩, hp2, hp3, hp4⟩
      have hx_coord : (x.1, x.2, g x) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
        ⟨hxS.1, hxS.2, (hS_full.between i0 x hxS).1, (hS_full.between i0 x hxS).2⟩
      have heq_c := hB.map_injOn hx_coord hp_coord (hPx.trans hpEq.symm)
      have hx1 : x.1 = p.1 := congrArg Prod.fst heq_c
      exact ⟨by rw [hx1]; exact hp1, hxS.2⟩
    have hinv_q : invFun Y P = q := by rw [← hYq]; exact leftInverse_invFun embedded.injective q
    change N_V (invFun Y P) 2 < 0
    rw [hinv_q]
    exact hneg' x hxS' q hqV (hYq.trans hPx.symm)
  have hν_neg_all := otherHalf_lemmaA_orientation_transfer hr_le hPreconn hNonempty' hν_cont
    (fun P hP => hNV_ne_E1 (invFun Y P) (hinv_spec P hP).1 (by rw [(hinv_spec P hP).2]; exact hP.1))
    hν_neg'
  refine ⟨hConn, g, hS_full.continuousG i0, hS_full.between i0, hEq_single, hDisj, fun x hx q hqV hYq => ?_⟩
  have hP_mem : Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V :=
    ⟨⟨(x.1, x.2, g x), ⟨hx.1, hx.2, (hS_full.between i0 x hx).1, (hS_full.between i0 x hx).2⟩, hYq.symm⟩,
      ⟨q, hqV, rfl⟩⟩
  have hlt := hν_neg_all (Y q) hP_mem
  have hinv_q : invFun Y (Y q) = q := leftInverse_invFun embedded.injective q
  change N_V (invFun Y (Y q)) 2 < 0 at hlt
  rwa [hinv_q] at hlt

/-! ### 3. Option 1 Double-Spiral Inner `(N - 2)`-Sheet vs Full `N`-Sheet Buffer Decomposition -/

/-- **Option 1 (`ThinSlabOtherHalfData` v3) Double-Spiral Buffer Theorem:**
Given the full double-spiral output `(u, g)` over `(r_in, r_out) × (φ_a, φ_b)` with `φ_a + 4π < φ_b`
(e.g., `φ_b = φ_a + 2π(N - 1)` for `N ≥ 4` sheets), let:
* `Σ₁_full` be the full `N`-turn spiral over `(r_in, r_out) × (φ_a, φ_b + 2π)`,
* `Σ₂_full` be the single interleaved opposite-orientation graph `g` over `(r_in, r_out) × (φ_a, φ_b)`,
* `Ehat_ann := otherHalfBandSpace r_in r_out φ_a φ_b u ∪ Σ₁_full` (full `N`-sheet annulus region),
* `E_inner := otherHalfBandSpace r_in r_out (φ_a + 2π) (φ_b - 2π) u ∪ Σ₁_inner` (inner `(N - 2)`-sheet
  region leaving a 1-turn buffer on top and bottom).

Then:
1. `E_inner ⊆ Ehat_ann`,
2. `Ehat_ann ∩ Y '' V = Σ₁_full ∪ Σ₂_full` and `E_inner ∩ Y '' V = Σ₁_inner ∪ Σ₂_inner`,
3. **Non-vacuous bottom 1-turn buffer outside `closure E_inner`**: for every `ρ ∈ Ioo r_in r_out`
   and `φ ∈ Ioo (φ_b - 2π) φ_b`, BOTH the bottom-turn spiral point `otherHalfBandMap (ρ, φ + 2π, u (ρ, φ + 2π))`
   AND the bottom-turn second-sheet point `otherHalfBandMap (ρ, φ, g (ρ, φ))` lie in
   `(Ehat_ann ∩ Y '' V) \ closure E_inner`! -/
theorem otherHalf_propII13_option1_double_spiral
    {M : Type*} {Y : M → Fin 3 → ℝ} {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u g : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hspan : φ_a + 4 * Real.pi < φ_b)
    (hU_in_V : ∀ x ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      otherHalfBandMap (x.1, x.2, u x) ∈ Y '' V)
    (hg_between : ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x)
    (hE1_eq : otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V =
      otherHalfStripGraph r_in r_out φ_a φ_b g) :
    let S1_full : Set (Fin 3 → ℝ) :=
      (fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, u x)) '' (Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi))
    let S2_full : Set (Fin 3 → ℝ) := otherHalfStripGraph r_in r_out φ_a φ_b g
    let S1_inner : Set (Fin 3 → ℝ) :=
      (fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, u x)) '' (Ioo r_in r_out ×ˢ Ioo (φ_a + 2 * Real.pi) φ_b)
    let S2_inner : Set (Fin 3 → ℝ) := otherHalfStripGraph r_in r_out (φ_a + 2 * Real.pi) (φ_b - 2 * Real.pi) g
    let Ehat_ann : Set (Fin 3 → ℝ) := otherHalfBandSpace r_in r_out φ_a φ_b u ∪ S1_full
    let E_inner : Set (Fin 3 → ℝ) := otherHalfBandSpace r_in r_out (φ_a + 2 * Real.pi) (φ_b - 2 * Real.pi) u ∪ S1_inner
    E_inner ⊆ Ehat_ann ∧
    Ehat_ann ∩ Y '' V = S1_full ∪ S2_full ∧
    E_inner ∩ Y '' V = S1_inner ∪ S2_inner ∧
    (∀ ρ ∈ Ioo r_in r_out, ∀ φ ∈ Ioo (φ_b - 2 * Real.pi) φ_b,
      otherHalfBandMap (ρ, φ + 2 * Real.pi, u (ρ, φ + 2 * Real.pi)) ∈ (Ehat_ann ∩ Y '' V) \ closure E_inner ∧
      otherHalfBandMap (ρ, φ, g (ρ, φ)) ∈ (Ehat_ann ∩ Y '' V) \ closure E_inner) := by
  intro S1_full S2_full S1_inner S2_inner Ehat_ann E_inner
  have hBand_sub : otherHalfBandSpace r_in r_out (φ_a + 2 * Real.pi) (φ_b - 2 * Real.pi) u ⊆
      otherHalfBandSpace r_in r_out φ_a φ_b u := by
    rintro _ ⟨p, ⟨h1, ⟨h2a, h2b⟩, h3, h4⟩, rfl⟩
    exact ⟨p, ⟨h1, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h3, h4⟩, rfl⟩
  have hS1_sub : S1_inner ⊆ S1_full := by
    rintro _ ⟨x, ⟨h1, ⟨h2a, h2b⟩⟩, rfl⟩
    exact ⟨x, ⟨h1, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩, rfl⟩
  have hE_sub : E_inner ⊆ Ehat_ann := union_subset_union hBand_sub hS1_sub
  have hS1_in_V : S1_full ⊆ Y '' V := by
    rintro _ ⟨x, hx, rfl⟩; exact hU_in_V x hx
  have hEhat_inter : Ehat_ann ∩ Y '' V = S1_full ∪ S2_full := by
    rw [union_inter_distrib_right, hE1_eq, inter_eq_left.mpr hS1_in_V, union_comm]
  have hE1_inner_eq : otherHalfBandSpace r_in r_out (φ_a + 2 * Real.pi) (φ_b - 2 * Real.pi) u ∩ Y '' V = S2_inner := by
    ext P; constructor
    · rintro ⟨hPin, hPV⟩
      have hPfull : P ∈ S2_full := by dsimp only [S2_full]; rw [← hE1_eq]; exact ⟨hBand_sub hPin, hPV⟩
      obtain ⟨x, hxS, hPx⟩ := hPfull
      obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpEq⟩ := hPin
      have hpc : p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
        ⟨hp1, ⟨by linarith [hp2.1, Real.pi_pos], by linarith [hp2.2, Real.pi_pos]⟩, hp3, hp4⟩
      have hxc : (x.1, x.2, g x) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
        ⟨hxS.1, hxS.2, (hg_between x hxS).1, (hg_between x hxS).2⟩
      have heqc := hB.map_injOn hxc hpc (hPx.trans hpEq.symm)
      have hx2 : x.2 = p.2.1 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) heqc
      exact ⟨x, ⟨hxS.1, by rw [hx2]; exact hp2⟩, hPx⟩
    · rintro ⟨x, hx, rfl⟩
      have hxfull : x ∈ otherHalfBandStrip r_in r_out φ_a φ_b :=
        ⟨hx.1, ⟨by linarith [hx.2.1, Real.pi_pos], by linarith [hx.2.2, Real.pi_pos]⟩⟩
      have hmemFull : otherHalfBandMap (x.1, x.2, g x) ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V :=
        hE1_eq.symm ▸ ⟨x, hxfull, rfl⟩
      exact ⟨⟨(x.1, x.2, g x), ⟨hx.1, hx.2, (hg_between x hxfull).1, (hg_between x hxfull).2⟩, rfl⟩, hmemFull.2⟩
  have hEinner_inter : E_inner ∩ Y '' V = S1_inner ∪ S2_inner := by
    rw [union_inter_distrib_right, hE1_inner_eq, inter_eq_left.mpr (hS1_sub.trans hS1_in_V), union_comm]
  -- Iterated monotonicity helper for `u` in `2π` steps!
  have hdecrN : ∀ (n : ℕ) (ρ φ : ℝ), ρ ∈ Icc r_in r_out →
      φ_a ≤ φ → φ + (n : ℝ) * (2 * Real.pi) ≤ φ_b + 2 * Real.pi →
      u (ρ, φ + (n : ℝ) * (2 * Real.pi)) ≤ u (ρ, φ) := fun n => by
    induction n with
    | zero => intro ρ φ _ _ _; simp
    | succ n ih =>
      intro ρ φ hρ hlo hhi
      have hhi' : φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi ≤ φ_b + 2 * Real.pi := by
        have : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
          push_cast; ring
        linarith
      have hstep := hB.strictSep ρ hρ (φ + (n : ℝ) * (2 * Real.pi))
        ⟨by nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith⟩
      have hprev := ih ρ φ hρ hlo (by linarith [Real.pi_pos])
      have hrew : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [hrew]; linarith
  -- General separation lemma: ANY point `otherHalfBandMap (ρ₀, φ₀, t₀)` with `ρ₀ ∈ (r_in, r_out)`,
  -- `φ₀ ∈ (φ_b - 2π, φ_b)`, and `t₀ < u (ρ₀, φ₀)` misses `closure E_inner`!
  have hnot_cl : ∀ ρ₀ ∈ Ioo r_in r_out, ∀ φ₀ ∈ Ioo (φ_b - 2 * Real.pi) φ_b,
      ∀ t₀ : ℝ, t₀ < u (ρ₀, φ₀) → otherHalfBandMap (ρ₀, φ₀, t₀) ∉ closure E_inner := by
    intro ρ₀ hρ₀ φ₀ hφ₀ t₀ ht₀
    let ε_h : ℝ := (u (ρ₀, φ₀) - t₀) / 2
    have hεh_pos : 0 < ε_h := by dsimp [ε_h]; linarith
    have hDomU : (ρ₀, φ₀) ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi) :=
      ⟨hρ₀, ⟨by linarith [hφ₀.1, Real.pi_pos], by linarith [hφ₀.2, Real.pi_pos]⟩⟩
    have hU_contAt : ContinuousAt u (ρ₀, φ₀) :=
      hB.continuousU.continuousAt (Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hDomU) fun x hx =>
        ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
    obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp hU_contAt ε_h hεh_pos
    let δ_ang : ℝ := min (Real.pi / 4) (min (φ_b - φ₀) (φ₀ - (φ_b - 2 * Real.pi)))
    have hδang_pos : 0 < δ_ang :=
      lt_min (by positivity) (lt_min (sub_pos.mpr hφ₀.2) (sub_pos.mpr hφ₀.1))
    let δ_xy : ℝ := min (δ_u / 2) (min (min (ρ₀ - r_in) (r_out - ρ₀)) (δ_ang / 2))
    have hδxy_pos : 0 < δ_xy :=
      lt_min (half_pos hδu_pos) (lt_min (lt_min (sub_pos.mpr hρ₀.1) (sub_pos.mpr hρ₀.2)) (half_pos hδang_pos))
    -- Local polar chart inverse around `z₀ = ρ₀ e^{i φ₀}`: `‖z - z₀‖ < δ_z` ⇒ `|‖z‖ - ρ₀| < δ_xy` and `|arg(z e^{-i φ₀})| < δ_xy`!
    let z₀ : ℂ := (ρ₀ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
    have hρ₀_pos : 0 < ρ₀ := hB.r_in_pos.trans hρ₀.1
    let rot : ℂ → ℂ := fun z => z * Complex.exp (-(φ₀ : ℂ) * I)
    have hrot0 : rot z₀ = (ρ₀ : ℂ) := by
      dsimp only [rot, z₀]
      rw [mul_assoc, ← Complex.exp_add]
      have h0 : (φ₀ : ℂ) * I + -(φ₀ : ℂ) * I = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    have harg_cont : ContinuousAt (fun z => Complex.arg (rot z)) z₀ := by
      have hre : 0 < (rot z₀).re := by rw [hrot0]; simpa using hρ₀_pos
      exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl hre))
        (continuous_id.mul continuous_const).continuousAt
    have harg0 : Complex.arg (rot z₀) = 0 := by
      rw [hrot0]; exact Complex.arg_ofReal_of_nonneg hρ₀_pos.le
    obtain ⟨δ_z, hδz_pos, hδz⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (continuous_norm.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδxy_pos)))
        (harg_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [harg0]; exact mem_ball_self hδxy_pos))))
    -- Open neighborhood `U_sep` of `otherHalfBandMap (ρ₀, φ₀, t₀)` disjoint from `E_inner`!
    let U_sep : Set (Fin 3 → ℝ) :=
      {P : Fin 3 → ℝ | spatialGraphProjection 0 1 P ∈ ball z₀ δ_z ∧ P 2 < t₀ + ε_h}
    have hUsep_open : IsOpen U_sep :=
      (isOpen_ball.preimage (spatialGraphProjection 0 1).continuous).inter
        (isOpen_Iio.preimage (continuous_apply (2 : Fin 3)))
    have hmem_Usep : otherHalfBandMap (ρ₀, φ₀, t₀) ∈ U_sep := by
      refine ⟨?_, by change t₀ < t₀ + ε_h; linarith⟩
      rw [spatialGraphProjection_otherHalfBandMap]
      exact mem_ball_self hδz_pos
    intro hcl
    obtain ⟨P, hP_U, hP_E⟩ := mem_closure_iff.mp hcl U_sep hUsep_open hmem_Usep
    -- Every `P ∈ E_inner` has representation `otherHalfBandMap (ρ', ψ', t')` with `ρ' ∈ (r_in, r_out)`,
    -- `ψ' ∈ (φ_a + 2π, φ_b)`, and `u (ρ', ψ') ≤ t'`.
    obtain ⟨ρ', ψ', t', hρ'_Ioo, hψ'_Ioo, hu_le_t', hP_eq⟩ :
        ∃ ρ' ψ' t' : ℝ, ρ' ∈ Ioo r_in r_out ∧ ψ' ∈ Ioo (φ_a + 2 * Real.pi) φ_b ∧
          u (ρ', ψ') ≤ t' ∧ P = otherHalfBandMap (ρ', ψ', t') := by
      rcases hP_E with ⟨⟨ρ', φ', t'⟩, ⟨h1, ⟨h2a, h2b⟩, h3, _⟩, rfl⟩ | ⟨⟨ρ', ψ'⟩, ⟨h1, h2⟩, rfl⟩
      · refine ⟨ρ', φ' + 2 * Real.pi, t', h1, ⟨by linarith [Real.pi_pos], by linarith⟩, h3.le, ?_⟩
        ext i; fin_cases i
        · change ρ' * Real.cos φ' = ρ' * Real.cos (φ' + 2 * Real.pi); rw [Real.cos_add_two_pi]
        · change ρ' * Real.sin φ' = ρ' * Real.sin (φ' + 2 * Real.pi); rw [Real.sin_add_two_pi]
        · rfl
      · exact ⟨ρ', ψ', u (ρ', ψ'), h1, h2, le_rfl, rfl⟩
    have hprojP : spatialGraphProjection 0 1 P = (ρ' : ℂ) * Complex.exp ((ψ' : ℂ) * I) := by
      rw [hP_eq, spatialGraphProjection_otherHalfBandMap]
    have ⟨hnorm_close, harg_close⟩ := hδz (hprojP ▸ hP_U.1)
    have hρ'_pos : 0 < ρ' := hB.r_in_pos.trans hρ'_Ioo.1
    have hρ'_close : |ρ' - ρ₀| < δ_xy := by
      have h1 : ‖(ρ' : ℂ) * Complex.exp ((ψ' : ℂ) * I)‖ = ρ' := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 : ‖z₀‖ = ρ₀ := by
        dsimp [z₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h3 := mem_ball.mp hnorm_close
      simp only [Real.dist_eq, h1, h2] at h3
      exact h3
    let θ_rel : ℝ := Complex.arg (rot ((ρ' : ℂ) * Complex.exp ((ψ' : ℂ) * I)))
    have hθ_close : |θ_rel| < δ_xy := by
      have := mem_ball.mp harg_close
      simpa [θ_rel, harg0, Real.dist_eq] using this
    let φ_tilde : ℝ := φ₀ + θ_rel
    have hφt_Ioo : φ_tilde ∈ Ioo (φ_b - 2 * Real.pi) φ_b := by
      have h1 : |θ_rel| < δ_ang / 2 := hθ_close.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : δ_ang ≤ φ_b - φ₀ := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ_ang ≤ φ₀ - (φ_b - 2 * Real.pi) := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    -- Check `exp (φ_tilde * I) = exp (ψ' * I)`!
    have hexp_eq : Complex.exp ((φ_tilde : ℂ) * I) = Complex.exp ((ψ' : ℂ) * I) := by
      have hrot_val : rot ((ρ' : ℂ) * Complex.exp ((ψ' : ℂ) * I)) =
          (ρ' : ℂ) * Complex.exp (((ψ' - φ₀ : ℝ) : ℂ) * I) := by
        dsimp [rot]; rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hnorm_rot : ‖rot ((ρ' : ℂ) * Complex.exp ((ψ' : ℂ) * I))‖ = ρ' := by
        rw [hrot_val, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpol : (ρ' : ℂ) * Complex.exp ((θ_rel : ℂ) * I) =
          (ρ' : ℂ) * Complex.exp (((ψ' - φ₀ : ℝ) : ℂ) * I) := by
        have h0 := Complex.norm_mul_exp_arg_mul_I (rot ((ρ' : ℂ) * Complex.exp ((ψ' : ℂ) * I)))
        rw [hnorm_rot] at h0
        exact h0.trans hrot_val
      have hexp1 : Complex.exp ((θ_rel : ℂ) * I) = Complex.exp (((ψ' - φ₀ : ℝ) : ℂ) * I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ'_pos.ne') hpol
      dsimp [φ_tilde]; push_cast; rw [add_mul, Complex.exp_add, hexp1, ← Complex.exp_add]
      congr 1; push_cast; ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hdiff : φ_tilde - ψ' = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im (show ((φ_tilde - ψ' : ℝ) : ℂ) * I = ((k : ℝ) * (2 * Real.pi) : ℝ) * I by
        push_cast; linear_combination hk)
      simpa using this
    -- Since `ψ' < φ_b < φ_tilde + 2π`, we have `k ≥ 0`, so `u (ρ', φ_tilde) ≤ u (ρ', ψ') ≤ t'`!
    have hk_nn : 0 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [hψ'_Ioo.2, hφt_Ioo.1, Real.pi_pos]
    let n : ℕ := k.toNat
    have hn : (n : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
    have hφt_eq : φ_tilde = ψ' + (n : ℝ) * (2 * Real.pi) := by rw [hn]; linarith
    have hu_mono : u (ρ', φ_tilde) ≤ u (ρ', ψ') := by
      rw [hφt_eq]
      exact hdecrN n ρ' ψ' ⟨hρ'_Ioo.1.le, hρ'_Ioo.2.le⟩
        (by linarith [hψ'_Ioo.1, Real.pi_pos]) (by rw [← hφt_eq]; linarith [hφt_Ioo.2, Real.pi_pos])
    have hdist_xy : dist (ρ', φ_tilde) (ρ₀, φ₀) < δ_u := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |ρ' - ρ₀| < δ_u := hρ'_close.trans_le ((min_le_left _ _).trans (by linarith))
      have h2 : |φ_tilde - φ₀| < δ_u := by
        have : φ_tilde - φ₀ = θ_rel := by dsimp [φ_tilde]; ring
        rw [this]; exact hθ_close.trans_le ((min_le_left _ _).trans (by linarith))
      exact max_lt h1 h2
    have hu_close : |u (ρ', φ_tilde) - u (ρ₀, φ₀)| < (u (ρ₀, φ₀) - t₀) / 2 := by
      simpa [Real.dist_eq, ε_h] using hδu hdist_xy
    have hP2 : P 2 = t' := by rw [hP_eq]; rfl
    have hP2_lt : t' < t₀ + (u (ρ₀, φ₀) - t₀) / 2 := by rw [← hP2]; exact hP_U.2
    linarith [hP2_lt, (abs_lt.mp hu_close).1, hu_mono, hu_le_t']
  refine ⟨hE_sub, hEhat_inter, hEinner_inter, fun ρ hρ φ hφ => ?_⟩
  have hφ_full : φ ∈ Ioo φ_a φ_b := ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hφ2_full : φ + 2 * Real.pi ∈ Ioo φ_a (φ_b + 2 * Real.pi) :=
    ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  have hbet := hg_between (ρ, φ) ⟨hρ, hφ_full⟩
  constructor
  · refine ⟨⟨Or.inr ⟨(ρ, φ + 2 * Real.pi), ⟨hρ, hφ2_full⟩, rfl⟩, hU_in_V (ρ, φ + 2 * Real.pi) ⟨hρ, hφ2_full⟩⟩, ?_⟩
    have hmap_eq : otherHalfBandMap (ρ, φ + 2 * Real.pi, u (ρ, φ + 2 * Real.pi)) =
        otherHalfBandMap (ρ, φ, u (ρ, φ + 2 * Real.pi)) := by
      ext i; fin_cases i
      · change ρ * Real.cos (φ + 2 * Real.pi) = ρ * Real.cos φ; rw [Real.cos_add_two_pi]
      · change ρ * Real.sin (φ + 2 * Real.pi) = ρ * Real.sin φ; rw [Real.sin_add_two_pi]
      · rfl
    rw [hmap_eq]
    exact hnot_cl ρ hρ φ hφ (u (ρ, φ + 2 * Real.pi)) (hbet.1.trans hbet.2)
  · have hg_mem : otherHalfBandMap (ρ, φ, g (ρ, φ)) ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V :=
      hE1_eq.symm ▸ ⟨(ρ, φ), ⟨hρ, hφ_full⟩, rfl⟩
    exact ⟨⟨Or.inl hg_mem.1, hg_mem.2⟩, hnot_cl ρ hρ φ hφ (g (ρ, φ)) hbet.2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_locallyInjectiveAt_of_nonvertical_normal
#print axioms TwoAxisHelicoid.otherHalf_fr_away_of_outer_bound
#print axioms TwoAxisHelicoid.otherHalf_propII13_complete
#print axioms TwoAxisHelicoid.otherHalf_propII13_option1_double_spiral
