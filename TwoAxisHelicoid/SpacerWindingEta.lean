import TwoAxisHelicoid.TubeDiskCrossing
import TwoAxisHelicoid.ComplexCircleTraversal
import TwoAxisHelicoid.ParamDiskRecoveryDistanceCrosscut
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Node H14 (`cfix` §2.4–§2.5): The `(P_side)` winding lemma and `JoinedIn` escape path `η`

Formalizes §2.4–§2.5 of `lean/audit/independent-annals-20261127/spacer-route-constants-fix.md`:

* `spacer_slit_halfplane_disk_zero`: a continuous map `G : closedBall 0 1 → ℂ` whose boundary loop
  stays in `{Re ≤ 0} \ {0}` on `[t₀, t₁]`, avoids `(-∞, 0]` on `[t₁, t₀ + 1]`, and satisfies
  `Im G(t₁) > 0 > Im G(t₀)` has boundary circle degree `-1`, hence vanishes somewhere in
  `closedBall 0 1` by `tube_disk_covers_winding_point`.
* `spacer_box_component_meets_curve` (Lemma W): given `Q : ℂ → Fin 3 → ℝ` continuous on
  `closedBall 0 1`, continuous `g, h : (Fin 3 → ℝ) → ℝ`, and the `(P_side)` boundary hypotheses
  along `L = [t₀, t₁]` and `M = [t₁, t₀ + 1]`, the connected component `A₀` of
  `{z ∈ closedBall 0 1 | g (Q z) ≤ 0}` containing `L` meets `{g = 0 = h}` at an interior point
  `c ∈ ball 0 1`. Proved via `connectedComponent_eq_iInter_isClopen` in the compact Hausdorff
  space `A` and `spacer_slit_halfplane_disk_zero`.
* `spacer_pushed_loop_escape_path` (`cfix` §2.5): upgrades `c ∈ A₀` to a genuine `JoinedIn` path
  `η` in the open enlarged box `{z ∈ closedBall 0 1 | Q z ∈ R⁺}` from `c` to `ℓ_t ∈ L ⊆ sphere 0 1`
  using local path-connectedness of `closedBall 0 1` (`IsOpen.isConnected_iff_isPathConnected`),
  delivering both the `JoinedIn` path consumed by `ParameterDiskMinPrincipleWitness` /
  `ParameterDiskMinPrincipleStrip` and the `param_disk_recov_escape` continuum consumed by
  `ParamDiskRecoveryDistance` / `ParamDiskCrosscutCounting` / `SpacerSwept`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology
open scoped Topology

/-! ## Circle direction and continuous argument branches -/

/-- `orientationRay (t : OrientationCircle)` equals `complexCircleTraversal t`. -/
theorem spacer_orientationRay_coe_eq_traversal (t : ℝ) :
    orientationRay (t : OrientationCircle) = (complexCircleTraversal t : ℂ) := by
  simp only [orientationRay, orientationCircleHomeomorph, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, Circle.coe_exp, complexCircleTraversal, circleMap, zero_add,
    ofReal_one, one_mul, div_one, ofReal_mul, ofReal_ofNat]

/-- For `z ≠ 0`, `arg z / (2π)` projects to `planeOrientationDirection z`. -/
theorem spacer_coe_arg_div_two_pi_eq_direction {z : ℂ} (hz : z ≠ 0) :
    ((Complex.arg z / (2 * Real.pi) : ℝ) : OrientationCircle) = planeOrientationDirection z := by
  apply orientationCircleHomeomorph.injective
  apply Subtype.ext
  change orientationRay ((Complex.arg z / (2 * Real.pi) : ℝ) : OrientationCircle) =
    orientationRay (planeOrientationDirection z)
  rw [spacer_orientationRay_coe_eq_traversal, orientationRay_direction hz]
  change circleMap 0 1 (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = (‖z‖⁻¹ : ℝ) • z
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', circleMap_zero]
  have hre := Complex.norm_mul_exp_arg_mul_I z
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [Complex.real_smul]
  have h1 : ((‖z‖⁻¹ : ℝ) : ℂ) * z = ((‖z‖⁻¹ : ℝ) : ℂ) * ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * I)) := by
    rw [hre]
  rw [h1, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hnorm, Complex.ofReal_one, one_mul]

/-- For `z ≠ 0`, `(arg (-z) + π) / (2π)` also projects to `planeOrientationDirection z`. -/
theorem spacer_coe_arg_neg_add_pi_eq_direction {z : ℂ} (hz : z ≠ 0) :
    (((Complex.arg (-z) + Real.pi) / (2 * Real.pi) : ℝ) : OrientationCircle) =
      planeOrientationDirection z := by
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  have h1 := spacer_coe_arg_div_two_pi_eq_direction hnz
  have hsplit : (Complex.arg (-z) + Real.pi) / (2 * Real.pi) =
      Complex.arg (-z) / (2 * Real.pi) + 1 / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hsplit, AddCircle.coe_add, h1]
  apply orientationCircleHomeomorph.injective
  apply Subtype.ext
  change orientationRay (planeOrientationDirection (-z) + ((1 / 2 : ℝ) : OrientationCircle)) =
    orientationRay (planeOrientationDirection z)
  rw [orientationRay_add, orientationRay_direction hnz, orientationRay_direction hz,
    spacer_orientationRay_coe_eq_traversal]
  change ((‖-z‖⁻¹ : ℝ) • (-z)) * circleMap 0 1 (2 * Real.pi * (1 / 2)) = (‖z‖⁻¹ : ℝ) • z
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, circleMap_zero, Complex.exp_pi_mul_I,
    norm_neg, smul_neg]
  simp

/-- Any nonzero point with `Re z ≤ 0` satisfies `-z ∈ Complex.slitPlane`. -/
theorem spacer_neg_mem_slitPlane_of_re_nonpos {z : ℂ} (hre : z.re ≤ 0) (hne : z ≠ 0) :
    -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hre.lt_or_eq with hlt | heq
  · left; simp [hlt]
  · right
    have him : z.im ≠ 0 := by
      intro h0
      exact hne (Complex.ext heq h0)
    simp [him]

/-- In the open upper half-plane, `arg (-z) + π = arg z`. -/
theorem spacer_arg_neg_add_pi_of_im_pos {z : ℂ} (him : 0 < z.im) :
    Complex.arg (-z) + Real.pi = Complex.arg z := by
  have h1 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
  linarith

/-- In the open lower half-plane, `arg (-z) + π = arg z + 2π`. -/
theorem spacer_arg_neg_add_pi_of_im_neg {z : ℂ} (him : z.im < 0) :
    Complex.arg (-z) + Real.pi = Complex.arg z + 2 * Real.pi := by
  have h1 := Complex.arg_neg_eq_arg_add_pi_of_im_neg him
  linarith

/-! ## Step 1: Winding count for a half-plane / slit-plane boundary loop -/

/-- Continuous `1`-periodic extension of a continuous function on `[t₀, t₀ + 1]`
with matching endpoints. -/
theorem spacer_periodic_extension_continuous {g0 : ℝ → ℝ} {t₀ : ℝ}
    (hg0Cont : ContinuousOn g0 (Icc t₀ (t₀ + 1))) (hg0End : g0 t₀ = g0 (t₀ + 1)) :
    let gPer : ℝ → ℝ := fun t => g0 (t - (⌊t - t₀⌋ : ℤ))
    Continuous gPer ∧ (∀ t : ℝ, gPer (t + 1) = gPer t) ∧
      (∀ t ∈ Icc t₀ (t₀ + 1), gPer t = g0 t) := by
  intro gPer
  have hgPer_period : ∀ t : ℝ, gPer (t + 1) = gPer t := by
    intro t
    dsimp only [gPer]
    have hfl : ⌊t + 1 - t₀⌋ = ⌊t - t₀⌋ + 1 := by
      rw [show t + 1 - t₀ = (t - t₀) + (1 : ℤ) by push_cast; ring, Int.floor_add_intCast]
    rw [hfl]
    push_cast
    congr 1
    ring
  have hgPer_on : ∀ t ∈ Icc t₀ (t₀ + 1), gPer t = g0 t := by
    intro t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · have hfl : ⌊t - t₀⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [ht.1], by linarith⟩
      simp [gPer, hfl]
    · have hfl : ⌊t₀ + 1 - t₀⌋ = 1 := by
        rw [show t₀ + 1 - t₀ = (1 : ℤ) by push_cast; ring, Int.floor_intCast]
      dsimp only [gPer]
      rw [hfl]
      push_cast
      rw [add_sub_cancel_right]
      exact hg0End
  have hgPer_cont : Continuous gPer := by
    rw [continuous_iff_continuousAt]
    intro t
    let k : ℤ := ⌊t - t₀⌋
    have hk1 : t₀ + k ≤ t := by
      have := Int.floor_le (t - t₀)
      linarith
    have hk2 : t < t₀ + k + 1 := by
      have := Int.lt_floor_add_one (t - t₀)
      linarith
    rcases hk1.lt_or_eq with hgt | hEq
    · have hev : gPer =ᶠ[𝓝 t] fun s => g0 (s - (k : ℝ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hk2⟩] with s hs
        have hfl : ⌊s - t₀⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simp [gPer, hfl]
      have hmem : t - (k : ℝ) ∈ Ioo t₀ (t₀ + 1) := ⟨by linarith, by linarith⟩
      have hsub : ContinuousAt (fun s : ℝ => s - (k : ℝ)) t :=
        (continuous_id.sub continuous_const).continuousAt
      exact ((hg0Cont.continuousAt (Icc_mem_nhds hmem.1 hmem.2)).comp
        (f := fun s : ℝ => s - (k : ℝ)) hsub).congr hev.symm
    · have hright : ContinuousWithinAt gPer (Ici t) t := by
        have hsubR : ContinuousWithinAt (fun s : ℝ => s - (k : ℝ)) (Icc t (t + 1)) t :=
          (continuous_id.sub continuous_const).continuousWithinAt
        have hcontR : ContinuousWithinAt (fun s => g0 (s - (k : ℝ))) (Icc t (t + 1)) t :=
          (hg0Cont (t - (k : ℝ)) ⟨by linarith, by linarith⟩).comp (f := fun s : ℝ => s - (k : ℝ))
            hsubR (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have hcongrR : EqOn gPer (fun s => g0 (s - (k : ℝ))) (Icc t (t + 1)) := by
          intro s hs
          have hmem : s - (k : ℝ) ∈ Icc t₀ (t₀ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hshift : gPer s = gPer (s - (k : ℝ)) := by
            have hp : Function.Periodic gPer 1 := hgPer_period
            have h1 := hp.int_mul k (s - (k : ℝ))
            simpa only [mul_one, sub_add_cancel] using h1
          rw [hshift, hgPer_on (s - (k : ℝ)) hmem]
        have hIcc : ContinuousWithinAt gPer (Icc t (t + 1)) t :=
          hcontR.congr hcongrR (hcongrR ⟨le_rfl, by linarith⟩)
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith : t < t + 1))
      have hleft : ContinuousWithinAt gPer (Iic t) t := by
        have hsubL : ContinuousWithinAt (fun s : ℝ => s - ((k - 1 : ℤ) : ℝ)) (Icc (t - 1) t) t :=
          (continuous_id.sub continuous_const).continuousWithinAt
        have hcontL : ContinuousWithinAt (fun s => g0 (s - ((k - 1 : ℤ) : ℝ))) (Icc (t - 1) t) t :=
          (hg0Cont (t - ((k - 1 : ℤ) : ℝ)) ⟨by push_cast; linarith, by push_cast; linarith⟩).comp
            (f := fun s : ℝ => s - ((k - 1 : ℤ) : ℝ)) hsubL
            (fun s hs => ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩)
        have hcongrL : EqOn gPer (fun s => g0 (s - ((k - 1 : ℤ) : ℝ))) (Icc (t - 1) t) := by
          intro s hs
          have hmem : s - ((k - 1 : ℤ) : ℝ) ∈ Icc t₀ (t₀ + 1) :=
            ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
          have hshift : gPer s = gPer (s - ((k - 1 : ℤ) : ℝ)) := by
            have hp : Function.Periodic gPer 1 := hgPer_period
            have h1 := hp.int_mul (k - 1) (s - ((k - 1 : ℤ) : ℝ))
            simpa only [mul_one, sub_add_cancel] using h1
          rw [hshift, hgPer_on (s - ((k - 1 : ℤ) : ℝ)) hmem]
        have hIcc : ContinuousWithinAt gPer (Icc (t - 1) t) t :=
          hcontL.congr hcongrL (hcongrL ⟨by linarith, le_rfl⟩)
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith : t - 1 < t))
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  exact ⟨hgPer_cont, hgPer_period, hgPer_on⟩

/-- **Degree `-1` zero theorem (`cfix` §2.7 `slit_halfplane_disk_zero`).**
If `G : closedBall 0 1 → ℂ` is continuous, stays in `{Re ≤ 0} \ {0}` on `[t₀, t₁]`, avoids
`(-∞, 0]` on `[t₁, t₀ + 1]`, and satisfies `Im G(t₁) > 0 > Im G(t₀)`, then `G` vanishes
somewhere in `closedBall 0 1`. -/
theorem spacer_slit_halfplane_disk_zero (G : C(closedBall (0 : ℂ) 1, ℂ)) {t₀ t₁ : ℝ}
    (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 1)
    (left : ∀ t ∈ Icc t₀ t₁,
      (G ⟨(complexCircleTraversal t : ℂ), sphere_subset_closedBall (complexCircleTraversal t).2⟩).re ≤ 0 ∧
      G ⟨(complexCircleTraversal t : ℂ), sphere_subset_closedBall (complexCircleTraversal t).2⟩ ≠ 0)
    (slit : ∀ t ∈ Icc t₁ (t₀ + 1), ∀ x : ℝ, x ≤ 0 →
      G ⟨(complexCircleTraversal t : ℂ), sphere_subset_closedBall (complexCircleTraversal t).2⟩ ≠ x)
    (up : 0 < (G ⟨(complexCircleTraversal t₁ : ℂ),
      sphere_subset_closedBall (complexCircleTraversal t₁).2⟩).im)
    (down : (G ⟨(complexCircleTraversal t₀ : ℂ),
      sphere_subset_closedBall (complexCircleTraversal t₀).2⟩).im < 0) :
    ∃ z, G z = 0 := by
  let b : C(OrientationCircle, closedBall (0 : ℂ) 1) :=
    ⟨fun a => ⟨orientationRay a, by simp⟩,
      orientationRay_continuous.subtype_mk (fun a => by simp)⟩
  let γ : ℝ → ℂ := fun t =>
    G ⟨(complexCircleTraversal t : ℂ), sphere_subset_closedBall (complexCircleTraversal t).2⟩
  have hγCont : Continuous γ :=
    G.continuous.comp ((continuous_subtype_val.comp complexCircleTraversal_continuous).subtype_mk
      (fun t => sphere_subset_closedBall (complexCircleTraversal t).2))
  have hγPer : ∀ t : ℝ, γ (t + 1) = γ t := by
    intro t
    have htrav : complexCircleTraversal (t + 1) = complexCircleTraversal t := by
      apply Subtype.ext
      change circleMap 0 1 (2 * Real.pi * (t + 1)) = circleMap 0 1 (2 * Real.pi * t)
      rw [mul_add, mul_one]
      exact periodic_circleMap 0 1 (2 * Real.pi * t)
    dsimp only [γ]
    rw [htrav]
  have hγb : ∀ t : ℝ, G (b (t : OrientationCircle)) = γ t := by
    intro t
    congr 1
    apply Subtype.ext
    exact spacer_orientationRay_coe_eq_traversal t
  have hMslit : ∀ t ∈ Icc t₁ (t₀ + 1), γ t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    have ⟨h1, h2⟩ := not_or.mp h
    exact slit t ht (γ t).re (not_lt.mp h1) (Complex.ext rfl (by simpa using not_ne_iff.mp h2))
  have hMne : ∀ t ∈ Icc t₁ (t₀ + 1), γ t ≠ 0 := fun t ht h0 =>
    slit t ht 0 le_rfl (by simpa using h0)
  -- Piecewise continuous lift on `[t₀, t₀ + 1]`
  let f : ℝ → ℝ := fun t =>
    if t ≤ t₁ then (Complex.arg (-(γ t)) + Real.pi) / (2 * Real.pi)
    else Complex.arg (γ t) / (2 * Real.pi)
  have hfL : ∀ t ∈ Icc t₀ t₁, f t = (Complex.arg (-(γ t)) + Real.pi) / (2 * Real.pi) :=
    fun t ht => by simp [f, ht.2]
  have hfR : ∀ t ∈ Icc t₁ (t₀ + 1), f t = Complex.arg (γ t) / (2 * Real.pi) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [f, le_refl, ↓reduceIte]
      rw [spacer_arg_neg_add_pi_of_im_pos up]
    · simp [f, not_le_of_gt hlt]
  have hfEnd : f (t₀ + 1) = f t₀ - 1 := by
    rw [hfR (t₀ + 1) ⟨h10.le, le_rfl⟩, hfL t₀ ⟨le_rfl, h01.le⟩, hγPer t₀,
      spacer_arg_neg_add_pi_of_im_neg down]
    field_simp [Real.pi_ne_zero]
    ring
  have hfContL : ContinuousOn f (Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun t => (Complex.arg (-(γ t)) + Real.pi) / (2 * Real.pi)) (Icc t₀ t₁) := by
      intro t ht
      have hslit : -(γ t) ∈ Complex.slitPlane :=
        spacer_neg_mem_slitPlane_of_re_nonpos (left t ht).1 (left t ht).2
      have hneg : ContinuousAt (fun s => -(γ s)) t := hγCont.neg.continuousAt
      have harg : ContinuousAt (fun s => Complex.arg (-(γ s))) t :=
        (Complex.continuousAt_arg hslit).comp (f := fun s => -(γ s)) hneg
      exact ((harg.add continuousAt_const).div_const (2 * Real.pi)).continuousWithinAt
    exact h1.congr fun t ht => hfL t ht
  have hfContR : ContinuousOn f (Icc t₁ (t₀ + 1)) := by
    have h1 : ContinuousOn (fun t => Complex.arg (γ t) / (2 * Real.pi)) (Icc t₁ (t₀ + 1)) := by
      intro t ht
      have harg : ContinuousAt (fun s => Complex.arg (γ s)) t :=
        (Complex.continuousAt_arg (hMslit t ht)).comp hγCont.continuousAt
      exact (harg.div_const (2 * Real.pi)).continuousWithinAt
    exact h1.congr fun t ht => hfR t ht
  have hfCont : ContinuousOn f (Icc t₀ (t₀ + 1)) := by
    have hunion : Icc t₀ (t₀ + 1) = Icc t₀ t₁ ∪ Icc t₁ (t₀ + 1) :=
      (Icc_union_Icc_eq_Icc h01.le h10.le).symm
    rw [hunion]
    exact hfContL.union_of_isClosed hfContR isClosed_Icc isClosed_Icc
  let g0 : ℝ → ℝ := fun t => f t + t
  have hg0Cont : ContinuousOn g0 (Icc t₀ (t₀ + 1)) :=
    hfCont.add continuousOn_id
  have hg0End : g0 t₀ = g0 (t₀ + 1) := by
    dsimp only [g0]
    rw [hfEnd]
    ring
  let gPer : ℝ → ℝ := fun t => g0 (t - (⌊t - t₀⌋ : ℤ))
  obtain ⟨hgPer_cont, hgPer_period, hgPer_on⟩ :=
    spacer_periodic_extension_continuous hg0Cont hg0End
  -- Define `F t := gPer t - t`, a continuous lift with `F (t + 1) = F t + (-1 : ℤ)`
  let F : ℝ → ℝ := fun t => gPer t - t
  have hFCont : Continuous F := hgPer_cont.sub continuous_id
  have hFStep : ∀ t : ℝ, F (t + 1) = F t + ((-1 : ℤ) : ℝ) := by
    intro t
    have hper : gPer (t + 1) = gPer t := hgPer_period t
    dsimp only [F]
    rw [hper]
    push_cast
    ring
  have hFLift : ∀ t : ℝ, (F t : OrientationCircle) =
      planeOrientationDirection (G (b (t : OrientationCircle)) - 0) := by
    intro t
    rw [sub_zero, hγb t]
    let k : ℤ := ⌊t - t₀⌋
    let s : ℝ := t - (k : ℝ)
    have hs : s ∈ Icc t₀ (t₀ + 1) := by
      refine ⟨?_, ?_⟩
      · have := Int.floor_le (t - t₀); linarith
      · have := Int.lt_floor_add_one (t - t₀); linarith
    have hsPer : γ s = γ t := by
      have hp : Function.Periodic γ 1 := hγPer
      have h1 := hp.int_mul k s
      simpa only [s, mul_one, sub_add_cancel] using h1.symm
    have hFVal : F t = f s - (k : ℝ) := by
      have hp : Function.Periodic gPer 1 := hgPer_period
      have h1 := hp.int_mul k s
      have hgp : gPer t = gPer s := by simpa only [s, mul_one, sub_add_cancel] using h1
      have hgon : gPer s = g0 s := hgPer_on s hs
      dsimp only [F]
      rw [hgp, hgon]
      dsimp only [g0, s]
      ring
    rw [hFVal, ← hsPer, AddCircle.coe_sub, orientationCircle_int_zero, sub_zero]
    rcases le_total s t₁ with hle | hge
    · rw [hfL s ⟨hs.1, hle⟩]
      exact spacer_coe_arg_neg_add_pi_eq_direction (left s ⟨hs.1, hle⟩).2
    · rw [hfR s ⟨hge, hs.2⟩]
      exact spacer_coe_arg_div_two_pi_eq_direction (hMne s ⟨hge, hs.2⟩)
  have hdeg : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (G (b a) - 0)) (-1) :=
    ⟨F, hFCont, hFLift, hFStep⟩
  obtain ⟨z, hz⟩ := tube_disk_covers_winding_point G b (by norm_num : (-1 : ℤ) ≠ 0) hdeg
  exact ⟨z, hz⟩

/-! ## Step 2: Lemma W (`cfix` §2.4 `box_component_meets_curve`) -/

/-- **Lemma W (`cfix` §2.4, §2.7 `box_component_meets_curve`).**
Let `Q : ℂ → Fin 3 → ℝ` be continuous on `closedBall 0 1`, and `g, h : (Fin 3 → ℝ) → ℝ`
continuous. Suppose `g ∘ Q ≤ 0` on the arc `L = [t₀, t₁]`, `h ∘ Q ≠ 0` wherever `g ∘ Q = 0` on
`L`, `h ∘ Q ≠ 0` wherever `g ∘ Q ≤ 0` on the complementary arc `M = [t₁, t₀ + 1]`, and
`h(Q(ℓ_t)) > 0 > h(Q(ℓ_b))`. Then the connected component of `{z ∈ closedBall 0 1 | g (Q z) ≤ 0}`
containing `ℓ_t` contains an interior point `c ∈ ball 0 1` with `g (Q c) = 0` and `h (Q c) = 0`. -/
theorem spacer_box_component_meets_curve {Q : ℂ → Fin 3 → ℝ}
    (cont : ContinuousOn Q (closedBall (0 : ℂ) 1))
    {g h : (Fin 3 → ℝ) → ℝ} (cg : Continuous g) (ch : Continuous h)
    {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 1)
    (inL : ∀ t ∈ Icc t₀ t₁, g (Q (complexCircleTraversal t)) ≤ 0)
    (edgeL : ∀ t ∈ Icc t₀ t₁, g (Q (complexCircleTraversal t)) = 0 →
      h (Q (complexCircleTraversal t)) ≠ 0)
    (sideM : ∀ t ∈ Icc t₁ (t₀ + 1), g (Q (complexCircleTraversal t)) ≤ 0 →
      h (Q (complexCircleTraversal t)) ≠ 0)
    (up : 0 < h (Q (complexCircleTraversal t₁)))
    (down : h (Q (complexCircleTraversal t₀)) < 0) :
    ∃ c ∈ connectedComponentIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ g (Q z) ≤ 0}
        (complexCircleTraversal t₁),
      c ∈ ball (0 : ℂ) 1 ∧ g (Q c) = 0 ∧ h (Q c) = 0 := by
  let A : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ g (Q z) ≤ 0}
  let p₁ : ℂ := complexCircleTraversal t₁
  let A₀ : Set ℂ := connectedComponentIn A p₁
  let Y : Set ℂ := {z | z ∈ A ∧ g (Q z) = 0 ∧ h (Q z) = 0}
  have hp₁A : p₁ ∈ A :=
    ⟨sphere_subset_closedBall (complexCircleTraversal t₁).2, inL t₁ ⟨h01.le, le_rfl⟩⟩
  have hcompD : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hclosedA : IsClosed A := by
    let : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp hcompD
    have hcontg : ContinuousOn (fun z => g (Q z)) (closedBall (0 : ℂ) 1) :=
      cg.comp_continuousOn cont
    have hpre : IsClosed {z : closedBall (0 : ℂ) 1 | g (Q z) ≤ 0} :=
      isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hcontg)
    have hEq : A = (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ''
        {z : closedBall (0 : ℂ) 1 | g (Q z) ≤ 0} := by
      ext z
      constructor
      · rintro ⟨hzD, hzg⟩; exact ⟨⟨z, hzD⟩, hzg, rfl⟩
      · rintro ⟨⟨z, hzD⟩, hzg, rfl⟩; exact ⟨hzD, hzg⟩
    rw [hEq]
    exact (hpre.isCompact.image continuous_subtype_val).isClosed
  have hcompA : IsCompact A := hcompD.of_isClosed_subset hclosedA fun _ hz => hz.1
  -- No boundary point of the unit disk lies in `Y`
  have hYball : ∀ z ∈ Y, z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rcases (mem_closedBall_zero_iff.mp hz.1.1).lt_or_eq with hlt | heq
    · exact mem_ball_zero_iff.mpr hlt
    · exfalso
      obtain ⟨s, hs, htrav⟩ := complexCircleTraversal_covers ⟨z, mem_sphere_zero_iff_norm.mpr heq⟩
      -- Shift `s` by an integer into `[t₀, t₀ + 1]`
      let k : ℤ := ⌊s - t₀⌋
      let t : ℝ := s - (k : ℝ)
      have ht : t ∈ Icc t₀ (t₀ + 1) := by
        refine ⟨?_, ?_⟩
        · have := Int.floor_le (s - t₀); linarith
        · have := Int.lt_floor_add_one (s - t₀); linarith
      have htravEq : (complexCircleTraversal t : ℂ) = z := by
        have hper : Function.Periodic (fun r => (complexCircleTraversal r : ℂ)) 1 := by
          intro r
          change circleMap 0 1 (2 * Real.pi * (r + 1)) = circleMap 0 1 (2 * Real.pi * r)
          rw [mul_add, mul_one]
          exact periodic_circleMap 0 1 (2 * Real.pi * r)
        have h1 := hper.int_mul k t
        have h2 : (complexCircleTraversal t : ℂ) = (complexCircleTraversal s : ℂ) := by
          simpa only [t, mul_one, sub_add_cancel] using h1.symm
        rw [h2, htrav]
      rw [← htravEq] at hz
      rcases le_total t t₁ with hle | hge
      · exact edgeL t ⟨ht.1, hle⟩ hz.2.1 hz.2.2
      · exact sideM t ⟨hge, ht.2⟩ hz.1.2 hz.2.2
  -- The arc `L` lies inside `A₀`
  let L : Set ℂ := (fun t => (complexCircleTraversal t : ℂ)) '' Icc t₀ t₁
  have hLsubA₀ : L ⊆ A₀ := by
    have hLsubA : L ⊆ A := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨sphere_subset_closedBall (complexCircleTraversal t).2, inL t ht⟩
    have hLconn : IsPreconnected L :=
      isPreconnected_Icc.image _ (continuous_subtype_val.comp complexCircleTraversal_continuous).continuousOn
    exact hLconn.subset_connectedComponentIn ⟨t₁, ⟨h01.le, le_rfl⟩, rfl⟩ hLsubA
  -- Proof by contradiction: suppose `A₀` misses `Y`
  by_contra hnone
  have hdisjA₀Y : Disjoint A₀ Y := by
    rw [Set.disjoint_left]
    intro c hcA₀ hcY
    exact hnone ⟨c, hcA₀, hYball c hcY, hcY.2.1, hcY.2.2⟩
  -- Step 1: Clopen separation in compact Hausdorff space `A`
  let : CompactSpace A := isCompact_iff_compactSpace.mp hcompA
  let p₁A : A := ⟨p₁, hp₁A⟩
  let YA : Set A := (Subtype.val : A → ℂ) ⁻¹' Y
  have hclosedYA : IsClosed YA := by
    have hcontgA : Continuous (fun z : A => g (Q z.1)) :=
      cg.comp (cont.comp_continuous continuous_subtype_val fun z => z.2.1)
    have hconthA : Continuous (fun z : A => h (Q z.1)) :=
      ch.comp (cont.comp_continuous continuous_subtype_val fun z => z.2.1)
    have hEq : YA = {z : A | g (Q z.1) = 0} ∩ {z : A | h (Q z.1) = 0} := by
      ext z; simp [YA, Y]
    rw [hEq]
    exact (isClosed_eq hcontgA continuous_const).inter (isClosed_eq hconthA continuous_const)
  have hcompYA : IsCompact YA := hclosedYA.isCompact
  have hdisjComp : Disjoint (connectedComponent p₁A) YA := by
    rw [Set.disjoint_left]
    intro z hzC hzY
    have hzA₀ : z.1 ∈ A₀ := by
      have hconn : IsPreconnected ((Subtype.val : A → ℂ) '' connectedComponent p₁A) :=
        isConnected_connectedComponent.isPreconnected.image _ continuous_subtype_val.continuousOn
      have hsub : (Subtype.val : A → ℂ) '' connectedComponent p₁A ⊆ A := by
        rintro _ ⟨w, -, rfl⟩; exact w.2
      exact hconn.subset_connectedComponentIn ⟨p₁A, mem_connectedComponent, rfl⟩ hsub ⟨z, hzC, rfl⟩
    exact Set.disjoint_left.mp hdisjA₀Y hzA₀ hzY
  -- Cover `YA` by complements of clopen neighborhoods of `p₁A`
  let Clopens := {S : Set A // IsClopen S ∧ p₁A ∈ S}
  have hcover : YA ⊆ ⋃ S : Clopens, (S.1)ᶜ := by
    intro z hzY
    have hzNot : z ∉ connectedComponent p₁A :=
      fun hzC => Set.disjoint_left.mp hdisjComp hzC hzY
    rw [connectedComponent_eq_iInter_isClopen p₁A] at hzNot
    simp only [mem_iInter, not_forall] at hzNot
    obtain ⟨S, hzNotS⟩ := hzNot
    exact mem_iUnion.mpr ⟨S, hzNotS⟩
  obtain ⟨Ffin, hFfin⟩ := hcompYA.elim_finite_subcover (fun S : Clopens => (S.1)ᶜ)
    (fun S => S.2.1.isClosed.isOpen_compl) hcover
  let C₁ : Set A := ⋂ S ∈ Ffin, S.1
  have hC₁clopen : IsClopen C₁ :=
    isClopen_biInter_finset fun S _ => S.2.1
  have hp₁C₁ : p₁A ∈ C₁ := mem_biInter fun S _ => S.2.2
  have hC₁disjYA : Disjoint C₁ YA := by
    rw [Set.disjoint_left]
    intro z hzC₁ hzY
    have hzU := hFfin hzY
    simp only [mem_iUnion, mem_compl_iff] at hzU
    obtain ⟨S, hSF, hzNotS⟩ := hzU
    simp only [C₁, mem_iInter] at hzC₁
    exact hzNotS (hzC₁ S hSF)
  have hCompSubC₁ : connectedComponent p₁A ⊆ C₁ := by
    intro z hz
    rw [connectedComponent_eq_iInter_isClopen p₁A] at hz
    exact (mem_iInter.mp hz ⟨C₁, hC₁clopen, hp₁C₁⟩)
  -- Push `C₁` and `C₁ᶜ` back to `ℂ`
  let A₁ : Set ℂ := (Subtype.val : A → ℂ) '' C₁
  let A₂ : Set ℂ := (Subtype.val : A → ℂ) '' C₁ᶜ
  have hA₁comp : IsCompact A₁ := hC₁clopen.isClosed.isCompact.image continuous_subtype_val
  have hA₂comp : IsCompact A₂ := hC₁clopen.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  have hA₁subA : A₁ ⊆ A := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hA₂eq : A₂ = A \ A₁ := by
    ext z
    constructor
    · rintro ⟨w, hwC, rfl⟩
      refine ⟨w.2, ?_⟩
      rintro ⟨u, huC, huEq⟩
      exact hwC ((Subtype.ext huEq) ▸ huC)
    · rintro ⟨hzA, hzNotA₁⟩
      refine ⟨⟨z, hzA⟩, ?_, rfl⟩
      intro hmem
      exact hzNotA₁ ⟨⟨z, hzA⟩, hmem, rfl⟩
  have hA₀subA₁ : A₀ ⊆ A₁ := by
    intro z hzA₀
    have hzA : z ∈ A := connectedComponentIn_subset A p₁ hzA₀
    have hpreConn : IsPreconnected ((Subtype.val : A → ℂ) ⁻¹' A₀) := by
      have hEq : (Subtype.val : A → ℂ) ⁻¹' A₀ =
          (fun w : A => w) '' ((Subtype.val : A → ℂ) ⁻¹' A₀) := by simp
      have hind : Topology.IsInducing (Subtype.val : A → ℂ) := Topology.IsInducing.subtypeVal
      rw [← hind.isPreconnected_image]
      have himg : (Subtype.val : A → ℂ) '' ((Subtype.val : A → ℂ) ⁻¹' A₀) = A₀ := by
        ext w
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw; exact ⟨⟨w, connectedComponentIn_subset A p₁ hw⟩, hw, rfl⟩
      rw [himg]
      exact isPreconnected_connectedComponentIn
    have hsubC : (Subtype.val : A → ℂ) ⁻¹' A₀ ⊆ connectedComponent p₁A :=
      hpreConn.subset_connectedComponent (mem_connectedComponentIn hp₁A)
    exact ⟨⟨z, hzA⟩, hCompSubC₁ (hsubC hzA₀), rfl⟩
  have hLsubA₁ : L ⊆ A₁ := hLsubA₀.trans hA₀subA₁
  have hA₁disjY : Disjoint A₁ Y := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hwC₁, rfl⟩ hwY
    exact Set.disjoint_left.mp hC₁disjYA hwC₁ hwY
  have hA₁ne : A₁.Nonempty := ⟨p₁, hA₀subA₁ (mem_connectedComponentIn hp₁A)⟩
  -- Step 2: Distance gap `δ₁ > 0` between `A₁` and `A₂ = A \ A₁`
  obtain ⟨δ₁, hδ₁pos, hδ₁sep⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ b ∈ A₂, δ₁ ≤ infDist b A₁ := by
    rcases A₂.eq_empty_or_nonempty with hEmpty | hA₂ne
    · exact ⟨1, one_pos, fun b hb => by rw [hEmpty] at hb; exact hb.elim⟩
    · have hcontDist : ContinuousOn (fun b : ℂ => infDist b A₁) A₂ :=
        (Metric.continuous_infDist_pt A₁).continuousOn
      obtain ⟨b₀, hb₀A₂, hb₀min⟩ := hA₂comp.exists_isMinOn hA₂ne hcontDist
      have hb₀notA₁ : b₀ ∉ A₁ := (hA₂eq ▸ hb₀A₂).2
      have hpos : 0 < infDist b₀ A₁ := by
        have hne0 : infDist b₀ A₁ ≠ 0 := by
          intro h0
          have hmem : b₀ ∈ closure A₁ := (Metric.mem_closure_iff_infDist_zero hA₁ne).mpr h0
          rw [hA₁comp.isClosed.closure_eq] at hmem
          exact hb₀notA₁ hmem
        exact lt_of_le_of_ne infDist_nonneg hne0.symm
      exact ⟨infDist b₀ A₁, hpos, fun b hb => hb₀min hb⟩
  -- Define `G : C(closedBall 0 1, ℂ)` with `Re G = max (g ∘ Q) (infDist · A₁ - δ₁/2)` and `Im G = h ∘ Q`
  let μ : ℂ → ℝ := fun a => infDist a A₁ - δ₁ / 2
  have hμCont : Continuous μ := (Metric.continuous_infDist_pt A₁).sub continuous_const
  have hGCont : Continuous (fun z : closedBall (0 : ℂ) 1 =>
      ((max (g (Q z.1)) (μ z.1) : ℝ) : ℂ) + ((h (Q z.1) : ℝ) : ℂ) * I) := by
    have hQcont : Continuous (fun z : closedBall (0 : ℂ) 1 => Q z.1) :=
      cont.comp_continuous continuous_subtype_val fun z => z.2
    have hreCont : Continuous (fun z : closedBall (0 : ℂ) 1 => max (g (Q z.1)) (μ z.1)) :=
      (cg.comp hQcont).max (hμCont.comp continuous_subtype_val)
    have himCont : Continuous (fun z : closedBall (0 : ℂ) 1 => h (Q z.1)) := ch.comp hQcont
    exact (Complex.continuous_ofReal.comp hreCont).add
      ((Complex.continuous_ofReal.comp himCont).mul continuous_const)
  let G : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z => ((max (g (Q z.1)) (μ z.1) : ℝ) : ℂ) + ((h (Q z.1) : ℝ) : ℂ) * I, hGCont⟩
  have hGre : ∀ z : closedBall (0 : ℂ) 1, (G z).re = max (g (Q z.1)) (μ z.1) := fun z => by
    simp [G]
  have hGim : ∀ z : closedBall (0 : ℂ) 1, (G z).im = h (Q z.1) := fun z => by
    simp [G]
  have hμA₁ : ∀ a ∈ A₁, μ a = -(δ₁ / 2) := fun a ha => by
    dsimp only [μ]
    rw [infDist_zero_of_mem ha, zero_sub]
  have hμA₂ : ∀ a ∈ A₂, δ₁ / 2 ≤ μ a := fun a ha => by
    dsimp only [μ]
    linarith [hδ₁sep a ha]
  -- `Re G ≤ 0 ↔ z ∈ A₁`
  have hReLeIff : ∀ z : closedBall (0 : ℂ) 1, (G z).re ≤ 0 ↔ z.1 ∈ A₁ := by
    intro z
    rw [hGre z, max_le_iff]
    constructor
    · rintro ⟨hg, hμ⟩
      have hzA : z.1 ∈ A := ⟨z.2, hg⟩
      by_contra hnot
      have hzA₂ : z.1 ∈ A₂ := by rw [hA₂eq]; exact ⟨hzA, hnot⟩
      linarith [hμA₂ z.1 hzA₂]
    · intro hzA₁
      exact ⟨(hA₁subA hzA₁).2, by rw [hμA₁ z.1 hzA₁]; linarith⟩
  -- `G` has NO zeros on `closedBall 0 1`
  have hGne : ∀ z : closedBall (0 : ℂ) 1, G z ≠ 0 := by
    intro z h0
    have hre0 : (G z).re = 0 := by rw [h0]; simp
    have him0 : (G z).im = 0 := by rw [h0]; simp
    have hzA₁ : z.1 ∈ A₁ := (hReLeIff z).mp hre0.le
    have hμneg : μ z.1 < 0 := by rw [hμA₁ z.1 hzA₁]; linarith
    rw [hGre z] at hre0
    have hg0 : g (Q z.1) = 0 := by
      rcases max_choice (g (Q z.1)) (μ z.1) with hmax | hmax
      · linarith
      · linarith
    rw [hGim z] at him0
    exact Set.disjoint_left.mp hA₁disjY hzA₁ ⟨hA₁subA hzA₁, hg0, him0⟩
  -- Step 3-5: Apply `spacer_slit_halfplane_disk_zero` to get a contradiction
  have hzero := spacer_slit_halfplane_disk_zero G h01 h10
    (fun t ht => by
      refine ⟨(hReLeIff _).mpr (hLsubA₁ ⟨t, ht, rfl⟩), hGne _⟩)
    (fun t ht x hx hEq => by
      have hre : (G ⟨(complexCircleTraversal t : ℂ),
          sphere_subset_closedBall (complexCircleTraversal t).2⟩).re ≤ 0 := by
        rw [hEq]; simpa using hx
      have him : (G ⟨(complexCircleTraversal t : ℂ),
          sphere_subset_closedBall (complexCircleTraversal t).2⟩).im = 0 := by
        rw [hEq]; simp
      have hzA₁ : (complexCircleTraversal t : ℂ) ∈ A₁ := (hReLeIff _).mp hre
      rw [hGim] at him
      exact sideM t ht (hA₁subA hzA₁).2 him)
    (by rw [hGim]; exact up)
    (by rw [hGim]; exact down)
  obtain ⟨z, hz⟩ := hzero
  exact hGne z hz

/-! ## Step 3: `cfix` §2.5 `JoinedIn` escape path `η` and `param_disk_recov_escape` -/

/-- **Path upgrade (`cfix` §2.5)**: in `closedBall (0:ℂ) 1`, if `A₀ = connectedComponentIn A p₁`
lies inside a relatively open set `U⁺ = {z ∈ closedBall 0 1 | Q z ∈ R⁺}`, then every `c ∈ A₀`
is joined to `p₁` by a continuous path inside `U⁺`. -/
theorem spacer_joinedIn_enlarged_box_of_mem_component {Q : ℂ → Fin 3 → ℝ}
    (cont : ContinuousOn Q (closedBall (0 : ℂ) 1))
    {A : Set ℂ} {Rplus : Set (Fin 3 → ℝ)} (openR : IsOpen Rplus)
    (subBox : A ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧ Q z ∈ Rplus})
    {p₁ c : ℂ} (hc : c ∈ connectedComponentIn A p₁) :
    JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ Q z ∈ Rplus} c p₁ := by
  let D := closedBall (0 : ℂ) 1
  let U : Set ℂ := {z | z ∈ D ∧ Q z ∈ Rplus}
  let UD : Set D := (Subtype.val : D → ℂ) ⁻¹' U
  have hQcontD : Continuous (fun z : D => Q z.1) :=
    cont.comp_continuous continuous_subtype_val fun z => z.2
  have hUDopen : IsOpen UD := by
    have hEq : UD = (fun z : D => Q z.1) ⁻¹' Rplus := by
      ext z; simp [UD, U]
    rw [hEq]
    exact openR.preimage hQcontD
  have hp₁A : p₁ ∈ A := connectedComponentIn_nonempty_iff.mp ⟨c, hc⟩
  have hp₁D : p₁ ∈ D := (subBox hp₁A).1
  have hcA : c ∈ A := connectedComponentIn_subset A p₁ hc
  have hcD : c ∈ D := (subBox hcA).1
  let p₁D : D := ⟨p₁, hp₁D⟩
  let cD : D := ⟨c, hcD⟩
  have hp₁UD : p₁D ∈ UD := subBox hp₁A
  -- The component `C` of `UD` containing `p₁D` is open and connected in locally path-connected `D`
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let C : Set D := connectedComponentIn UD p₁D
  have hCopen : IsOpen C := hUDopen.connectedComponentIn
  have hCconn : IsConnected C :=
    ⟨⟨p₁D, mem_connectedComponentIn hp₁UD⟩, isPreconnected_connectedComponentIn⟩
  have hCpath : IsPathConnected C :=
    (hCopen.isConnected_iff_isPathConnected).mp hCconn
  -- `cD ∈ C` because `A₀ ⊆ U` is connected
  have hcC : cD ∈ C := by
    have hpreConn : IsPreconnected ((Subtype.val : D → ℂ) ⁻¹' connectedComponentIn A p₁) := by
      have hind : Topology.IsInducing (Subtype.val : D → ℂ) := Topology.IsInducing.subtypeVal
      rw [← hind.isPreconnected_image]
      have himg : (Subtype.val : D → ℂ) '' ((Subtype.val : D → ℂ) ⁻¹' connectedComponentIn A p₁) =
          connectedComponentIn A p₁ := by
        ext w
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw
          exact ⟨⟨w, (subBox (connectedComponentIn_subset A p₁ hw)).1⟩, hw, rfl⟩
      rw [himg]
      exact isPreconnected_connectedComponentIn
    have hpreSub : (Subtype.val : D → ℂ) ⁻¹' connectedComponentIn A p₁ ⊆ UD :=
      fun z hz => subBox (connectedComponentIn_subset A p₁ hz)
    exact hpreConn.subset_connectedComponentIn (mem_connectedComponentIn hp₁A) hpreSub hc
  obtain ⟨γD, hγD⟩ := hCpath.joinedIn cD hcC p₁D (mem_connectedComponentIn hp₁UD)
  refine ⟨γD.map continuous_subtype_val, fun t => ?_⟩
  exact connectedComponentIn_subset UD p₁D (hγD t)

/-- **Full `(P_side)` escape path `η` (`cfix` §2.4–§2.5).**
Under `(P_side)` for `Q`, `g`, `h` with closed box `{g ≤ 0}` inside the open box `Rplus`, produces
an interior witness `c ∈ ball 0 1` with `g (Q c) = 0 = h (Q c)` AND a continuous path `η` inside
`{z ∈ closedBall 0 1 | Q z ∈ Rplus}` from `c` to `ℓ_t = complexCircleTraversal t₁`. If `Rplus` lies in
`{|Π| ≤ r₀_II}` and avoids `Q '' (sphere 0 1 \ Near)`, this immediately yields both the `JoinedIn`
escape path and the `param_disk_recov_escape` continuum. -/
theorem spacer_pushed_loop_escape_path {Q : ℂ → Fin 3 → ℝ}
    (cont : ContinuousOn Q (closedBall (0 : ℂ) 1))
    {g h : (Fin 3 → ℝ) → ℝ} (cg : Continuous g) (ch : Continuous h)
    {Rplus : Set (Fin 3 → ℝ)} (openR : IsOpen Rplus) (boxSub : ∀ x, g x ≤ 0 → x ∈ Rplus)
    {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 1)
    (inL : ∀ t ∈ Icc t₀ t₁, g (Q (complexCircleTraversal t)) ≤ 0)
    (edgeL : ∀ t ∈ Icc t₀ t₁, g (Q (complexCircleTraversal t)) = 0 →
      h (Q (complexCircleTraversal t)) ≠ 0)
    (sideM : ∀ t ∈ Icc t₁ (t₀ + 1), g (Q (complexCircleTraversal t)) ≤ 0 →
      h (Q (complexCircleTraversal t)) ≠ 0)
    (up : 0 < h (Q (complexCircleTraversal t₁)))
    (down : h (Q (complexCircleTraversal t₀)) < 0)
    {Near : Set ℂ} {r₀_II : ℝ}
    (radR : ∀ x ∈ Rplus, ‖spatialGraphProjection 0 1 x‖ ≤ r₀_II)
    (nearR : ∀ z ∈ sphere (0 : ℂ) 1, Q z ∈ Rplus → z ∈ Near) :
    ∃ c ∈ ball (0 : ℂ) 1, g (Q c) = 0 ∧ h (Q c) = 0 ∧
      JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ Q z ∈ Rplus} c (complexCircleTraversal t₁) ∧
      param_disk_recov_escape Q Near r₀_II c := by
  obtain ⟨c, hcA₀, hcBall, hgc, hhc⟩ :=
    spacer_box_component_meets_curve cont cg ch h01 h10 inL edgeL sideM up down
  have hjoined := spacer_joinedIn_enlarged_box_of_mem_component cont openR
    (fun z hz => ⟨hz.1, boxSub (Q z) hz.2⟩) hcA₀
  obtain ⟨γ, hγ⟩ := hjoined
  have hescape : param_disk_recov_escape Q Near r₀_II c := by
    refine ⟨range γ, (isConnected_range γ.continuous).isPreconnected, ⟨0, γ.source⟩,
      ⟨complexCircleTraversal t₁, ⟨1, γ.target⟩, (complexCircleTraversal t₁).2⟩, ?_, ?_⟩
    · rintro z ⟨⟨t, rfl⟩, hzS⟩
      exact nearR (γ t) hzS (hγ t).2
    · rintro z ⟨t, rfl⟩
      exact radR (Q (γ t)) (hγ t).2
  exact ⟨c, hcBall, hgc, hhc, ⟨γ, hγ⟩, hescape⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacer_slit_halfplane_disk_zero
#print axioms TwoAxisHelicoid.spacer_box_component_meets_curve
#print axioms TwoAxisHelicoid.spacer_joinedIn_enlarged_box_of_mem_component
#print axioms TwoAxisHelicoid.spacer_pushed_loop_escape_path
