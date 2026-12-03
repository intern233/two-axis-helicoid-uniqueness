import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity
import TwoAxisHelicoid.RawPerpendicularAxis
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Track A2-1: Transverse Third-Axis Exclusion & Flat-Leaf Analytic Continuation

Zero-`TraceData`, pure-axiom foundational lemmas for blowdowns of normalized two-axis
`PaperSurface`s:

1. `two_axis_blowdown_regular_transverse_misses_x2Axis`: for any normalized two-axis
   `PaperSurface` and any blowdown regular atlas `(S, L, l, A)` with `a n → 0⁺`, at every
   regular point `x = (0, t, 0) ∈ (L \ S) ∩ (x2Axis \ {0})`, the `x₂`-axis direction
   `![0, 1, 0]` MUST lie in `A.tangentPlane x` (proved via Banach fixed point contraction on
   `ActualRegularLimitPatch` + `third_axis_intersection_exactly_three`).
2. `two_axis_blowdown_no_x2_plane_at_nonzero_regular`: no regular point `(0, t, 0)` (`t ≠ 0`)
   can have tangent plane `{v | v 1 = 0}`.
3. `BlowdownRegularAtlas.normalProjection_const_on_leaf_of_nhds`: real-analytic continuation of
   constant normal projection along any regular leaf `A.leaf x`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Transverse Regular Points Miss `x2Axis \ {0}` -/

private theorem contraction_hits_zero_of_c1_limit
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {l : Ultrafilter ℕ} {r : ℝ} (hr : 0 < r)
    (hg_diff : ContDiffOn ℝ 1 g (ball 0 r))
    (hg0 : g 0 = 0)
    (hL_inj : Injective (fderiv ℝ g 0))
    (hf_diff : ∀ n, ∀ z ∈ ball 0 r, DifferentiableAt ℝ (f n) z)
    (hval : TendstoLocallyUniformlyOn f g (l : Filter ℕ) (ball 0 r))
    (hder : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) (l : Filter ℕ) (ball 0 r)) :
    ∀ δ : ℝ, 0 < δ → δ < r → ∀ᶠ n in (l : Filter ℕ), ∃ z ∈ closedBall (0 : ℂ) δ, f n z = 0 := by
  intro δ hδ_pos hδ_lt
  let L0 : ℂ →L[ℝ] ℂ := fderiv ℝ g 0
  have hL0_bij : Bijective L0 :=
    ⟨hL_inj, LinearMap.surjective_of_injective (f := L0.toLinearMap) hL_inj⟩
  let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L0.toLinearMap hL0_bij).toContinuousLinearEquiv
  let Linv : ℂ →L[ℝ] ℂ := eL.symm.toContinuousLinearMap
  have hLinv_L0 : Linv.comp L0 = ContinuousLinearMap.id ℝ ℂ := by
    ext v; exact eL.symm_apply_apply v
  have hLinv_pos : 0 < ‖Linv‖ + 1 := by positivity
  -- Pick `ρ ∈ (0, δ]` so `‖Linv‖ * ‖fderiv g z - L0‖ ≤ 1/4` on `closedBall 0 ρ`.
  have hcont_dg : ContinuousAt (fderiv ℝ g) 0 :=
    (hg_diff.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hε_pos : (0 : ℝ) < 1 / (4 * (‖Linv‖ + 1)) := by positivity
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.continuousAt_iff.mp hcont_dg _ hε_pos
  let ρ : ℝ := min (ρ₀ / 2) δ
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀_pos) hδ_pos
  have hρ_le_δ : ρ ≤ δ := min_le_right _ _
  have hρ_lt_r : ρ < r := lt_of_le_of_lt hρ_le_δ hδ_lt
  have hρ_lt_ρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀_pos)
  have hK_sub : closedBall (0 : ℂ) ρ ⊆ ball 0 r :=
    closedBall_subset_ball hρ_lt_r
  have hK_comp : IsCompact (closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
  -- Uniform derivative convergence on `closedBall 0 ρ`
  have hder_u : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) (l : Filter ℕ)
      (closedBall 0 ρ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hder _ hK_sub hK_comp
  have hder_ev : ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ closedBall (0 : ℂ) ρ,
      ‖fderiv ℝ (f n) z - fderiv ℝ g z‖ < 1 / (4 * (‖Linv‖ + 1)) := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp hder_u (1 / (4 * (‖Linv‖ + 1))) hε_pos
    filter_upwards [h1] with n hn z hz
    simpa only [dist_eq_norm, norm_sub_rev] using hn z hz
  -- Pointwise value convergence at `0`
  have hval0 : Tendsto (fun n => f n 0) (l : Filter ℕ) (𝓝 0) := by
    simpa only [hg0] using hval.tendsto_at (mem_ball_self hr)
  have hval0_ev : ∀ᶠ n in (l : Filter ℕ), ‖f n 0‖ < ρ / (4 * (‖Linv‖ + 1)) := by
    have h1 := (Metric.tendsto_nhds.mp hval0) (ρ / (4 * (‖Linv‖ + 1))) (by positivity)
    filter_upwards [h1] with n hn
    simpa only [dist_zero_right] using hn
  filter_upwards [hder_ev, hval0_ev] with n hdn hv0
  let T : ℂ → ℂ := fun z => z - Linv (f n z)
  have hT_fderiv : ∀ z ∈ closedBall (0 : ℂ) ρ,
      HasFDerivAt T (ContinuousLinearMap.id ℝ ℂ - Linv.comp (fderiv ℝ (f n) z)) z := fun z hz =>
    (hasFDerivAt_id z).sub (Linv.hasFDerivAt.comp z (hf_diff n z (hK_sub hz)).hasFDerivAt)
  have hT_deriv_le : ∀ z ∈ closedBall (0 : ℂ) ρ,
      ‖fderiv ℝ T z‖ ≤ (1 / 2 : ℝ) := fun z hz => by
    rw [(hT_fderiv z hz).fderiv]
    have hrew : ContinuousLinearMap.id ℝ ℂ - Linv.comp (fderiv ℝ (f n) z) =
        -(Linv.comp (fderiv ℝ (f n) z - fderiv ℝ g z) + Linv.comp (fderiv ℝ g z - L0)) := by
      ext v
      have h1 : Linv (L0 v) = v := eL.symm_apply_apply v
      simp [h1]
    rw [hrew, norm_neg]
    have hd1 : ‖fderiv ℝ (f n) z - fderiv ℝ g z‖ < 1 / (4 * (‖Linv‖ + 1)) := hdn z hz
    have hd2 : ‖fderiv ℝ g z - L0‖ < 1 / (4 * (‖Linv‖ + 1)) := by
      have hz' : dist z 0 < ρ₀ := lt_of_le_of_lt (mem_closedBall.mp hz) hρ_lt_ρ₀
      simpa only [dist_eq_norm, L0] using hρ₀_ball hz'
    have h1 : ‖Linv.comp (fderiv ℝ (f n) z - fderiv ℝ g z)‖ ≤ 1 / 4 := by
      have hm := ContinuousLinearMap.opNorm_comp_le Linv (fderiv ℝ (f n) z - fderiv ℝ g z)
      have hle : ‖Linv‖ * ‖fderiv ℝ (f n) z - fderiv ℝ g z‖ ≤
          (‖Linv‖ + 1) * (1 / (4 * (‖Linv‖ + 1))) :=
        mul_le_mul (by linarith) hd1.le (norm_nonneg _) hLinv_pos.le
      have heq : (‖Linv‖ + 1) * (1 / (4 * (‖Linv‖ + 1))) = 1 / 4 := by
        field_simp [hLinv_pos.ne']
      linarith [hm, hle, heq]
    have h2 : ‖Linv.comp (fderiv ℝ g z - L0)‖ ≤ 1 / 4 := by
      have hm := ContinuousLinearMap.opNorm_comp_le Linv (fderiv ℝ g z - L0)
      have hle : ‖Linv‖ * ‖fderiv ℝ g z - L0‖ ≤
          (‖Linv‖ + 1) * (1 / (4 * (‖Linv‖ + 1))) :=
        mul_le_mul (by linarith) hd2.le (norm_nonneg _) hLinv_pos.le
      have heq : (‖Linv‖ + 1) * (1 / (4 * (‖Linv‖ + 1))) = 1 / 4 := by
        field_simp [hLinv_pos.ne']
      linarith [hm, hle, heq]
    exact (norm_add_le _ _).trans (by linarith)
  have hT_lip : LipschitzOnWith (⟨1 / 2, by norm_num⟩ : NNReal) T (closedBall (0 : ℂ) ρ) :=
    (convex_closedBall (0 : ℂ) ρ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hT_fderiv z hz).differentiableAt)
      (fun z hz => by
        change ‖fderiv ℝ T z‖ ≤ (1 / 2 : ℝ)
        exact hT_deriv_le z hz)
  have hT0_le : ‖T 0‖ ≤ ρ / 4 := by
    have hT0 : T 0 = -Linv (f n 0) := by simp [T]
    rw [hT0, norm_neg]
    have h1 := Linv.le_opNorm (f n 0)
    have h2 : ‖Linv‖ * ‖f n 0‖ ≤ (‖Linv‖ + 1) * (ρ / (4 * (‖Linv‖ + 1))) :=
      mul_le_mul (by linarith) hv0.le (norm_nonneg _) hLinv_pos.le
    have h3 : (‖Linv‖ + 1) * (ρ / (4 * (‖Linv‖ + 1))) = ρ / 4 := by
      field_simp [hLinv_pos.ne']
    linarith [h1, h2, h3]
  have hT_maps : MapsTo T (closedBall (0 : ℂ) ρ) (closedBall (0 : ℂ) ρ) := by
    intro z hz_mem
    have hz : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz_mem
    rw [mem_closedBall_zero_iff]
    have hdist : ‖T z - T 0‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      have h1 := hT_lip.dist_le_mul z hz_mem 0 (mem_closedBall_self hρ_pos.le)
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
      exact h1
    have htri : ‖T z‖ ≤ ‖T 0‖ + ‖T z - T 0‖ := norm_le_insert' _ _
    linarith
  let Ksub := closedBall (0 : ℂ) ρ
  let TK : Ksub → Ksub := fun z => ⟨T z.1, hT_maps z.2⟩
  have hTK_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) TK := by
    refine ⟨by change ((1 / 2 : ℝ) < 1); norm_num, ?_⟩
    intro x y
    exact hT_lip x.2 y.2
  have hcomplete : CompleteSpace Ksub := isClosed_closedBall.completeSpace_coe
  let x0 : Ksub := ⟨0, mem_closedBall_self hρ_pos.le⟩
  obtain ⟨zfix, hzfix_eq, _⟩ := hTK_contr.exists_fixedPoint x0 (edist_ne_top _ _)
  have hTz : T zfix.1 = zfix.1 := congrArg Subtype.val hzfix_eq
  have hLinv_fn : Linv (f n zfix.1) = 0 := by
    have : zfix.1 - Linv (f n zfix.1) = zfix.1 := hTz
    exact sub_eq_self.mp this
  have hfn0 : f n zfix.1 = 0 := eL.symm.injective (by simpa [Linv] using hLinv_fn)
  exact ⟨zfix.1, closedBall_subset_closedBall hρ_le_δ zfix.2, hfn0⟩

/-- **Transverse third-axis exclusion for normalized two-axis blowdowns**:
at every regular blowdown point `x = (0, t, 0) ∈ (L \ S) ∩ (x2Axis \ {0})`, the `x₂`-axis
direction `![0, 1, 0]` MUST belong to `A.tangentPlane x`. Equivalently, no regular blowdown leaf
can cross `x2Axis \ {0}` transversely. -/
theorem two_axis_blowdown_regular_transverse_misses_x2Axis (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {t : ℝ} (ht : t ≠ 0) (hreg : coordinateToEuclidean ![0, t, 0] ∈ L \ S) :
    (![0, 1, 0] : Fin 3 → ℝ) ∈ A.tangentPlane (coordinateToEuclidean ![0, t, 0]) := by
  by_contra hnot
  obtain ⟨a₀, ha₀_pos, h3⟩ := third_axis_intersection_exactly_three s horizontal vertical
  let x : E3 := coordinateToEuclidean ![0, t, 0]
  let P := A.patches x hreg
  let π : (Fin 3 → ℝ) →L[ℝ] ℂ := spatialGraphProjection 0 2
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hP0 : P.position 0 = ![0, t, 0] := surfaceCartesianEquiv.symm.injective P.center
  have hπP0 : π (P.position 0) = 0 := by
    rw [hP0]; apply Complex.ext <;> simp [π, spatialGraphProjection]
  have htan_eq : A.tangentPlane x = (fderiv ℝ P.position 0).range := by
    unfold BlowdownRegularAtlas.tangentPlane; rw [dite_eq_left hreg]
  have hkerπ : ∀ v : Fin 3 → ℝ, π v = 0 → v = v 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
    intro v hv
    have hv0 : v 0 = 0 := by simpa [π, spatialGraphProjection] using congrArg Complex.re hv
    have hv2 : v 2 = 0 := by simpa [π, spatialGraphProjection] using congrArg Complex.im hv
    ext j; fin_cases j <;> simp [hv0, hv2]
  have hL_inj : Injective (fderiv ℝ (π ∘ P.position) 0) := by
    have hfd : fderiv ℝ (π ∘ P.position) 0 = π.comp (fderiv ℝ P.position 0) :=
      (π.hasFDerivAt.comp 0 (P.analytic 0 h0).differentiableAt.hasFDerivAt).fderiv
    rw [hfd]
    intro u v huv
    have hsub : π (fderiv ℝ P.position 0 (u - v)) = 0 := by
      simp only [map_sub, ContinuousLinearMap.comp_apply] at huv ⊢
      exact sub_eq_zero.mpr huv
    have hvec := hkerπ _ hsub
    by_cases h1 : fderiv ℝ P.position 0 (u - v) 1 = 0
    · rw [h1, zero_smul] at hvec
      have h0' : u - v = 0 := P.regular 0 h0 (hvec.trans (map_zero _).symm)
      exact sub_eq_zero.mp h0'
    · exfalso; apply hnot; rw [htan_eq]
      refine ⟨(fderiv ℝ P.position 0 (u - v) 1)⁻¹ • (u - v), ?_⟩
      change fderiv ℝ P.position 0 ((fderiv ℝ P.position 0 (u - v) 1)⁻¹ • (u - v)) = ![0, 1, 0]
      rw [map_smul]
      conv_lhs => arg 2; rw [hvec]
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
  -- Pick `δ ∈ (0, 1/8192)` so `|P.position z 1 - t| < |t| / 4` on `closedBall 0 δ`.
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hcont_P1 : ContinuousAt (fun z => P.position z 1) 0 :=
    (continuous_apply 1).continuousAt.comp (P.analytic 0 h0).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_P1 (|t| / 4) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (1 / 8192)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt : δ < 1 / 4096 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let f : ℕ → ℂ → ℂ := fun n z => π (a n • s.position (P.parameter n z))
  let g : ℂ → ℂ := π ∘ P.position
  have hg_diff : ContDiffOn ℝ 1 g (ball 0 (1 / 4096)) := fun z hz =>
    (π.contDiff.contDiffAt.comp z (P.analytic z hz).contDiffAt).contDiffWithinAt
  have hf_diff : ∀ n, ∀ z ∈ ball 0 (1 / 4096), DifferentiableAt ℝ (f n) z := fun n z hz =>
    π.differentiableAt.comp z (P.differentiable n z hz)
  have hval_π : TendstoLocallyUniformlyOn f g (l : Filter ℕ) (ball 0 (1 / 4096)) :=
    π.uniformContinuous.comp_tendstoLocallyUniformlyOn P.values
  have hder_π : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) (l : Filter ℕ)
      (ball 0 (1 / 4096)) := by
    let postComp : (ℂ →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ ℂ (Fin 3 → ℝ) ℂ π
    have hlim := postComp.uniformContinuous.comp_tendstoLocallyUniformlyOn P.derivatives
    refine (hlim.congr fun n z hz => ?_).congr_right fun z hz => ?_
    · change postComp (fderiv ℝ (fun w => a n • s.position (P.parameter n w)) z) =
          fderiv ℝ (π ∘ fun w => a n • s.position (P.parameter n w)) z
      rw [(π.hasFDerivAt.comp z (P.differentiable n z hz).hasFDerivAt).fderiv]; rfl
    · change postComp (fderiv ℝ P.position z) = fderiv ℝ (π ∘ P.position) z
      rw [(π.hasFDerivAt.comp z (P.analytic z hz).differentiableAt.hasFDerivAt).fderiv]; rfl
  have hhit := contraction_hits_zero_of_c1_limit (by norm_num : (0 : ℝ) < 1 / 4096)
    hg_diff hπP0 hL_inj hf_diff hval_π hder_π δ hδ_pos hδ_lt
  -- Uniform convergence of the `x₂`-coordinate on `closedBall 0 δ`
  have hval_u : TendstoUniformlyOn (fun n z => a n • s.position (P.parameter n z)) P.position
      (l : Filter ℕ) (closedBall 0 δ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp P.values _
      (closedBall_subset_ball hδ_lt) (isCompact_closedBall 0 δ)
  have hval_ev : ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ closedBall (0 : ℂ) δ,
      ‖a n • s.position (P.parameter n z) - P.position z‖ < |t| / 4 := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp hval_u (|t| / 4) (by positivity)
    filter_upwards [h1] with n hn z hz
    simpa only [dist_eq_norm, norm_sub_rev] using hn z hz
  -- `a n * a₀ < |t| / 2` eventually along `l`
  have hshrink_ev : ∀ᶠ n in (l : Filter ℕ), a n * a₀ < |t| / 2 := by
    have hlim : Tendsto (fun n => a n * a₀) atTop (𝓝 0) := by
      simpa using shrinks.mul_const a₀
    exact hfiner ((tendsto_order.mp hlim).2 (|t| / 2) (by positivity))
  have hcomb : ∀ᶠ n in (l : Filter ℕ), False := by
    filter_upwards [hhit, hval_ev, hshrink_ev] with n ⟨z, hz, hfz0⟩ hclose hsmall
    let q := P.parameter n z
    have ha_pos : 0 < a n := A.positive n
    have hq0 : s.position q 0 = 0 := by
      have h0' : a n * s.position q 0 = 0 := by
        simpa [f, q, π, spatialGraphProjection] using congrArg Complex.re hfz0
      exact (mul_eq_zero.mp h0').resolve_left ha_pos.ne'
    have hq2 : s.position q 2 = 0 := by
      have h2' : a n * s.position q 2 = 0 := by
        simpa [f, q, π, spatialGraphProjection] using congrArg Complex.im hfz0
      exact (mul_eq_zero.mp h2').resolve_left ha_pos.ne'
    have hq_mem : (![0, s.position q 1, 0] : Fin 3 → ℝ) ∈ range s.position := by
      refine ⟨q, ?_⟩; ext j; fin_cases j <;> simp [hq0, hq2]
    have hq1_le : |s.position q 1| ≤ a₀ := by
      rcases (h3 (s.position q 1)).mp hq_mem with h | h | h
      · rw [h, abs_zero]; exact ha₀_pos.le
      · rw [h, abs_of_pos ha₀_pos]
      · rw [h, abs_neg, abs_of_pos ha₀_pos]
    have hprod_le : |a n * s.position q 1| < |t| / 2 := by
      rw [abs_mul, abs_of_pos ha_pos]
      exact (mul_le_mul_of_nonneg_left hq1_le ha_pos.le).trans_lt hsmall
    -- Meanwhile `|a n * s.position q 1 - t| < |t| / 2`, contradiction!
    have hdiff1 : |a n * s.position q 1 - P.position z 1| < |t| / 4 := by
      have h1 : ‖(a n • s.position q - P.position z) 1‖ ≤ ‖a n • s.position q - P.position z‖ :=
        norm_le_pi_norm _ 1
      have h2 := hclose z hz
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using h1.trans_lt h2
    have hdiff2 : |P.position z 1 - t| < |t| / 4 := by
      have hz' : dist z 0 < δ₀ := lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
      have h1 := hδ₀ hz'
      rw [hP0] at h1
      simpa only [Real.dist_eq, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using h1
    have htri : |t| - |a n * s.position q 1| ≤ |a n * s.position q 1 - t| := by
      have := abs_sub_abs_le_abs_sub t (a n * s.position q 1)
      rw [abs_sub_comm] at this
      exact this
    have htri2 : |a n * s.position q 1 - t| ≤ |a n * s.position q 1 - P.position z 1| + |P.position z 1 - t| :=
      abs_sub_le _ _ _
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hcomb) |> (Filter.NeBot.ne inferInstance)

/-- No regular blowdown point `(0, t, 0)` (`t ≠ 0`) of a normalized two-axis `PaperSurface`
can have tangent plane `{v | v 1 = 0}` (orthogonal to `e₂`). -/
theorem two_axis_blowdown_no_x2_plane_at_nonzero_regular (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {t : ℝ} (ht : t ≠ 0) (hreg : coordinateToEuclidean ![0, t, 0] ∈ L \ S)
    (hperp : ∀ v ∈ A.tangentPlane (coordinateToEuclidean ![0, t, 0]), v 1 = 0) : False := by
  have hmem := two_axis_blowdown_regular_transverse_misses_x2Axis s horizontal vertical shrinks
    hfiner A ht hreg
  have h0 := hperp _ hmem
  norm_num at h0

/-! ### Part 2: Real-Analytic Continuation of Constant Normal Projection along a Leaf -/

/-- Along any regular limit patch `Q`, `z ↦ A.normalProjection (coord (Q.position z))` is
real-analytic (`AnalyticAt ℝ`) at every `w ∈ ball 0 (1/4096)` mapped into `L \ S`. -/
theorem BlowdownRegularAtlas.normalProjection_analyticAt_along_patch {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {y : E3} (Q : ActualRegularLimitPatch s a l L y) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (1 / 4096)) (hreg : coordinateToEuclidean (Q.position w) ∈ L \ S) :
    AnalyticAt ℝ (fun z => A.normalProjection (coordinateToEuclidean (Q.position z))) w := by
  have hproj_an : AnalyticAt ℝ (fun z => unorientedNormalProj (euclideanUnitChartNormal Q.position z)) w := by
    have hQ := Q.analytic w hw
    have hcr_an : AnalyticAt ℝ (surfaceTangentCross Q.position) w := by
      have h1 : AnalyticAt ℝ (fun z => fderiv ℝ Q.position z 1) w :=
        ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℂ)).analyticAt _).comp hQ.fderiv
      have h2 : AnalyticAt ℝ (fun z => fderiv ℝ Q.position z I) w :=
        ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (I : ℂ)).analyticAt _).comp hQ.fderiv
      rw [analyticAt_pi_iff]
      intro j
      have h1j (k : Fin 3) : AnalyticAt ℝ (fun z => fderiv ℝ Q.position z 1 k) w :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).analyticAt _).comp h1
      have h2j (k : Fin 3) : AnalyticAt ℝ (fun z => fderiv ℝ Q.position z I k) w :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).analyticAt _).comp h2
      fin_cases j
      · exact (((h1j 1).mul (h2j 2)).sub ((h1j 2).mul (h2j 1)))
      · exact (((h1j 2).mul (h2j 0)).sub ((h1j 0).mul (h2j 2)))
      · exact (((h1j 0).mul (h2j 1)).sub ((h1j 1).mul (h2j 0)))
    have hcr_ne : coordinateToEuclidean (surfaceTangentCross Q.position w) ≠ 0 := by
      intro h0
      have hcr0 : surfaceTangentCross Q.position w = 0 :=
        surfaceCartesianEquiv.symm.injective (h0.trans (map_zero _).symm)
      exact surfaceTangentCross_ne_zero_of_injective (Q.regular w hw) hcr0
    have hnormSq_an : AnalyticAt ℝ (fun z => ‖coordinateToEuclidean (surfaceTangentCross Q.position z)‖ ^ 2) w := by
      have hcoord (k : Fin 3) : AnalyticAt ℝ (fun z => surfaceTangentCross Q.position z k) w :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).analyticAt _).comp hcr_an
      have heq : (fun z => ‖coordinateToEuclidean (surfaceTangentCross Q.position z)‖ ^ 2) =
          fun z => surfaceTangentCross Q.position z 0 ^ 2 +
            surfaceTangentCross Q.position z 1 ^ 2 +
            surfaceTangentCross Q.position z 2 ^ 2 := by
        funext z
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [coordinateToEuclidean, dotProduct, Fin.sum_univ_three, sq]
      rw [heq]
      exact (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)
    have hnormSq_pos : 0 < ‖coordinateToEuclidean (surfaceTangentCross Q.position w)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hcr_ne)
    have hcE_an : AnalyticAt ℝ (fun z => coordinateToEuclidean (surfaceTangentCross Q.position z)) w :=
      (coordinateToEuclidean.toContinuousLinearMap.analyticAt _).comp hcr_an
    let S_bil : E3 →L[ℝ] E3 →L[ℝ] (E3 →L[ℝ] E3) :=
      (ContinuousLinearMap.smulRightL ℝ E3 E3).comp (innerSL ℝ)
    have hrat_an : AnalyticAt ℝ
        (fun z => (‖coordinateToEuclidean (surfaceTangentCross Q.position z)‖ ^ 2)⁻¹ •
          S_bil (coordinateToEuclidean (surfaceTangentCross Q.position z))
            (coordinateToEuclidean (surfaceTangentCross Q.position z))) w :=
      (hnormSq_an.inv hnormSq_pos.ne').smul ((S_bil.analyticAt_bilinear _).comp₂ hcE_an hcE_an)
    refine hrat_an.congr ?_
    filter_upwards with z
    apply ContinuousLinearMap.ext
    intro v
    rw [unorientedNormalProj_apply]
    have hS_app (c : E3) : (S_bil c c) v = ⟪c, v⟫ • c := rfl
    change (‖coordinateToEuclidean (surfaceTangentCross Q.position z)‖ ^ 2)⁻¹ •
        (S_bil (coordinateToEuclidean (surfaceTangentCross Q.position z))
          (coordinateToEuclidean (surfaceTangentCross Q.position z)) v) =
      ⟪euclideanUnitChartNormal Q.position z, v⟫ • euclideanUnitChartNormal Q.position z
    rw [hS_app]
    unfold euclideanUnitChartNormal
    rw [real_inner_smul_left, smul_smul, smul_smul]
    congr 1; rw [← inv_pow]; ring
  have hnotS : ∀ᶠ z in 𝓝 w, coordinateToEuclidean (Q.position z) ∉ S :=
    ((coordinateToEuclidean.continuous.continuousAt.comp
      (Q.analytic w hw).continuousAt).preimage_mem_nhds (A.closedS.isOpen_compl.mem_nhds hreg.2))
  refine hproj_an.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hw, hnotS] with z hz hznS
  exact A.normalProjection_eq_of_patch ⟨Q.in_limit z hz, hznS⟩ Q hz rfl

/-- **Real-analytic continuation of constant normal projection along a regular leaf**:
if `x ∈ L \ S` and `A.normalProjection` equals `unorientedNormalProj n₀` on a neighborhood of
`0` along `A.patches x hx`, then `A.normalProjection y = unorientedNormalProj n₀` for EVERY
`y ∈ A.leaf x` (so the entire leaf `A.leaf x` is flat with normal `n₀`). -/
theorem BlowdownRegularAtlas.normalProjection_const_on_leaf_of_patch_nhds {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) {n₀ : E3}
    (hnhds : ∀ᶠ z in 𝓝 (0 : ℂ),
      A.normalProjection (coordinateToEuclidean ((A.patches x hx).position z)) = unorientedNormalProj n₀) :
    ∀ y ∈ A.leaf x, A.normalProjection y = unorientedNormalProj n₀ := by
  let P_prop : E3 → Prop := fun y =>
    ∃ hy : y ∈ L \ S, ∀ᶠ z in 𝓝 (0 : ℂ),
      A.normalProjection (coordinateToEuclidean ((A.patches y hy).position z)) = unorientedNormalProj n₀
  have hstep : ∀ u v, A.directStep u v → (P_prop u ↔ P_prop v) := by
    intro u v ⟨hu, hv, r, hr_pos, hr_le, hreg_ball, z₀, hz₀_ball, hPz₀⟩
    let Q := A.patches u hu
    let F : ℂ → (E3 →L[ℝ] E3) := fun z => A.normalProjection (coordinateToEuclidean (Q.position z))
    have hF_an : AnalyticOnNhd ℝ F (ball (0 : ℂ) r) := fun w hw =>
      A.normalProjection_analyticAt_along_patch Q (ball_subset_ball hr_le hw) (hreg_ball w hw)
    have hconn : IsPreconnected (ball (0 : ℂ) r) := (convex_ball (0 : ℂ) r).isPreconnected
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr_pos
    -- Transfer between `Q` near `z₀` and `A.patches v hv` near `0` via `ActualRegularLimitPatch.compatible`
    have hcomp_iff : (∀ᶠ z in 𝓝 z₀, F z = unorientedNormalProj n₀) ↔ P_prop v := by
      have hsame : Q.position z₀ = (A.patches v hv).position 0 :=
        surfaceCartesianEquiv.symm.injective (hPz₀.trans (A.patches v hv).center.symm)
      have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
      constructor
      · intro hFz₀
        refine ⟨hv, ?_⟩
        obtain ⟨W, hW_eq, hWo, hz₀W⟩ := _root_.eventually_nhds_iff.mp hFz₀
        obtain ⟨U, V, _, hVo, _, h0V, hUsub, _, _, _, himg⟩ :=
          Q.compatible A.positive (A.patches v hv) (ball_subset_ball hr_le hz₀_ball) h0_in hsame
            (hWo.mem_nhds hz₀W) (isOpen_ball.mem_nhds h0_in)
        filter_upwards [hVo.mem_nhds h0V] with w hw
        have hmem : (A.patches v hv).position w ∈ Q.position '' U := himg ▸ mem_image_of_mem _ hw
        obtain ⟨u', hu'U, hu'eq⟩ := hmem
        rw [← hu'eq]
        exact hW_eq u' (hUsub hu'U)
      · rintro ⟨_, hFv⟩
        obtain ⟨W, hW_eq, hWo, h0W⟩ := _root_.eventually_nhds_iff.mp hFv
        obtain ⟨U, V, hUo, _, hz₀U, _, _, hVsub, _, _, himg⟩ :=
          Q.compatible A.positive (A.patches v hv) (ball_subset_ball hr_le hz₀_ball) h0_in hsame
            (isOpen_ball.mem_nhds hz₀_ball) (hWo.mem_nhds h0W)
        filter_upwards [hUo.mem_nhds hz₀U] with z hz
        have hmem : Q.position z ∈ (A.patches v hv).position '' V := himg.symm ▸ mem_image_of_mem _ hz
        obtain ⟨w', hw'V, hw'eq⟩ := hmem
        change A.normalProjection (coordinateToEuclidean (Q.position z)) = unorientedNormalProj n₀
        rw [← hw'eq]
        exact hW_eq w' (hVsub hw'V)
    constructor
    · rintro ⟨_, hFu⟩
      have hall : EqOn F (fun _ => unorientedNormalProj n₀) (ball (0 : ℂ) r) :=
        hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn h0_mem hFu
      exact hcomp_iff.mp (Filter.mem_of_superset (isOpen_ball.mem_nhds hz₀_ball) fun z hz => hall hz)
    · intro hPv
      have hFz₀ := hcomp_iff.mpr hPv
      have hall : EqOn F (fun _ => unorientedNormalProj n₀) (ball (0 : ℂ) r) :=
        hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hz₀_ball hFz₀
      exact ⟨hu, Filter.mem_of_superset (isOpen_ball.mem_nhds h0_mem) fun z hz => hall hz⟩
  have hrel : ∀ u v, A.leafRel u v → (P_prop u ↔ P_prop v) := by
    intro u v huv
    induction huv with
    | rel u v hst => exact hstep u v hst
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro y hy
  have hPy : P_prop y := (hrel x y hy).mp ⟨hx, hnhds⟩
  obtain ⟨hyreg, hFy⟩ := hPy
  have h0eq := hFy.self_of_nhds
  rwa [(A.patches y hyreg).center] at h0eq

end TwoAxisHelicoid.Paper
