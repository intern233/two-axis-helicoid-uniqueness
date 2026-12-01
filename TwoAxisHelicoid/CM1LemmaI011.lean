import TwoAxisHelicoid.CatenoidImplicitContinuation
import TwoAxisHelicoid.CatenoidCenterFromCriticalProjection
import TwoAxisHelicoid.PhysicalCatenoidContactBranches
import TwoAxisHelicoid.CatenoidBranchTransport
import TwoAxisHelicoid.PhysicalBranchConnectionAttachment
import TwoAxisHelicoid.PhysicalBridgeInterior
import TwoAxisHelicoid.ThinBridgeAttachedBackward
import TwoAxisHelicoid.CatenoidMonotoneChain
import TwoAxisHelicoid.TubeCatenoidSweep
import TwoAxisHelicoid.JordanLevelArcs
import TwoAxisHelicoid.CM1PushoffLoopAux

/-!
# CM I Lemma I.0.11 & Unified Catenoid-Sweep Loop Separation (Line-Free)

Provides the line-free thin-slab catenoid/non-graphicality machinery for CM I Lemma I.0.11,
Proposition I.0.16, and Proposition III.1.1 on any transverse closed minimal disk `U ⊆ M`:

1. `cm1_disk_interior_closure_eq`: proves `interior (closure U) = U`, `frontier (closure U) = frontier U`,
   `IsCompact (closure U)`, `(frontier (closure U)).Nonempty`, and constructs both
   `χ : Schoenflies.Plane → M` (`IsOpenEmbedding χ ∧ range χ = U`) and `Φ : ℂ ≃ₜ ⟨U, hUopen⟩`.
2. `cm1_slab_catenoid_nontrivial`: line-free catenoid non-constancy via
   `analytic_equation_continues_in_local_charts` + `catenoidImplicit_of_leaf` + outer boundary clearance.
3. `cm1_slab_catenoid_sweep_avoidance`: lifts `catenoid_sweep_ball_avoidance` (`TubeCatenoidSweep`)
   to any compact subset `D ⊆ U` of an open minimal disk `U ≃ₜ ℂ` without global noncompactness on `M`.
4. `cm1_monotone_loop_sweep_contradiction`: unified `jordan_level_filled_loop_leaves` + horizontal
   ray catenoid-sweep contradiction (covers Lemma I.0.11 Steps 2–3, Prop. I.0.16 Step 1, and
   Prop. III.1.1 Step 1 in one theorem!).
5. `cm1_critical_projection_backward_bridge`: line-free version of
   `thin_bridge_standard_backward_attached`, producing `StandardBackwardBridgeFrom Z K r B p`
   directly from a vertical/critical projection point `p ∈ interior K` in a thin slab.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Transverse minimal disk topology (`interior (closure U) = U` & plane embedding `χ`) -/

/-- On a transverse closed minimal disk `U ⊆ M` inside `ball x₀ R`, `interior (closure U) = U`,
`frontier (closure U) = frontier U`, `closure U` is compact, `frontier U` is nonempty, and `U`
admits both an open embedding `χ : Schoenflies.Plane → M` (`range χ = U`) and a homeomorphism
`Φ : ℂ ≃ₜ Opens.mk U hUopen`. -/
theorem cm1_disk_interior_closure_eq
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {x₀ : 𝔼} {R : ℝ}
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball x₀ R))
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere x₀ R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0) :
    IsCompact (closure U) ∧
    interior (closure U) = U ∧
    frontier (closure U) = frontier U ∧
    (frontier U).Nonempty ∧
    (∃ χ : Schoenflies.Plane → M, IsOpenEmbedding χ ∧ range χ = U) ∧
    Nonempty (ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M)) := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  obtain ⟨D_U, hDU⟩ := hUdisk
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp embedded.continuous
  have hcl_comp : IsCompact (closure U) := by
    have h1 : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)).isCompact_univ
    have hEq : closure U = (Subtype.val : closure U → M) '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1))) := by
      rw [Set.image_univ, D_U.surjective.range_eq]; simp
    rw [hEq]; exact (h1.image D_U.continuous).image continuous_subtype_val
  -- `X '' closure U ⊆ closedBall x₀ R`.
  have hcl_cb : MapsTo X (closure U) (closedBall x₀ R) := fun q hq =>
    closure_ball_subset_closedBall
      (closure_mono (image_subset_iff.mpr hUmaps) (image_closure_subset_closure_image hXcont ⟨q, hq, rfl⟩))
  -- Transversality on `sphere x₀ R` pushes points of `frontier U` outside `closedBall x₀ R`,
  -- hence outside `closure U`; therefore `interior (closure U) = U`!
  have hint_eq : interior (closure U) = U := by
    apply Subset.antisymm _ (interior_maximal subset_closure hUopen)
    intro q hq
    by_contra hqNotU
    have hq_fr : q ∈ frontier U := ⟨interior_subset hq, by rw [hUopen.interior_eq]; exact hqNotU⟩
    have hq_sph : dist (X q) x₀ = R := mem_sphere.mp (hUfr q hq_fr)
    obtain ⟨a, hqa, v, hv_ne⟩ := transverse q hq_sph
    let c := chartAt ℂ a
    let z₀ := c q
    have hz₀_t : z₀ ∈ c.target := c.map_source hqa
    let G : ℂ → 𝔼 := fun z => coordinateToEuclidean (Y (c.symm z))
    let g_rad : ℝ → ℝ := fun t => ‖G (z₀ + t • v) - x₀‖ ^ 2
    have hfd_G : HasFDerivAt G (coordinateToEuclidean.toContinuousLinearMap.comp
        (fderiv ℝ (Y ∘ c.symm) z₀)) z₀ := by
      have h1 : HasFDerivAt (Y ∘ c.symm) (fderiv ℝ (Y ∘ c.symm) z₀) z₀ :=
        ((regular a z₀ hz₀_t).1.differentiableAt (by simp)).hasFDerivAt
      exact coordinateToEuclidean.hasFDerivAt.comp z₀ h1
    have hd_line : HasDerivAt (fun t : ℝ => G (z₀ + t • v) - x₀)
        (coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => z₀ + t • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z₀
      have hfd_0 : HasFDerivAt G (coordinateToEuclidean.toContinuousLinearMap.comp
          (fderiv ℝ (Y ∘ c.symm) z₀)) (z₀ + (0 : ℝ) • v) := by simpa using hfd_G
      have h2 := hfd_0.comp_hasDerivAt (0 : ℝ) h1
      simpa using h2.sub_const x₀
    have hd_sq : HasDerivAt g_rad
        (2 * ⟪G z₀ - x₀, coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v)⟫) (0 : ℝ) := by
      have h1 := hd_line.inner ℝ hd_line
      have hEq : g_rad = fun t => ⟪G (z₀ + t • v) - x₀, G (z₀ + t • v) - x₀⟫ := by
        funext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [hEq]
      have hval : G (z₀ + (0 : ℝ) • v) - x₀ = G z₀ - x₀ := by simp
      rw [hval] at h1
      have hcomm : ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v), G z₀ - x₀⟫ =
          ⟪G z₀ - x₀, coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v)⟫ := real_inner_comm _ _
      rw [hcomm, ← two_mul] at h1
      exact h1
    have hder_ne : 2 * ⟪G z₀ - x₀, coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v)⟫ ≠ 0 := by
      have hGz : G z₀ = X q := by dsimp [G, X, z₀]; rw [c.left_inv hqa]
      rw [hGz]
      have hneg : ⟪X q - x₀, coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v)⟫ =
          -⟪coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v), x₀ - X q⟫ := by
        rw [real_inner_comm, show X q - x₀ = -(x₀ - X q) by abel, inner_neg_right]
      rw [hneg]
      exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr hv_ne)
    -- Since `g_rad'(0) ≠ 0`, `g_rad t > g_rad 0 = R^2` for arbitrarily small `t` (either `t > 0` or `t < 0`).
    have hgt : ∃ᶠ t in 𝓝 (0 : ℝ), R ^ 2 < g_rad t := by
      let d0 : ℝ := 2 * ⟪G z₀ - x₀, coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ v)⟫
      have hg0 : g_rad 0 = R ^ 2 := by
        dsimp only [g_rad, G]; rw [zero_smul, add_zero, c.left_inv hqa, ← dist_eq_norm]; exact congrArg (· ^ 2) hq_sph
      rcases lt_or_gt_of_ne hder_ne with hneg | hpos
      · have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), g_rad 0 < g_rad t := by
          have hlo := (Asymptotics.isLittleO_iff.mp hd_sq.hasFDerivAt.isLittleO) (half_pos (neg_pos.mpr hneg))
          filter_upwards [self_mem_nhdsWithin, hlo.filter_mono nhdsWithin_le_nhds] with t ht hlt
          have ht' : t < 0 := ht
          simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_of_neg ht'] at hlt
          have h1 := (abs_le.mp hlt).1
          change -(-d0 / 2 * -t) ≤ g_rad t - g_rad 0 - t * d0 at h1
          have hd0_neg : d0 < 0 := hneg
          nlinarith
        rw [Filter.frequently_iff]
        intro U_0 hU0
        have hinter : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ U_0 ∧ g_rad 0 < g_rad t :=
          Filter.inter_mem (nhdsWithin_le_nhds hU0) hev
        obtain ⟨t, htU, htlt⟩ := hinter.exists
        exact ⟨t, htU, hg0 ▸ htlt⟩
      · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g_rad 0 < g_rad t := by
          have hlo := (Asymptotics.isLittleO_iff.mp hd_sq.hasFDerivAt.isLittleO) (half_pos hpos)
          filter_upwards [self_mem_nhdsWithin, hlo.filter_mono nhdsWithin_le_nhds] with t ht hlt
          have ht' : 0 < t := ht
          simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_of_pos ht'] at hlt
          have h1 := (abs_le.mp hlt).1
          change -(d0 / 2 * t) ≤ g_rad t - g_rad 0 - t * d0 at h1
          have hd0_pos : 0 < d0 := hpos
          nlinarith
        rw [Filter.frequently_iff]
        intro U_0 hU0
        have hinter : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ U_0 ∧ g_rad 0 < g_rad t :=
          Filter.inter_mem (nhdsWithin_le_nhds hU0) hev
        obtain ⟨t, htU, htlt⟩ := hinter.exists
        exact ⟨t, htU, hg0 ▸ htlt⟩
    -- Pull `interior (closure U)` back along `t ↦ c.symm (z₀ + t • v)`.
    have hcont_line : ContinuousAt (fun t : ℝ => z₀ + t • v) (0 : ℝ) :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hmem_t : ∀ᶠ t in 𝓝 (0 : ℝ), z₀ + t • v ∈ c.target ∧ c.symm (z₀ + t • v) ∈ closure U := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), z₀ + t • v ∈ c.target :=
        hcont_line.preimage_mem_nhds (by simpa [zero_smul, add_zero] using c.open_target.mem_nhds hz₀_t)
      have hsym_ca : ContinuousAt c.symm (z₀ + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hz₀_t)
      have h2 : ContinuousAt (fun t : ℝ => c.symm (z₀ + t • v)) (0 : ℝ) :=
        ContinuousAt.comp (f := fun t : ℝ => z₀ + t • v) (g := c.symm) hsym_ca hcont_line
      have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), c.symm (z₀ + t • v) ∈ interior (closure U) :=
        h2.preimage_mem_nhds (by simpa [zero_smul, add_zero, z₀, c.left_inv hqa] using isOpen_interior.mem_nhds hq)
      filter_upwards [h1, h3] with t ht1 ht3
      exact ⟨ht1, interior_subset ht3⟩
    obtain ⟨t, ht_gt, -, ht_cl⟩ := (hgt.and_eventually hmem_t).exists
    have hle : dist (X (c.symm (z₀ + t • v))) x₀ ≤ R := mem_closedBall.mp (hcl_cb ht_cl)
    have hsq_le : g_rad t ≤ R ^ 2 := by
      dsimp only [g_rad, G]; rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hle 2
    linarith
  have hfr_eq : frontier (closure U) = frontier U := by
    rw [isClosed_closure.frontier_eq, hint_eq, frontier, hUopen.interior_eq]
  have hfr_ne : (frontier U).Nonempty := by
    let p1 := (D_U ⟨1, by simp⟩).1
    refine ⟨p1, (D_U ⟨1, by simp⟩).2, ?_⟩
    rw [hUopen.interior_eq]
    intro hU1
    have h1 := mem_ball_zero_iff.mp ((hDU ⟨1, by simp⟩).mpr hU1)
    simp at h1
  -- Build `Φ : ℂ ≃ₜ ⟨U, hUopen⟩` and `χ : Schoenflies.Plane → M`.
  let V_U : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let e_ball_U : ball (0 : ℂ) 1 ≃ₜ V_U :=
    { toFun := fun z => ⟨(D_U ⟨z.1, ball_subset_closedBall z.2⟩).1, (hDU ⟨z.1, ball_subset_closedBall z.2⟩).mp z.2⟩
      invFun := fun m => ⟨(D_U.symm ⟨m.1, subset_closure m.2⟩).1,
        (hDU (D_U.symm ⟨m.1, subset_closure m.2⟩)).mpr (by
          have := congrArg Subtype.val (D_U.apply_symm_apply ⟨m.1, subset_closure m.2⟩)
          have hmU : m.1 ∈ U := m.2
          simpa only [this] using hmU)⟩
      left_inv := fun z => Subtype.ext (by
        change (D_U.symm ⟨(D_U ⟨z.1, ball_subset_closedBall z.2⟩).1, _⟩).1 = z.1
        exact congrArg Subtype.val (D_U.symm_apply_apply ⟨z.1, ball_subset_closedBall z.2⟩))
      right_inv := fun m => Subtype.ext (by
        change (D_U ⟨(D_U.symm ⟨m.1, subset_closure m.2⟩).1, _⟩).1 = m.1
        exact congrArg Subtype.val (D_U.apply_symm_apply ⟨m.1, subset_closure m.2⟩))
      continuous_toFun := (continuous_subtype_val.comp (D_U.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (D_U.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let Φ : ℂ ≃ₜ V_U := cm1BallHomeomorphComplex.symm.trans e_ball_U
  let ePl : Schoenflies.Plane ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  let χ : Schoenflies.Plane → M := fun z => (Φ (ePl z)).1
  have hχ_open : IsOpenEmbedding χ :=
    hUopen.isOpenEmbedding_subtypeVal.comp (Φ.isOpenEmbedding.comp ePl.isOpenEmbedding)
  have hχ_range : range χ = U := by
    ext m; constructor
    · rintro ⟨z, rfl⟩; exact (Φ (ePl z)).2
    · intro hm; exact ⟨ePl.symm (Φ.symm ⟨m, hm⟩), by simp [χ]⟩
  exact ⟨hcl_comp, hint_eq, hfr_eq, hfr_ne, ⟨χ, hχ_open, hχ_range⟩, ⟨Φ⟩⟩

/-! ### 2. Line-free catenoid non-constancy on a thin-slab minimal disk -/

/-- On a compact minimal disk `K` in a thin slab `{|(Y (χ q) - c) 2| ≤ r / 100}` whose frontier
stays outside `4 * B`, `catenoidLeafScale (Y · - c)` cannot be locally constant near `χ p`. -/
theorem cm1_slab_catenoid_nontrivial
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {K : Set M} (hK_cl : K = closure (interior K)) (hfr_ne : (frontier K).Nonempty)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = interior K)
    {p : Schoenflies.Plane} {c : Fin 3 → ℝ} {r : ℝ}
    (positive : 0 < r) (thin : ∀ q, |(Y (χ q) - c) 2| ≤ r / 100)
    (above : r < catenoidLeafScale (Y (χ p) - c))
    (inside : Y (χ p) - c ∈ CatenoidThinCone)
    (edge : ∀ q ∈ frontier K, 4 * catenoidLeafScale (Y (χ p) - c) < ‖coordinateToEuclidean (Y q - c)‖) :
    ¬ ∀ᶠ q in 𝓝 (χ p), catenoidLeafScale (Y q - c) = catenoidLeafScale (Y (χ p) - c) := by
  intro hconst
  let B : ℝ := catenoidLeafScale (Y (χ p) - c)
  have hB_pos : 0 < B := positive.trans above
  let G : (Fin 3 → ℝ) → ℝ := fun P => catenoidImplicit B (P - c)
  have hG_an : AnalyticOnNhd ℝ G univ := fun P _ =>
    (catenoidImplicit_analytic B (P - c)).comp (f := fun Q : Fin 3 → ℝ => Q - c)
      (analyticAt_id.sub analyticAt_const)
  -- Pull `G ∘ Y` back to `Schoenflies.Plane` (`PreconnectedSpace`) and apply unique continuation.
  let f_pl : Schoenflies.Plane → ℝ := fun x => G (Y (χ x))
  have hseed : f_pl =ᶠ[𝓝 p] 0 := by
    have hnear : ∀ᶠ q in 𝓝 (χ p), Y q - c ∈ CatenoidThinCone :=
      (continuousY.continuousAt.sub continuousAt_const) (catenoidThinCone_open.mem_nhds inside)
    have hcomb : ∀ᶠ q in 𝓝 (χ p), G (Y q) = 0 := by
      filter_upwards [hnear, hconst] with q hq heq
      change catenoidImplicit B (Y q - c) = 0
      dsimp only [B]; rw [← heq]
      exact catenoidImplicit_of_leaf hq
    exact parameter.continuous.continuousAt.eventually hcomb
  have hcharts : ∀ x : Schoenflies.Plane,
      ∃ e : OpenPartialHomeomorph Schoenflies.Plane ℂ, x ∈ e.source ∧ AnalyticAt ℝ (f_pl ∘ e.symm) (e x) := by
    intro x
    obtain ⟨eM, hxeM, hYan⟩ := regular_minimal_local_analytic_parameters regular minimal (χ x)
    let eχ := parameter.toOpenPartialHomeomorph χ
    let e := eχ.trans eM
    have hx_src : x ∈ e.source := ⟨mem_univ x, hxeM⟩
    have hcomp_eq : (f_pl ∘ e.symm) =ᶠ[𝓝 (e x)] (G ∘ (Y ∘ eM.symm)) := by
      have he_t : e x ∈ e.target := e.map_source hx_src
      filter_upwards [e.open_target.mem_nhds he_t] with w hw
      have hw_img : eM.symm w ∈ range χ := by
        have h1 := hw.2
        change eM.symm w ∈ eχ.target at h1
        simpa [eχ] using h1
      change G (Y (χ (eχ.symm (eM.symm w)))) = G (Y (eM.symm w))
      rw [show χ (eχ.symm (eM.symm w)) = eχ (eχ.symm (eM.symm w)) from rfl, eχ.right_inv hw.2]
    refine ⟨e, hx_src, ?_⟩
    have hAn : AnalyticAt ℝ (G ∘ (Y ∘ eM.symm)) (e x) :=
      (hG_an _ (mem_univ _)).comp (f := Y ∘ eM.symm) (by simpa [e, eχ] using hYan)
    exact hAn.congr hcomp_eq.symm
  have hall_pl : ∀ x : Schoenflies.Plane, G (Y (χ x)) = 0 :=
    analytic_equation_continues_in_local_charts hcharts hseed
  -- Extend `G (Y q) = 0` and `|(Y q - c) 2| ≤ r / 100` by continuity to `frontier K ⊆ K = closure (interior K)`.
  obtain ⟨q₀, hq₀_fr⟩ := hfr_ne
  have hq₀_cl : q₀ ∈ closure (interior K) := by
    have h1 : q₀ ∈ closure K := frontier_subset_closure hq₀_fr
    rwa [hK_cl, closure_closure] at h1
  have hG_cont : Continuous (fun q => G (Y q)) :=
    (continuous_iff_continuousAt.mpr fun P => (hG_an P (mem_univ P)).continuousAt).comp continuousY
  have hG_q0 : G (Y q₀) = 0 := by
    have hsub : interior K ⊆ (fun q => G (Y q)) ⁻¹' {0} := fun q hq => by
      obtain ⟨x, rfl⟩ : q ∈ range χ := image.symm ▸ hq
      exact hall_pl x
    exact closure_minimal hsub (isClosed_singleton.preimage hG_cont) hq₀_cl
  have hthin_q0 : |(Y q₀ - c) 2| ≤ r / 100 := by
    have hsub : interior K ⊆ {q | |(Y q - c) 2| ≤ r / 100} := fun q hq => by
      obtain ⟨x, rfl⟩ : q ∈ range χ := image.symm ▸ hq
      exact thin x
    exact closure_minimal hsub
      (isClosed_le (((continuous_apply 2).comp (continuousY.sub continuous_const)).abs) continuous_const) hq₀_cl
  -- On `catenoidImplicit B P = 0` with `|P 2| ≤ r / 100 < B / 100`, `‖P‖ < 4 * B`!
  have hcosh : Real.cosh ((Y q₀ - c) 2 / B) < 3 := by
    refine catenoid_cosh_bound ?_
    rw [abs_div, abs_of_pos hB_pos, div_le_one hB_pos]
    linarith
  have hrad_sq : ((Y q₀ - c) 0) ^ 2 + ((Y q₀ - c) 1) ^ 2 = B ^ 2 * Real.cosh ((Y q₀ - c) 2 / B) ^ 2 := by
    unfold G catenoidImplicit at hG_q0; linarith
  have hnorm_sq : ‖coordinateToEuclidean (Y q₀ - c)‖ ^ 2 < (4 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change ((Y q₀ - c) 0) ^ 2 + ((Y q₀ - c) 1) ^ 2 + ((Y q₀ - c) 2) ^ 2 < (4 * B) ^ 2
    rw [hrad_sq]
    have h1 : Real.cosh ((Y q₀ - c) 2 / B) ^ 2 ≤ 9 := by
      have := Real.cosh_pos ((Y q₀ - c) 2 / B); nlinarith
    have h2 : ((Y q₀ - c) 2) ^ 2 ≤ (B / 100) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    nlinarith [sq_pos_of_pos hB_pos]
  have hfar := edge q₀ hq₀_fr
  have hfar_sq : (4 * B) ^ 2 < ‖coordinateToEuclidean (Y q₀ - c)‖ ^ 2 := by
    change 4 * B < ‖coordinateToEuclidean (Y q₀ - c)‖ at hfar
    nlinarith [norm_nonneg (coordinateToEuclidean (Y q₀ - c)), hB_pos]
  linarith

/-! ### 3. Catenoid sweep on any open minimal disk `U ≃ₜ ℂ` -/

/-- Lifts `catenoid_sweep_ball_avoidance` (`TubeCatenoidSweep`) to any compact subset `D ⊆ U` of an
open minimal disk `U ⊆ M` (`T_U : ℂ ≃ₜ ⟨U, hUopen⟩`), requiring no global noncompactness on `M`. -/
theorem cm1_slab_catenoid_sweep_avoidance
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {D : Set (⟨U, hUopen⟩ : TopologicalSpace.Opens M)} (compactD : IsCompact D)
    {c : ℝ → Fin 3 → ℝ} (continuousC : Continuous c)
    {r B : ℝ} (positive : 0 < r) (gap : r < B)
    (thin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, |(Y q.1 - c t) 2| ≤ r / 100)
    (start : ∀ q ∈ D, B < catenoidLeafScale (Y q.1 - c 0))
    (edge : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ frontier D, B < catenoidLeafScale (Y q.1 - c t)) :
    ∀ q ∈ D, B < ‖coordinateToEuclidean (Y q.1 - c 1)‖ := by
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  have instPreV : PreconnectedSpace V :=
    ⟨by
      have hEq : (univ : Set V) = Φ '' (univ : Set ℂ) := by rw [Set.image_univ, Φ.surjective.range_eq]
      rw [hEq]; exact isPreconnected_univ.image Φ Φ.continuous.continuousOn⟩
  have instNoncompV : NoncompactSpace V := by
    refine ⟨fun hcomp => ?_⟩
    have hC : IsCompact (univ : Set ℂ) := by
      have : (univ : Set ℂ) = Φ.symm '' (univ : Set V) := by
        rw [Set.image_univ, Φ.symm.surjective.range_eq]
      rw [this]; exact hcomp.image Φ.symm.continuous
    exact noncompact_univ ℂ hC
  let YV : V → Fin 3 → ℝ := fun v => Y v.1
  have hregV : ∀ x : V, RegularImmersionChart YV (chartAt ℂ x) := by
    intro x u hu
    obtain ⟨_, h2⟩ := tube_opens_chart_symm V x hu
    have heq : YV ∘ (chartAt ℂ x).symm =ᶠ[𝓝 u] Y ∘ (chartAt ℂ (x : M)).symm := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hu] with w hw
      exact congrArg Y (tube_opens_chart_symm V x hw).1
    obtain ⟨hsm, hinj⟩ := regular (x : M) u h2
    exact ⟨hsm.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact hinj⟩
  have hminV : ∀ x : V, coordinateMeanCurvature (YV ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 := by
    intro x
    have hx_t : (chartAt ℂ x) x ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    have heq : YV ∘ (chartAt ℂ x).symm =ᶠ[𝓝 ((chartAt ℂ x) x)] Y ∘ (chartAt ℂ (x : M)).symm := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hx_t] with w hw
      exact congrArg Y (tube_opens_chart_symm V x hw).1
    have h1 := coordinateMeanCurvature_congr heq
    have h2 : (chartAt ℂ x) x = (chartAt ℂ (x : M)) (x : M) := rfl
    rw [h1, h2]
    exact minimal (x : M)
  intro q hq
  exact (catenoid_sweep_ball_avoidance (Y := YV) (continuousY.comp continuous_subtype_val)
    hregV hminV compactD continuousC positive gap thin start edge q hq).1

/-! ### 4. Unified `jordan_level_filled_loop_leaves` + horizontal ray catenoid-sweep contradiction -/

/-- **Unified Corollary A.11 + `jordan_level_filled_loop_leaves` separation engine.**
Suppose a continuous loop `ℓ` in an open minimal disk `U ≃ₜ ℂ` has the sign pattern of
`jordan_level_filled_loop_leaves` around level `ρ` of `f`, landing in distinct components of
`O` on `[t₀, t₁]` and `[t₂, t₃]`, and every point `w` on `{f = ρ} \ O` admits a horizontal unit ray
`τ ↦ Y w + τ • v` (`τ ≥ 0`) staying at distance `≥ 5 * B_sw` from `Y (ℓ [t₀, t₄])` in a thin slab
`|Y q 2 - Y w 2| ≤ r_sw / 100` (`0 < r_sw < B_sw`). Then `False`! -/
theorem cm1_monotone_loop_sweep_contradiction
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {f : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) → ℝ} (continuousF : Continuous f) {ρ : ℝ}
    {ℓ : ℝ → (⟨U, hUopen⟩ : TopologicalSpace.Opens M)} (continuousℓ : Continuous ℓ)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄)
    (closes : ℓ t₄ = ℓ t₀)
    (below : ∀ t ∈ Ioo t₁ t₂, f (ℓ t) < ρ)
    (above : ∀ t ∈ Ioo t₃ t₄, ρ < f (ℓ t))
    {O : Set (⟨U, hUopen⟩ : TopologicalSpace.Opens M)} {x₁ x₂ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (distinct : connectedComponentIn O x₁ ≠ connectedComponentIn O x₂)
    (first : ∀ t ∈ Icc t₀ t₁, f (ℓ t) = ρ → ℓ t ∈ connectedComponentIn O x₁)
    (second : ∀ t ∈ Icc t₂ t₃, f (ℓ t) = ρ → ℓ t ∈ connectedComponentIn O x₂)
    {r_sw B_sw : ℝ} (hr_sw : 0 < r_sw) (hgap : r_sw < B_sw)
    (thin_all : ∀ q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M),
      ∀ w : (⟨U, hUopen⟩ : TopologicalSpace.Opens M), |(Y q.1 - Y w.1) 2| ≤ r_sw / 100)
    (ray_exists : ∀ w : (⟨U, hUopen⟩ : TopologicalSpace.Opens M), f w = ρ → w ∉ O →
      ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ ‖coordinateToEuclidean v‖ = 1 ∧
        ∀ t ∈ Icc t₀ t₄, ∀ τ : ℝ, 0 ≤ τ →
          5 * B_sw ≤ ‖coordinateToEuclidean (Y (ℓ t).1 - (Y w.1 + τ • v))‖) :
    False := by
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  have hB_pos : 0 < B_sw := hr_sw.trans hgap
  let O_loop : Set V := {q : V | ∃ t ∈ Icc t₀ t₄, ‖coordinateToEuclidean (Y q.1 - Y (ℓ t).1)‖ < B_sw}
  have hOloop_open : IsOpen O_loop := by
    have hEq : O_loop = ⋃ t ∈ Icc t₀ t₄, {q : V | ‖coordinateToEuclidean (Y q.1 - Y (ℓ t).1)‖ < B_sw} := by
      ext q; simp [O_loop]
    rw [hEq]
    refine isOpen_biUnion fun t _ => ?_
    exact isOpen_lt ((coordinateToEuclidean.continuous.comp
      ((continuousY.comp continuous_subtype_val).sub continuous_const)).norm) continuous_const
  have hloop_in : ∀ t ∈ Icc t₀ t₄, ℓ t ∈ O_loop := fun t ht =>
    ⟨t, ht, by simp [hB_pos]⟩
  obtain ⟨D, hD_comp, hD_fr, -, K, hKD, -, hK_level, -, -, hK_notO⟩ :=
    jordan_level_filled_loop_leaves Φ continuousF continuousℓ h₀₁ h₁₂ h₂₃ h₃₄ closes
      below above hOloop_open hloop_in distinct first second
  have hK_diff : (K \ O).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty; exact hK_notO hempty
  obtain ⟨w, hwK, hwNotO⟩ := hK_diff
  obtain ⟨v, hv2, hv1, hray⟩ := ray_exists w (hK_level w hwK) hwNotO
  -- Pick `L > 0` large enough that `∀ q ∈ D, 4 * B_sw ≤ ‖X (Y q.1 - (Y w.1 + L • v))‖`.
  obtain ⟨R_D, hRD⟩ := (hD_comp.image (coordinateToEuclidean.continuous.comp
    (continuousY.comp continuous_subtype_val))).isBounded.subset_ball (coordinateToEuclidean (Y w.1))
  let L : ℝ := max R_D 0 + 5 * B_sw
  have hL_pos : 0 < L := by dsimp [L]; linarith [le_max_right R_D 0]
  let c : ℝ → Fin 3 → ℝ := fun s => Y w.1 + ((1 - s) * L) • v
  have hc_cont : Continuous c :=
    continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const).smul continuous_const)
  have hc_thin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, |(Y q.1 - c s) 2| ≤ r_sw / 100 := by
    intro s _ q _
    have h2 : (Y q.1 - c s) 2 = (Y q.1 - Y w.1) 2 := by
      dsimp only [c]; simp [hv2]
    rw [h2]; exact thin_all q w
  have hc_start : ∀ q ∈ D, B_sw < catenoidLeafScale (Y q.1 - c 0) := by
    intro q hq
    by_contra hle; push Not at hle
    have hlt := thin_slab_catenoid_sublevel_spatial_bound hr_sw hgap (hc_thin 0 ⟨le_rfl, zero_le_one⟩ q hq) hle
    have hqR : ‖coordinateToEuclidean (Y q.1 - Y w.1)‖ < R_D := by
      have h1 : dist (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y w.1)) < R_D :=
        mem_ball.mp (hRD ⟨q, hq, rfl⟩)
      rwa [dist_eq_norm, ← map_sub] at h1
    have hnorm_c0 : ‖coordinateToEuclidean (Y q.1 - c 0)‖ ≥ L - ‖coordinateToEuclidean (Y q.1 - Y w.1)‖ := by
      have hsub : Y q.1 - c 0 = (Y q.1 - Y w.1) - L • v := by dsimp [c]; simp; abel
      rw [hsub, map_sub, map_smul]
      have htri := norm_sub_norm_le (L • coordinateToEuclidean v) (coordinateToEuclidean (Y q.1 - Y w.1))
      rw [norm_sub_rev, norm_smul, hv1, mul_one, Real.norm_of_nonneg hL_pos.le] at htri
      linarith
    have hRle : R_D ≤ max R_D 0 := le_max_left _ _
    dsimp only [L] at hnorm_c0
    linarith
  have hc_edge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ frontier D, B_sw < catenoidLeafScale (Y q.1 - c s) := by
    intro s hs q hq
    obtain ⟨t, ht, hqt⟩ := hD_fr hq
    by_contra hle; push Not at hle
    have hlt := thin_slab_catenoid_sublevel_spatial_bound hr_sw hgap
      (hc_thin s hs q (hD_comp.isClosed.closure_eq ▸ frontier_subset_closure hq)) hle
    have hτ : 0 ≤ (1 - s) * L := mul_nonneg (by linarith [hs.2]) hL_pos.le
    have hfar := hray t ht ((1 - s) * L) hτ
    have htri : ‖coordinateToEuclidean (Y (ℓ t).1 - c s)‖ ≤
        ‖coordinateToEuclidean (Y q.1 - Y (ℓ t).1)‖ + ‖coordinateToEuclidean (Y q.1 - c s)‖ := by
      have hEq : Y (ℓ t).1 - c s = -(Y q.1 - Y (ℓ t).1) + (Y q.1 - c s) := by abel
      rw [hEq, map_add, map_neg]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  have havoid := cm1_slab_catenoid_sweep_avoidance continuousY regular minimal hUopen Φ hD_comp
    hc_cont hr_sw hgap hc_thin hc_start hc_edge w (hKD hwK)
  have hc1 : c 1 = Y w.1 := by dsimp [c]; simp
  rw [hc1, sub_self, map_zero, norm_zero] at havoid
  linarith

/-! ### 5. Line-free backward bridge from a vertical/critical projection point -/

/-- **Line-free CM I Lemma I.0.11 Step 1–2 (`StandardBackwardBridgeFrom`)**:
given a vertical/critical horizontal projection point `p ∈ interior K` with `‖X p‖ ≤ 2 * B`
in a compact thin-slab minimal disk `K` (`|Y q 2| ≤ r / 400`, `16 * r < B`, `16 * B ≤ ‖X q‖`
on `frontier K`), produces rigid horizontal coordinates `Z = lineAxisCoordinates u unit b ∘ Y`
and `StandardBackwardBridgeFrom Z K r B p` (with ZERO `line` hypothesis!). -/
theorem cm1_critical_projection_backward_bridge
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {K : Set M} (compactK : IsCompact K) (hK_cl : K = closure (interior K))
    (hfr_ne : (frontier K).Nonempty)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = interior K)
    {r B : ℝ} (positive : 0 < r) (gap : 16 * r < B)
    (thin : ∀ q ∈ K, |Y q 2| ≤ r / 400)
    (edge : ∀ q ∈ frontier K, 16 * B ≤ ‖coordinateToEuclidean (Y q)‖)
    {p : M} (hp_int : p ∈ interior K) (hp_near : ‖coordinateToEuclidean (Y p)‖ ≤ 2 * B)
    (hp_crit : ¬ Function.Injective
      ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp
          (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))))) :
    ∃ (b : Fin 3 → ℝ) (u : ℂ) (unit : ‖u‖ = 1),
      |b 2| ≤ r / 400 ∧ ‖coordinateToEuclidean b‖ ≤ 6 * B ∧
      let Z := lineAxisCoordinates u unit b ∘ Y
      (∀ q ∈ K, |Z q 2| ≤ r / 200) ∧
      (∀ q ∈ frontier K, 4 * B < ‖coordinateToEuclidean (Z q)‖) ∧
      StandardBackwardBridgeFrom Z K r B p := by
  have bp : 0 < B := by linarith
  have rb : r < B := by linarith
  obtain ⟨z_p, hz_p⟩ : p ∈ range χ := image.symm ▸ hp_int
  subst hz_p
  -- 1. Place tangent catenoid center `c` at distance `B` from `Y (χ z_p)`.
  have hreg_p := regular (χ z_p) ((chartAt ℂ (χ z_p)) (χ z_p))
    ((chartAt ℂ (χ z_p)).map_source (mem_chart_source ℂ (χ z_p)))
  obtain ⟨c, hc_h, hc_dist, hc_cone, hc_scale, hc_crit⟩ :=
    critical_horizontal_projection_has_catenoid_center
      (hreg_p.1.differentiableAt (by simp)) hreg_p.2 hp_crit bp
  have hchart_p : (Y ∘ (chartAt ℂ (χ z_p)).symm) ((chartAt ℂ (χ z_p)) (χ z_p)) = Y (χ z_p) :=
    congrArg Y ((chartAt ℂ (χ z_p)).left_inv (mem_chart_source ℂ (χ z_p)))
  rw [hchart_p] at hc_h hc_dist hc_cone hc_scale
  have hc_height : |c 2| ≤ r / 400 := by
    rw [hc_h]; exact thin (χ z_p) (interior_subset hp_int)
  have hc_bound : ‖coordinateToEuclidean c‖ ≤ 3 * B := by
    have htri := norm_sub_le (coordinateToEuclidean (Y (χ z_p))) (coordinateToEuclidean (Y (χ z_p) - c))
    rw [← map_sub, sub_sub_cancel, hc_dist] at htri; linarith
  have hthin_c : ∀ q : Schoenflies.Plane, |(Y (χ q) - c) 2| ≤ r / 100 := fun q => by
    have h1 := thin (χ q) (interior_subset (image ▸ mem_range_self q))
    change |Y (χ q) 2 - c 2| ≤ r / 100
    have h2 := abs_sub (Y (χ q) 2) (c 2)
    linarith
  have hedge_c : ∀ q ∈ frontier K, 4 * B < ‖coordinateToEuclidean (Y q - c)‖ := by
    intro q hq
    have htri := norm_add_le (coordinateToEuclidean (Y q - c)) (coordinateToEuclidean c)
    rw [← map_add, sub_add_cancel] at htri
    linarith [edge q hq]
  have hnontriv : ¬ ∀ᶠ q in 𝓝 (χ z_p), catenoidLeafScale (Y q - c) = catenoidLeafScale (Y (χ z_p) - c) :=
    cm1_slab_catenoid_nontrivial continuousY regular minimal hK_cl hfr_ne parameter image
      positive hthin_c (hc_scale.symm ▸ rb) hc_cone (fun q hq => hc_scale.symm ▸ hedge_c q hq)
  -- 2. Extract two distinct components `a, b` in `B_B(c)` and transport along `[c, d]`.
  obtain ⟨a, b, ha_int, hb_int, ha_near, hb_near, hsep, γ, hγ_p, hγ_bd⟩ :=
    minimal_catenoid_contact_physical_branches continuousY regular minimal compactK parameter image
      positive hthin_c (hc_scale.symm ▸ rb) hc_cone (fun q hq => hc_scale.symm ▸ hedge_c q hq)
      hc_crit hnontriv
  rw [hc_scale] at hsep hγ_bd
  obtain ⟨d, hd_h, hd_dist, -, hd_bound, htrans⟩ :=
    catenoid_branch_transport continuousY regular minimal compactK (interior_subset hp_int)
      positive gap (fun q hq => (thin q hq).trans (by linarith)) hp_near hc_h hc_dist
      (fun q hq => (edge q hq).trans_lt' (by linarith))
  obtain ⟨u_pt, huK, hu_near, hfirst⟩ := htrans a (interior_subset ha_int) ha_near
  obtain ⟨v_pt, hvK, hv_near, hsecond⟩ := htrans b (interior_subset hb_int) hb_near
  have hinit : JoinedIn {q | q ∈ K ∧ ‖coordinateToEuclidean (Y q - c)‖ < 5 * B / 4} a b :=
    ⟨γ, fun t => ⟨interior_subset (hγ_bd t).1, (hγ_bd t).2⟩⟩
  have hedge_d : ∀ q ∈ frontier K, B ≤ ‖coordinateToEuclidean (Y q - d)‖ := by
    intro q hq
    have htri := norm_add_le (coordinateToEuclidean (Y q - d)) (coordinateToEuclidean d)
    rw [← map_add, sub_add_cancel] at htri
    linarith [edge q hq]
  let U_8B : Set M := {q | q ∈ interior K ∧ ‖coordinateToEuclidean (Y q)‖ < 8 * B}
  have instLpcM : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  have hpathInside : range γ ⊆ U_8B := by
    rintro q ⟨t, rfl⟩
    refine ⟨(hγ_bd t).1, ?_⟩
    have htri := norm_add_le (coordinateToEuclidean (Y (γ t) - c)) (coordinateToEuclidean c)
    rw [← map_add, sub_add_cancel] at htri
    linarith [(hγ_bd t).2]
  have instPcIcc : PathConnectedSpace (Icc (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have htoFirst : JoinedIn U_8B (χ z_p) a :=
    ((isPathConnected_range γ.continuous).joinedIn (χ z_p) hγ_p a γ.source_mem_range).mono hpathInside
  have htubeInside : K ∩ physicalSegmentTube Y c d (4 * r) ⊆ U_8B := by
    intro q hq
    have hest := physical_tube_norm_bound (R := 6 * B) (by linarith) hd_bound hq.2
    have hsmall : ‖coordinateToEuclidean (Y q)‖ < 8 * B := by linarith
    refine ⟨?_, hsmall⟩
    by_contra outside
    exact hsmall.not_ge ((edge q ⟨subset_closure hq.1, outside⟩).trans' (by linarith))
  -- Helper completing backward extension from either `(c, d)` or `(d, c)`!
  have hfinish : ∀ (c₀ d₀ : Fin 3 → ℝ), d₀ 2 = c₀ 2 → |c₀ 2| ≤ r / 400 →
      ‖coordinateToEuclidean (d₀ - c₀)‖ = 5 * B / 2 → ‖coordinateToEuclidean c₀‖ ≤ 6 * B →
      PhysicalBranchConnectionFrom Y K r B c₀ d₀ U_8B (χ z_p) →
      ∃ (b : Fin 3 → ℝ) (u : ℂ) (unit : ‖u‖ = 1),
        |b 2| ≤ r / 400 ∧ ‖coordinateToEuclidean b‖ ≤ 6 * B ∧
        let Z := lineAxisCoordinates u unit b ∘ Y
        (∀ q ∈ K, |Z q 2| ≤ r / 200) ∧
        (∀ q ∈ frontier K, 4 * B < ‖coordinateToEuclidean (Z q)‖) ∧
        StandardBackwardBridgeFrom Z K r B (χ z_p) := by
    intro c₀ d₀ hdh hch hdist hcb hbr
    obtain ⟨u, unit, movedThin, movedBranches⟩ :=
      physical_branch_standard_coordinates_attached bp hdh hdist thin hch hbr
    let Z := lineAxisCoordinates u unit c₀ ∘ Y
    let U_acc := {q | q ∈ interior K ∧ ‖coordinateToEuclidean (Z q)‖ < 14 * B}
    have hslab : ∀ q ∈ K, |Z q 2| ≤ r / 200 := fun q hq => by linarith [movedThin q hq]
    have hbound : ∀ q ∈ frontier K, 4 * B < ‖coordinateToEuclidean (Z q)‖ := fun q hq => by
      change 4 * B < ‖coordinateToEuclidean (verticalRotation (conj u) (Y q - c₀))‖
      rw [unit_vertical_rotation_physical_norm (by simpa using unit), map_sub]
      have htri := norm_add_le (coordinateToEuclidean (Y q) - coordinateToEuclidean c₀) (coordinateToEuclidean c₀)
      rw [sub_add_cancel] at htri
      linarith [edge q hq]
    have hacc_sub : U_8B ⊆ U_acc := fun q hq => by
      refine ⟨hq.1, ?_⟩
      change ‖coordinateToEuclidean (verticalRotation (conj u) (Y q - c₀))‖ < 14 * B
      rw [unit_vertical_rotation_physical_norm (by simpa using unit), map_sub]
      exact (norm_sub_le _ _).trans_lt (by linarith [hq.2])
    have hattached : PhysicalBranchConnectionFrom Z K r B 0 (horizontalBridgeCenter B) U_acc (χ z_p) := by
      obtain ⟨x₁, x₂, h1, h2, h3, h4, h5, h6, h7⟩ := movedBranches
      exact ⟨x₁, x₂, h1, h2, h3, h4, h5, h6, h7.mono hacc_sub⟩
    have hint_br := physical_standard_bridge_interior_attached positive gap
      (fun q hq => (hbound q hq).le) hattached
    have hactual : PhysicalBranchConnectionFrom Z (range χ) r B 0 (horizontalBridgeCenter B) U_acc (χ z_p) := by
      rw [image]; exact hint_br
    have htube : interior K ∩ physicalSegmentTube Z 0 (backwardBridgeCenter B) (4 * r) ⊆ U_acc := fun q hq =>
      ⟨hq.1, (backward_tube_norm_lt positive gap hq.2).trans (by linarith)⟩
    obtain ⟨contZ, regZ, minZ⟩ := line_axis_coordinates_regular_minimal continuousY regular minimal u unit c₀
    exact ⟨c₀, u, unit, hch, hcb, hslab, hbound,
      physical_bridge_standard_backward_extension_attached contZ regZ minZ compactK parameter image
        positive gap hslab hactual (fun q hq => (hbound q hq).le) htube⟩
  rcases physical_branches_exchange_end_attached continuousY compactK positive rb
      (interior_subset ha_int) (interior_subset hb_int) huK hvK ha_near hb_near hu_near hv_near
      hsep hinit hfirst hsecond hedge_d htoFirst htubeInside with hfwd | hrev
  · exact hfinish c d hd_h hc_height hd_dist (by linarith) hfwd
  · have hd_height : |d 2| ≤ r / 400 := hd_h.symm ▸ hc_height
    have hdist_rev : ‖coordinateToEuclidean (c - d)‖ = 5 * B / 2 := by
      rw [show c - d = -(d - c) by abel, map_neg, norm_neg]; exact hd_dist
    exact hfinish d c hd_h.symm hd_height hdist_rev hd_bound hrev

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_disk_interior_closure_eq
#print axioms TwoAxisHelicoid.cm1_slab_catenoid_nontrivial
#print axioms TwoAxisHelicoid.cm1_slab_catenoid_sweep_avoidance
#print axioms TwoAxisHelicoid.cm1_monotone_loop_sweep_contradiction
#print axioms TwoAxisHelicoid.cm1_critical_projection_backward_bridge
