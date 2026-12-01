import TwoAxisHelicoid.OtherHalfDiskData
import TwoAxisHelicoid.ProvedPlanarSchoenflies
import TwoAxisHelicoid.LemmaOneTenRadoLoop
import TwoAxisHelicoid.LemmaOneTenRadoGraph
import TwoAxisHelicoid.LemmaOneTenRadoContact
import TwoAxisHelicoid.LemmaOneTenRadoMaximum
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# CM I Proposition III.1.1 (Part 1): Radó Circle Obstruction & Vertical-Point Rings

Unconditional Radó-based tools for closed embedded minimal disks `U ⊆ M` in `ℝ³`
(non-circular: zero imports of `CM1PropI016NBA*` or `ThinSlabPropII13CM1Bridge`):

1. `cm1_propIII11_rado_open_disk_nonvertical`: if `Ψ : ball 0 1 → ℝ³` is a smooth regular minimal
   immersion and `Ω ⊆ ℂ` is a bounded nonempty open connected set with `closure Ω ⊆ ball 0 1` whose
   frontier `frontier Ω` maps bijectively and regularly under `π ∘ Ψ` onto `sphere (0 : ℂ) ρ`, then
   every `z ∈ Ω` satisfies `‖π (Ψ z)‖ < ρ` and `Injective (fderiv ℝ (π ∘ Ψ) z)`.
2. `cm1_propIII11_no_closed_graph_circle_around_vertical`: a closed embedded minimal disk `U ⊆ M`
   containing a vertical-tangent point `p* ∈ U` (`‖π (Y p*)‖ < ρ`) cannot contain a continuous
   non-vertical graphical circle `γ : sphere 0 1 → U` over `sphere 0 ρ` meeting
   `closure (connectedComponentIn (U ∩ {m | ‖π (Y m)‖ < ρ}) p*)`.
3. `cm1_propIII11_vertical_point_on_circle`: for every `ρ > ‖π (Y p*)‖` such that
   `closure (connectedComponentIn (U ∩ {m | ‖π (Y m)‖ < ρ}) p*) ⊆ U` and `U` meets `{ρ < ‖π (Y ·)‖}`,
   the frontier of `connectedComponentIn (U ∩ {m | ‖π (Y m)‖ < ρ}) p*` contains a vertical-tangent
   point `q_ρ ∈ U` with `‖π (Y q_ρ)‖ = ρ`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### 1. Open disk homeomorph to `ℂ` and conformal-chart minimal/horizontal transport -/

/-- Convert a closed topological disk `D : closedBall 0 1 ≃ₜ closure U` (mapping `ball 0 1 ↔ U`)
into a homeomorphism `(⟨U, hUopen⟩ : TopologicalSpace.Opens M) ≃ₜ ℂ`. -/
theorem cm1_propIII11_open_disk_homeomorph_complex {M : Type*} [TopologicalSpace M]
    {U : Set M} (hUopen : IsOpen U)
    (D : closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hD : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) :
    Nonempty ((⟨U, hUopen⟩ : TopologicalSpace.Opens M) ≃ₜ ℂ) := by
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let e1 : V ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun v =>
        ⟨(D.symm ⟨v.1, subset_closure v.2⟩).1,
          (hD (D.symm ⟨v.1, subset_closure v.2⟩)).mpr (by simp)⟩
      invFun := fun z =>
        ⟨(D ⟨z.1, ball_subset_closedBall z.2⟩).1, (hD ⟨z.1, ball_subset_closedBall z.2⟩).mp z.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      continuous_toFun :=
        (continuous_subtype_val.comp (D.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (D.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let e_ub := OpenPartialHomeomorph.univBall (E := ℂ) (0 : ℂ) (1 : ℝ)
  have hPlaneBall : ℂ ≃ₜ ball (0 : ℂ) 1 :=
    (Homeomorph.Set.univ ℂ).symm.trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) (0 : ℂ) (1 : ℝ)).symm).trans
        (e_ub.toHomeomorphSourceTarget.trans
          (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) zero_lt_one))))
  exact ⟨e1.trans hPlaneBall.symm⟩

/-- On the conformal Green-disk chart `(W, F, Ψ)` produced by `otherHalf_green_disk_conformal_chart`,
`Ψ` has vanishing `coordinateMeanCurvature` everywhere on `ball (0 : ℂ) 1`, and horizontal
derivative injectivity of `Ψ` at `w` is equivalent to horizontal derivative injectivity of
`Y ∘ (chartAt ℂ q).symm` at `(chartAt ℂ q) q` (`q = (F.symm ⟨w, hw⟩).1`). -/
theorem cm1_propIII11_green_chart_min_and_horiz {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0 : ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0 : ℂ) 1))
    (hΨprop : ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧ Injective (fderiv ℝ Ψ w))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    let q : M := (F.symm ⟨w, hw⟩).1
    coordinateMeanCurvature Ψ w = 0 ∧
    (Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) w) ↔
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm)
        ((chartAt ℂ q) q))) := by
  intro q
  let c := chartAt ℂ q
  let z₀ := c q
  have hqc : q ∈ c.source := mem_chart_source ℂ q
  have hz₀ : z₀ ∈ c.target := c.map_source hqc
  have hYc_sm : ContDiffAt ℝ ∞ (Y ∘ c.symm) z₀ := (regular q z₀ hz₀).1
  have hYc_inj : Injective (fderiv ℝ (Y ∘ c.symm) z₀) := (regular q z₀ hz₀).2
  -- Build a linear projection `P : (Fin 3 → ℝ) →L[ℝ] ℂ` making `P ∘ fderiv ℝ (Y ∘ c.symm) z₀` bijective.
  let v₁ : Fin 3 → ℝ := fderiv ℝ (Y ∘ c.symm) z₀ 1
  let v₂ : Fin 3 → ℝ := fderiv ℝ (Y ∘ c.symm) z₀ I
  let P : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => ⟨x ⬝ᵥ v₁, x ⬝ᵥ v₂⟩
        map_add' := fun a b => by apply Complex.ext <;> simp [add_dotProduct]
        map_smul' := fun r a => by apply Complex.ext <;> simp [smul_dotProduct] }
  let g : ℂ → ℂ := P ∘ (Y ∘ c.symm)
  have hg_sm : ContDiffAt ℝ ∞ g z₀ := P.contDiff.contDiffAt.comp z₀ hYc_sm
  have hg_fd : fderiv ℝ g z₀ = P.comp (fderiv ℝ (Y ∘ c.symm) z₀) :=
    (P.hasFDerivAt.comp z₀ (hYc_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hg_inj : Injective (fderiv ℝ g z₀) := by
    rw [hg_fd]
    intro a b hab
    have h0 : P (fderiv ℝ (Y ∘ c.symm) z₀ (a - b)) = 0 := by
      rw [map_sub, map_sub]; exact sub_eq_zero.mpr hab
    set u : ℂ := a - b
    have hu_exp : fderiv ℝ (Y ∘ c.symm) z₀ u = u.re • v₁ + u.im • v₂ :=
      real_linear_complex_expansion (fderiv ℝ (Y ∘ c.symm) z₀) u
    have hre : (fderiv ℝ (Y ∘ c.symm) z₀ u) ⬝ᵥ v₁ = 0 := congrArg Complex.re h0
    have him : (fderiv ℝ (Y ∘ c.symm) z₀ u) ⬝ᵥ v₂ = 0 := congrArg Complex.im h0
    have hdot : (fderiv ℝ (Y ∘ c.symm) z₀ u) ⬝ᵥ (fderiv ℝ (Y ∘ c.symm) z₀ u) = 0 := by
      rw [hu_exp, dotProduct_add, dotProduct_smul, dotProduct_smul, ← hu_exp, hre, him]
      simp
    have hvec0 : fderiv ℝ (Y ∘ c.symm) z₀ u = 0 := by
      ext j
      have hnn : ∀ i : Fin 3, 0 ≤ fderiv ℝ (Y ∘ c.symm) z₀ u i * fderiv ℝ (Y ∘ c.symm) z₀ u i :=
        fun i => mul_self_nonneg _
      have hsq : fderiv ℝ (Y ∘ c.symm) z₀ u j * fderiv ℝ (Y ∘ c.symm) z₀ u j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp hdot j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hsq
    have hu0 : u = 0 := hYc_inj (hvec0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hu0
  have hg_bij : Bijective (fderiv ℝ g z₀) :=
    ⟨hg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ g z₀).toLinearMap)).mp hg_inj⟩
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ g z₀).toLinearMap hg_bij).toContinuousLinearEquiv
  have hg_strict : HasStrictFDerivAt g A.toContinuousLinearMap z₀ :=
    hg_sm.hasStrictFDerivAt (by simp)
  let e := hg_strict.toOpenPartialHomeomorph g
  have hz₀_e : z₀ ∈ e.source := hg_strict.mem_toOpenPartialHomeomorph_source
  have he_sm : ContDiffAt ℝ ∞ e.symm (g z₀) := hg_sm.to_localInverse hg_strict.hasFDerivAt (by simp)
  let k : ℂ → ℂ := fun z => e.symm (P (Ψ z))
  have hgz₀ : g z₀ = P (Ψ w) := by
    dsimp only [g, z₀, Function.comp_apply]
    rw [c.left_inv hqc, (hΨprop w hw).1]
  have hkw : k w = z₀ := by
    dsimp only [k]; rw [← hgz₀]; exact e.left_inv hz₀_e
  have hΨ_at : ContDiffAt ℝ ∞ Ψ w := hΨsm.contDiffAt (isOpen_ball.mem_nhds hw)
  have hk_sm : ContDiffAt ℝ ∞ k w :=
    (hgz₀ ▸ he_sm).comp w (P.contDiff.contDiffAt.comp w hΨ_at)
  -- Local agreement `Ψ =ᶠ[𝓝 w] (Y ∘ c.symm) ∘ k`.
  have hO_open_M : IsOpen (c.source ∩ c ⁻¹' e.source) :=
    c.continuousOn.isOpen_inter_preimage c.open_source e.open_source
  let A_ball : Set (ball (0 : ℂ) 1) := (fun z : ball (0 : ℂ) 1 => (F.symm z).1) ⁻¹' (c.source ∩ c ⁻¹' e.source)
  have hA_open : IsOpen A_ball :=
    hO_open_M.preimage (continuous_subtype_val.comp F.symm.continuous)
  let A_C : Set ℂ := Subtype.val '' A_ball
  have hAC_open : IsOpen A_C := isOpen_ball.isOpenMap_subtype_val _ hA_open
  have hw_AC : w ∈ A_C := ⟨⟨w, hw⟩, ⟨hqc, hz₀_e⟩, rfl⟩
  have hgerm : Ψ =ᶠ[𝓝 w] (Y ∘ c.symm) ∘ k := by
    filter_upwards [hAC_open.mem_nhds hw_AC] with z hz_AC
    obtain ⟨⟨z', hz⟩, hO, rfl⟩ := hz_AC
    have hcz_e : c (F.symm ⟨z', hz⟩).1 ∈ e.source := hO.2
    have hkz : k z' = c (F.symm ⟨z', hz⟩).1 := by
      dsimp only [k]
      have h1 : P (Ψ z') = g (c (F.symm ⟨z', hz⟩).1) := by
        dsimp only [g, Function.comp_apply]
        rw [c.left_inv hO.1, (hΨprop z' hz).1]
      rw [h1]; exact e.left_inv hcz_e
    change Ψ z' = Y (c.symm (k z'))
    rw [hkz, c.left_inv hO.1, (hΨprop z' hz).1]
  have hmin_w : coordinateMeanCurvature Ψ w = 0 := by
    rw [coordinateMeanCurvature_congr hgerm]
    exact minimal_surface_reparametrization (by rw [hkw]; exact hYc_sm.of_le (by norm_num))
      (hk_sm.of_le (by norm_num)) (by rw [hkw]; exact minimal q)
  have hfd_eq : fderiv ℝ Ψ w = (fderiv ℝ (Y ∘ c.symm) z₀).comp (fderiv ℝ k w) := by
    rw [hgerm.fderiv_eq]
    have h1 : HasFDerivAt (Y ∘ c.symm) (fderiv ℝ (Y ∘ c.symm) z₀) (k w) := by
      rw [hkw]; exact (hYc_sm.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp w (hk_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hk_inj : Injective (fderiv ℝ k w) := fun a b hab =>
    (hΨprop w hw).2 (by rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab])
  have hk_bij : Bijective (fderiv ℝ k w) :=
    ⟨hk_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ k w).toLinearMap)).mp hk_inj⟩
  have hπ_fd : fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) w =
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ c.symm) z₀).comp (fderiv ℝ k w) := by
    have h1 : fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) w =
        (spatialGraphProjection 0 1).comp (fderiv ℝ Ψ w) :=
      ((spatialGraphProjection 0 1).hasFDerivAt.comp w (hΨ_at.differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ c.symm) z₀ =
        (spatialGraphProjection 0 1).comp (fderiv ℝ (Y ∘ c.symm) z₀) :=
      ((spatialGraphProjection 0 1).hasFDerivAt.comp z₀ (hYc_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h1, h2, hfd_eq, ContinuousLinearMap.comp_assoc]
  refine ⟨hmin_w, ?_⟩
  rw [hπ_fd]
  constructor
  · intro hinj a b hab
    obtain ⟨a', rfl⟩ := hk_bij.2 a
    obtain ⟨b', rfl⟩ := hk_bij.2 b
    exact congrArg (fderiv ℝ k w) (hinj hab)
  · intro hinj a b hab
    exact hk_inj (hinj hab)

/-! ### 2. Radó on a planar bounded open connected domain in `ball (0 : ℂ) 1` -/

/-- **Planar Radó non-verticality on a minimal immersion `Ψ : ball 0 1 → ℝ³`**:
if `Ω ⊆ ℂ` is bounded, nonempty, open, connected, `closure Ω ⊆ ball 0 1`, and `π ∘ Ψ` maps
`frontier Ω` bijectively and regularly onto `sphere (0 : ℂ) ρ` (`ρ > 0`), then every `z ∈ Ω`
satisfies `‖π (Ψ z)‖ < ρ` and `Injective (fderiv ℝ (π ∘ Ψ) z)`. -/
theorem cm1_propIII11_rado_open_disk_nonvertical
    {Ψ : ℂ → Fin 3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0 : ℂ) 1))
    (hΨimm : ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ Ψ z))
    (hΨmin : ∀ z ∈ ball (0 : ℂ) 1, coordinateMeanCurvature Ψ z = 0)
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconn : IsPreconnected Ω)
    (hΩbd : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩcl : closure Ω ⊆ ball (0 : ℂ) 1)
    (hlevel : ∀ z ∈ frontier Ω, ‖spatialGraphProjection 0 1 (Ψ z)‖ = ρ)
    (hInj : InjOn (spatialGraphProjection 0 1 ∘ Ψ) (frontier Ω))
    (hOnto : ∀ w : ℂ, ‖w‖ = ρ → ∃ z ∈ frontier Ω, spatialGraphProjection 0 1 (Ψ z) = w)
    (hReg : ∀ z ∈ frontier Ω, Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) z)) :
    ∀ z ∈ Ω, ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ ∧
      Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) z) := by
  have hcompΓ : IsCompact (frontier Ω) :=
    hΩbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hsm : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ Ψ z := fun z hz =>
    hΨsm.contDiffAt (isOpen_ball.mem_nhds (hΩcl hz))
  have hsm2 : ∀ z ∈ closure Ω, ContDiffAt ℝ 2 Ψ z := fun z hz => (hsm z hz).of_le (by norm_num)
  have himm : ∀ z ∈ closure Ω, Injective (fderiv ℝ Ψ z) := fun z hz => hΨimm z (hΩcl hz)
  have hminNear : ∀ z ∈ closure Ω, ∀ᶠ w in 𝓝 z, coordinateMeanCurvature Ψ w = 0 := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds (hΩcl hz)] with w hw
    exact hΨmin w hw
  have hqcont : ContinuousOn (spatialGraphProjection 0 1 ∘ Ψ) (closure Ω) := fun z hz =>
    ((spatialGraphProjection 0 1).continuous.continuousAt.comp (hsm z hz).continuousAt).continuousWithinAt
  -- (1) Smooth embedded boundary loop and (2) Morrey minimal graph `G` spanning it.
  obtain ⟨γ, hγ, hcircle, honLoop⟩ := lemma110_rado_level_loop hρ hcompΓ
    (fun z hz => hsm z (frontier_subset_closure hz)) hlevel hInj hOnto hReg
  obtain ⟨G, hGcont, -, hGloop, hGanalytic⟩ := lemma110_rado_morrey_graph γ hγ hρ hcircle
  -- (3) `‖π (Ψ z)‖ < ρ` on `Ω`.
  have hlinear : ∀ u : ℂ, ∀ z ∈ Ω,
      (∀ w ∈ Ω, ⟪u, spatialGraphProjection 0 1 (Ψ w)⟫ ≤ ⟪u, spatialGraphProjection 0 1 (Ψ z)⟫) →
      ∀ᶠ w in 𝓝 z, ⟪u, spatialGraphProjection 0 1 (Ψ w)⟫ = ⟪u, spatialGraphProjection 0 1 (Ψ z)⟫ := by
    intro u z hz hmax
    have hz' := subset_closure hz
    exact lemma110_rado_linear_contact (hsm2 z hz') (himm z hz') (hminNear z hz')
      ((innerSL ℝ u).comp (spatialGraphProjection 0 1))
      (by filter_upwards [hΩopen.mem_nhds hz] with w hw; exact hmax w hw)
  have hinnerCont (u : ℂ) : ContinuousOn (fun w => ⟪u, spatialGraphProjection 0 1 (Ψ w)⟫) (closure Ω) :=
    continuousOn_const.inner hqcont
  have hqle : ∀ z ∈ closure Ω, ‖spatialGraphProjection 0 1 (Ψ z)‖ ≤ ρ := by
    intro z hz
    by_cases hq0 : spatialGraphProjection 0 1 (Ψ z) = 0
    · rw [hq0, norm_zero]; exact hρ.le
    have hn : ‖spatialGraphProjection 0 1 (Ψ z)‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
    let u : ℂ := (‖spatialGraphProjection 0 1 (Ψ z)‖⁻¹ : ℝ) • spatialGraphProjection 0 1 (Ψ z)
    have hunorm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    have huz : ⟪u, spatialGraphProjection 0 1 (Ψ z)⟫ = ‖spatialGraphProjection 0 1 (Ψ z)‖ := by
      dsimp only [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    obtain ⟨y, hy, hymax⟩ := lemma110_rado_max_on_frontier hΩopen hΩconn hΩbd hΩne
      (hinnerCont u) (hlinear u)
    have hbd := hymax z hz
    have hcs := real_inner_le_norm u (spatialGraphProjection 0 1 (Ψ y))
    rw [hunorm, one_mul, hlevel y hy] at hcs
    linarith only [hbd, hcs, huz]
  have hqlt : ∀ z ∈ Ω, ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ := by
    intro z hz
    rcases (hqle z (subset_closure hz)).lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    let u : ℂ := (ρ⁻¹ : ℝ) • spatialGraphProjection 0 1 (Ψ z)
    have hunorm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, heq, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
    have huz : ⟪u, spatialGraphProjection 0 1 (Ψ z)⟫ = ρ := by
      dsimp only [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, heq, pow_two, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    have humax : ∀ w ∈ Ω, ⟪u, spatialGraphProjection 0 1 (Ψ w)⟫ ≤ ⟪u, spatialGraphProjection 0 1 (Ψ z)⟫ := by
      intro w hw
      have hcs := real_inner_le_norm u (spatialGraphProjection 0 1 (Ψ w))
      rw [hunorm, one_mul] at hcs
      rw [huz]; exact hcs.trans (hqle w (subset_closure hw))
    have hconst : ∀ w ∈ Ω, ⟪u, spatialGraphProjection 0 1 (Ψ w)⟫ = ρ := fun w hw => by
      have h1 := lemma110_rado_constant_of_local hΩopen hΩconn ((hinnerCont u).mono subset_closure)
        ⟨z, hz, rfl⟩
        (fun x hx hxz => (hlinear u x hx (fun y hy => (humax y hy).trans_eq hxz.symm)).mono
          fun y hy => hy.trans hxz) w hw
      rwa [huz] at h1
    have hcl_const : EqOn (fun w => ⟪u, spatialGraphProjection 0 1 (Ψ w)⟫) (fun _ => ρ) (closure Ω) :=
      EqOn.of_subset_closure hconst (hinnerCont u) continuousOn_const subset_closure Subset.rfl
    obtain ⟨y_opp, hy_opp, hΨy⟩ := hOnto (-(ρ • u)) (by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hunorm, mul_one])
    have hat : ⟪u, spatialGraphProjection 0 1 (Ψ y_opp)⟫ = ρ :=
      hcl_const (frontier_subset_closure hy_opp)
    rw [hΨy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hunorm] at hat
    linarith only [hat, hρ]
  -- (4) Comparison `H = Ψ · 2 - G(π ∘ Ψ) 2` vanishes identically on `Ω`.
  have hqclosed : ∀ z ∈ closure Ω, spatialGraphProjection 0 1 (Ψ z) ∈ closedBall (0 : ℂ) ρ :=
    fun z hz => mem_closedBall_zero_iff.mpr (hqle z hz)
  have hHcont : ContinuousOn (fun z => Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2) (closure Ω) :=
    (show ContinuousOn (fun z => Ψ z 2) (closure Ω) from
      fun z hz => ((continuous_apply 2).continuousAt.comp (hsm z hz).continuousAt).continuousWithinAt).sub
      (((continuous_apply 2).comp_continuousOn hGcont).comp hqcont hqclosed)
  have hHfr : ∀ z ∈ frontier Ω, Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2 = 0 := by
    intro z hz
    obtain ⟨θ, hθ⟩ := honLoop z hz
    have hqz : spatialGraphProjection 0 1 (Ψ z) = (ρ : ℂ) * (AddCircle.toCircle θ : ℂ) := by
      rw [← hθ]; exact hcircle θ
    rw [hqz, hGloop θ, hθ, sub_self]
  have hlocalExt : ∀ z ∈ Ω,
      ((∀ w ∈ Ω, Ψ w 2 - G (spatialGraphProjection 0 1 (Ψ w)) 2 ≤
          Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2) ∨
        (∀ w ∈ Ω, Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2 ≤
          Ψ w 2 - G (spatialGraphProjection 0 1 (Ψ w)) 2)) →
      ∀ᶠ w in 𝓝 z, Ψ w 2 - G (spatialGraphProjection 0 1 (Ψ w)) 2 =
        Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2 := by
    intro z hz hext
    have hz' := subset_closure hz
    have hball : spatialGraphProjection 0 1 (Ψ z) ∈ ball (0 : ℂ) ρ :=
      mem_ball_zero_iff.mpr (hqlt z hz)
    set c := Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2
    have hAn : AnalyticAt ℝ (fun x => G x 2 + c) (spatialGraphProjection 0 1 (Ψ z)) :=
      (hGanalytic _ hball).1.add analyticAt_const
    have hEq : ∀ᶠ w in 𝓝 (spatialGraphProjection 0 1 (Ψ z)),
        cartesianMinimalGraphOperator (fun x => G x 2 + c) w = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hball] with w hw
      have e1 : fderiv ℝ (fun x => G x 2 + c) = fderiv ℝ (fun x => G x 2) :=
        funext fun x => fderiv_add_const c
      unfold cartesianMinimalGraphOperator; rw [e1]; exact (hGanalytic w hw).2
    have hdiff (w : ℂ) : immersionGraphDifference Ψ (fun x => G x 2 + c) w =
        (Ψ w 2 - G (spatialGraphProjection 0 1 (Ψ w)) 2) - c := by
      show Ψ w 2 - (G (spatialGraphProjection 0 1 (Ψ w)) 2 + c) = _; ring
    have hside : (∀ᶠ w in 𝓝 z, 0 ≤ immersionGraphDifference Ψ (fun x => G x 2 + c) w) ∨
        (∀ᶠ w in 𝓝 z, immersionGraphDifference Ψ (fun x => G x 2 + c) w ≤ 0) := by
      rcases hext with hmax | hmin
      · right; filter_upwards [hΩopen.mem_nhds hz] with w hw; rw [hdiff]; linarith [hmax w hw]
      · left; filter_upwards [hΩopen.mem_nhds hz] with w hw; rw [hdiff]; linarith [hmin w hw]
    exact (lemma110_rado_graph_contact (hsm2 z hz') (himm z hz') (hminNear z hz') hAn hEq
      (by rw [hdiff, sub_self]) hside).mono fun w hw => by rw [hdiff] at hw; linarith
  have hHzero : ∀ z ∈ Ω, Ψ z 2 - G (spatialGraphProjection 0 1 (Ψ z)) 2 = 0 :=
    lemma110_rado_zero_of_frontier hΩopen hΩconn hΩbd hΩne hHcont hHfr
      (fun z hz hmax => hlocalExt z hz (Or.inl hmax))
      (fun z hz hmin => hlocalExt z hz (Or.inr hmin))
  -- Deduce `Injective (fderiv ℝ (π ∘ Ψ) z)` from `Ψ =ᶠ[𝓝 z] euclideanGraph (fun x => G x 2) ∘ (π ∘ Ψ)`!
  intro z hz
  refine ⟨hqlt z hz, ?_⟩
  have hball : spatialGraphProjection 0 1 (Ψ z) ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (hqlt z hz)
  have hgerm : Ψ =ᶠ[𝓝 z] euclideanGraph (fun x => G x 2) ∘ (spatialGraphProjection 0 1 ∘ Ψ) := by
    filter_upwards [hΩopen.mem_nhds hz] with w hw
    have h2 : Ψ w 2 = G (spatialGraphProjection 0 1 (Ψ w)) 2 := sub_eq_zero.mp (hHzero w hw)
    ext j; fin_cases j
    · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
    · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
    · simpa [euclideanGraph] using h2
  have hG2_diff : DifferentiableAt ℝ (euclideanGraph (fun x => G x 2)) (spatialGraphProjection 0 1 (Ψ z)) :=
    (euclideanGraph_contDiffAt ((hGanalytic _ hball).1.contDiffAt (n := ∞))).differentiableAt (by simp)
  have hq_diff : DifferentiableAt ℝ (spatialGraphProjection 0 1 ∘ Ψ) z :=
    (spatialGraphProjection 0 1).differentiableAt.comp z ((hsm z (subset_closure hz)).differentiableAt (by simp))
  have hfd : fderiv ℝ Ψ z =
      (fderiv ℝ (euclideanGraph (fun x => G x 2)) (spatialGraphProjection 0 1 (Ψ z))).comp
        (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) z) := by
    rw [hgerm.fderiv_eq]
    exact (hG2_diff.hasFDerivAt.comp z hq_diff.hasFDerivAt).fderiv
  intro a b hab
  exact himm z (subset_closure hz)
    (by rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab])

/-! ### 3. Jordan domain interior stays inside `ball (0 : ℂ) 1` and coincides with `Ω₀` -/

private theorem cm1_propIII11_jordan_domain_in_unit_ball
    {γ : sphere (0 : ℂ) 1 → ℂ} (hγ : IsEmbedding γ) (hsub : range γ ⊆ ball (0 : ℂ) 1) :
    ∃ D : Set ℂ, IsOpen D ∧ IsPreconnected D ∧ Bornology.IsBounded D ∧ D.Nonempty ∧
      closure D ⊆ ball (0 : ℂ) 1 ∧ frontier D = range γ := by
  obtain ⟨H, hH⟩ := proved_planar_schoenflies γ hγ
  let D : Set ℂ := H ⁻¹' ball (0 : ℂ) 1
  have hD_open : IsOpen D := isOpen_ball.preimage H.continuous
  have hD_conn : IsPreconnected D := by
    have : D = H.symm '' ball (0 : ℂ) 1 := by
      ext z; constructor
      · intro hz; exact ⟨H z, hz, H.symm_apply_apply z⟩
      · rintro ⟨x, hx, rfl⟩; simpa [D] using hx
    rw [this]; exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ H.symm.continuous.continuousOn
  have hD_ne : D.Nonempty := ⟨H.symm 0, by simp [D]⟩
  have hD_cl : closure D = H ⁻¹' closedBall (0 : ℂ) 1 := by
    rw [← H.preimage_closure, closure_ball (0 : ℂ) one_ne_zero]
  have hD_fr : frontier D = range γ := by
    rw [← H.preimage_frontier, frontier_ball (0 : ℂ) one_ne_zero]
    ext z; simp only [mem_preimage]
    constructor
    · intro hz; rw [← hH] at hz; obtain ⟨w, hw, hEq⟩ := hz; exact (H.injective hEq) ▸ hw
    · intro hz; rw [← hH]; exact mem_image_of_mem H hz
  have hD_bd : Bornology.IsBounded D := by
    have hcomp : IsCompact (H ⁻¹' closedBall (0 : ℂ) 1) := by
      have : H ⁻¹' closedBall (0 : ℂ) 1 = H.symm '' closedBall (0 : ℂ) 1 := by
        ext z; constructor
        · intro hz; exact ⟨H z, hz, H.symm_apply_apply z⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
      rw [this]; exact (isCompact_closedBall (0 : ℂ) 1).image H.symm.continuous
    exact hcomp.isBounded.subset (hD_cl ▸ subset_closure)
  -- Show `closure D ⊆ ball 0 1`: the connected unbounded set `(ball 0 1)ᶜ` misses `frontier D = range γ`.
  have hD_in : closure D ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    by_contra hz_out
    have hcompl_conn : IsPreconnected ((ball (0 : ℂ) 1)ᶜ : Set ℂ) := by
      have hEq : ((ball (0 : ℂ) 1)ᶜ : Set ℂ) =
          (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) '' (Ici (1 : ℝ) ×ˢ univ) := by
        ext w; simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_image, mem_prod, mem_Ici, mem_univ, and_true]
        constructor
        · intro hw
          refine ⟨(‖w‖, Complex.arg w), hw, ?_⟩
          exact Complex.norm_mul_exp_arg_mul_I w
        · rintro ⟨⟨r, θ⟩, hr, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr),
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
      rw [hEq]
      exact (isPreconnected_Ici.prod isPreconnected_univ).image _
        (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))).continuousOn
    obtain ⟨R, hR⟩ := hD_bd.subset_closedBall (0 : ℂ)
    let w_far : ℂ := ((max R 1 + 1 : ℝ) : ℂ)
    have hw_far_out : w_far ∈ ((ball (0 : ℂ) 1)ᶜ : Set ℂ) := by
      simp only [w_far, mem_compl_iff, mem_ball_zero_iff, not_lt, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_max_right R 1] : 0 ≤ max R 1 + 1)]
      linarith [le_max_right R 1]
    have hw_far_notD : w_far ∈ (closure D)ᶜ := by
      intro hmem
      have hle : ‖w_far‖ ≤ R := by
        have := closure_minimal hR isClosed_closedBall hmem
        simpa [mem_closedBall_zero_iff] using this
      simp only [w_far, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_max_right R 1] : 0 ≤ max R 1 + 1)] at hle
      linarith [le_max_left R 1]
    have hdisj_fr : Disjoint ((ball (0 : ℂ) 1)ᶜ : Set ℂ) (frontier D) := by
      rw [hD_fr, Set.disjoint_left]; intro x hx hxγ; exact hx (hsub hxγ)
    have hcov : ((ball (0 : ℂ) 1)ᶜ : Set ℂ) ⊆ D ∪ (closure D)ᶜ := fun x hx => by
      by_cases h1 : x ∈ D
      · exact Or.inl h1
      · refine Or.inr fun hcl => Set.disjoint_left.mp hdisj_fr hx ⟨hcl, ?_⟩
        rwa [hD_open.interior_eq]
    have hz_in_D : z ∈ D := by
      by_contra hz_notD
      exact Set.disjoint_left.mp hdisj_fr hz_out ⟨hz, by rwa [hD_open.interior_eq]⟩
    obtain ⟨m, _, hm1, hm2⟩ := hcompl_conn D (closure D)ᶜ hD_open isClosed_closure.isOpen_compl hcov
      ⟨z, hz_out, hz_in_D⟩ ⟨w_far, hw_far_out, hw_far_notD⟩
    exact hm2 (subset_closure hm1)
  exact ⟨D, hD_open, hD_conn, hD_bd, hD_ne, hD_in, hD_fr⟩

/-! ### 4. Core planar contradiction: a non-vertical graphical circle enclosing `Ω₀` -/

/-- If `Ω₀` is a connected component of `{z ∈ ball 0 1 | ‖π(Ψ z)‖ < ρ}` containing a vertical
point `z*`, then no continuous non-vertical circle `γ : sphere 0 1 → ball 0 1` projecting via
`π ∘ Ψ` to `u ↦ ρ • u.1` can meet `closure Ω₀`. -/
private theorem cm1_propIII11_planar_no_circle_around_vertical
    {Ψ : ℂ → Fin 3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0 : ℂ) 1))
    (hΨimm : ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ Ψ z))
    (hΨmin : ∀ z ∈ ball (0 : ℂ) 1, coordinateMeanCurvature Ψ z = 0)
    {z_star : ℂ} (hzs_ball : z_star ∈ ball (0 : ℂ) 1)
    (hzs_lt : ‖spatialGraphProjection 0 1 (Ψ z_star)‖ < ρ)
    (hzs_vert : ¬ Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) z_star))
    {γ : sphere (0 : ℂ) 1 → ℂ} (hγ_cont : Continuous γ)
    (hγ_ball : ∀ u, γ u ∈ ball (0 : ℂ) 1)
    (hγ_proj : ∀ u, spatialGraphProjection 0 1 (Ψ (γ u)) = (ρ : ℂ) * u.1)
    (hγ_reg : ∀ u, Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) (γ u)))
    {u₀ : sphere (0 : ℂ) 1}
    (hu₀_cl : γ u₀ ∈ closure (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star)) :
    False := by
  let q : ℂ → ℂ := spatialGraphProjection 0 1 ∘ Ψ
  let S_lt : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖q z‖ < ρ}
  let Ω₀ : Set ℂ := connectedComponentIn S_lt z_star
  have hq_cont : ContinuousOn q (ball (0 : ℂ) 1) :=
    (spatialGraphProjection 0 1).continuous.comp_continuousOn hΨsm.continuousOn
  have hS_open : IsOpen S_lt := by
    have : S_lt = (ball (0 : ℂ) 1) ∩ q ⁻¹' ball (0 : ℂ) ρ := by ext z; simp [S_lt]
    rw [this]; exact hq_cont.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hΩ₀_open : IsOpen Ω₀ := hS_open.connectedComponentIn
  have hΩ₀_conn : IsPreconnected Ω₀ := isPreconnected_connectedComponentIn
  have hzs_Ω₀ : z_star ∈ Ω₀ := mem_connectedComponentIn ⟨hzs_ball, hzs_lt⟩
  -- `γ` is an embedding since `sphere 0 1` is compact and `q ∘ γ` is injective.
  have hγ_inj : Injective γ := fun u₁ u₂ hEq => by
    have h1 := congrArg q hEq
    dsimp only [q, Function.comp_apply] at h1
    rw [hγ_proj u₁, hγ_proj u₂] at h1
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') h1)
  have hγ_emb : IsEmbedding γ := (hγ_cont.isClosedEmbedding hγ_inj).isEmbedding
  obtain ⟨D, hD_open, hD_conn, hD_bd, hD_ne, hD_in, hD_fr⟩ :=
    cm1_propIII11_jordan_domain_in_unit_ball hγ_emb (by rintro _ ⟨u, rfl⟩; exact hγ_ball u)
  -- Apply planar Radó to `D`!
  have hD_rado : ∀ z ∈ D, ‖q z‖ < ρ ∧ Injective (fderiv ℝ q z) :=
    cm1_propIII11_rado_open_disk_nonvertical hρ hΨsm hΨimm hΨmin hD_open hD_conn hD_bd hD_ne hD_in
      (fun z hz => by
        rw [hD_fr] at hz; obtain ⟨u, rfl⟩ := hz
        rw [hγ_proj u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
          mem_sphere_zero_iff_norm.mp u.2, mul_one])
      (fun z₁ hz₁ z₂ hz₂ hEq => by
        rw [hD_fr] at hz₁ hz₂; obtain ⟨u₁, rfl⟩ := hz₁; obtain ⟨u₂, rfl⟩ := hz₂
        change spatialGraphProjection 0 1 (Ψ (γ u₁)) = spatialGraphProjection 0 1 (Ψ (γ u₂)) at hEq
        rw [hγ_proj u₁, hγ_proj u₂] at hEq
        have hu : u₁ = u₂ := Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') hEq)
        rw [hu])
      (fun w hw => by
        let u : sphere (0 : ℂ) 1 := ⟨(ρ⁻¹ : ℝ) • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, hw, inv_mul_cancel₀ hρ.ne']⟩
        refine ⟨γ u, hD_fr ▸ mem_range_self u, ?_⟩
        rw [hγ_proj u]
        simp only [u, Complex.real_smul, Complex.ofReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_mul])
      (fun z hz => by rw [hD_fr] at hz; obtain ⟨u, rfl⟩ := hz; exact hγ_reg u)
  -- Show `Ω₀ ∩ D` is nonempty via local diffeomorphism of `q` at `γ u₀`!
  have hmeet : (Ω₀ ∩ D).Nonempty := by
    let z₀ := γ u₀
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := hγ_ball u₀
    have hq_sm : ContDiffAt ℝ ∞ q z₀ :=
      (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (hΨsm.contDiffAt (isOpen_ball.mem_nhds hz₀_ball))
    have hq_inj := hγ_reg u₀
    have hq_bij : Bijective (fderiv ℝ q z₀) :=
      ⟨hq_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ q z₀).toLinearMap)).mp hq_inj⟩
    let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ q z₀).toLinearMap hq_bij).toContinuousLinearEquiv
    have hq_strict : HasStrictFDerivAt q A.toContinuousLinearMap z₀ := hq_sm.hasStrictFDerivAt (by simp)
    let e := hq_strict.toOpenPartialHomeomorph q
    have hz₀_e : z₀ ∈ e.source := hq_strict.mem_toOpenPartialHomeomorph_source
    have hez₀ : e z₀ = q z₀ := rfl
    let V_src : Set ℂ := e.source ∩ ball (0 : ℂ) 1
    have hV_open : IsOpen V_src := e.open_source.inter isOpen_ball
    let W_tgt : Set ℂ := e.target ∩ e.symm ⁻¹' V_src
    have hW_open : IsOpen W_tgt := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
    have hqz₀_W : q z₀ ∈ W_tgt := ⟨hez₀ ▸ e.map_source hz₀_e, by
      change e.symm (q z₀) ∈ V_src; rw [← hez₀, e.left_inv hz₀_e]; exact ⟨hz₀_e, hz₀_ball⟩⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open _ hqz₀_W
    let O_z : Set ℂ := V_src ∩ e ⁻¹' ball (q z₀) δ
    have hOz_open : IsOpen O_z := (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage hV_open isOpen_ball
    have hz₀_Oz : z₀ ∈ O_z := ⟨⟨hz₀_e, hz₀_ball⟩, by show e z₀ ∈ ball (q z₀) δ; rw [hez₀]; exact mem_ball_self hδ_pos⟩
    -- `S_in := ball (q z₀) δ ∩ ball 0 ρ` is convex, and `e.symm '' S_in ⊆ S_lt` meets `Ω₀`!
    let S_in : Set ℂ := ball (q z₀) δ ∩ ball (0 : ℂ) ρ
    have hSin_conn : IsPreconnected S_in :=
      ((convex_ball (q z₀) δ).inter (convex_ball (0 : ℂ) ρ)).isPreconnected
    have hImg_sub : e.symm '' S_in ⊆ S_lt := by
      rintro _ ⟨w, hw, rfl⟩
      have hwW := hδ_sub hw.1
      refine ⟨hwW.2.2, ?_⟩
      change ‖e (e.symm w)‖ < ρ
      rw [e.right_inv hwW.1]
      exact mem_ball_zero_iff.mp hw.2
    have hImg_conn : IsPreconnected (e.symm '' S_in) :=
      hSin_conn.image _ (e.continuousOn_symm.mono (inter_subset_left.trans (hδ_sub.trans inter_subset_left)))
    obtain ⟨y₁, hy₁_Oz, hy₁_Ω₀⟩ := _root_.mem_closure_iff.mp hu₀_cl O_z hOz_open hz₀_Oz
    have hy₁_img : y₁ ∈ e.symm '' S_in := by
      refine ⟨q y₁, ⟨hy₁_Oz.2, mem_ball_zero_iff.mpr (connectedComponentIn_subset S_lt z_star hy₁_Ω₀).2⟩, ?_⟩
      exact e.left_inv hy₁_Oz.1.1
    have hImg_sub_Ω₀ : e.symm '' S_in ⊆ Ω₀ := by
      have hceq : connectedComponentIn S_lt y₁ = Ω₀ := (connectedComponentIn_eq hy₁_Ω₀).symm
      exact hceq ▸ hImg_conn.subset_connectedComponentIn hy₁_img hImg_sub
    -- Since `z₀ ∈ range γ = frontier D`, `O_z` meets `D` at some `y₂ ∈ D`, and `y₂ ∈ e.symm '' S_in ⊆ Ω₀`!
    have hz₀_clD : z₀ ∈ closure D := frontier_subset_closure (hD_fr.symm ▸ mem_range_self u₀)
    obtain ⟨y₂, hy₂_Oz, hy₂_D⟩ := _root_.mem_closure_iff.mp hz₀_clD O_z hOz_open hz₀_Oz
    have hy₂_img : y₂ ∈ e.symm '' S_in := by
      refine ⟨q y₂, ⟨hy₂_Oz.2, mem_ball_zero_iff.mpr (hD_rado y₂ hy₂_D).1⟩, ?_⟩
      exact e.left_inv hy₂_Oz.1.1
    exact ⟨y₂, hImg_sub_Ω₀ hy₂_img, hy₂_D⟩
  -- `Ω₀` is disjoint from `frontier D = range γ` (since `‖q‖ = ρ` on `range γ` and `‖q‖ < ρ` on `Ω₀`),
  -- so `Ω₀ ⊆ D`, contradicting `hzs_vert`!
  have hΩ₀_sub_D : Ω₀ ⊆ D := by
    intro z hz
    by_contra hz_notD
    have hcov : Ω₀ ⊆ D ∪ (closure D)ᶜ := fun x hx => by
      by_cases hxD : x ∈ D
      · exact Or.inl hxD
      · refine Or.inr fun hcl => ?_
        have hxfr : x ∈ frontier D := ⟨hcl, by rwa [hD_open.interior_eq]⟩
        rw [hD_fr] at hxfr; obtain ⟨u, rfl⟩ := hxfr
        have hlt := (connectedComponentIn_subset S_lt z_star hx).2
        have heq : ‖q (γ u)‖ = ρ := by
          change ‖spatialGraphProjection 0 1 (Ψ (γ u))‖ = ρ
          rw [hγ_proj u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
            mem_sphere_zero_iff_norm.mp u.2, mul_one]
        linarith only [hlt, heq]
    have hz_notcl : z ∈ (closure D)ᶜ := (hcov hz).resolve_left hz_notD
    obtain ⟨y, hyΩ, hyD⟩ := hmeet
    obtain ⟨m, _, hm1, hm2⟩ := hΩ₀_conn D (closure D)ᶜ hD_open isClosed_closure.isOpen_compl hcov
      ⟨y, hyΩ, hyD⟩ ⟨z, hz, hz_notcl⟩
    exact hm2 (subset_closure hm1)
  exact hzs_vert (hD_rado z_star (hΩ₀_sub_D hzs_Ω₀)).2

/-! ### 5. Main Theorem 1: No closed graphical circle enclosing a vertical point in `U` -/

/-- **Radó circle obstruction**: a closed embedded minimal disk `U ⊆ M` containing a vertical-tangent
point `p* ∈ U` (`‖π (Y p*)‖ < ρ`) cannot contain a continuous non-vertical graphical circle
`γ : sphere 0 1 → U` over `sphere 0 ρ` meeting `closure (connectedComponentIn (U ∩ {‖π (Y ·)‖ < ρ}) p*)`. -/
theorem cm1_propIII11_no_closed_graph_circle_around_vertical
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U)
    (D : closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hD : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    {p_star : M} (hpsU : p_star ∈ U)
    (hps_vert : ¬ Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p_star).symm) ((chartAt ℂ p_star) p_star)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hps_lt : ‖spatialGraphProjection 0 1 (Y p_star)‖ < ρ)
    (hcl_sub : closure (connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star) ⊆ U)
    (hcl_comp : IsCompact (closure (connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star)))
    {γ : sphere (0 : ℂ) 1 → M} (hγ_cont : Continuous γ)
    (hγ_spec : ∀ u, γ u ∈ U ∧ spatialGraphProjection 0 1 (Y (γ u)) = (ρ : ℂ) * u.1 ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (γ u)).symm) ((chartAt ℂ (γ u)) (γ u))))
    {u₀ : sphere (0 : ℂ) 1}
    (hu₀_cl : γ u₀ ∈ closure (connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star)) :
    False := by
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  obtain ⟨T⟩ := cm1_propIII11_open_disk_homeomorph_complex hUopen D hD
  let W₀ : Set M := connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star
  let K : Set M := closure W₀ ∪ range γ
  have hK_comp : IsCompact K := hcl_comp.union (isCompact_range hγ_cont)
  have hK_sub : K ⊆ U := union_subset hcl_sub (by rintro _ ⟨u, rfl⟩; exact (hγ_spec u).1)
  obtain ⟨W, F, Ψ, _, hKW, hWV, hΨsm, _, _, hΨprop⟩ :=
    otherHalf_green_disk_conformal_chart embedded.injective regular minimal T hK_comp hK_sub
  have hΨ_mh : ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      coordinateMeanCurvature Ψ w = 0 ∧
      (Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) w) ↔
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (F.symm ⟨w, hw⟩).1).symm)
          ((chartAt ℂ (F.symm ⟨w, hw⟩).1) (F.symm ⟨w, hw⟩).1))) := fun w hw =>
    cm1_propIII11_green_chart_min_and_horiz regular minimal F hΨsm
      (fun z hz => ⟨(hΨprop z hz).1, (hΨprop z hz).2.1⟩) hw
  have hps_W : p_star ∈ (W : Set M) := hKW (Or.inl (subset_closure (mem_connectedComponentIn ⟨hpsU, hps_lt⟩)))
  let z_star : ℂ := (F ⟨p_star, hps_W⟩).1
  have hzs_ball : z_star ∈ ball (0 : ℂ) 1 := (F ⟨p_star, hps_W⟩).2
  have hFsymm_zs : (F.symm ⟨z_star, hzs_ball⟩).1 = p_star := by
    have : (⟨z_star, hzs_ball⟩ : ball (0 : ℂ) 1) = F ⟨p_star, hps_W⟩ := Subtype.ext rfl
    rw [this, F.symm_apply_apply]
  have hΨ_zs : Ψ z_star = Y p_star := by rw [(hΨprop z_star hzs_ball).1, hFsymm_zs]
  have hzs_vert : ¬ Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) z_star) := by
    rw [(hΨ_mh z_star hzs_ball).2, hFsymm_zs]; exact hps_vert
  let γ_c : sphere (0 : ℂ) 1 → ℂ := fun u => (F ⟨γ u, hKW (Or.inr (mem_range_self u))⟩).1
  have hγc_cont : Continuous γ_c :=
    continuous_subtype_val.comp (F.continuous.comp (hγ_cont.subtype_mk _))
  have hγc_ball : ∀ u, γ_c u ∈ ball (0 : ℂ) 1 := fun u => (F ⟨γ u, hKW (Or.inr (mem_range_self u))⟩).2
  have hFsymm_γ : ∀ u, (F.symm ⟨γ_c u, hγc_ball u⟩).1 = γ u := fun u => by
    have : (⟨γ_c u, hγc_ball u⟩ : ball (0 : ℂ) 1) = F ⟨γ u, hKW (Or.inr (mem_range_self u))⟩ := Subtype.ext rfl
    rw [this, F.symm_apply_apply]
  have hγc_proj : ∀ u, spatialGraphProjection 0 1 (Ψ (γ_c u)) = (ρ : ℂ) * u.1 := fun u => by
    rw [(hΨprop (γ_c u) (hγc_ball u)).1, hFsymm_γ u]; exact (hγ_spec u).2.1
  have hγc_reg : ∀ u, Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) (γ_c u)) := fun u => by
    rw [(hΨ_mh (γ_c u) (hγc_ball u)).2, hFsymm_γ u]; exact (hγ_spec u).2.2
  -- Show `γ_c u₀ ∈ closure Ω₀_c`.
  let S_lt : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ}
  let Ω₀_c : Set ℂ := connectedComponentIn S_lt z_star
  have hW₀_sub_W : W₀ ⊆ (W : Set M) := subset_closure.trans (subset_union_left.trans hKW)
  have himg_sub : (fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' W₀) ⊆ Ω₀_c := by
    have hpre_conn : IsPreconnected ((Subtype.val : W → M) ⁻¹' W₀) := by
      have hW_pre : (Subtype.val : W → M) '' ((Subtype.val : W → M) ⁻¹' W₀) = W₀ :=
        image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hW₀_sub_W)
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (hW_pre.symm ▸ isPreconnected_connectedComponentIn)
    have himg_conn : IsPreconnected ((fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' W₀)) :=
      hpre_conn.image _ (continuous_subtype_val.comp F.continuous).continuousOn
    refine himg_conn.subset_connectedComponentIn ⟨⟨p_star, hps_W⟩, mem_connectedComponentIn ⟨hpsU, hps_lt⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(F x).2, ?_⟩
    rw [(hΨprop (F x).1 (F x).2).1]
    have hEq : (F.symm ⟨(F x).1, (F x).2⟩).1 = x.1 := by
      have : (⟨(F x).1, (F x).2⟩ : ball (0 : ℂ) 1) = F x := Subtype.ext rfl
      rw [this, F.symm_apply_apply]
    rw [hEq]; exact (connectedComponentIn_subset _ _ hx).2
  have hu₀_cl_c : γ_c u₀ ∈ closure Ω₀_c := by
    rw [_root_.mem_closure_iff]
    intro O hO hγO
    let O_M : Set M := (Subtype.val : W → M) '' ((fun x : W => (F x).1) ⁻¹' O)
    have hOM_open : IsOpen O_M :=
      W.isOpen.isOpenMap_subtype_val _ (hO.preimage (continuous_subtype_val.comp F.continuous))
    have hγOM : γ u₀ ∈ O_M := ⟨⟨γ u₀, hKW (Or.inr (mem_range_self u₀))⟩, hγO, rfl⟩
    obtain ⟨m, hmOM, hmW₀⟩ := _root_.mem_closure_iff.mp hu₀_cl O_M hOM_open hγOM
    obtain ⟨x, hxO, rfl⟩ := hmOM
    exact ⟨(F x).1, hxO, himg_sub ⟨x, hmW₀, rfl⟩⟩
  exact cm1_propIII11_planar_no_circle_around_vertical hρ hΨsm
    (fun z hz => (hΨprop z hz).2.1) (fun z hz => (hΨ_mh z hz).1)
    hzs_ball (by rw [hΨ_zs]; exact hps_lt) hzs_vert hγc_cont hγc_ball hγc_proj hγc_reg hu₀_cl_c

/-! ### 6. Circle lifting on a compact non-vertical frontier and Main Theorem 2 -/

private lemma cm1_propIII11_circle_lip {ρ θ₀ : ℝ} (hρ : 0 ≤ ρ) (a b : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (((θ₀ + a : ℝ) : ℂ) * I) -
      (ρ : ℂ) * Complex.exp (((θ₀ + b : ℝ) : ℂ) * I)‖ ≤ ρ * |a - b| := by
  have h1 : (ρ : ℂ) * Complex.exp (((θ₀ + a : ℝ) : ℂ) * I) -
      (ρ : ℂ) * Complex.exp (((θ₀ + b : ℝ) : ℂ) * I) =
      (ρ : ℂ) * Complex.exp (((θ₀ + b : ℝ) : ℂ) * I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp : ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ ≤ |a - b| := by
    set x : ℝ := a - b
    have hsq : ‖Complex.exp ((x : ℂ) * I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hsc := Real.sin_sq_add_cos_sq x
      have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul' (x / 2)
        rw [show 2 * (x / 2) = x by ring] at this
        nlinarith only [this, Real.sin_sq_add_cos_sq (x / 2)]
      rw [mul_pow, sq_abs]
      nlinarith only [hsc, h2]
    have hnorm : ‖Complex.exp ((x : ℂ) * I) - 1‖ = 2 * |Real.sin (x / 2)| :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [hnorm]
    have hsin := Real.abs_sin_le_abs (x := x / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    linarith only [hsin]
  exact mul_le_mul_of_nonneg_left hexp hρ

/-- **Planar non-vertical frontier circle lift**: if `Ω₀` is a connected component of
`{z ∈ ball 0 1 | ‖π(Ψ z)‖ < ρ}` whose frontier `frontier Ω₀` is compact, nonempty, contained in
`ball 0 1`, lies on `{‖π(Ψ z)‖ = ρ}`, and is everywhere non-vertical, then `frontier Ω₀` contains
a continuous 1-valued graphical circle `γ : sphere 0 1 → frontier Ω₀` over `sphere 0 ρ`. -/
private theorem cm1_propIII11_planar_frontier_circle_lift
    {Ψ : ℂ → Fin 3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0 : ℂ) 1))
    (hΨinj : InjOn Ψ (ball (0 : ℂ) 1))
    {z_star : ℂ}
    (hF_comp : IsCompact (frontier (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star)))
    (hF_ne : (frontier (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star)).Nonempty)
    (hF_sub : frontier (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star) ⊆ ball (0 : ℂ) 1)
    (hF_norm : ∀ z ∈ frontier (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star),
      ‖spatialGraphProjection 0 1 (Ψ z)‖ = ρ)
    (hF_reg : ∀ z ∈ frontier (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star),
      Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) z)) :
    ∃ γ : sphere (0 : ℂ) 1 → ℂ, Continuous γ ∧
      (∀ u, γ u ∈ frontier (connectedComponentIn {z ∈ ball (0 : ℂ) 1 | ‖spatialGraphProjection 0 1 (Ψ z)‖ < ρ} z_star)) ∧
      (∀ u, spatialGraphProjection 0 1 (Ψ (γ u)) = (ρ : ℂ) * u.1) := by
  classical
  let q : ℂ → ℂ := spatialGraphProjection 0 1 ∘ Ψ
  let S_lt : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖q z‖ < ρ}
  let Ω₀ : Set ℂ := connectedComponentIn S_lt z_star
  let F_fr : Set ℂ := frontier Ω₀
  have hq_cont : ContinuousOn q (ball (0 : ℂ) 1) :=
    (spatialGraphProjection 0 1).continuous.comp_continuousOn hΨsm.continuousOn
  have hS_open : IsOpen S_lt := by
    have : S_lt = ball (0 : ℂ) 1 ∩ q ⁻¹' ball (0 : ℂ) ρ := by ext z; simp [S_lt]
    rw [this]; exact hq_cont.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hΩ₀_open : IsOpen Ω₀ := hS_open.connectedComponentIn
  -- Step 1: Local diffeomorphism at every `z ∈ F_fr` sending `ball (q z) δ ∩ sphere 0 ρ` into `F_fr`!
  have hloc : ∀ z ∈ F_fr, ∃ (δ : ℝ) (σ : ℂ → ℂ) (O : Set ℂ),
      0 < δ ∧ IsOpen O ∧ z ∈ O ∧ σ (q z) = z ∧
      ContinuousOn σ (ball (q z) δ) ∧
      (∀ w ∈ ball (q z) δ, q (σ w) = w ∧ σ w ∈ ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (q z) δ, ‖w‖ = ρ → σ w ∈ F_fr) ∧
      (∀ y ∈ O, q y ∈ ball (q z) (δ / 2) ∧ σ (q y) = y) := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hF_sub hz
    have hq_sm : ContDiffAt ℝ ∞ q z :=
      (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z (hΨsm.contDiffAt (isOpen_ball.mem_nhds hz_ball))
    have hq_inj := hF_reg z hz
    have hq_bij : Bijective (fderiv ℝ q z) :=
      ⟨hq_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ q z).toLinearMap)).mp hq_inj⟩
    let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ q z).toLinearMap hq_bij).toContinuousLinearEquiv
    have hq_strict : HasStrictFDerivAt q A.toContinuousLinearMap z := hq_sm.hasStrictFDerivAt (by simp)
    let e := hq_strict.toOpenPartialHomeomorph q
    have hz_e : z ∈ e.source := hq_strict.mem_toOpenPartialHomeomorph_source
    have hez : e z = q z := rfl
    let V_src : Set ℂ := e.source ∩ ball (0 : ℂ) 1
    have hV_open : IsOpen V_src := e.open_source.inter isOpen_ball
    let W_tgt : Set ℂ := e.target ∩ e.symm ⁻¹' V_src
    have hW_open : IsOpen W_tgt := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
    have hqz_W : q z ∈ W_tgt := ⟨hez ▸ e.map_source hz_e, by
      change e.symm (q z) ∈ V_src; rw [← hez, e.left_inv hz_e]; exact ⟨hz_e, hz_ball⟩⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hW_open _ hqz_W
    let δ : ℝ := min δ₁ ρ
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hρ
    have hδ_sub : ball (q z) δ ⊆ W_tgt := (ball_subset_ball (min_le_left _ _)).trans hδ₁_sub
    let O_full : Set ℂ := V_src ∩ e ⁻¹' ball (q z) δ
    have hOfull_open : IsOpen O_full := (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage hV_open isOpen_ball
    have hz_Ofull : z ∈ O_full := ⟨⟨hz_e, hz_ball⟩, by show e z ∈ ball (q z) δ; rw [hez]; exact mem_ball_self hδ_pos⟩
    let S_in : Set ℂ := ball (q z) δ ∩ ball (0 : ℂ) ρ
    have hImg_sub : e.symm '' S_in ⊆ S_lt := by
      rintro _ ⟨w, hw, rfl⟩
      have hwW := hδ_sub hw.1
      refine ⟨hwW.2.2, ?_⟩
      change ‖e (e.symm w)‖ < ρ; rw [e.right_inv hwW.1]; exact mem_ball_zero_iff.mp hw.2
    obtain ⟨y₁, hy₁_O, hy₁_Ω₀⟩ := _root_.mem_closure_iff.mp hz.1 O_full hOfull_open hz_Ofull
    have hy₁_img : y₁ ∈ e.symm '' S_in :=
      ⟨q y₁, ⟨hy₁_O.2, mem_ball_zero_iff.mpr (connectedComponentIn_subset S_lt z_star hy₁_Ω₀).2⟩,
        e.left_inv hy₁_O.1.1⟩
    have hImg_sub_Ω₀ : e.symm '' S_in ⊆ Ω₀ := by
      have hceq : connectedComponentIn S_lt y₁ = Ω₀ := (connectedComponentIn_eq hy₁_Ω₀).symm
      exact hceq ▸ (((convex_ball (q z) δ).inter (convex_ball (0 : ℂ) ρ)).isPreconnected.image _
        (e.continuousOn_symm.mono (inter_subset_left.trans (hδ_sub.trans inter_subset_left)))).subset_connectedComponentIn
        hy₁_img hImg_sub
    let O : Set ℂ := V_src ∩ e ⁻¹' ball (q z) (δ / 2)
    have hO_open : IsOpen O := (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage hV_open isOpen_ball
    refine ⟨δ, e.symm, O, hδ_pos, hO_open,
      ⟨⟨hz_e, hz_ball⟩, by show e z ∈ ball (q z) (δ / 2); rw [hez]; exact mem_ball_self (half_pos hδ_pos)⟩,
      by rw [← hez, e.left_inv hz_e],
      e.continuousOn_symm.mono (hδ_sub.trans inter_subset_left),
      fun w hw => ⟨e.right_inv (hδ_sub hw).1, (hδ_sub hw).2.2⟩,
      fun w hw hwn => ?_,
      fun y hy => ⟨hy.2, e.left_inv hy.1.1⟩⟩
    -- Prove `e.symm w ∈ F_fr = frontier Ω₀`!
    have hcl : e.symm w ∈ closure Ω₀ := by
      rw [_root_.mem_closure_iff]
      intro U' hU' hew
      have h1 : ContinuousAt (fun t : ℝ => t • w) 1 := continuousAt_id.smul continuousAt_const
      have hcont : ContinuousAt (fun t : ℝ => e.symm (t • w)) 1 := by
        have h2 : ContinuousAt e.symm ((1 : ℝ) • w) := by
          rw [one_smul]; exact e.symm.continuousAt (hδ_sub hw).1
        exact ContinuousAt.comp (g := e.symm) (f := fun t : ℝ => t • w) h2 h1
      have hnhd : (fun t : ℝ => e.symm (t • w)) ⁻¹' U' ∈ 𝓝 (1 : ℝ) :=
        hcont.preimage_mem_nhds (by simpa only [one_smul] using hU'.mem_nhds hew)
      have hball_nhd : (fun t : ℝ => t • w) ⁻¹' ball (q z) δ ∈ 𝓝 (1 : ℝ) :=
        h1.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa only [one_smul] using hw))
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhd hball_nhd)
      let t₀ : ℝ := 1 - min (ε / 2) (1 / 2)
      have ht₀_lt1 : t₀ < 1 := by dsimp only [t₀]; linarith [lt_min (half_pos hε_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
      have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith [min_le_right (ε / 2) (1 / 2)]
      have ht₀_ball : t₀ ∈ ball (1 : ℝ) ε := by
        rw [mem_ball, Real.dist_eq]; dsimp only [t₀]
        rw [show 1 - min (ε / 2) (1 / 2) - 1 = -min (ε / 2) (1 / 2) by ring, abs_neg,
          abs_of_pos (lt_min (half_pos hε_pos) (by norm_num : (0 : ℝ) < 1 / 2))]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
      have ht₀_in := hε_sub ht₀_ball
      have ht₀_Sin : t₀ • w ∈ S_in := ⟨ht₀_in.2, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht₀_pos.le, hwn]
        nlinarith only [ht₀_lt1, hρ]⟩
      exact ⟨e.symm (t₀ • w), ht₀_in.1, hImg_sub_Ω₀ ⟨t₀ • w, ht₀_Sin, rfl⟩⟩
    refine ⟨hcl, fun hint => ?_⟩
    rw [hΩ₀_open.interior_eq] at hint
    have hlt := (connectedComponentIn_subset S_lt z_star hint).2
    have hqeq : q (e.symm w) = w := e.right_inv (hδ_sub hw).1
    rw [hqeq, hwn] at hlt
    exact lt_irrefl ρ hlt
  -- Step 2: Uniform lifting radius `δ₀ > 0` across compact `F_fr`.
  choose! δ_loc σ_loc O_loc hloc_spec using hloc
  let O_cov : ℂ → Set ℂ := fun z => if z ∈ F_fr then O_loc z else ∅
  obtain ⟨F_fin, hF_cov⟩ := hF_comp.elim_finite_subcover O_cov
    (fun z => by dsimp only [O_cov]; split_ifs with hz; exact (hloc_spec z hz).2.1; exact isOpen_empty)
    (fun z hz => mem_iUnion.mpr ⟨z, by
      have hz' : z ∈ F_fr := hz
      dsimp only [O_cov]; simp only [hz', ↓reduceIte]; exact (hloc_spec z hz').2.2.1⟩)
  -- Restrict `F_fin` to points in `F_fr`.
  let F_good : Finset ℂ := F_fin.filter (fun z => z ∈ F_fr)
  have hF_good_cov : ∀ z ∈ F_fr, ∃ x ∈ F_good, z ∈ O_loc x := fun z hz => by
    obtain ⟨x, hxF, hxO⟩ := mem_iUnion₂.mp (hF_cov hz)
    dsimp only [O_cov] at hxO
    split_ifs at hxO with hxf
    · exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxf⟩, hxO⟩
    · exact absurd hxO (notMem_empty z)
  obtain ⟨z_init, hz_init⟩ := hF_ne
  have hFgood_ne : F_good.Nonempty := by
    obtain ⟨x, hx, _⟩ := hF_good_cov z_init hz_init; exact ⟨x, hx⟩
  let δ₀ : ℝ := (F_good.image fun x => δ_loc x / 2).min' (hFgood_ne.image _)
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨x, hxG, hxEq⟩ := Finset.mem_image.mp (Finset.min'_mem (F_good.image fun x => δ_loc x / 2) (hFgood_ne.image _))
    dsimp only [δ₀]; rw [← hxEq]
    exact half_pos (hloc_spec x (Finset.mem_filter.mp hxG).2).1
  -- Deterministic local section `σ_u z` for every `z ∈ F_fr` on `ball (q z) δ₀`.
  have hunif : ∀ z ∈ F_fr, ∃ σ : ℂ → ℂ,
      σ (q z) = z ∧ ContinuousOn σ (ball (q z) δ₀) ∧
      (∀ w ∈ ball (q z) δ₀, q (σ w) = w ∧ σ w ∈ ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (q z) δ₀, ‖w‖ = ρ → σ w ∈ F_fr) := by
    intro z hz
    obtain ⟨x, hxG, hzx⟩ := hF_good_cov z hz
    have hxf : x ∈ F_fr := (Finset.mem_filter.mp hxG).2
    have hsp := hloc_spec x hxf
    have hδ₀_le : δ₀ ≤ δ_loc x / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxG, rfl⟩)
    have hsub : ball (q z) δ₀ ⊆ ball (q x) (δ_loc x) := fun w hw => by
      have h1 : dist (q z) (q x) < δ_loc x / 2 := (hsp.2.2.2.2.2.2.2 z hzx).1
      rw [mem_ball] at hw ⊢
      exact (dist_triangle w (q z) (q x)).trans_lt (by linarith only [hw, h1, hδ₀_le])
    exact ⟨σ_loc x, (hsp.2.2.2.2.2.2.2 z hzx).2, hsp.2.2.2.2.1.mono hsub,
      fun w hw => hsp.2.2.2.2.2.1 w (hsub hw), fun w hw hwn => hsp.2.2.2.2.2.2.1 w (hsub hw) hwn⟩
  let σ_u : ℂ → ℂ → ℂ := fun z => if hz : z ∈ F_fr then Classical.choose (hunif z hz) else fun _ => z_init
  have hσu_spec : ∀ z (hz : z ∈ F_fr),
      σ_u z (q z) = z ∧ ContinuousOn (σ_u z) (ball (q z) δ₀) ∧
      (∀ w ∈ ball (q z) δ₀, q (σ_u z w) = w ∧ σ_u z w ∈ ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (q z) δ₀, ‖w‖ = ρ → σ_u z w ∈ F_fr) := fun z hz => by
    simpa only [σ_u, dite_eq_left hz] using Classical.choose_spec (hunif z hz)
  -- Step 3: Discrete recursion `pt : ℕ → ℂ` and continuous lift `γ_ray : ℝ → ℂ` along `sphere 0 ρ`!
  let M_step : ℕ := Nat.ceil (4 * Real.pi * ρ / δ₀) + 1
  have hM_pos : 0 < M_step := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M_step : ℝ) := by exact_mod_cast hM_pos
  let Δ : ℝ := 2 * Real.pi / (M_step : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hρΔ_lt : ρ * Δ < δ₀ := by
    have hceil : 4 * Real.pi * ρ / δ₀ < (M_step : ℝ) := by
      have := Nat.le_ceil (4 * Real.pi * ρ / δ₀)
      dsimp only [M_step]; push_cast; linarith
    have h1 := (div_lt_iff₀ hδ₀_pos).mp hceil
    dsimp only [Δ]; rw [mul_div_assoc', div_lt_iff₀ hM_real]; nlinarith only [h1, hδ₀_pos, Real.pi_pos, hρ]
  let θ₀ : ℝ := Complex.arg (q z_init)
  let c : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp (((θ₀ + θ : ℝ) : ℂ) * I)
  have hc_norm : ∀ θ : ℝ, ‖c θ‖ = ρ := fun θ => by
    dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc_zero : c 0 = q z_init := by
    dsimp only [c, θ₀]; rw [add_zero, ← hF_norm z_init hz_init]; exact Complex.norm_mul_exp_arg_mul_I (q z_init)
  have hc_per : ∀ (θ : ℝ) (k : ℕ), c (θ + 2 * Real.pi * (k : ℝ)) = c θ := fun θ k => by
    dsimp only [c]; congr 1
    rw [show (((θ₀ + (θ + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * I) =
        (((θ₀ + θ : ℝ) : ℂ) * I) + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hc_cont : Continuous c := by
    dsimp only [c]; fun_prop
  let pt : ℕ → ℂ := Nat.rec z_init (fun n prev => σ_u prev (c (((n + 1 : ℕ) : ℝ) * Δ)))
  have hpt_spec : ∀ n : ℕ, pt n ∈ F_fr ∧ q (pt n) = c ((n : ℝ) * Δ) := by
    intro n; induction n with
    | zero => simpa [pt] using ⟨hz_init, hc_zero.symm⟩
    | succ n ih =>
      have hball : c (((n + 1 : ℕ) : ℝ) * Δ) ∈ ball (q (pt n)) δ₀ := by
        rw [mem_ball, dist_eq_norm, ih.2]
        have hlip := cm1_propIII11_circle_lip (θ₀ := θ₀) hρ.le (((n + 1 : ℕ) : ℝ) * Δ) ((n : ℝ) * Δ)
        have hsub : ((n + 1 : ℕ) : ℝ) * Δ - (n : ℝ) * Δ = Δ := by push_cast; ring
        rw [hsub, abs_of_pos hΔ_pos] at hlip
        exact hlip.trans_lt hρΔ_lt
      exact ⟨(hσu_spec (pt n) ih.1).2.2.2 _ hball (hc_norm _), (hσu_spec (pt n) ih.1).2.2.1 _ hball |>.1⟩
  have hpt_shift : ∀ a b : ℕ, pt (a * M_step) = pt (b * M_step) →
      ∀ j : ℕ, pt (a * M_step + j) = pt (b * M_step + j) := by
    intro a b hab j; induction j with
    | zero => simpa using hab
    | succ j ih =>
      show σ_u (pt (a * M_step + j)) (c (((a * M_step + j + 1 : ℕ) : ℝ) * Δ)) =
           σ_u (pt (b * M_step + j)) (c (((b * M_step + j + 1 : ℕ) : ℝ) * Δ))
      have hc_a : c (((a * M_step + j + 1 : ℕ) : ℝ) * Δ) = c (((j + 1 : ℕ) : ℝ) * Δ) := by
        have heq : ((a * M_step + j + 1 : ℕ) : ℝ) * Δ = ((j + 1 : ℕ) : ℝ) * Δ + 2 * Real.pi * (a : ℝ) := by
          dsimp only [Δ]; push_cast; field_simp [hM_real.ne']; ring
        rw [heq, hc_per]
      have hc_b : c (((b * M_step + j + 1 : ℕ) : ℝ) * Δ) = c (((j + 1 : ℕ) : ℝ) * Δ) := by
        have heq : ((b * M_step + j + 1 : ℕ) : ℝ) * Δ = ((j + 1 : ℕ) : ℝ) * Δ + 2 * Real.pi * (b : ℝ) := by
          dsimp only [Δ]; push_cast; field_simp [hM_real.ne']; ring
        rw [heq, hc_per]
      rw [ih, hc_a, hc_b]
  -- Define continuous ray lift `γ_ray θ := σ_u (pt ⌊θ / Δ⌋₊) (c θ)` on `[0, ∞)`!
  let γ_ray : ℝ → ℂ := fun θ => σ_u (pt (Nat.floor (θ / Δ))) (c θ)
  have hγ_piece : ∀ (n : ℕ) {θ : ℝ}, (n : ℝ) * Δ ≤ θ → θ ≤ ((n + 1 : ℕ) : ℝ) * Δ →
      γ_ray θ = σ_u (pt n) (c θ) ∧ c θ ∈ ball (q (pt n)) δ₀ := by
    intro n θ hlo hhi
    have hball : c θ ∈ ball (q (pt n)) δ₀ := by
      rw [mem_ball, dist_eq_norm, (hpt_spec n).2]
      have hlip := cm1_propIII11_circle_lip (θ₀ := θ₀) hρ.le θ ((n : ℝ) * Δ)
      have habs : |θ - (n : ℝ) * Δ| ≤ Δ := by
        rw [abs_of_nonneg (by linarith only [hlo])]; push_cast at hhi; linarith only [hhi]
      exact (hlip.trans (mul_le_mul_of_nonneg_left habs hρ.le)).trans_lt hρΔ_lt
    refine ⟨?_, hball⟩
    rcases hhi.lt_or_eq with hlt | rfl
    · have hθ_nn : 0 ≤ θ := le_trans (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le) hlo
      have hfl : Nat.floor (θ / Δ) = n :=
        (Nat.floor_eq_iff (div_nonneg hθ_nn hΔ_pos.le)).mpr
          ⟨(le_div_iff₀ hΔ_pos).mpr hlo, (div_lt_iff₀ hΔ_pos).mpr (by push_cast at hlt ⊢; exact hlt)⟩
      dsimp only [γ_ray]; rw [hfl]
    · have hdiv : ((n + 1 : ℕ) : ℝ) * Δ / Δ = ((n + 1 : ℕ) : ℝ) := mul_div_cancel_right₀ _ hΔ_pos.ne'
      have hfl : Nat.floor (((n + 1 : ℕ) : ℝ) * Δ / Δ) = n + 1 := by rw [hdiv]; exact Nat.floor_natCast _
      have h1 : σ_u (pt (n + 1)) (c (((n + 1 : ℕ) : ℝ) * Δ)) = pt (n + 1) := by
        rw [← (hpt_spec (n + 1)).2]
        exact (hσu_spec (pt (n + 1)) (hpt_spec (n + 1)).1).1
      dsimp only [γ_ray]; rw [hfl, h1]
  have hγ_props : ∀ θ : ℝ, 0 ≤ θ → γ_ray θ ∈ F_fr ∧ q (γ_ray θ) = c θ := fun θ hθ => by
    let n := Nat.floor (θ / Δ)
    have hlo : (n : ℝ) * Δ ≤ θ := (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hθ hΔ_pos.le))
    have hhi : θ ≤ ((n + 1 : ℕ) : ℝ) * Δ := by
      have := (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (θ / Δ))
      push_cast; linarith
    obtain ⟨hEq, hball⟩ := hγ_piece n hlo hhi
    rw [hEq]
    exact ⟨(hσu_spec (pt n) (hpt_spec n).1).2.2.2 _ hball (hc_norm θ),
      (hσu_spec (pt n) (hpt_spec n).1).2.2.1 _ hball |>.1⟩
  have hγ_cont : ∀ m : ℕ, ContinuousOn γ_ray (Icc (0 : ℝ) ((m : ℝ) * Δ)) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hpiece : ContinuousOn γ_ray (Icc ((m : ℝ) * Δ) (((m + 1 : ℕ) : ℝ) * Δ)) := by
        have h1 : ContinuousOn (fun θ => σ_u (pt m) (c θ)) (Icc ((m : ℝ) * Δ) (((m + 1 : ℕ) : ℝ) * Δ)) :=
          (hσu_spec (pt m) (hpt_spec m).1).2.1.comp hc_cont.continuousOn fun θ hθ => (hγ_piece m hθ.1 hθ.2).2
        exact h1.congr fun θ hθ => (hγ_piece m hθ.1 hθ.2).1
      have hunion : Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * Δ) =
          Icc (0 : ℝ) ((m : ℝ) * Δ) ∪ Icc ((m : ℝ) * Δ) (((m + 1 : ℕ) : ℝ) * Δ) :=
        (Icc_union_Icc_eq_Icc (mul_nonneg (Nat.cast_nonneg m) hΔ_pos.le)
          (mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ_pos.le)).symm
      rw [hunion]; exact ih.union_of_isClosed hpiece isClosed_Icc isClosed_Icc
  -- Step 4: Fiber finiteness → periodic orbit `pt (a * M_step + k * M_step) = pt (a * M_step)` with minimal `k ≥ 1`!
  have hfib_fin : Set.Finite {z ∈ F_fr | q z = q z_init} := by
    let Fib : Set ℂ := {z ∈ F_fr | q z = q z_init}
    -- Every `x ∈ F_good` has `O_loc x ∩ Fib` a subsingleton (since `σ_loc x (q y) = y` on `O_loc x`)!
    have hsub : Fib ⊆ ⋃ x ∈ F_good, (O_loc x ∩ Fib) := fun z hz => by
      obtain ⟨x, hxG, hzx⟩ := hF_good_cov z hz.1
      exact mem_iUnion₂.mpr ⟨x, hxG, hzx, hz⟩
    refine (F_good.finite_toSet.biUnion fun x hxG => ?_).subset hsub
    refine Set.Subsingleton.finite fun y₁ hy₁ y₂ hy₂ => ?_
    have hsp := hloc_spec x (Finset.mem_filter.mp hxG).2
    have h1 := (hsp.2.2.2.2.2.2.2 y₁ hy₁.1).2
    have h2 := (hsp.2.2.2.2.2.2.2 y₂ hy₂.1).2
    rw [hy₁.2.2] at h1; rw [hy₂.2.2] at h2
    exact h1.symm.trans h2
  have hptM_mem : ∀ n : ℕ, pt (n * M_step) ∈ {z ∈ F_fr | q z = q z_init} := fun n => by
    refine ⟨(hpt_spec (n * M_step)).1, ?_⟩
    rw [(hpt_spec (n * M_step)).2]
    have heq : ((n * M_step : ℕ) : ℝ) * Δ = 0 + 2 * Real.pi * (n : ℝ) := by
      dsimp only [Δ]; push_cast; field_simp [hM_real.ne']; ring
    rw [heq, hc_per, hc_zero]
  let instFinFib : Finite {z ∈ F_fr | q z = q z_init} := hfib_fin.to_subtype
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨pt (n * M_step), hptM_mem n⟩ : {z ∈ F_fr | q z = q z_init}))
  have hab_pt : pt (a * M_step) = pt (b * M_step) := congrArg Subtype.val hab_eq
  -- Ensure `a < b` by swapping if necessary.
  obtain ⟨a₀, k_ex, hk_pos, hak_eq⟩ : ∃ a₀ k : ℕ, 0 < k ∧ pt (a₀ * M_step + k * M_step) = pt (a₀ * M_step) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b - a, Nat.sub_pos_of_lt hlt, by
        rw [← add_mul, Nat.add_sub_cancel' hlt.le]; exact hab_pt.symm⟩
    · exact ⟨b, a - b, Nat.sub_pos_of_lt hgt, by
        rw [← add_mul, Nat.add_sub_cancel' hgt.le]; exact hab_pt⟩
  have hex_min : ∃ k : ℕ, (0 < k ∧ pt (a₀ * M_step + k * M_step) = pt (a₀ * M_step)) ∧
      ∀ m : ℕ, 0 < m → m < k → pt (a₀ * M_step + m * M_step) ≠ pt (a₀ * M_step) := by
    suffices ∀ n₀ : ℕ, 0 < n₀ → pt (a₀ * M_step + n₀ * M_step) = pt (a₀ * M_step) →
        ∃ k : ℕ, (0 < k ∧ pt (a₀ * M_step + k * M_step) = pt (a₀ * M_step)) ∧
          ∀ m : ℕ, 0 < m → m < k → pt (a₀ * M_step + m * M_step) ≠ pt (a₀ * M_step) from
      this k_ex hk_pos hak_eq
    intro n₀
    induction n₀ using Nat.strong_induction_on with
    | h n₀ ih =>
      intro hn hEq
      rcases Classical.em (∀ m : ℕ, 0 < m → m < n₀ → pt (a₀ * M_step + m * M_step) ≠ pt (a₀ * M_step)) with hmin | hmin
      · exact ⟨n₀, ⟨hn, hEq⟩, hmin⟩
      · push Not at hmin
        obtain ⟨m, hm1, hm2, hmEq⟩ := hmin
        exact ih m hm2 hm1 hmEq
  obtain ⟨k, hk_spec, hk_min⟩ := hex_min
  -- Define shifted periodic curve `γ_per θ := γ_ray (2π a₀ + θ)` for `θ ≥ 0`!
  let γ_per : ℝ → ℂ := fun θ => γ_ray (2 * Real.pi * (a₀ : ℝ) + θ)
  have h2pi_M : ∀ m : ℕ, 2 * Real.pi * (m : ℝ) = ((m * M_step : ℕ) : ℝ) * Δ := fun m => by
    dsimp only [Δ]; push_cast; field_simp [hM_real.ne']
  have hγper_props : ∀ θ : ℝ, 0 ≤ θ → γ_per θ ∈ F_fr ∧ q (γ_per θ) = c θ := fun θ hθ => by
    have hnn : 0 ≤ 2 * Real.pi * (a₀ : ℝ) + θ :=
      add_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg a₀)) hθ
    obtain ⟨h1, h2⟩ := hγ_props _ hnn
    refine ⟨h1, ?_⟩
    rw [h2, add_comm]; exact hc_per θ a₀
  have hγper_cont : ∀ m : ℕ, ContinuousOn γ_per (Icc (0 : ℝ) (2 * Real.pi * (m : ℝ))) := fun m => by
    have hsub : MapsTo (fun θ : ℝ => 2 * Real.pi * (a₀ : ℝ) + θ) (Icc 0 (2 * Real.pi * (m : ℝ)))
        (Icc 0 ((((a₀ + m) * M_step : ℕ) : ℝ) * Δ)) := fun θ hθ => by
      refine ⟨add_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg a₀)) hθ.1, ?_⟩
      rw [← h2pi_M (a₀ + m)]; push_cast; linarith only [hθ.2]
    exact (hγ_cont ((a₀ + m) * M_step)).comp (continuous_const.add continuous_id).continuousOn hsub
  have hγper_at_mult : ∀ m : ℕ, γ_per (2 * Real.pi * (m : ℝ)) = pt ((a₀ + m) * M_step) := fun m => by
    dsimp only [γ_per]
    have harg : 2 * Real.pi * (a₀ : ℝ) + 2 * Real.pi * (m : ℝ) = (((a₀ + m) * M_step : ℕ) : ℝ) * Δ := by
      rw [← h2pi_M (a₀ + m)]; push_cast; ring
    rw [harg]
    have hEq := (hγ_piece ((a₀ + m) * M_step) le_rfl (mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ_pos.le)).1
    rw [hEq, ← (hpt_spec ((a₀ + m) * M_step)).2, (hσu_spec _ (hpt_spec _).1).1]
  have hγper_per : ∀ θ : ℝ, 0 ≤ θ → γ_per (θ + 2 * Real.pi * (k : ℝ)) = γ_per θ := fun θ hθ => by
    dsimp only [γ_per]
    let n := Nat.floor ((2 * Real.pi * (a₀ : ℝ) + θ) / Δ)
    have hnn : 0 ≤ 2 * Real.pi * (a₀ : ℝ) + θ := by positivity
    have hlo : (n : ℝ) * Δ ≤ 2 * Real.pi * (a₀ : ℝ) + θ := (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hnn hΔ_pos.le))
    have hhi : 2 * Real.pi * (a₀ : ℝ) + θ ≤ ((n + 1 : ℕ) : ℝ) * Δ := by
      have := (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one ((2 * Real.pi * (a₀ : ℝ) + θ) / Δ))
      push_cast; linarith
    have haM_le : a₀ * M_step ≤ n := by
      have h1 : (a₀ * M_step : ℕ) ≤ (2 * Real.pi * (a₀ : ℝ) + θ) / Δ := by
        rw [le_div_iff₀ hΔ_pos, ← h2pi_M a₀]; linarith only [hθ]
      exact Nat.le_floor h1
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le haM_le
    have hpt_eq : pt (n + k * M_step) = pt n := by
      rw [hj, show a₀ * M_step + j + k * M_step = (a₀ + k) * M_step + j by ring]
      exact (hpt_shift (a₀ + k) a₀ (by rw [add_mul]; exact hk_spec.2) j)
    have harg_eq : 2 * Real.pi * (a₀ : ℝ) + (θ + 2 * Real.pi * (k : ℝ)) =
        (2 * Real.pi * (a₀ : ℝ) + θ) + ((k * M_step : ℕ) : ℝ) * Δ := by
      rw [← h2pi_M k]; ring
    have hlo' : ((n + k * M_step : ℕ) : ℝ) * Δ ≤ 2 * Real.pi * (a₀ : ℝ) + (θ + 2 * Real.pi * (k : ℝ)) := by
      rw [harg_eq]; push_cast; linarith only [hlo]
    have hhi' : 2 * Real.pi * (a₀ : ℝ) + (θ + 2 * Real.pi * (k : ℝ)) ≤ (((n + k * M_step) + 1 : ℕ) : ℝ) * Δ := by
      rw [harg_eq]; push_cast at hhi ⊢; linarith only [hhi]
    have h1 := (hγ_piece n hlo hhi).1
    have h2 := (hγ_piece (n + k * M_step) hlo' hhi').1
    rw [h1, h2, hpt_eq]
    have hc_eq : c (2 * Real.pi * (a₀ : ℝ) + (θ + 2 * Real.pi * (k : ℝ))) = c (2 * Real.pi * (a₀ : ℝ) + θ) := by
      rw [show 2 * Real.pi * (a₀ : ℝ) + (θ + 2 * Real.pi * (k : ℝ)) =
          (2 * Real.pi * (a₀ : ℝ) + θ) + 2 * Real.pi * (k : ℝ) by ring, hc_per]
    rw [hc_eq]
  -- Step 5: Distinct sheets for `i < j < k` → height-order preservation forces `k = 1`!
  have hsheets_ne : ∀ (i j : ℕ), i < j → j < k → ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      γ_per (θ + 2 * Real.pi * (i : ℝ)) ≠ γ_per (θ + 2 * Real.pi * (j : ℝ)) := by
    intro i j hij hjk
    have h0_ne : γ_per (0 + 2 * Real.pi * (i : ℝ)) ≠ γ_per (0 + 2 * Real.pi * (j : ℝ)) := by
      rw [zero_add, zero_add, hγper_at_mult i, hγper_at_mult j]
      intro hEq
      have hsh := hpt_shift (a₀ + i) (a₀ + j) hEq ((k - i) * M_step)
      have hL : (a₀ + i) * M_step + (k - i) * M_step = a₀ * M_step + k * M_step := by
        have : i ≤ k := hij.le.trans hjk.le
        rw [← add_mul, ← add_mul, show a₀ + i + (k - i) = a₀ + k by omega]
      have hR : (a₀ + j) * M_step + (k - i) * M_step = (a₀ + k) * M_step + (j - i) * M_step := by
        have : i ≤ k := hij.le.trans hjk.le
        rw [← add_mul, ← add_mul, show a₀ + j + (k - i) = a₀ + k + (j - i) by omega]
      rw [hL, hk_spec.2, hR] at hsh
      have hsh2 := hpt_shift (a₀ + k) a₀ (by rw [add_mul]; exact hk_spec.2) ((j - i) * M_step)
      rw [hsh2] at hsh
      exact hk_min (j - i) (Nat.sub_pos_of_lt hij) (by omega) hsh.symm
    let f₁ : ℝ → ℂ := fun θ => γ_per (θ + 2 * Real.pi * (i : ℝ))
    let f₂ : ℝ → ℂ := fun θ => γ_per (θ + 2 * Real.pi * (j : ℝ))
    have hf₁_cont : ContinuousOn f₁ (Icc 0 (2 * Real.pi)) :=
      (hγper_cont (i + 1)).comp (continuous_id.add continuous_const).continuousOn fun θ hθ =>
        ⟨add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg i)), by push_cast; linarith only [hθ.2]⟩
    have hf₂_cont : ContinuousOn f₂ (Icc 0 (2 * Real.pi)) :=
      (hγper_cont (j + 1)).comp (continuous_id.add continuous_const).continuousOn fun θ hθ =>
        ⟨add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg j)), by push_cast; linarith only [hθ.2]⟩
    -- `{θ ∈ [0, 2π] | f₁ θ = f₂ θ}` is clopen in `[0, 2π]` and misses `0`, hence empty!
    let A : Set ℝ := {θ ∈ Icc (0 : ℝ) (2 * Real.pi) | f₁ θ = f₂ θ}
    let B : Set ℝ := {θ ∈ Icc (0 : ℝ) (2 * Real.pi) | f₁ θ ≠ f₂ θ}
    have hA_open_in : ∃ U_A : Set ℝ, IsOpen U_A ∧ Icc (0 : ℝ) (2 * Real.pi) ∩ U_A = A := by
      have hopen : ∀ θ ∈ A, ∃ δ > 0, ∀ θ' ∈ Icc (0 : ℝ) (2 * Real.pi), |θ' - θ| < δ → f₁ θ' = f₂ θ' := by
        intro θ ⟨hθ, hEq⟩
        have hzF : f₁ θ ∈ F_fr := (hγper_props _ (add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg i)))).1
        obtain ⟨x, hxG, hzx⟩ := hF_good_cov (f₁ θ) hzF
        have hxf : x ∈ F_fr := (Finset.mem_filter.mp hxG).2
        have hO_open : IsOpen (O_loc x) := (hloc_spec x hxf).2.1
        have h1_nhd : f₁ ⁻¹' O_loc x ∈ 𝓝[Icc 0 (2 * Real.pi)] θ :=
          (hf₁_cont θ hθ).preimage_mem_nhdsWithin (hO_open.mem_nhds hzx)
        have h2_nhd : f₂ ⁻¹' O_loc x ∈ 𝓝[Icc 0 (2 * Real.pi)] θ :=
          (hf₂_cont θ hθ).preimage_mem_nhdsWithin (hO_open.mem_nhds (hEq ▸ hzx))
        obtain ⟨V', hV'_nhd, hV'_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (Filter.inter_mem h1_nhd h2_nhd)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV'_nhd
        refine ⟨δ, hδ, fun θ' hθ' hdist => ?_⟩
        have hmem := hV'_sub ⟨hδ_sub (by simpa [mem_ball, Real.dist_eq] using hdist), hθ'⟩
        have hq1 : q (f₁ θ') = c θ' := by
          rw [(hγper_props _ (add_nonneg hθ'.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg i)))).2, hc_per]
        have hq2 : q (f₂ θ') = c θ' := by
          rw [(hγper_props _ (add_nonneg hθ'.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg j)))).2, hc_per]
        have hL := ((hloc_spec x hxf).2.2.2.2.2.2.2 (f₁ θ') hmem.1).2
        have hR := ((hloc_spec x hxf).2.2.2.2.2.2.2 (f₂ θ') hmem.2).2
        rw [hq1] at hL; rw [hq2] at hR; exact hL.symm.trans hR
      choose! δ_a hδ_a using hopen
      refine ⟨⋃ θ ∈ A, ball θ (δ_a θ), isOpen_biUnion fun _ _ => isOpen_ball, ?_⟩
      ext θ; constructor
      · rintro ⟨hθ, hU⟩
        obtain ⟨θ₁, hθ₁A, hdist⟩ := mem_iUnion₂.mp hU
        exact ⟨hθ, (hδ_a θ₁ hθ₁A).2 θ hθ (by simpa [mem_ball, Real.dist_eq] using hdist)⟩
      · intro hθA; exact ⟨hθA.1, mem_iUnion₂.mpr ⟨θ, hθA, mem_ball_self (hδ_a θ hθA).1⟩⟩
    have hB_open_in : ∃ U_B : Set ℝ, IsOpen U_B ∧ Icc (0 : ℝ) (2 * Real.pi) ∩ U_B = B := by
      have hopen : ∀ θ ∈ B, ∃ δ > 0, ∀ θ' ∈ Icc (0 : ℝ) (2 * Real.pi), |θ' - θ| < δ → f₁ θ' ≠ f₂ θ' := by
        intro θ ⟨hθ, hne⟩
        obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, hdisj⟩ := t2_separation hne
        have h1_nhd := (hf₁_cont θ hθ).preimage_mem_nhdsWithin (hO₁.mem_nhds h1)
        have h2_nhd := (hf₂_cont θ hθ).preimage_mem_nhdsWithin (hO₂.mem_nhds h2)
        obtain ⟨V', hV'_nhd, hV'_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (Filter.inter_mem h1_nhd h2_nhd)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV'_nhd
        refine ⟨δ, hδ, fun θ' hθ' hdist hEq => ?_⟩
        have hmem := hV'_sub ⟨hδ_sub (by simpa [mem_ball, Real.dist_eq] using hdist), hθ'⟩
        exact Set.disjoint_left.mp hdisj hmem.1 (hEq ▸ hmem.2)
      choose! δ_b hδ_b using hopen
      refine ⟨⋃ θ ∈ B, ball θ (δ_b θ), isOpen_biUnion fun _ _ => isOpen_ball, ?_⟩
      ext θ; constructor
      · rintro ⟨hθ, hU⟩
        obtain ⟨θ₁, hθ₁B, hdist⟩ := mem_iUnion₂.mp hU
        exact ⟨hθ, (hδ_b θ₁ hθ₁B).2 θ hθ (by simpa [mem_ball, Real.dist_eq] using hdist)⟩
      · intro hθB; exact ⟨hθB.1, mem_iUnion₂.mpr ⟨θ, hθB, mem_ball_self (hδ_b θ hθB).1⟩⟩
    obtain ⟨U_A, hUA_open, hUA_eq⟩ := hA_open_in
    obtain ⟨U_B, hUB_open, hUB_eq⟩ := hB_open_in
    intro θ hθ hEq
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
    have hcov : Icc (0 : ℝ) (2 * Real.pi) ⊆ U_A ∪ U_B := fun t ht => by
      by_cases h : f₁ t = f₂ t
      · exact Or.inl (hUA_eq.symm.subset ⟨ht, h⟩).2
      · exact Or.inr (hUB_eq.symm.subset ⟨ht, h⟩).2
    obtain ⟨t, htI, htA, htB⟩ := isPreconnected_Icc U_A U_B hUA_open hUB_open hcov
      ⟨θ, hθ, (hUA_eq.symm.subset ⟨hθ, hEq⟩).2⟩ ⟨0, h0_mem, (hUB_eq.symm.subset ⟨h0_mem, h0_ne⟩).2⟩
    exact ((hUB_eq.subset ⟨htI, htB⟩).2) ((hUA_eq.subset ⟨htI, htA⟩).2)
  have hk_eq_one : k = 1 := by
    by_contra hk_ne1
    have hk_ge2 : 2 ≤ k := by have := hk_spec.1; omega
    let h : Fin k → ℝ → ℝ := fun j θ => Ψ (γ_per (θ + 2 * Real.pi * (j.1 : ℝ))) 2
    have hh_cont : ∀ j : Fin k, ContinuousOn (h j) (Icc 0 (2 * Real.pi)) := fun j =>
      ((continuous_apply 2).comp_continuousOn hΨsm.continuousOn).comp
        ((hγper_cont (j.1 + 1)).comp (continuous_id.add continuous_const).continuousOn
          fun θ hθ => ⟨add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg j.1)), by push_cast; linarith only [hθ.2]⟩)
        fun θ hθ => hF_sub (hγper_props _ (add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg j.1)))).1
    have hh_ne : ∀ (i j : Fin k), i ≠ j → ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), h i θ ≠ h j θ := by
      intro i j hij θ hθ hEq
      have hq_i : q (γ_per (θ + 2 * Real.pi * (i.1 : ℝ))) = c θ := by
        rw [(hγper_props _ (add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg i.1)))).2, hc_per]
      have hq_j : q (γ_per (θ + 2 * Real.pi * (j.1 : ℝ))) = c θ := by
        rw [(hγper_props _ (add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg j.1)))).2, hc_per]
      have hΨ_eq : Ψ (γ_per (θ + 2 * Real.pi * (i.1 : ℝ))) = Ψ (γ_per (θ + 2 * Real.pi * (j.1 : ℝ))) := by
        ext idx; fin_cases idx
        · exact congrArg Complex.re (hq_i.trans hq_j.symm)
        · exact congrArg Complex.im (hq_i.trans hq_j.symm)
        · exact hEq
      have hz_eq := hΨinj
        (hF_sub (hγper_props _ (add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg i.1)))).1)
        (hF_sub (hγper_props _ (add_nonneg hθ.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg j.1)))).1) hΨ_eq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hsheets_ne i.1 j.1 hlt j.2 θ hθ hz_eq
      · exact hsheets_ne j.1 i.1 hgt i.2 θ hθ hz_eq.symm
    have horder : ∀ (i j : Fin k), h i 0 < h j 0 → h i (2 * Real.pi) < h j (2 * Real.pi) := by
      intro i j hlt
      have hij : i ≠ j := fun hEq => by rw [hEq] at hlt; exact lt_irrefl _ hlt
      by_contra hge; push Not at hge
      have h0_in : (0 : ℝ) ∈ (fun θ => h j θ - h i θ) '' Icc 0 (2 * Real.pi) :=
        (isPreconnected_Icc.image _ ((hh_cont j).sub (hh_cont i))).Icc_subset
          (mem_image_of_mem (fun θ => h j θ - h i θ) ⟨Real.two_pi_pos.le, le_rfl⟩)
          (mem_image_of_mem (fun θ => h j θ - h i θ) ⟨le_rfl, Real.two_pi_pos.le⟩)
          ⟨sub_nonpos.mpr hge, sub_nonneg.mpr hlt.le⟩
      obtain ⟨θ, hθ, hθ0⟩ := h0_in
      exact hh_ne i j hij θ hθ (by linarith only [hθ0])
    have hh_2pi : ∀ j : Fin k, h j (2 * Real.pi) = h ⟨(j.1 + 1) % k, Nat.mod_lt _ hk_spec.1⟩ 0 := fun j => by
      dsimp only [h]
      by_cases hlast : j.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlast, zero_add]
        congr 2; push_cast; ring
      · have hj_eq : j.1 + 1 = k := by omega
        rw [hj_eq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_add]
        have harg : 2 * Real.pi + 2 * Real.pi * (j.1 : ℝ) = 0 + 2 * Real.pi * (k : ℝ) := by
          have : (k : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast hj_eq.symm
          rw [this]; ring
        rw [harg, hγper_per 0 le_rfl]
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k => h j 0)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_spec.1⟩⟩)
    let j_next : Fin k := ⟨(j_min.1 + 1) % k, Nat.mod_lt _ hk_spec.1⟩
    let j_prev : Fin k := ⟨(j_min.1 + k - 1) % k, Nat.mod_lt _ hk_spec.1⟩
    have hj_next_ne : j_next ≠ j_min := by
      intro hEq; have hv := congrArg Fin.val hEq
      dsimp only [j_next] at hv
      by_cases h1 : j_min.1 + 1 < k
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have : j_min.1 + 1 = k := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hj_prev_ne : j_prev ≠ j_min := by
      intro hEq; have hv := congrArg Fin.val hEq
      dsimp only [j_prev] at hv
      by_cases h0 : j_min.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv; omega
      · have : j_min.1 + k - 1 = (j_min.1 - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j_min.1 - 1 < k)] at hv; omega
    have hlt1 : h j_min 0 < h j_next 0 :=
      lt_of_le_of_ne (hj_min j_next (Finset.mem_univ _)) (hh_ne j_min j_next hj_next_ne.symm 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
    have hlt2 : h j_min 0 < h j_prev 0 :=
      lt_of_le_of_ne (hj_min j_prev (Finset.mem_univ _)) (hh_ne j_min j_prev hj_prev_ne.symm 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
    have hord := horder j_min j_prev hlt2
    have hprev_2pi : h j_prev (2 * Real.pi) = h j_min 0 := by
      rw [hh_2pi j_prev]
      congr 1; apply Fin.ext; dsimp only [j_prev]
      by_cases h0 : j_min.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), show k - 1 + 1 = k by omega, Nat.mod_self]
      · have h1 : j_min.1 + k - 1 = (j_min.1 - 1) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j_min.1 - 1 < k),
          show j_min.1 - 1 + 1 = j_min.1 by omega, Nat.mod_eq_of_lt j_min.2]
    rw [hh_2pi j_min, hprev_2pi] at hord
    exact lt_asymm hlt1 hord
  -- Step 6: Since `k = 1`, `γ_per` closes up in 1 turn → build continuous `γ_circ : sphere 0 1 → F_fr`!
  let C_img : Set ℂ := γ_per '' Icc (0 : ℝ) (2 * Real.pi)
  have hC_comp : IsCompact C_img :=
    isCompact_Icc.image_of_continuousOn (by simpa only [Nat.cast_one, mul_one] using hγper_cont 1)
  have hC_sub : C_img ⊆ F_fr := by rintro _ ⟨θ, hθ, rfl⟩; exact (hγper_props θ hθ.1).1
  have hq_inj_C : InjOn q C_img := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ hqEq
    rw [(hγper_props θ₁ hθ₁.1).2, (hγper_props θ₂ hθ₂.1).2] at hqEq
    dsimp only [c] at hqEq
    have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') hqEq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have him := congrArg Complex.im hm
    have himL : (((θ₀ + θ₁ : ℝ) : ℂ) * I).im = θ₀ + θ₁ := by simp
    have himR : (((θ₀ + θ₂ : ℝ) : ℂ) * I + (m : ℂ) * (2 * Real.pi * I)).im =
        (θ₀ + θ₂) + (m : ℝ) * (2 * Real.pi) := by simp
    rw [himL, himR] at him
    have hdiff : θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) := by linarith only [him]
    have hm_bound : -1 ≤ m ∧ m ≤ 1 := by
      have hpi := Real.pi_pos
      have h1 : -(2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) := by linarith only [hθ₁.1, hθ₂.2, hdiff]
      have h2 : (m : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith only [hθ₁.2, hθ₂.1, hdiff]
      have h1' : (-1 : ℝ) ≤ (m : ℝ) := by nlinarith only [h1, hpi]
      have h2' : (m : ℝ) ≤ (1 : ℝ) := by nlinarith only [h2, hpi]
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have h1 : θ₁ = 0 ∧ θ₂ = 2 * Real.pi := by
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hdiff
        exact ⟨by linarith only [hθ₁.1, hθ₂.2, hdiff], by linarith only [hθ₁.1, hθ₂.2, hdiff]⟩
      rw [h1.1, h1.2]
      have hp := hγper_per 0 le_rfl
      rw [hk_eq_one, Nat.cast_one, mul_one, zero_add] at hp; exact hp.symm
    · have : θ₁ = θ₂ := by simp at hdiff; linarith only [hdiff]
      rw [this]
    · have h1 : θ₁ = 2 * Real.pi ∧ θ₂ = 0 := by
        simp only [Int.cast_one, one_mul] at hdiff
        exact ⟨by linarith only [hθ₁.2, hθ₂.1, hdiff], by linarith only [hθ₁.2, hθ₂.1, hdiff]⟩
      rw [h1.1, h1.2]
      have hp := hγper_per 0 le_rfl
      rw [hk_eq_one, Nat.cast_one, mul_one, zero_add] at hp; exact hp
  let α_ang : sphere (0 : ℂ) 1 → ℝ := fun u =>
    let d := Complex.arg (u.1 * Complex.exp (-((θ₀ : ℂ) * I)))
    if 0 ≤ d then d else d + 2 * Real.pi
  have hα_mem : ∀ u : sphere (0 : ℂ) 1, α_ang u ∈ Icc (0 : ℝ) (2 * Real.pi) := fun u => by
    dsimp only [α_ang]
    set d := Complex.arg (u.1 * Complex.exp (-((θ₀ : ℂ) * I)))
    have hd_lo := Complex.neg_pi_lt_arg (u.1 * Complex.exp (-((θ₀ : ℂ) * I)))
    have hd_hi := Complex.arg_le_pi (u.1 * Complex.exp (-((θ₀ : ℂ) * I)))
    split_ifs with h0
    · exact ⟨h0, by linarith only [hd_hi, Real.pi_pos]⟩
    · exact ⟨by linarith only [hd_lo, Real.pi_pos], by linarith only [h0, Real.pi_pos]⟩
  have hc_α : ∀ u : sphere (0 : ℂ) 1, c (α_ang u) = (ρ : ℂ) * u.1 := fun u => by
    dsimp only [c, α_ang]
    set w := u.1 * Complex.exp (-((θ₀ : ℂ) * I))
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_mul, mem_sphere_zero_iff_norm.mp u.2, one_mul,
        show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hpolar : Complex.exp ((Complex.arg w : ℂ) * I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw_norm, Complex.ofReal_one, one_mul] at h
    congr 1
    split_ifs with h0
    · rw [show (((θ₀ + Complex.arg w : ℝ) : ℂ) * I) = ((θ₀ : ℂ) * I) + ((Complex.arg w : ℂ) * I) by push_cast; ring,
        Complex.exp_add, hpolar]
      dsimp only [w]; rw [mul_comm u.1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    · rw [show (((θ₀ + (Complex.arg w + 2 * Real.pi) : ℝ) : ℂ) * I) =
          (((θ₀ : ℂ) * I) + ((Complex.arg w : ℂ) * I)) + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add, hpolar]
      dsimp only [w]; rw [mul_comm u.1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let γ_circ : sphere (0 : ℂ) 1 → ℂ := fun u => γ_per (α_ang u)
  have hγcirc_mem : ∀ u, γ_circ u ∈ C_img := fun u => ⟨α_ang u, hα_mem u, rfl⟩
  have hγcirc_q : ∀ u, q (γ_circ u) = (ρ : ℂ) * u.1 := fun u => by
    rw [(hγper_props (α_ang u) (hα_mem u).1).2, hc_α u]
  have hγcirc_cont : Continuous γ_circ := by
    rw [continuous_iff_continuousAt]
    intro u
    have hcw := lemma110_rado_continuousWithinAt_of_injOn hC_comp
      (fun x hx => hq_cont.continuousAt (isOpen_ball.mem_nhds (hF_sub (hC_sub hx)))) hq_inj_C
      (S := (univ : Set (sphere (0 : ℂ) 1))) (φ := γ_circ) (mem_univ u)
      (fun v _ => hγcirc_mem v) (by
        have hcomp : (fun v : sphere (0 : ℂ) 1 => q (γ_circ v)) = fun v : sphere (0 : ℂ) 1 => (ρ : ℂ) * v.1 :=
          funext hγcirc_q
        rw [hcomp]; exact (continuous_const.mul continuous_subtype_val).continuousAt.continuousWithinAt)
    rwa [continuousWithinAt_univ] at hcw
  exact ⟨γ_circ, hγcirc_cont, fun u => hC_sub (hγcirc_mem u), hγcirc_q⟩

/-- **Vertical-point ring theorem**: on a closed embedded minimal disk `U ⊆ M` containing a
vertical-tangent point `p* ∈ U` (`‖π (Y p*)‖ < ρ`), if `W₀ := connectedComponentIn (U ∩ {‖π (Y ·)‖ < ρ}) p*`
has compact closure inside `U` and `U` meets `{ρ < ‖π (Y ·)‖}`, then `frontier W₀` contains a
vertical-tangent point `q_ρ ∈ U` with `‖π (Y q_ρ)‖ = ρ`. -/
theorem cm1_propIII11_vertical_point_on_circle
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U)
    (D : closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hD : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    {p_star : M} (hpsU : p_star ∈ U)
    (hps_vert : ¬ Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p_star).symm) ((chartAt ℂ p_star) p_star)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hps_lt : ‖spatialGraphProjection 0 1 (Y p_star)‖ < ρ)
    (hcl_sub : closure (connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star) ⊆ U)
    (hcl_comp : IsCompact (closure (connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star)))
    (hU_out : ∃ m ∈ U, ρ < ‖spatialGraphProjection 0 1 (Y m)‖) :
    let W₀ := connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star
    ∃ q_ρ ∈ frontier W₀, q_ρ ∈ U ∧ ‖spatialGraphProjection 0 1 (Y q_ρ)‖ = ρ ∧
      ¬ Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q_ρ).symm) ((chartAt ℂ q_ρ) q_ρ)) := by
  intro W₀
  have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hπY_cont : Continuous (spatialGraphProjection 0 1 ∘ Y) :=
    (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hS_open : IsOpen (U ∩ {m : M | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) :=
    hUopen.inter (isOpen_lt hπY_cont.norm continuous_const)
  have hW₀_open : IsOpen W₀ := hS_open.connectedComponentIn
  let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  obtain ⟨T⟩ := cm1_propIII11_open_disk_homeomorph_complex hUopen D hD
  have hU_conn : IsPreconnected U := by
    have hEq : U = (fun x : V => x.1) '' (T.symm '' (univ : Set ℂ)) := by
      ext m; constructor
      · intro hm; exact ⟨⟨m, hm⟩, ⟨T ⟨m, hm⟩, mem_univ _, T.symm_apply_apply _⟩, rfl⟩
      · rintro ⟨x, -, rfl⟩; exact x.2
    rw [hEq]
    exact (isPreconnected_univ.image _ T.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
  have hfr_ne : (frontier W₀).Nonempty := by
    by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0
    obtain ⟨m_out, hmU, hm_gt⟩ := hU_out
    have hm_not : m_out ∉ W₀ := fun h => by
      have hlt : ‖spatialGraphProjection 0 1 (Y m_out)‖ < ρ := (connectedComponentIn_subset _ _ h).2
      linarith only [hlt, hm_gt]
    have hcov : U ⊆ W₀ ∪ (closure W₀)ᶜ := fun x hx => by
      by_cases h1 : x ∈ W₀
      · exact Or.inl h1
      · refine Or.inr fun hcl => ?_
        have hfr : x ∈ frontier W₀ := ⟨hcl, by rwa [hW₀_open.interior_eq]⟩
        rw [h0] at hfr; exact hfr
    have hm_notcl : m_out ∈ (closure W₀)ᶜ := (hcov hmU).resolve_left hm_not
    obtain ⟨x, _, hx1, hx2⟩ := hU_conn W₀ (closure W₀)ᶜ hW₀_open isClosed_closure.isOpen_compl hcov
      ⟨p_star, hpsU, mem_connectedComponentIn ⟨hpsU, hps_lt⟩⟩ ⟨m_out, hmU, hm_notcl⟩
    exact hx2 (subset_closure hx1)
  have hfr_norm : ∀ q ∈ frontier W₀, ‖spatialGraphProjection 0 1 (Y q)‖ = ρ := by
    intro q hq
    have hle : ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ρ :=
      closure_minimal ((connectedComponentIn_subset _ _).trans fun m hm =>
        show ‖spatialGraphProjection 0 1 (Y m)‖ ≤ ρ from le_of_lt hm.2)
        (isClosed_le hπY_cont.norm continuous_const) hq.1
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hqS : q ∈ U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ} := ⟨hcl_sub hq.1, hlt⟩
    have hq_comp_open := hS_open.connectedComponentIn (x := q)
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hq.1 _ hq_comp_open (mem_connectedComponentIn hqS)
    have hqW₀ : q ∈ W₀ := by
      have h1 := connectedComponentIn_eq hy1
      have h2 := connectedComponentIn_eq hy2
      change q ∈ connectedComponentIn (U ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) p_star
      rw [← h1.trans h2.symm]
      exact mem_connectedComponentIn hqS
    exact hq.2 (hW₀_open.interior_eq.symm ▸ hqW₀)
  -- Suppose for contradiction that every `q ∈ frontier W₀` is non-vertical!
  by_contra hall_nv; push Not at hall_nv
  have hfr_reg : ∀ q ∈ frontier W₀,
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) :=
    fun q hq => hall_nv q hq (hcl_sub hq.1) (hfr_norm q hq)
  obtain ⟨W, F, Ψ, _, hKW, hWV, hΨsm, _, hΨinj, hΨprop⟩ :=
    otherHalf_green_disk_conformal_chart embedded.injective regular minimal T hcl_comp hcl_sub
  have hΨ_mh : ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      coordinateMeanCurvature Ψ w = 0 ∧
      (Injective (fderiv ℝ (spatialGraphProjection 0 1 ∘ Ψ) w) ↔
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (F.symm ⟨w, hw⟩).1).symm)
          ((chartAt ℂ (F.symm ⟨w, hw⟩).1) (F.symm ⟨w, hw⟩).1))) := fun w hw =>
    cm1_propIII11_green_chart_min_and_horiz regular minimal F hΨsm
      (fun z hz => ⟨(hΨprop z hz).1, (hΨprop z hz).2.1⟩) hw
  let q : ℂ → ℂ := spatialGraphProjection 0 1 ∘ Ψ
  have hps_W : p_star ∈ (W : Set M) := hKW (subset_closure (mem_connectedComponentIn ⟨hpsU, hps_lt⟩))
  let z_star : ℂ := (F ⟨p_star, hps_W⟩).1
  have hzs_ball : z_star ∈ ball (0 : ℂ) 1 := (F ⟨p_star, hps_W⟩).2
  have hFsymm_zs : (F.symm ⟨z_star, hzs_ball⟩).1 = p_star := by
    have : (⟨z_star, hzs_ball⟩ : ball (0 : ℂ) 1) = F ⟨p_star, hps_W⟩ := Subtype.ext rfl
    rw [this, F.symm_apply_apply]
  have hzs_lt : ‖q z_star‖ < ρ := by
    dsimp only [q, Function.comp_apply]; rw [(hΨprop z_star hzs_ball).1, hFsymm_zs]; exact hps_lt
  have hzs_vert : ¬ Injective (fderiv ℝ q z_star) := by
    rw [(hΨ_mh z_star hzs_ball).2, hFsymm_zs]; exact hps_vert
  let S_lt : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖q z‖ < ρ}
  let Ω₀ : Set ℂ := connectedComponentIn S_lt z_star
  -- Exact identification `Ω₀ = (fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' W₀)`!
  have hΩ₀_eq : Ω₀ = (fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' W₀) := by
    have hW₀_sub_W : W₀ ⊆ (W : Set M) := subset_closure.trans hKW
    have hpre_conn : IsPreconnected ((Subtype.val : W → M) ⁻¹' W₀) := by
      have hW_pre : (Subtype.val : W → M) '' ((Subtype.val : W → M) ⁻¹' W₀) = W₀ :=
        image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hW₀_sub_W)
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (hW_pre.symm ▸ isPreconnected_connectedComponentIn)
    have hsub1 : (fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' W₀) ⊆ Ω₀ := by
      refine (hpre_conn.image _ (continuous_subtype_val.comp F.continuous).continuousOn).subset_connectedComponentIn
        ⟨⟨p_star, hps_W⟩, mem_connectedComponentIn ⟨hpsU, hps_lt⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(F x).2, ?_⟩
      dsimp only [q, Function.comp_apply]; rw [(hΨprop (F x).1 (F x).2).1]
      have hEq : (F.symm ⟨(F x).1, (F x).2⟩).1 = x.1 := by
        have : (⟨(F x).1, (F x).2⟩ : ball (0 : ℂ) 1) = F x := Subtype.ext rfl
        rw [this, F.symm_apply_apply]
      rw [hEq]; exact (connectedComponentIn_subset _ _ hx).2
    have hsub2 : Ω₀ ⊆ (fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' W₀) := by
      have hΩ₀_sub_ball : Ω₀ ⊆ ball (0 : ℂ) 1 := (connectedComponentIn_subset S_lt z_star).trans fun _ h => h.1
      have hpre_Ω₀ : IsPreconnected ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' Ω₀) := by
        have hEq : (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' Ω₀) = Ω₀ :=
          image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hΩ₀_sub_ball)
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (hEq.symm ▸ isPreconnected_connectedComponentIn)
      have himg_W₀ : (fun z : ball (0 : ℂ) 1 => (F.symm z).1) '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' Ω₀) ⊆ W₀ := by
        refine (hpre_Ω₀.image _ (continuous_subtype_val.comp F.symm.continuous).continuousOn).subset_connectedComponentIn
          ⟨⟨z_star, hzs_ball⟩, mem_connectedComponentIn ⟨hzs_ball, hzs_lt⟩, hFsymm_zs⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        have hzS := connectedComponentIn_subset S_lt z_star hz
        refine ⟨hWV (F.symm z).2, ?_⟩
        have := hzS.2
        dsimp only [q, Function.comp_apply] at this
        rwa [(hΨprop z.1 z.2).1] at this
      intro z hz
      have hzb := hΩ₀_sub_ball hz
      refine ⟨F.symm ⟨z, hzb⟩, himg_W₀ ⟨⟨z, hzb⟩, hz, rfl⟩, ?_⟩
      simp
    exact Subset.antisymm hsub2 hsub1
  -- Compactness and exact characterization of `frontier Ω₀`!
  let cl_img : Set ℂ := (fun x : W => (F x).1) '' ((Subtype.val : W → M) ⁻¹' closure W₀)
  have hcl_img_comp : IsCompact cl_img := by
    have hpre : IsCompact ((Subtype.val : W → M) ⁻¹' closure W₀) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKW)).mpr hcl_comp
    exact hpre.image (continuous_subtype_val.comp F.continuous)
  have hcl_img_sub : cl_img ⊆ ball (0 : ℂ) 1 := by rintro _ ⟨x, -, rfl⟩; exact (F x).2
  have hΩ₀_cl_sub : closure Ω₀ ⊆ cl_img := by
    refine closure_minimal ?_ hcl_img_comp.isClosed
    rw [hΩ₀_eq]; exact image_mono (preimage_mono subset_closure)
  have hF_comp : IsCompact (frontier Ω₀) :=
    hcl_img_comp.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hΩ₀_cl_sub)
  have hF_sub : frontier Ω₀ ⊆ ball (0 : ℂ) 1 := (frontier_subset_closure.trans hΩ₀_cl_sub).trans hcl_img_sub
  have hF_to_frW₀ : ∀ z (hz : z ∈ frontier Ω₀), (F.symm ⟨z, hF_sub hz⟩).1 ∈ frontier W₀ := by
    intro z hz
    obtain ⟨x, hx_cl, hxEq⟩ := hΩ₀_cl_sub hz.1
    have hsymm_eq : F.symm ⟨z, hF_sub hz⟩ = x := by
      have : (⟨z, hF_sub hz⟩ : ball (0 : ℂ) 1) = F x := Subtype.ext hxEq.symm
      rw [this, F.symm_apply_apply]
    rw [hsymm_eq]
    refine ⟨hx_cl, fun hint => ?_⟩
    rw [hW₀_open.interior_eq] at hint
    have hzΩ : z ∈ Ω₀ := by rw [hΩ₀_eq]; exact ⟨x, hint, hxEq⟩
    have hq_cont : ContinuousOn q (ball (0 : ℂ) 1) :=
      (spatialGraphProjection 0 1).continuous.comp_continuousOn hΨsm.continuousOn
    have hS_open_c : IsOpen S_lt := by
      have : S_lt = ball (0 : ℂ) 1 ∩ q ⁻¹' ball (0 : ℂ) ρ := by ext w; simp [S_lt]
      rw [this]; exact hq_cont.isOpen_inter_preimage isOpen_ball isOpen_ball
    exact hz.2 (hS_open_c.connectedComponentIn.interior_eq.symm ▸ hzΩ)
  have hF_ne : (frontier Ω₀).Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hfr_ne
    let x₀ : W := ⟨m₀, hKW hm₀.1⟩
    refine ⟨(F x₀).1, ?_, ?_⟩
    · rw [_root_.mem_closure_iff]; intro O hO hxO
      let O_M : Set M := (Subtype.val : W → M) '' ((fun x : W => (F x).1) ⁻¹' O)
      have hOM_open : IsOpen O_M :=
        W.isOpen.isOpenMap_subtype_val _ (hO.preimage (continuous_subtype_val.comp F.continuous))
      obtain ⟨m, hmOM, hmW₀⟩ := _root_.mem_closure_iff.mp hm₀.1 O_M hOM_open ⟨x₀, hxO, rfl⟩
      obtain ⟨x, hxO', rfl⟩ := hmOM
      exact ⟨(F x).1, hxO', hΩ₀_eq.symm ▸ ⟨x, hmW₀, rfl⟩⟩
    · intro hint
      have hzΩ : (F x₀).1 ∈ Ω₀ := interior_subset hint
      rw [hΩ₀_eq] at hzΩ
      obtain ⟨x, hxW₀, hxEq⟩ := hzΩ
      have hx_eq : x = x₀ := F.injective (Subtype.ext hxEq)
      rw [hx_eq] at hxW₀
      exact hm₀.2 (hW₀_open.interior_eq.symm ▸ hxW₀)
  have hF_norm : ∀ z ∈ frontier Ω₀, ‖q z‖ = ρ := fun z hz => by
    dsimp only [q, Function.comp_apply]; rw [(hΨprop z (hF_sub hz)).1]
    exact hfr_norm _ (hF_to_frW₀ z hz)
  have hF_reg : ∀ z ∈ frontier Ω₀, Injective (fderiv ℝ q z) := fun z hz => by
    rw [(hΨ_mh z (hF_sub hz)).2]; exact hfr_reg _ (hF_to_frW₀ z hz)
  -- Apply the planar frontier circle lift + planar Radó obstruction → `False`!
  obtain ⟨γ_circ, hγc_cont, hγc_fr, hγc_proj⟩ :=
    cm1_propIII11_planar_frontier_circle_lift hρ hΨsm hΨinj hF_comp hF_ne hF_sub hF_norm hF_reg
  let u₀ : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  exact cm1_propIII11_planar_no_circle_around_vertical hρ hΨsm
    (fun z hz => (hΨprop z hz).2.1) (fun z hz => (hΨ_mh z hz).1)
    hzs_ball hzs_lt hzs_vert hγc_cont (fun u => hF_sub (hγc_fr u)) hγc_proj
    (fun u => hF_reg _ (hγc_fr u)) (u₀ := u₀) (hγc_fr u₀).1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_open_disk_homeomorph_complex
#print axioms TwoAxisHelicoid.cm1_propIII11_green_chart_min_and_horiz
#print axioms TwoAxisHelicoid.cm1_propIII11_rado_open_disk_nonvertical
#print axioms TwoAxisHelicoid.cm1_propIII11_no_closed_graph_circle_around_vertical
#print axioms TwoAxisHelicoid.cm1_propIII11_vertical_point_on_circle
