import TwoAxisHelicoid.OtherHalfPropII13
import TwoAxisHelicoid.ThinSlabUTSBasics

/-!
# Track 2 Foundation 3: CM I Theorem III.2.4 Interface & Local Horizontal Graph Bridge

Defines the faithful statement `CM1TheoremIII24Statement` of Colding–Minicozzi I Theorem III.2.4
(Ann. of Math. 160 (2004), p. 64, in the exact `∂Σ ∩ B_{d₁ r₀} = ∅` form invoked by CM IV
Proposition II.1.3, p. 594, l. 964–966) and proves unconditionally:

1. `thinSlab_cm1_thmIII24_component_covers_ball`: any between-graphs component `K` of `B_{r₀}(y₀) ∩ U`
   whose horizontal projection is injective and non-vertical covers the full horizontal disk
   `ball y₀ (r₀ / 2)` as a continuous local horizontal graph `σ` inside `K`.
2. `thinSlab_local_horiz_graph_of_cm1_thmIII24`: given `CM1TheoremIII24Statement` and a `T = id`
   almost-flat multigraph `(Ψ₁, u₁)` inside `V` with `ε ≤ min (d₂ / 100) (1 / 1000)`, produces BOTH
   `OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u` (with scale factor `c = 1 / 10`) AND
   nonvanishing vertical unit normal `N_V q 2 ≠ 0` on all of `otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Faithful Statement of CM I Theorem III.2.4 -/

/-- **CM I Theorem III.2.4 (Colding–Minicozzi I, Annals 2004, p. 64; as invoked by CM IV Prop II.1.3,
p. 594, l. 964–966)**:
there exist universal constants `d₁ ≥ 8` and `0 < d₂ ≤ 1` such that on any closed embedded regular
minimal surface `(M, Y)` containing a compact closed minimal disk `U ⊆ M` whose boundary avoids
`ball 0 (d₁ * r₀)` (`∀ p ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y p)) 0`) and any
`y₀ ∈ ℂ` with `‖y₀‖ = 5 * r₀`:
if `Σ₁, Σ₂ ⊂ U` are disjoint smooth graphs over `ball y₀ (3 * r₀)` (`u₁ < u₂`) with gradient `≤ d₂`,
both meeting `ball (y₀, 0) (d₂ * r₀)`, and `Σ₁` and `Σ₂` can be joined by a path inside
`U ∩ ball 0 (3 * r₀)`, then every component `K` of `U ∩ ball (y₀, 0) r₀` containing a point between
`Σ₁` and `Σ₂` is a smooth horizontal graph (injective horizontal projection and non-vertical tangent
plane at every point of `K`). -/
def CM1TheoremIII24Statement : Prop :=
  ∃ (d₁ d₂ : ℝ), 8 ≤ d₁ ∧ 0 < d₂ ∧ d₂ ≤ 1 ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
      IsClosedEmbedding Y →
      (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M) (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y q)) 0) →
        ∀ (σ₁ σ₂ : ℂ → M) (u₁ u₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
            Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
            u₁ w < u₂ w ∧
            ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w ∧
            ‖fderiv ℝ u₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            u₁ (spatialGraphProjection 0 1 (Y q)) < Y q 2 →
            Y q 2 < u₂ (spatialGraphProjection 0 1 (Y q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y) K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))

/-! ## 2. Clopen horizontal covering of `ball y₀ (r₀ / 2)` by a between-graphs component -/

/-- A regular immersion with injective horizontal derivative at `p` has a local horizontal inverse
mapping an open neighborhood of `π (Y p)` into an open neighborhood of `p`. -/
private theorem thinSlab_local_horiz_open_and_inv {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {p : M}
    (hπ_inj : Function.Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    ∀ S : Set M, IsOpen S → p ∈ S →
      ∃ W : Set ℂ, IsOpen W ∧ spatialGraphProjection 0 1 (Y p) ∈ W ∧
        ∃ τ : ℂ → M, ContinuousOn τ W ∧ τ (spatialGraphProjection 0 1 (Y p)) = p ∧
          (∀ w ∈ W, τ w ∈ S ∧ spatialGraphProjection 0 1 (Y (τ w)) = w) ∧
          LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) p := by
  intro S hS hpS
  let c := chartAt ℂ p
  let z₀ := c p
  have hpc : p ∈ c.source := mem_chart_source ℂ p
  have hz₀ : z₀ ∈ c.target := c.map_source hpc
  let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hP_sm : ContDiffAt ℝ ∞ P z₀ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular p z₀ hz₀).1
  have hP_bij : Function.Bijective (fderiv ℝ P z₀) :=
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P z₀).toLinearMap)).mp hπ_inj⟩
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ :=
    hP_sm.hasStrictFDerivAt (by simp)
  let e := hP_strict.toOpenPartialHomeomorph P
  have hz₀_e : z₀ ∈ e.source := hP_strict.mem_toOpenPartialHomeomorph_source
  let V_src : Set ℂ := e.source ∩ (c.target ∩ c.symm ⁻¹' S)
  have hV_open : IsOpen V_src :=
    e.open_source.inter (c.continuousOn_symm.isOpen_inter_preimage c.open_target hS)
  have hz₀_V : z₀ ∈ V_src := ⟨hz₀_e, hz₀, by simpa [z₀, c.left_inv hpc] using hpS⟩
  let W : Set ℂ := e.target ∩ e.symm ⁻¹' V_src
  have hW_open : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hPz₀ : P z₀ = spatialGraphProjection 0 1 (Y p) := congrArg (spatialGraphProjection 0 1 ∘ Y) (c.left_inv hpc)
  have hez₀ : e z₀ = spatialGraphProjection 0 1 (Y p) := hPz₀
  have hπp_W : spatialGraphProjection 0 1 (Y p) ∈ W := by
    refine ⟨hez₀ ▸ e.map_source hz₀_e, ?_⟩
    change e.symm (spatialGraphProjection 0 1 (Y p)) ∈ V_src
    rw [← hez₀, e.left_inv hz₀_e]; exact hz₀_V
  let τ : ℂ → M := fun w => c.symm (e.symm w)
  have hτ_cont : ContinuousOn τ W :=
    c.continuousOn_symm.comp (e.continuousOn_symm.mono inter_subset_left) fun w hw => hw.2.2.1
  have hτ_p : τ (spatialGraphProjection 0 1 (Y p)) = p := by
    dsimp [τ]; rw [← hez₀, e.left_inv hz₀_e]; exact c.left_inv hpc
  have hτ_mem : ∀ w ∈ W, τ w ∈ S ∧ spatialGraphProjection 0 1 (Y (τ w)) = w := fun w hw => by
    refine ⟨hw.2.2.2, ?_⟩
    change P (e.symm w) = w
    exact e.right_inv hw.1
  have hloc : LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) p := by
    let O : Set M := c.source ∩ c ⁻¹' e.source
    have hO_open : IsOpen O := c.continuousOn.isOpen_inter_preimage c.open_source e.open_source
    refine ⟨O, hO_open.mem_nhds ⟨hpc, hz₀_e⟩, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
    have hPeq : P (c p₁) = P (c p₂) := by
      dsimp only [P, Function.comp_apply]
      rw [c.left_inv hp₁.1, c.left_inv hp₂.1]; exact hEq
    have hce : c p₁ = c p₂ := e.injOn hp₁.2 hp₂.2 hPeq
    have := congrArg c.symm hce
    rwa [c.left_inv hp₁.1, c.left_inv hp₂.1] at this
  exact ⟨W, hW_open, hπp_W, τ, hτ_cont, hτ_p, hτ_mem, hloc⟩

/-- A smooth graph `σ : ball y₀ R → M` inside a regular embedded surface `Y : M → ℝ³` has open image
in `M` (pure 2D IFT without Brouwer invariance of domain). -/
theorem thinSlab_smooth_graph_image_isOpen {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {y₀ : ℂ} {R : ℝ} {σ : ℂ → M} {u : ℂ → ℝ}
    (hσ_cont : ContinuousOn σ (ball y₀ R))
    (hσ_graph : ∀ w ∈ ball y₀ R, Y (σ w) = euclideanGraph u w ∧ ContDiffAt ℝ ∞ u w) :
    IsOpen (σ '' ball y₀ R) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let c := chartAt ℂ (σ w₀)
  let z₀ := c (σ w₀)
  have hpc : σ w₀ ∈ c.source := mem_chart_source ℂ (σ w₀)
  have hz₀ : z₀ ∈ c.target := c.map_source hpc
  let F : ℂ → Fin 3 → ℝ := Y ∘ c.symm
  have hF_reg := regular (σ w₀) z₀ hz₀
  let D : ℂ →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ F z₀
  have hproj_exists : ∃ P : (Fin 3 → ℝ) →L[ℝ] ℂ, Function.Injective (P.comp D) := by
    let P₀₁ := spatialGraphProjection 0 1
    let P₀₂ := spatialGraphProjection 0 2
    let P₁₂ := spatialGraphProjection 1 2
    by_contra hnone; push Not at hnone
    have hnot : ∀ P : (Fin 3 → ℝ) →L[ℝ] ℂ, ∃ v : ℂ, v ≠ 0 ∧ P (D v) = 0 := fun P => by
      have hni := hnone P
      unfold Function.Injective at hni; push Not at hni
      obtain ⟨v₁, v₂, heq, hne⟩ := hni
      exact ⟨v₁ - v₂, sub_ne_zero.mpr hne, by rw [map_sub, map_sub, sub_eq_zero]; exact heq⟩
    obtain ⟨v₁, hv₁_ne, hv₁⟩ := hnot P₀₁
    obtain ⟨v₂, hv₂_ne, hv₂⟩ := hnot P₀₂
    obtain ⟨v₃, hv₃_ne, hv₃⟩ := hnot P₁₂
    have hd1 : D v₁ 0 = 0 ∧ D v₁ 1 = 0 ∧ D v₁ 2 ≠ 0 := by
      have h0 : D v₁ 0 = 0 := by simpa [P₀₁, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hv₁
      have h1 : D v₁ 1 = 0 := by simpa [P₀₁, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hv₁
      refine ⟨h0, h1, fun h2 => hv₁_ne (hF_reg.2 (by rw [map_zero]; ext j; fin_cases j <;> assumption))⟩
    have hd2 : D v₂ 0 = 0 ∧ D v₂ 2 = 0 ∧ D v₂ 1 ≠ 0 := by
      have h0 : D v₂ 0 = 0 := by simpa [P₀₂, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hv₂
      have h2 : D v₂ 2 = 0 := by simpa [P₀₂, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hv₂
      refine ⟨h0, h2, fun h1 => hv₂_ne (hF_reg.2 (by rw [map_zero]; ext j; fin_cases j <;> assumption))⟩
    have hd3 : D v₃ 1 = 0 ∧ D v₃ 2 = 0 ∧ D v₃ 0 ≠ 0 := by
      have h1 : D v₃ 1 = 0 := by simpa [P₁₂, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hv₃
      have h2 : D v₃ 2 = 0 := by simpa [P₁₂, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hv₃
      refine ⟨h1, h2, fun h0 => hv₃_ne (hF_reg.2 (by rw [map_zero]; ext j; fin_cases j <;> assumption))⟩
    have hv12_ind : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have hD0 := congrArg D hab
      rw [map_add, map_smul, map_smul, map_zero] at hD0
      have h1 := congrFun hD0 1
      have h2 := congrFun hD0 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hd1.2.1, hd2.2.1,
        mul_zero, zero_add, add_zero] at h1 h2
      exact ⟨(mul_eq_zero.mp h2).resolve_right hd1.2.2, (mul_eq_zero.mp h1).resolve_right hd2.2.2⟩
    set det12 : ℝ := v₁.re * v₂.im - v₁.im * v₂.re
    have hdet_ne : det12 ≠ 0 := by
      intro hdet0
      by_cases h1 : v₁.re = 0 ∧ v₁.im = 0
      · exact hv₁_ne (Complex.ext h1.1 h1.2)
      · have hrel : (v₂.re • v₁ + (-v₁.re) • v₂ = 0) ∧ (v₂.im • v₁ + (-v₁.im) • v₂ = 0) := by
          constructor <;> apply Complex.ext <;> simp [det12] at hdet0 ⊢ <;> linarith only [hdet0]
        rcases not_and_or.mp h1 with hre | him
        · exact hre (neg_eq_zero.mp (hv12_ind _ _ hrel.1).2)
        · exact him (neg_eq_zero.mp (hv12_ind _ _ hrel.2).2)
    set a : ℝ := (v₃.re * v₂.im - v₃.im * v₂.re) / det12
    set b : ℝ := (v₁.re * v₃.im - v₁.im * v₃.re) / det12
    have hv3_eq : v₃ = a • v₁ + b • v₂ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hm : v₃.re * det12 = (a * v₁.re + b * v₂.re) * det12 := by
          dsimp only [a, b]; field_simp [hdet_ne]; dsimp only [det12]; ring
        exact mul_right_cancel₀ hdet_ne hm
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have hm : v₃.im * det12 = (a * v₁.im + b * v₂.im) * det12 := by
          dsimp only [a, b]; field_simp [hdet_ne]; dsimp only [det12]; ring
        exact mul_right_cancel₀ hdet_ne hm
    have hD3 := congrFun (congrArg D hv3_eq) 0
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd1.1, hd2.1,
      mul_zero, add_zero] at hD3
    exact hd3.2.2 hD3
  obtain ⟨P, hP_inj⟩ := hproj_exists
  have hPF_sm : ContDiffAt ℝ ∞ (P ∘ F) z₀ := P.contDiff.contDiffAt.comp z₀ hF_reg.1
  have hPF_fd : fderiv ℝ (P ∘ F) z₀ = P.comp D :=
    (P.hasFDerivAt.comp z₀ (hF_reg.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hPF_bij : Function.Bijective (fderiv ℝ (P ∘ F) z₀) := by
    rw [hPF_fd]
    exact ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (P.comp D).toLinearMap)).mp hP_inj⟩
  let A_P : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ (P ∘ F) z₀).toLinearMap hPF_bij).toContinuousLinearEquiv
  have hPF_str : HasStrictFDerivAt (P ∘ F) A_P.toContinuousLinearMap z₀ :=
    hPF_sm.hasStrictFDerivAt (by simp)
  let eP := hPF_str.toOpenPartialHomeomorph (P ∘ F)
  have hz₀_eP : z₀ ∈ eP.source := hPF_str.mem_toOpenPartialHomeomorph_source
  have heP_inv_diff : DifferentiableAt ℝ eP.symm (P (F z₀)) :=
    hPF_str.to_localInverse.differentiableAt
  have hσ_at : ContinuousAt σ w₀ := hσ_cont.continuousAt (isOpen_ball.mem_nhds hw₀)
  have hcσ_at : ContinuousAt (fun w => c (σ w)) w₀ := (c.continuousAt hpc).comp hσ_at
  have hφ_germ : (fun w => c (σ w)) =ᶠ[𝓝 w₀] fun w => eP.symm (P (euclideanGraph u w)) := by
    filter_upwards [isOpen_ball.mem_nhds hw₀, hσ_at.preimage_mem_nhds (c.open_source.mem_nhds hpc),
      hcσ_at.preimage_mem_nhds (eP.open_source.mem_nhds hz₀_eP)] with w hwB hwc hwe
    have hPF_val : P (F (c (σ w))) = P (euclideanGraph u w) := by
      dsimp [F]; rw [c.left_inv hwc, (hσ_graph w hwB).1]
    have hleft : eP.symm (eP (c (σ w))) = c (σ w) := eP.left_inv hwe
    change eP.symm (P (F (c (σ w)))) = c (σ w) at hleft
    rw [hPF_val] at hleft; exact hleft.symm
  have hFz₀ : F z₀ = euclideanGraph u w₀ := (congrArg Y (c.left_inv hpc)).trans (hσ_graph w₀ hw₀).1
  have hφ_diff : DifferentiableAt ℝ (fun w => c (σ w)) w₀ := by
    have h1 : DifferentiableAt ℝ (fun w => P (euclideanGraph u w)) w₀ :=
      P.differentiableAt.comp w₀ ((euclideanGraph_contDiffAt (hσ_graph w₀ hw₀).2).differentiableAt (by simp))
    have h2 : DifferentiableAt ℝ eP.symm (P (euclideanGraph u w₀)) := hFz₀ ▸ heP_inv_diff
    exact (h2.comp w₀ h1).congr_of_eventuallyEq hφ_germ
  let πF : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hπF_diff : DifferentiableAt ℝ πF z₀ :=
    (spatialGraphProjection 0 1).differentiableAt.comp z₀ (hF_reg.1.differentiableAt (by simp))
  have hcomp_id : (πF ∘ fun w => c (σ w)) =ᶠ[𝓝 w₀] id := by
    filter_upwards [isOpen_ball.mem_nhds hw₀, hσ_at.preimage_mem_nhds (c.open_source.mem_nhds hpc)] with w hwB hwc
    dsimp [πF, Function.comp_apply]
    rw [c.left_inv hwc, (hσ_graph w hwB).1]
    apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
  have hchain : (fderiv ℝ πF z₀).comp (fderiv ℝ (fun w => c (σ w)) w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := (hπF_diff.hasFDerivAt.comp w₀ hφ_diff.hasFDerivAt).congr_of_eventuallyEq hcomp_id.symm
    exact h1.unique (hasFDerivAt_id w₀)
  have hπF_surj : Function.Surjective (fderiv ℝ πF z₀) := fun v =>
    ⟨fderiv ℝ (fun w => c (σ w)) w₀ v, by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hchain
      simpa using this⟩
  have hπF_inj : Function.Injective (fderiv ℝ πF z₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ πF z₀).toLinearMap)).mpr hπF_surj
  obtain ⟨_, _, _, _, _, _, _, hloc_raw⟩ :=
    thinSlab_local_horiz_open_and_inv regular hπF_inj univ isOpen_univ trivial
  obtain ⟨O_loc, hO_nhds, hO_inj⟩ := hloc_raw
  obtain ⟨O, hO_sub, hO_open, hpO⟩ := _root_.mem_nhds_iff.mp hO_nhds
  let πY : M → ℂ := spatialGraphProjection 0 1 ∘ Y
  have hπY_cont : Continuous πY := (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hπY_p : πY (σ w₀) = w₀ := by
    dsimp [πY]; rw [(hσ_graph w₀ hw₀).1]
    apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
  let O' : Set M := O ∩ πY ⁻¹' ball y₀ R ∩ (fun q => σ (πY q)) ⁻¹' O
  have hσπ_at : ContinuousAt (fun q => σ (πY q)) (σ w₀) :=
    (hπY_p.symm ▸ hσ_at).comp hπY_cont.continuousAt
  have hO'_nhds : O' ∈ 𝓝 (σ w₀) :=
    Filter.inter_mem (Filter.inter_mem (hO_open.mem_nhds hpO)
      (hπY_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hπY_p]))))
      (hσπ_at.preimage_mem_nhds (hO_open.mem_nhds (by simpa [hπY_p] using hpO)))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hpU₀⟩ := _root_.mem_nhds_iff.mp hO'_nhds
  refine ⟨U₀, fun q hq => ?_, hU₀_open, hpU₀⟩
  have hq' := hU₀_sub hq
  have hπ_eq : πY q = πY (σ (πY q)) := by
    change πY q = spatialGraphProjection 0 1 (Y (σ (πY q)))
    rw [(hσ_graph (πY q) hq'.1.2).1]
    apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
  have hq_eq : q = σ (πY q) := hO_inj (hO_sub hq'.1.1) (hO_sub hq'.2) hπ_eq
  exact ⟨πY q, hq'.1.2, hq_eq.symm⟩

/-- **Clopen horizontal covering theorem**: if `K` is a component of `U ∩ B_{r₀}(y₀)` lying between
two smooth graphs `σ₁ < σ₂` over `ball y₀ (3 * r₀)` whose heights stay `< r₀ / 2` over `ball y₀ (r₀ / 2)`,
and `K` is a smooth horizontal graph (`InjOn (π ∘ Y) K` + injective horizontal tangent map), then
`π ∘ Y` maps `K` onto a set containing `ball y₀ (r₀ / 2)` with continuous inverse `σ : ball y₀ (r₀ / 2) → K`. -/
theorem thinSlab_cm1_thmIII24_component_covers_ball {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set M} (hU_open : IsOpen U) (hU_comp : IsCompact (closure U))
    {d₁ r₀ : ℝ} (hd₁ : 8 ≤ d₁) (hr₀ : 0 < r₀)
    {y₀ : ℂ} (hy₀ : ‖y₀‖ = 5 * r₀)
    (hU_fr : ∀ p ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y p)) 0)
    {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧ ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w)
    (hu_small : ∀ w ∈ ball y₀ (r₀ / 2), |u₁ w| < r₀ / 2 ∧ |u₂ w| < r₀ / 2)
    {q : M} (hqU : q ∈ U)
    (hq_π : spatialGraphProjection 0 1 (Y q) = y₀)
    (hq_bet : u₁ y₀ < Y q 2 ∧ Y q 2 < u₂ y₀)
    (hK_inj : InjOn (spatialGraphProjection 0 1 ∘ Y)
      (connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
        ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q))
    (hK_reg : ∀ p ∈ connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
        ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q,
      Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    let K := connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
      ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
    ∃ σ : ℂ → M,
      σ y₀ = q ∧
      ContinuousOn σ (ball y₀ (r₀ / 2)) ∧
      ∀ w ∈ ball y₀ (r₀ / 2),
        σ w ∈ K ∧ spatialGraphProjection 0 1 (Y (σ w)) = w ∧
        LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w) := by
  classical
  have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have instFC : FirstCountableTopology M := embedded.isEmbedding.firstCountableTopology
  let c₀ : 𝔼 := coordinateToEuclidean ![y₀.re, y₀.im, 0]
  let B_amb : Set M := U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀
  let K : Set M := connectedComponentIn B_amb q
  have hB_open : IsOpen B_amb :=
    hU_open.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous))
  have hdist_sq : ∀ P : Fin 3 → ℝ,
      dist (coordinateToEuclidean P) c₀ ^ 2 =
        ‖spatialGraphProjection 0 1 P - y₀‖ ^ 2 + P 2 ^ 2 := fun P => by
    dsimp only [c₀]
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← map_sub, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial, Complex.sq_norm, Complex.normSq_apply]
    have hre : (spatialGraphProjection 0 1 P).re = P 0 := by
      simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
    have him : (spatialGraphProjection 0 1 P).im = P 1 := by
      simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im,
      hre, him, sub_zero]
    ring
  have hq_ball : coordinateToEuclidean (Y q) ∈ ball c₀ r₀ := by
    rw [mem_ball]
    have h0 := hu_small y₀ (mem_ball_self (half_pos hr₀))
    have hq2 : |Y q 2| < r₀ / 2 := abs_lt.mpr
      ⟨(abs_lt.mp h0.1).1.trans hq_bet.1, hq_bet.2.trans (abs_lt.mp h0.2).2⟩
    have hsq := hdist_sq (Y q)
    rw [hq_π, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    have hlt : dist (coordinateToEuclidean (Y q)) c₀ ^ 2 < r₀ ^ 2 := by
      rw [hsq, ← sq_abs]; nlinarith only [hq2, hr₀, abs_nonneg (Y q 2)]
    nlinarith only [hlt, hr₀, dist_nonneg (x := coordinateToEuclidean (Y q)) (y := c₀)]
  have hqB : q ∈ B_amb := ⟨hqU, hq_ball⟩
  have hqK : q ∈ K := mem_connectedComponentIn hqB
  have hK_open : IsOpen K := hB_open.connectedComponentIn
  have hK_conn : IsConnected K := isConnected_connectedComponentIn_iff.mpr hqB
  have hK_sub_B : K ⊆ B_amb := connectedComponentIn_subset B_amb q
  have hK_proj : ∀ p ∈ K, spatialGraphProjection 0 1 (Y p) ∈ ball y₀ r₀ := fun p hp => by
    rw [mem_ball, dist_eq_norm]
    have hlt : dist (coordinateToEuclidean (Y p)) c₀ < r₀ := mem_ball.mp (hK_sub_B hp).2
    have hsq := hdist_sq (Y p)
    have hlt2 : ‖spatialGraphProjection 0 1 (Y p) - y₀‖ ^ 2 < r₀ ^ 2 := by
      nlinarith only [hlt, hsq, sq_nonneg (Y p 2), dist_nonneg (x := coordinateToEuclidean (Y p)) (y := c₀), hr₀]
    nlinarith only [hlt2, hr₀, norm_nonneg (spatialGraphProjection 0 1 (Y p) - y₀)]
  have hσ₁_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.1, (hσ_spec w hw).2.2.2.2.2.1⟩)
  have hσ₂_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.2.1, (hσ_spec w hw).2.2.2.2.2.2⟩)
  have hu₁_cont : ContinuousOn u₁ (ball y₀ (3 * r₀)) := fun w hw =>
    ((hσ_spec w hw).2.2.2.2.2.1.continuousAt).continuousWithinAt
  have hu₂_cont : ContinuousOn u₂ (ball y₀ (3 * r₀)) := fun w hw =>
    ((hσ_spec w hw).2.2.2.2.2.2.continuousAt).continuousWithinAt
  have hK_disj₁ : Disjoint K (σ₁ '' ball y₀ (3 * r₀)) := by
    rw [Set.disjoint_left]
    intro p₀ hp₀ hmem₁
    have hsub3 : ∀ p ∈ K, spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := fun p hp =>
      ball_subset_ball (by linarith only [hr₀]) (hK_proj p hp)
    have hcl_open : IsOpen (K ∩ (σ₁ '' ball y₀ (3 * r₀))) := hK_open.inter hσ₁_open
    let g₁ : M → ℝ := fun p => Y p 2 - u₁ (spatialGraphProjection 0 1 (Y p))
    have hg₁_cont : ContinuousOn g₁ K :=
      ((continuous_apply (2 : Fin 3)).comp embedded.continuous).continuousOn.sub
        (hu₁_cont.comp ((spatialGraphProjection 0 1).continuous.comp embedded.continuous).continuousOn hsub3)
    have hiff : ∀ p ∈ K, p ∈ σ₁ '' ball y₀ (3 * r₀) ↔ g₁ p = 0 := fun p hp => by
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hY := (hσ_spec w hw).2.2.1
        have hπ : spatialGraphProjection 0 1 (Y (σ₁ w)) = w := by
          rw [hY]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
        dsimp [g₁]; rw [hπ, hY]; simp [euclideanGraph]
      · intro hg0
        have hY2 : Y p 2 = u₁ (spatialGraphProjection 0 1 (Y p)) := sub_eq_zero.mp hg0
        have hYeq : Y p = Y (σ₁ (spatialGraphProjection 0 1 (Y p))) := by
          rw [(hσ_spec _ (hsub3 p hp)).2.2.1]
          ext j; fin_cases j
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · exact hY2
        exact ⟨spatialGraphProjection 0 1 (Y p), hsub3 p hp, (embedded.injective hYeq).symm⟩
    have hK_compl_open : IsOpen (K \ (σ₁ '' ball y₀ (3 * r₀))) := by
      have heq : K \ (σ₁ '' ball y₀ (3 * r₀)) = K ∩ g₁ ⁻¹' {0}ᶜ := by
        ext p; constructor
        · rintro ⟨hpK, hpNot⟩; exact ⟨hpK, fun h0 => hpNot ((hiff p hpK).mpr h0)⟩
        · rintro ⟨hpK, hpNe⟩; exact ⟨hpK, fun hm => hpNe ((hiff p hpK).mp hm)⟩
      rw [heq]
      exact hg₁_cont.isOpen_inter_preimage hK_open isOpen_compl_singleton
    have hcov : K ⊆ (K ∩ (σ₁ '' ball y₀ (3 * r₀))) ∪ (K \ (σ₁ '' ball y₀ (3 * r₀))) :=
      fun p hp => by by_cases hm : p ∈ σ₁ '' ball y₀ (3 * r₀) <;> simp [hp]
    have hq_not : q ∈ K \ (σ₁ '' ball y₀ (3 * r₀)) :=
      ⟨hqK, fun hm => by
        have h0 := (hiff q hqK).mp hm
        dsimp [g₁] at h0; rw [hq_π] at h0; linarith only [h0, hq_bet.1]⟩
    obtain ⟨p', _, hp1, hp2⟩ := hK_conn.isPreconnected _ _ hcl_open hK_compl_open hcov
      ⟨p₀, hp₀, hp₀, hmem₁⟩ ⟨q, hqK, hq_not⟩
    exact hp2.2 hp1.2
  have hK_disj₂ : Disjoint K (σ₂ '' ball y₀ (3 * r₀)) := by
    rw [Set.disjoint_left]
    intro p₀ hp₀ hmem₂
    have hsub3 : ∀ p ∈ K, spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := fun p hp =>
      ball_subset_ball (by linarith only [hr₀]) (hK_proj p hp)
    have hcl_open : IsOpen (K ∩ (σ₂ '' ball y₀ (3 * r₀))) := hK_open.inter hσ₂_open
    let g₂ : M → ℝ := fun p => u₂ (spatialGraphProjection 0 1 (Y p)) - Y p 2
    have hg₂_cont : ContinuousOn g₂ K :=
      (hu₂_cont.comp ((spatialGraphProjection 0 1).continuous.comp embedded.continuous).continuousOn hsub3).sub
        ((continuous_apply (2 : Fin 3)).comp embedded.continuous).continuousOn
    have hiff : ∀ p ∈ K, p ∈ σ₂ '' ball y₀ (3 * r₀) ↔ g₂ p = 0 := fun p hp => by
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hY := (hσ_spec w hw).2.2.2.1
        have hπ : spatialGraphProjection 0 1 (Y (σ₂ w)) = w := by
          rw [hY]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
        dsimp [g₂]; rw [hπ, hY]; simp [euclideanGraph]
      · intro hg0
        have hY2 : Y p 2 = u₂ (spatialGraphProjection 0 1 (Y p)) := (sub_eq_zero.mp hg0).symm
        have hYeq : Y p = Y (σ₂ (spatialGraphProjection 0 1 (Y p))) := by
          rw [(hσ_spec _ (hsub3 p hp)).2.2.2.1]
          ext j; fin_cases j
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · exact hY2
        exact ⟨spatialGraphProjection 0 1 (Y p), hsub3 p hp, (embedded.injective hYeq).symm⟩
    have hK_compl_open : IsOpen (K \ (σ₂ '' ball y₀ (3 * r₀))) := by
      have heq : K \ (σ₂ '' ball y₀ (3 * r₀)) = K ∩ g₂ ⁻¹' {0}ᶜ := by
        ext p; constructor
        · rintro ⟨hpK, hpNot⟩; exact ⟨hpK, fun h0 => hpNot ((hiff p hpK).mpr h0)⟩
        · rintro ⟨hpK, hpNe⟩; exact ⟨hpK, fun hm => hpNe ((hiff p hpK).mp hm)⟩
      rw [heq]
      exact hg₂_cont.isOpen_inter_preimage hK_open isOpen_compl_singleton
    have hcov : K ⊆ (K ∩ (σ₂ '' ball y₀ (3 * r₀))) ∪ (K \ (σ₂ '' ball y₀ (3 * r₀))) :=
      fun p hp => by by_cases hm : p ∈ σ₂ '' ball y₀ (3 * r₀) <;> simp [hp]
    have hq_not : q ∈ K \ (σ₂ '' ball y₀ (3 * r₀)) :=
      ⟨hqK, fun hm => by
        have h0 := (hiff q hqK).mp hm
        dsimp [g₂] at h0; rw [hq_π] at h0; linarith only [h0, hq_bet.2]⟩
    obtain ⟨p', _, hp1, hp2⟩ := hK_conn.isPreconnected _ _ hcl_open hK_compl_open hcov
      ⟨p₀, hp₀, hp₀, hmem₂⟩ ⟨q, hqK, hq_not⟩
    exact hp2.2 hp1.2
  have hK_bet : ∀ p ∈ K, u₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧
      Y p 2 < u₂ (spatialGraphProjection 0 1 (Y p)) := by
    have hsub3 : ∀ p ∈ K, spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := fun p hp =>
      ball_subset_ball (by linarith only [hr₀]) (hK_proj p hp)
    let g₁ : M → ℝ := fun p => Y p 2 - u₁ (spatialGraphProjection 0 1 (Y p))
    let g₂ : M → ℝ := fun p => u₂ (spatialGraphProjection 0 1 (Y p)) - Y p 2
    have hg₁_c : ContinuousOn g₁ K :=
      ((continuous_apply (2 : Fin 3)).comp embedded.continuous).continuousOn.sub
        (hu₁_cont.comp ((spatialGraphProjection 0 1).continuous.comp embedded.continuous).continuousOn hsub3)
    have hg₂_c : ContinuousOn g₂ K :=
      (hu₂_cont.comp ((spatialGraphProjection 0 1).continuous.comp embedded.continuous).continuousOn hsub3).sub
        ((continuous_apply (2 : Fin 3)).comp embedded.continuous).continuousOn
    have hg₁_ne : ∀ p ∈ K, g₁ p ≠ 0 := fun p hp h0 => by
      have hYeq : Y p = Y (σ₁ (spatialGraphProjection 0 1 (Y p))) := by
        rw [(hσ_spec _ (hsub3 p hp)).2.2.1]; ext j; fin_cases j
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · exact sub_eq_zero.mp h0
      exact Set.disjoint_left.mp hK_disj₁ hp ⟨spatialGraphProjection 0 1 (Y p), hsub3 p hp,
        (embedded.injective hYeq).symm⟩
    have hg₂_ne : ∀ p ∈ K, g₂ p ≠ 0 := fun p hp h0 => by
      have hYeq : Y p = Y (σ₂ (spatialGraphProjection 0 1 (Y p))) := by
        rw [(hσ_spec _ (hsub3 p hp)).2.2.2.1]; ext j; fin_cases j
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · exact (sub_eq_zero.mp h0).symm
      exact Set.disjoint_left.mp hK_disj₂ hp ⟨spatialGraphProjection 0 1 (Y p), hsub3 p hp,
        (embedded.injective hYeq).symm⟩
    have hpos₁ : ∀ p ∈ K, 0 < g₁ p := by
      rcases hK_conn.isPreconnected.mapsTo_Ioi_or_Iio hg₁_c hg₁_ne with hpos | hneg
      · exact hpos
      · exfalso; have hlt : g₁ q < 0 := hneg hqK; dsimp [g₁] at hlt; rw [hq_π] at hlt; linarith only [hlt, hq_bet.1]
    have hpos₂ : ∀ p ∈ K, 0 < g₂ p := by
      rcases hK_conn.isPreconnected.mapsTo_Ioi_or_Iio hg₂_c hg₂_ne with hpos | hneg
      · exact hpos
      · exfalso; have hlt : g₂ q < 0 := hneg hqK; dsimp [g₂] at hlt; rw [hq_π] at hlt; linarith only [hlt, hq_bet.2]
    exact fun p hp => ⟨sub_pos.mp (hpos₁ p hp), sub_pos.mp (hpos₂ p hp)⟩
  let πY : M → ℂ := spatialGraphProjection 0 1 ∘ Y
  let S : Set ℂ := πY '' K
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨p, hpK, rfl⟩
    obtain ⟨W, hW_open, hpW, τ, _, _, hτ_mem, _⟩ :=
      thinSlab_local_horiz_open_and_inv regular (hK_reg p hpK) K hK_open hpK
    exact ⟨W, fun w hw => ⟨τ w, (hτ_mem w hw).1, (hτ_mem w hw).2⟩, hW_open, hpW⟩
  have hB_sub_S : ball y₀ (r₀ / 2) ⊆ S := by
    have hcompl_open : IsOpen (ball y₀ (r₀ / 2) \ S) := by
      rw [isOpen_iff_forall_mem_open]
      intro z ⟨hzB, hzNot⟩
      by_contra hno
      have hz_cl : z ∈ closure S := by
        rw [_root_.mem_closure_iff]
        intro O hO hzO
        by_contra hemp
        push Not at hemp
        have hsub : O ∩ ball y₀ (r₀ / 2) ⊆ ball y₀ (r₀ / 2) \ S := fun w hw =>
          ⟨hw.2, fun hwS => Set.not_nonempty_iff_eq_empty.mpr hemp ⟨w, hw.1, hwS⟩⟩
        exact hno ⟨O ∩ ball y₀ (r₀ / 2), hsub, hO.inter isOpen_ball, hzO, hzB⟩
      obtain ⟨wseq, hwseq_S, hwseq_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
      choose pseq hpseq_K hpseq_π using hwseq_S
      have hpseq_cl : ∀ n, pseq n ∈ closure U := fun n => subset_closure (hK_sub_B (hpseq_K n)).1
      obtain ⟨p_lim, hp_clU, φ, hφ_mono, hp_tend⟩ := hU_comp.tendsto_subseq hpseq_cl
      have hπ_sub_tend : Tendsto (fun k => πY (pseq (φ k))) atTop (𝓝 z) :=
        (hwseq_lim.comp hφ_mono.tendsto_atTop).congr fun k => (hpseq_π (φ k)).symm
      have hπ_lim : πY p_lim = z :=
        tendsto_nhds_unique (((spatialGraphProjection 0 1).continuous.comp embedded.continuous).continuousAt.tendsto.comp hp_tend)
          hπ_sub_tend
      have hY2_tend : Tendsto (fun k => Y (pseq (φ k)) 2) atTop (𝓝 (Y p_lim 2)) :=
        ((continuous_apply (2 : Fin 3)).comp embedded.continuous).continuousAt.tendsto.comp hp_tend
      have hz3 : z ∈ ball y₀ (3 * r₀) := ball_subset_ball (by linarith only [hr₀]) hzB
      have hu₁_tend : Tendsto (fun k => u₁ (πY (pseq (φ k)))) atTop (𝓝 (u₁ z)) :=
        (hu₁_cont.continuousAt (isOpen_ball.mem_nhds hz3)).tendsto.comp hπ_sub_tend
      have hu₂_tend : Tendsto (fun k => u₂ (πY (pseq (φ k)))) atTop (𝓝 (u₂ z)) :=
        (hu₂_cont.continuousAt (isOpen_ball.mem_nhds hz3)).tendsto.comp hπ_sub_tend
      have hlo : u₁ z ≤ Y p_lim 2 := le_of_tendsto_of_tendsto hu₁_tend hY2_tend
        (Eventually.of_forall fun k => (hK_bet _ (hpseq_K (φ k))).1.le)
      have hhi : Y p_lim 2 ≤ u₂ z := le_of_tendsto_of_tendsto hY2_tend hu₂_tend
        (Eventually.of_forall fun k => (hK_bet _ (hpseq_K (φ k))).2.le)
      have hsmall_z := hu_small z hzB
      have hY2_abs : |Y p_lim 2| < r₀ / 2 := abs_lt.mpr
        ⟨(abs_lt.mp hsmall_z.1).1.trans_le hlo, hhi.trans_lt (abs_lt.mp hsmall_z.2).2⟩
      have hp_ball : coordinateToEuclidean (Y p_lim) ∈ ball c₀ r₀ := by
        rw [mem_ball]
        have hsq := hdist_sq (Y p_lim)
        have hzn : ‖z - y₀‖ < r₀ / 2 := by simpa only [mem_ball, dist_eq_norm] using hzB
        have hπ_lim' : spatialGraphProjection 0 1 (Y p_lim) = z := hπ_lim
        rw [hπ_lim'] at hsq
        have hlt2 : dist (coordinateToEuclidean (Y p_lim)) c₀ ^ 2 < r₀ ^ 2 := by
          rw [hsq, ← sq_abs (Y p_lim 2)]
          nlinarith only [hzn, hY2_abs, hr₀, norm_nonneg (z - y₀), abs_nonneg (Y p_lim 2)]
        nlinarith only [hlt2, hr₀, dist_nonneg (x := coordinateToEuclidean (Y p_lim)) (y := c₀)]
      have hp_not_fr : p_lim ∉ frontier U := by
        intro hfr
        have hnorm_fr : d₁ * r₀ ≤ dist (coordinateToEuclidean (Y p_lim)) 0 := hU_fr p_lim hfr
        have hc₀_norm : dist c₀ (0 : 𝔼) = 5 * r₀ := by
          rw [dist_zero_right]
          have hsq : ‖c₀‖ ^ 2 = (5 * r₀) ^ 2 := by
            dsimp only [c₀]
            rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
              star_trivial]
            have hy_sq : y₀.re ^ 2 + y₀.im ^ 2 = (5 * r₀) ^ 2 := by
              rw [← hy₀, Complex.sq_norm, Complex.normSq_apply]; ring
            simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            linarith only [hy_sq]
          nlinarith only [hsq, norm_nonneg c₀, hr₀]
        have htri := dist_triangle (coordinateToEuclidean (Y p_lim)) c₀ 0
        have hlt := mem_ball.mp hp_ball
        nlinarith only [hnorm_fr, hc₀_norm, htri, hlt, hd₁, hr₀]
      have hp_U : p_lim ∈ U := by
        by_contra hnotU
        exact hp_not_fr ⟨hp_clU, by rwa [hU_open.interior_eq]⟩
      have hp_B : p_lim ∈ B_amb := ⟨hp_U, hp_ball⟩
      have hcomp_open : IsOpen (connectedComponentIn B_amb p_lim) := hB_open.connectedComponentIn
      have hev := hp_tend.eventually (hcomp_open.mem_nhds (mem_connectedComponentIn hp_B))
      obtain ⟨k₀, hk₀⟩ := hev.exists
      have hsame : connectedComponentIn B_amb p_lim = K := by
        have h1 : connectedComponentIn B_amb p_lim = connectedComponentIn B_amb (pseq (φ k₀)) :=
          connectedComponentIn_eq hk₀
        have h2 : connectedComponentIn B_amb q = connectedComponentIn B_amb (pseq (φ k₀)) :=
          connectedComponentIn_eq (hpseq_K (φ k₀))
        exact h1.trans h2.symm
      have hp_K : p_lim ∈ K := hsame ▸ mem_connectedComponentIn hp_B
      exact hzNot ⟨p_lim, hp_K, hπ_lim⟩
    by_contra hnot_sub
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z₀, hz₀B, hz₀Not⟩ := hnot_sub
    have hcov : ball y₀ (r₀ / 2) ⊆ S ∪ (ball y₀ (r₀ / 2) \ S) := fun z hz => by
      by_cases h : z ∈ S <;> simp [hz, h]
    obtain ⟨w, _, hwS, hwNot⟩ := (convex_ball y₀ (r₀ / 2)).isPreconnected _ _ hS_open hcompl_open hcov
      ⟨y₀, mem_ball_self (half_pos hr₀), ⟨q, hqK, hq_π⟩⟩ ⟨z₀, hz₀B, hz₀B, hz₀Not⟩
    exact hwNot.2 hwS
  let σ : ℂ → M := fun w => if hw : w ∈ ball y₀ (r₀ / 2) then Classical.choose (hB_sub_S hw) else q
  have hσ_spec_K : ∀ w ∈ ball y₀ (r₀ / 2), σ w ∈ K ∧ πY (σ w) = w := fun w hw => by
    simp only [σ, hw, ↓reduceDIte]
    exact Classical.choose_spec (hB_sub_S hw)
  have hσ_y₀ : σ y₀ = q :=
    hK_inj (hσ_spec_K y₀ (mem_ball_self (half_pos hr₀))).1 hqK
      ((hσ_spec_K y₀ (mem_ball_self (half_pos hr₀))).2.trans hq_π.symm)
  have hσ_cont : ContinuousOn σ (ball y₀ (r₀ / 2)) := by
    intro w hw
    obtain ⟨hsw_K, hsw_π⟩ := hσ_spec_K w hw
    obtain ⟨W, hW_open, hwW, τ, hτ_cont, _, hτ_mem, _⟩ :=
      thinSlab_local_horiz_open_and_inv regular (hK_reg (σ w) hsw_K) K hK_open hsw_K
    have hsw_π' : spatialGraphProjection 0 1 (Y (σ w)) = w := hsw_π
    rw [hsw_π'] at hwW
    have hτ_at : ContinuousAt τ w := hτ_cont.continuousAt (hW_open.mem_nhds hwW)
    have hagree : σ =ᶠ[𝓝 w] τ := by
      filter_upwards [isOpen_ball.mem_nhds hw, hW_open.mem_nhds hwW] with z hzB hzW
      exact hK_inj (hσ_spec_K z hzB).1 (hτ_mem z hzW).1
        ((hσ_spec_K z hzB).2.trans (hτ_mem z hzW).2.symm)
    exact (hτ_at.congr hagree.symm).continuousWithinAt
  refine ⟨σ, hσ_y₀, hσ_cont, fun w hw => ?_⟩
  obtain ⟨hsw_K, hsw_π⟩ := hσ_spec_K w hw
  obtain ⟨_, _, _, _, _, _, _, hloc⟩ :=
    thinSlab_local_horiz_open_and_inv regular (hK_reg (σ w) hsw_K) K hK_open hsw_K
  exact ⟨hsw_K, hsw_π, hloc⟩

/-! ## 3. Bridge: `CM1TheoremIII24Statement` → `OtherHalfLocalHorizGraph` + `N_V q 2 ≠ 0` -/

/-- Auxiliary angle bound: if `‖w - y₀‖ < (3 / 5) * ‖y₀‖` (`y₀ ≠ 0`), then
`w / y₀ ∈ slitPlane`, `|Complex.arg (w / y₀)| < 1`, and `(2 / 5) * ‖y₀‖ < ‖w‖ < (8 / 5) * ‖y₀‖`. -/
private theorem thinSlab_ball_3_5_arg_bound {y₀ w : ℂ} (hy₀ : y₀ ≠ 0)
    (hw : ‖w - y₀‖ < (3 / 5 : ℝ) * ‖y₀‖) :
    w / y₀ ∈ slitPlane ∧ |Complex.arg (w / y₀)| < 1 ∧
      (2 / 5 : ℝ) * ‖y₀‖ < ‖w‖ ∧ ‖w‖ < (8 / 5 : ℝ) * ‖y₀‖ := by
  have hy_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  set ζ : ℂ := w / y₀
  have hζ_dist : ‖ζ - 1‖ < 3 / 5 := by
    have hsub : ζ - 1 = (w - y₀) / y₀ := by dsimp [ζ]; field_simp [hy₀]
    rw [hsub, norm_div, div_lt_iff₀ hy_pos]; exact hw
  have hslit : ζ ∈ slitPlane := by
    have h1 : 1 + (ζ - 1) ∈ slitPlane := mem_slitPlane_of_norm_lt_one (by linarith only [hζ_dist])
    simpa using h1
  have hre_pos : 0 < ζ.re := by
    have h1 : |ζ.re - 1| ≤ ‖ζ - 1‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - 1)
    linarith only [(abs_le.mp h1).1, hζ_dist]
  have hζ_ne : ζ ≠ 0 := slitPlane_ne_zero hslit
  have hsin_sq : Real.sin (Complex.arg ζ) ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    rw [Complex.sin_arg, div_pow]
    have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    rw [div_lt_iff₀ (sq_pos_of_pos hnorm_pos)]
    have hnorm_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdist_sq : (ζ.re - 1) ^ 2 + ζ.im ^ 2 < (3 / 5 : ℝ) ^ 2 := by
      have h1 : ‖ζ - 1‖ ^ 2 = (ζ.re - 1) ^ 2 + ζ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← h1]; nlinarith only [hζ_dist, norm_nonneg (ζ - 1)]
    have hid : (ζ.re ^ 2 + ζ.im ^ 2) * ((ζ.re - 1) ^ 2 + ζ.im ^ 2) - ζ.im ^ 2 =
        (ζ.re ^ 2 + ζ.im ^ 2 - ζ.re) ^ 2 := by ring
    have hle : ζ.im ^ 2 ≤ ‖ζ‖ ^ 2 * ((ζ.re - 1) ^ 2 + ζ.im ^ 2) := by
      rw [hnorm_sq]; nlinarith only [hid, sq_nonneg (ζ.re ^ 2 + ζ.im ^ 2 - ζ.re)]
    nlinarith only [hle, hdist_sq, sq_pos_of_pos hnorm_pos]
  have harg_lt : |Complex.arg ζ| < 1 := by
    have hsin_abs : |Real.sin (Complex.arg ζ)| < 3 / 5 := by
      nlinarith only [hsin_sq, sq_abs (Real.sin (Complex.arg ζ)), abs_nonneg (Real.sin (Complex.arg ζ))]
    have hpi2 : |Complex.arg ζ| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hsin_eq : Real.sin |Complex.arg ζ| = |Real.sin (Complex.arg ζ)| := by
      rcases le_total 0 (Complex.arg ζ) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [(abs_lt.mp hpi2).2, Real.pi_pos]))]
      · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith only [(abs_lt.mp hpi2).1, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith only [this])]
    by_contra hge; push Not at hge
    have h1_lt : (1 : ℝ) ≤ |Complex.arg ζ| := hge
    have hsin1_gt : (3 / 5 : ℝ) < Real.sin 1 := by
      have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)
      linarith only [this]
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hpi2.le h1_lt
    linarith only [hsin_eq, hsin_abs, hsin1_gt, hmono]
  have hw_lo : (2 / 5 : ℝ) * ‖y₀‖ < ‖w‖ := by
    have htri := norm_sub_norm_le y₀ w
    rw [norm_sub_rev] at htri; linarith only [htri, hw]
  have hw_hi : ‖w‖ < (8 / 5 : ℝ) * ‖y₀‖ := by
    have htri : ‖w‖ ≤ ‖w - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (w - y₀) y₀
    linarith only [htri, hw]
  exact ⟨hslit, harg_lt, hw_lo, hw_hi⟩

/-- **CM I Theorem III.2.4 → `OtherHalfLocalHorizGraph` + non-vertical normal on `E₁ ∩ Y '' V`**:
on any closed embedded minimal disk `V` containing a `T = id` almost-flat multigraph `(Ψ₁, u₁)`
whose sheets decrease strictly by turn (`u₁(z + 2πi) < u₁ z`), CM I Theorem III.2.4 supplies
both `OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u` (with scale factor `c = 1 / 10`) and
`N_V q 2 ≠ 0` at every point `q ∈ V` with `Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u`. -/
theorem thinSlab_local_horiz_graph_of_cm1_thmIII24
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0 : ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ V)
    {N_V : M → 𝔼} (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    {Ψ₁ : ℂ → M} {u₁ : ℂ → ℝ} {r_g_in r_g_out α₁ : ℝ} {N₁ : ℕ} {ε : ℝ}
    (hrg_pos : 0 < r_g_in)
    (mg₁ : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₁ u₁ r_g_in r_g_out α₁ N₁ ε)
    (hΨ₁_in_V : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁, Ψ₁ w ∈ V)
    (hsep₁ : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ →
      u₁ (w + logarithmicGraphStep) < u₁ w)
    {r_in r_out φ_a φ_b : ℝ}
    (hr_in : 0 < r_in)
    (hmargin_in : r_g_in < (2 / 5 : ℝ) * r_in)
    (hmargin_out : (8 / 5 : ℝ) * r_out < r_g_out)
    (hmargin_lo : α₁ + 1 ≤ φ_a)
    (hmargin_hi : φ_b + 2 * Real.pi + 1 ≤ α₁ + 2 * Real.pi * (N₁ : ℝ))
    {d₁ d₂ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂_pos : 0 < d₂)
    (hIII24 : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧
            ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))
    (hε_pos : 0 < ε) (hε_d₂ : ε ≤ d₂ / 100) (hε_milli : ε ≤ 1 / 1000)
    (hFr_away : ∀ ρ ∈ Ioo r_in r_out, ∀ φ ∈ Ioo φ_a φ_b,
      let z_mid := (u₁ ((Real.log ρ : ℂ) + (φ : ℂ) * I) +
        u₁ ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I)) / 2
      ∀ q ∈ frontier V, (d₁ / 5) * ρ ≤ dist (coordinateToEuclidean (Y q))
        (coordinateToEuclidean ![0, 0, z_mid])) :
    let u : ℝ × ℝ → ℝ := fun x => u₁ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
    OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u ∧
    ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u → N_V q 2 ≠ 0 := by
  classical
  intro u
  have hV_comp : IsCompact (closure V) := by
    have hc : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_closedBall (0 : ℂ) 1)
    have himg : IsCompact (Subtype.val '' (H '' (univ : Set (closedBall (0 : ℂ) 1)))) :=
      (hc.image H.continuous).image continuous_subtype_val
    have heq : Subtype.val '' (H '' (univ : Set (closedBall (0 : ℂ) 1))) = closure V := by
      ext m; constructor
      · rintro ⟨⟨_, hm⟩, _, rfl⟩; exact hm
      · intro hm; exact ⟨⟨m, hm⟩, ⟨H.symm ⟨m, hm⟩, trivial, H.apply_symm_apply _⟩, rfl⟩
    rwa [heq] at himg
  -- Vertical-segment MVT: `|u₁ (z + t * I) - u₁ z| ≤ |t| * ε * exp z.re` for `t ∈ [0, 2π]`:
  have hstep_gap : ∀ z : ℂ, z ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ →
      z + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ →
      ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        |u₁ (z + (t : ℂ) * I) - u₁ z| ≤ t * (ε * Real.exp z.re) := by
    intro z hz0 hz1 t ht
    let γ : ℝ → ℂ := fun τ => z + (τ : ℂ) * I
    have hdom : ∀ τ ∈ Icc (0 : ℝ) t, γ τ ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ := by
      intro τ hτ
      refine ⟨by simpa [γ] using hz0.1, by simpa [γ] using hz0.2.1, ?_, ?_⟩
      · simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        linarith only [hz0.2.2.1, hτ.1]
      · simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        have h1 := hz1.2.2.2
        simp only [logarithmicGraphStep, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
          re_ofNat, im_ofNat, mul_one, mul_zero, add_zero, sub_zero] at h1
        linarith only [h1, hτ.2, ht.2]
    have hder : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt (u₁ ∘ γ) (fderiv ℝ u₁ (γ τ) I) τ := fun τ hτ =>
      ((mg₁.smooth (γ τ) (hdom τ hτ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
        (by simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const I).const_add z)
    have hbd : ∀ τ ∈ Icc (0 : ℝ) t, ‖deriv (u₁ ∘ γ) τ‖ ≤ ε * Real.exp z.re := fun τ hτ => by
      rw [(hder τ hτ).deriv, Real.norm_eq_abs]
      have hgr := mg₁.gradient (γ τ) (hdom τ hτ)
      rw [show (γ τ).re = z.re by simp [γ]] at hgr
      apply le_of_sq_le_sq _ (mul_nonneg hε_pos.le (Real.exp_pos _).le)
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * z.re = 2 * z.re := by norm_num
      rw [h2]; nlinarith only [hgr, sq_nonneg (fderiv ℝ u₁ (γ τ) 1)]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun τ hτ => (hder τ hτ).differentiableAt)
      hbd (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have hγ0 : γ 0 = z := by simp [γ]
    rw [Function.comp_apply, Function.comp_apply, hγ0, Real.norm_eq_abs, Real.norm_eq_abs,
      sub_zero, abs_of_nonneg ht.1] at hmvt
    linarith only [hmvt]
  -- Core pointwise step at any `q ∈ V` with `Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u`:
  have hpoint : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
      (∃ σ : ℂ → M,
        σ (spatialGraphProjection 0 1 (Y q)) = q ∧
        ContinuousOn σ (ball (spatialGraphProjection 0 1 (Y q))
          ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖)) ∧
        ∀ w ∈ ball (spatialGraphProjection 0 1 (Y q))
            ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖),
          σ w ∈ V ∧ spatialGraphProjection 0 1 (Y (σ w)) = w ∧
          LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w)) ∧
      N_V q 2 ≠ 0 := by
    intro q hqV hqE
    obtain ⟨⟨ρ, φ, z⟩, ⟨hρ_Ioo, hφ_Ioo, hlo_z, hhi_z⟩, hYq_eq_raw⟩ := hqE
    have hYq_eq : Y q = otherHalfBandMap (ρ, φ, z) := hYq_eq_raw.symm
    have hρ_pos : 0 < ρ := hr_in.trans hρ_Ioo.1
    set r₀ : ℝ := ρ / 5
    have hr₀_pos : 0 < r₀ := by positivity
    set y₀ : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * I)
    have hy₀_norm : ‖y₀‖ = 5 * r₀ := by
      dsimp [y₀, r₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; ring
    have hy₀_ne : y₀ ≠ 0 := by rw [← norm_ne_zero_iff, hy₀_norm]; positivity
    have hπq : spatialGraphProjection 0 1 (Y q) = y₀ := by
      rw [hYq_eq, spatialGraphProjection_otherHalfBandMap]
    let a : ℂ := (Real.log ρ : ℂ) + (φ : ℂ) * I
    have ha_exp : Complex.exp a = y₀ := by
      dsimp [a, y₀]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
    let z_mid : ℝ := (u (ρ, φ) + u (ρ, φ + 2 * Real.pi)) / 2
    let shift : Fin 3 → ℝ := ![0, 0, z_mid]
    let Y' : M → Fin 3 → ℝ := fun m => Y m - shift
    have hY'_emb : IsClosedEmbedding Y' := (Homeomorph.subRight shift).isClosedEmbedding.comp embedded
    have hY'_reg : ∀ m, RegularImmersionChart Y' (chartAt ℂ m) := fun m w hw => by
      refine ⟨(regular m w hw).1.sub contDiffAt_const, ?_⟩
      have hd := (((regular m w hw).1.differentiableAt (by simp)).hasFDerivAt.sub_const shift).fderiv
      change Function.Injective (fderiv ℝ (fun t => (Y ∘ (chartAt ℂ m).symm) t - shift) w)
      rw [hd]; exact (regular m w hw).2
    have hY'_min : ∀ m, coordinateMeanCurvature (Y' ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m) = 0 := fun m => by
      simpa only [one_smul, Function.comp_def] using
        coordinate_minimal_dilation_translation (a := 1) one_ne_zero shift (minimal m)
    have hY'_π : ∀ m, spatialGraphProjection 0 1 (Y' m) = spatialGraphProjection 0 1 (Y m) := fun m => by
      have h0 : Y' m 0 = Y m 0 := by
        change Y m 0 - (![0, 0, z_mid] : Fin 3 → ℝ) 0 = Y m 0; simp
      have h1 : Y' m 1 = Y m 1 := by
        change Y m 1 - (![0, 0, z_mid] : Fin 3 → ℝ) 1 = Y m 1; simp
      simp [spatialGraphProjection, h0, h1]
    have hY'_fr : ∀ m ∈ frontier V, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' m)) 0 := fun m hm => by
      have hdist_eq : dist (coordinateToEuclidean (Y' m)) 0 =
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean shift) := by
        rw [dist_zero_right, dist_eq_norm, ← map_sub]
      rw [hdist_eq, show d₁ * r₀ = (d₁ / 5) * ρ by dsimp [r₀]; ring]
      exact hFr_away ρ hρ_Ioo φ hφ_Ioo m hm
    -- Lift `ball y₀ (3 * r₀)` into log-polar coordinates via `liftLog w := a + log (w / y₀)`:
    let liftLog : ℂ → ℂ := fun w => a + Complex.log (w / y₀)
    have hlift_ctrl : ∀ w ∈ ball y₀ (3 * r₀),
        liftLog w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ ∧
        liftLog w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ ∧
        Complex.exp (liftLog w) = w ∧
        HasDerivAt liftLog w⁻¹ w ∧
        ContDiffAt ℝ ∞ liftLog w ∧
        w ≠ 0 := by
      intro w hw
      have hw_dist : ‖w - y₀‖ < (3 / 5 : ℝ) * ‖y₀‖ := by
        rw [hy₀_norm]; have h := mem_ball.mp hw; rw [dist_eq_norm] at h; linarith only [h]
      obtain ⟨hslit, harg, hw_lo, hw_hi⟩ := thinSlab_ball_3_5_arg_bound hy₀_ne hw_dist
      have hw_pos : 0 < ‖w‖ := lt_trans (by rw [hy₀_norm]; positivity) hw_lo
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      have hexp : Complex.exp (liftLog w) = w := by
        dsimp [liftLog]; rw [Complex.exp_add, ha_exp, Complex.exp_log (slitPlane_ne_zero hslit)]
        field_simp [hy₀_ne]
      have hre : (liftLog w).re = Real.log ‖w‖ := by
        have h1 : Real.exp (liftLog w).re = ‖w‖ := by rw [← Complex.norm_exp, hexp]
        rw [← Real.log_exp (liftLog w).re, h1]
      have him : (liftLog w).im = φ + Complex.arg (w / y₀) := by
        simp [liftLog, a, Complex.log_im]
      have hlo_rg : r_g_in < ‖w‖ := by
        rw [hy₀_norm] at hw_lo; dsimp [r₀] at hw_lo; linarith only [hmargin_in, hρ_Ioo.1, hw_lo]
      have hhi_rg : ‖w‖ < r_g_out := by
        rw [hy₀_norm] at hw_hi; dsimp [r₀] at hw_hi; linarith only [hmargin_out, hρ_Ioo.2, hw_hi]
      have harg_b := abs_lt.mp harg
      have hdom0 : liftLog w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ :=
        ⟨by rw [hre]; exact Real.log_lt_log hrg_pos hlo_rg,
         by rw [hre]; exact Real.log_lt_log hw_pos hhi_rg,
         by rw [him]; linarith only [hmargin_lo, hφ_Ioo.1, harg_b.1],
         by rw [him]; linarith only [hmargin_hi, hφ_Ioo.2, harg_b.2, Real.pi_pos]⟩
      have hdom1 : liftLog w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ := by
        have hre1 : (liftLog w + logarithmicGraphStep).re = Real.log ‖w‖ := by
          simp [logarithmicGraphStep, hre]
        have him1 : (liftLog w + logarithmicGraphStep).im = φ + Complex.arg (w / y₀) + 2 * Real.pi := by
          simp [logarithmicGraphStep, him]
        exact ⟨by rw [hre1]; exact Real.log_lt_log hrg_pos hlo_rg,
          by rw [hre1]; exact Real.log_lt_log hw_pos hhi_rg,
          by rw [him1]; linarith only [hmargin_lo, hφ_Ioo.1, harg_b.1, Real.pi_pos],
          by rw [him1]; linarith only [hmargin_hi, hφ_Ioo.2, harg_b.2]⟩
      have hderiv : HasDerivAt liftLog w⁻¹ w := by
        have h1 : HasDerivAt (fun t : ℂ => t / y₀) (1 / y₀) w := (hasDerivAt_id w).div_const y₀
        have h2 := (h1.clog hslit).const_add a
        have hval : (1 / y₀) / (w / y₀) = w⁻¹ := by field_simp [hy₀_ne, hw_ne]
        rwa [hval] at h2
      have hana : AnalyticAt ℂ liftLog w :=
        analyticAt_const.add ((analyticAt_id.div_const).clog hslit)
      exact ⟨hdom0, hdom1, hexp, hderiv, hana.contDiffAt.restrict_scalars ℝ, hw_ne⟩
    -- Define the two shifted Cartesian sheets `σ₁ < σ₂` (lower: `liftLog + 2πi`, upper: `liftLog`):
    let σ₁ : ℂ → M := fun w => Ψ₁ (liftLog w + logarithmicGraphStep)
    let σ₂ : ℂ → M := fun w => Ψ₁ (liftLog w)
    let v₁ : ℂ → ℝ := fun w => u₁ (liftLog w + logarithmicGraphStep) - z_mid
    let v₂ : ℂ → ℝ := fun w => u₁ (liftLog w) - z_mid
    have hlift_cont : ContinuousOn liftLog (ball y₀ (3 * r₀)) := fun w hw =>
      (hlift_ctrl w hw).2.2.2.2.1.continuousAt.continuousWithinAt
    have hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)) :=
      mg₁.continuous.comp (hlift_cont.add continuousOn_const) fun w hw => (hlift_ctrl w hw).2.1
    have hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)) :=
      mg₁.continuous.comp hlift_cont fun w hw => (hlift_ctrl w hw).1
    -- Helper: `‖fderiv (f ∘ liftLog) w‖ ≤ ε` for `f = u₁` and `f = u₁ (· + 2πi)`:
    have hfderiv_lift : ∀ (f : ℂ → ℝ) (w : ℂ), w ∈ ball y₀ (3 * r₀) →
        DifferentiableAt ℝ f (liftLog w) →
        fderiv ℝ f (liftLog w) 1 ^ 2 + fderiv ℝ f (liftLog w) I ^ 2 ≤
          ε ^ 2 * Real.exp (2 * (liftLog w).re) →
        ‖fderiv ℝ (fun t => f (liftLog t) - z_mid) w‖ ≤ ε := by
      intro f w hw hdiff hgrad
      obtain ⟨_, _, hexp, hderiv, _, hw_ne⟩ := hlift_ctrl w hw
      have hfd : HasFDerivAt (fun t => f (liftLog t) - z_mid)
          ((fderiv ℝ f (liftLog w)).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ w⁻¹).restrictScalars ℝ)) w :=
        (hdiff.hasFDerivAt.comp w (hderiv.hasFDerivAt.restrictScalars ℝ)).sub_const z_mid
      rw [hfd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hε_pos.le fun v => ?_
      set zc : ℂ := w⁻¹ * v
      have hval : ((fderiv ℝ f (liftLog w)).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ w⁻¹).restrictScalars ℝ)) v =
          fderiv ℝ f (liftLog w) zc := by simp [zc, mul_comm]
      rw [hval, Real.norm_eq_abs, real_linear_complex_expansion (fderiv ℝ f (liftLog w)) zc]
      simp only [smul_eq_mul]
      have hcs : (zc.re * fderiv ℝ f (liftLog w) 1 + zc.im * fderiv ℝ f (liftLog w) I) ^ 2 ≤
          (zc.re ^ 2 + zc.im ^ 2) * (fderiv ℝ f (liftLog w) 1 ^ 2 + fderiv ℝ f (liftLog w) I ^ 2) := by
        nlinarith only [sq_nonneg (zc.re * fderiv ℝ f (liftLog w) I - zc.im * fderiv ℝ f (liftLog w) 1)]
      have hzc_sq : zc.re ^ 2 + zc.im ^ 2 = ‖zc‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hzn : ‖zc‖ = ‖w‖⁻¹ * ‖v‖ := by dsimp [zc]; rw [norm_mul, norm_inv]
      have hnorm_w : ‖w‖ = Real.exp (liftLog w).re := by
        calc ‖w‖ = ‖Complex.exp (liftLog w)‖ := by rw [hexp]
          _ = Real.exp (liftLog w).re := Complex.norm_exp _
      have hexp_sq : (Real.exp (liftLog w).re)⁻¹ ^ 2 * Real.exp (2 * (liftLog w).re) = 1 := by
        rw [inv_pow, ← Real.exp_nat_mul]
        have h2 : ((2 : ℕ) : ℝ) * (liftLog w).re = 2 * (liftLog w).re := by norm_num
        rw [h2, inv_mul_cancel₀ (Real.exp_pos _).ne']
      apply le_of_sq_le_sq _ (mul_nonneg hε_pos.le (norm_nonneg v))
      rw [sq_abs]
      calc (zc.re * fderiv ℝ f (liftLog w) 1 + zc.im * fderiv ℝ f (liftLog w) I) ^ 2
          ≤ ‖zc‖ ^ 2 * (fderiv ℝ f (liftLog w) 1 ^ 2 + fderiv ℝ f (liftLog w) I ^ 2) := by rwa [hzc_sq] at hcs
        _ ≤ ‖zc‖ ^ 2 * (ε ^ 2 * Real.exp (2 * (liftLog w).re)) := mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
        _ = (ε * ‖v‖) ^ 2 * ((Real.exp (liftLog w).re)⁻¹ ^ 2 * Real.exp (2 * (liftLog w).re)) := by
            rw [hzn, hnorm_w, mul_pow]; ring
        _ = (ε * ‖v‖) ^ 2 := by rw [hexp_sq, mul_one]
    have hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
        σ₁ w ∈ V ∧ σ₂ w ∈ V ∧
        Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
        v₁ w < v₂ w ∧
        ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
        ‖fderiv ℝ v₁ w‖ ≤ ε ∧ ‖fderiv ℝ v₂ w‖ ≤ ε := by
      intro w hw
      obtain ⟨hdom0, hdom1, hexp, _, hsm_l, _⟩ := hlift_ctrl w hw
      have hY1 : Y' (σ₁ w) = euclideanGraph v₁ w := by
        have hg := mg₁.graph (liftLog w + logarithmicGraphStep) hdom1
        change Y (σ₁ w) = logarithmicGraph u₁ (liftLog w + logarithmicGraphStep) at hg
        ext j; fin_cases j
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, logarithmicGraph_horizontal_period, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, logarithmicGraph_horizontal_period, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, v₁]
      have hY2 : Y' (σ₂ w) = euclideanGraph v₂ w := by
        have hg := mg₁.graph (liftLog w) hdom0
        change Y (σ₂ w) = logarithmicGraph u₁ (liftLog w) at hg
        ext j; fin_cases j
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, v₂]
      have hv_lt : v₁ w < v₂ w := sub_lt_sub_right (hsep₁ (liftLog w) hdom0 hdom1) z_mid
      have hv1_sm : ContDiffAt ℝ ∞ v₁ w :=
        ((mg₁.smooth _ hdom1).comp w (hsm_l.add contDiffAt_const)).sub contDiffAt_const
      have hv2_sm : ContDiffAt ℝ ∞ v₂ w :=
        ((mg₁.smooth _ hdom0).comp w hsm_l).sub contDiffAt_const
      have hv1_fd : ‖fderiv ℝ v₁ w‖ ≤ ε := by
        have hsh_diff : DifferentiableAt ℝ (fun t => u₁ (t + logarithmicGraphStep)) (liftLog w) :=
          ((mg₁.smooth _ hdom1).differentiableAt (by simp)).comp (liftLog w)
            (differentiableAt_id.add (differentiableAt_const _))
        have hsh_fd : fderiv ℝ (fun t => u₁ (t + logarithmicGraphStep)) (liftLog w) =
            fderiv ℝ u₁ (liftLog w + logarithmicGraphStep) := fderiv_comp_add_right logarithmicGraphStep
        have hsh_re : (liftLog w + logarithmicGraphStep).re = (liftLog w).re := by simp [logarithmicGraphStep]
        exact hfderiv_lift (fun t => u₁ (t + logarithmicGraphStep)) w hw hsh_diff
          (by rw [hsh_fd, ← hsh_re]; exact mg₁.gradient _ hdom1)
      have hv2_fd : ‖fderiv ℝ v₂ w‖ ≤ ε :=
        hfderiv_lift u₁ w hw ((mg₁.smooth _ hdom0).differentiableAt (by simp)) (mg₁.gradient _ hdom0)
      exact ⟨hΨ₁_in_V _ hdom1, hΨ₁_in_V _ hdom0, hY1, hY2, hv_lt, hv1_sm, hv2_sm, hv1_fd, hv2_fd⟩
    -- Check `v₁, v₂` at `y₀`: `liftLog y₀ = a`, so `|v₁ y₀| = |v₂ y₀| ≤ π ε ρ = 5π ε r₀ < (1/4) d₂ r₀`:
    have hlift_y₀ : liftLog y₀ = a := by dsimp [liftLog]; rw [div_self hy₀_ne, Complex.log_one, add_zero]
    have hy₀_mem3 : y₀ ∈ ball y₀ (3 * r₀) := mem_ball_self (by positivity)
    have hgap_a : u (ρ, φ) - u (ρ, φ + 2 * Real.pi) ≤ 2 * Real.pi * (ε * ρ) := by
      have ha0 := (hlift_ctrl y₀ hy₀_mem3).1
      have ha1 := (hlift_ctrl y₀ hy₀_mem3).2.1
      rw [hlift_y₀] at ha0 ha1
      have hg := hstep_gap a ha0 ha1 (2 * Real.pi) (right_mem_Icc.mpr (by positivity))
      have heq1 : a + ((2 * Real.pi : ℝ) : ℂ) * I = (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        dsimp [a]; push_cast; ring
      have hare : a.re = Real.log ρ := by simp [a]
      rw [heq1, hare, Real.exp_log hρ_pos] at hg
      have h1 := (abs_le.mp hg).1
      change u₁ ((Real.log ρ : ℂ) + (φ : ℂ) * I) - u₁ ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I) ≤ _
      linarith only [h1]
    have hv1_y₀ : v₁ y₀ = -(u (ρ, φ) - u (ρ, φ + 2 * Real.pi)) / 2 := by
      dsimp [v₁, z_mid, u]; rw [hlift_y₀]
      have heq : a + logarithmicGraphStep = (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        dsimp [a, logarithmicGraphStep]; push_cast; ring
      rw [heq]; ring
    have hv2_y₀ : v₂ y₀ = (u (ρ, φ) - u (ρ, φ + 2 * Real.pi)) / 2 := by
      dsimp [v₂, z_mid, u]; rw [hlift_y₀]; ring
    have hgap_pos : 0 < u (ρ, φ) - u (ρ, φ + 2 * Real.pi) := by linarith only [hlo_z, hhi_z]
    have hv_y₀_abs : |v₁ y₀| ≤ 5 * Real.pi * ε * r₀ ∧ |v₂ y₀| ≤ 5 * Real.pi * ε * r₀ := by
      have hhalf : (u (ρ, φ) - u (ρ, φ + 2 * Real.pi)) / 2 ≤ 5 * Real.pi * ε * r₀ := by
        dsimp [r₀]; linarith only [hgap_a]
      constructor
      · rw [hv1_y₀, abs_div, abs_neg, abs_of_pos hgap_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact hhalf
      · rw [hv2_y₀, abs_div, abs_of_pos hgap_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact hhalf
    have h5pi_d2 : 5 * Real.pi * ε < d₂ := by
      have hpi := Real.pi_lt_four
      nlinarith only [hpi, hε_d₂, hε_pos, hd₂_pos]
    have hv_y₀_d₂ : |v₁ y₀| < d₂ * r₀ ∧ |v₂ y₀| < d₂ * r₀ := by
      have hmul : 5 * Real.pi * ε * r₀ < d₂ * r₀ := mul_lt_mul_of_pos_right h5pi_d2 hr₀_pos
      exact ⟨hv_y₀_abs.1.trans_lt hmul, hv_y₀_abs.2.trans_lt hmul⟩
    have hmeet₁ : ∃ w₁ ∈ ball y₀ (3 * r₀),
        dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀ := by
      refine ⟨y₀, hy₀_mem3, ?_⟩
      rw [(hσ_spec y₀ hy₀_mem3).2.2.1, dist_eq_norm, ← map_sub]
      have hsq : ‖coordinateToEuclidean (euclideanGraph v₁ y₀ - ![y₀.re, y₀.im, 0])‖ ^ 2 = |v₁ y₀| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
          star_trivial, sq_abs]
        simp [dotProduct, Fin.sum_univ_three, euclideanGraph, sq]
      have hnorm : ‖coordinateToEuclidean (euclideanGraph v₁ y₀ - ![y₀.re, y₀.im, 0])‖ = |v₁ y₀| := by
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (euclideanGraph v₁ y₀ - ![y₀.re, y₀.im, 0])), abs_nonneg (v₁ y₀)]
      rw [hnorm]; exact hv_y₀_d₂.1
    have hmeet₂ : ∃ w₂ ∈ ball y₀ (3 * r₀),
        dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀ := by
      refine ⟨y₀, hy₀_mem3, ?_⟩
      rw [(hσ_spec y₀ hy₀_mem3).2.2.2.1, dist_eq_norm, ← map_sub]
      have hsq : ‖coordinateToEuclidean (euclideanGraph v₂ y₀ - ![y₀.re, y₀.im, 0])‖ ^ 2 = |v₂ y₀| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
          star_trivial, sq_abs]
        simp [dotProduct, Fin.sum_univ_three, euclideanGraph, sq]
      have hnorm : ‖coordinateToEuclidean (euclideanGraph v₂ y₀ - ![y₀.re, y₀.im, 0])‖ = |v₂ y₀| := by
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (euclideanGraph v₂ y₀ - ![y₀.re, y₀.im, 0])), abs_nonneg (v₂ y₀)]
      rw [hnorm]; exact hv_y₀_d₂.2
    -- Connect `σ₁` and `σ₂` inside `V ∩ B_{3 r₀}(0)` via the helical arc at radius `2.2 * r₀`!
    have hconn : ∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
        JoinedIn (V ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂ := by
      let w_c : ℂ := ((11 / 25 : ℝ) : ℂ) * y₀
      have hw_c_mem : w_c ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]
        have hsub : w_c - y₀ = (((11 / 25 - 1 : ℝ)) : ℂ) * y₀ := by dsimp [w_c]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hy₀_norm]
        norm_num; linarith only [hr₀_pos]
      have hwc_norm : ‖w_c‖ = (11 / 5 : ℝ) * r₀ := by
        dsimp [w_c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hy₀_norm]; ring
      have hwc_lift : liftLog w_c = (Real.log ((11 / 5 : ℝ) * r₀) : ℂ) + (φ : ℂ) * I := by
        dsimp [liftLog, w_c]
        have hdiv : (((11 / 25 : ℝ) : ℂ) * y₀) / y₀ = ((11 / 25 : ℝ) : ℂ) := mul_div_cancel_right₀ _ hy₀_ne
        rw [hdiv, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 11 / 25)]
        apply Complex.ext
        · simp only [a, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          rw [← Real.log_mul hρ_pos.ne' (by norm_num)]
          congr 1; dsimp [r₀]; ring
        · simp [a]
      -- Lipschitz bound on `v₂` gives `|v₂ w_c| ≤ |v₂ y₀| + ε * ‖w_c - y₀‖ < r₀ / 5`!
      have hv2_wc : |v₂ w_c| ≤ (5 * Real.pi + 3) * ε * r₀ := by
        have hlip : |v₂ w_c - v₂ y₀| ≤ ε * ‖w_c - y₀‖ := by
          simpa only [Real.norm_eq_abs] using (convex_ball y₀ (3 * r₀)).norm_image_sub_le_of_norm_fderiv_le
            (fun w hw => (hσ_spec w hw).2.2.2.2.2.2.1.differentiableAt (by simp))
            (fun w hw => (hσ_spec w hw).2.2.2.2.2.2.2.2) hy₀_mem3 hw_c_mem
        have hwd : ‖w_c - y₀‖ < 3 * r₀ := by simpa only [mem_ball, dist_eq_norm] using hw_c_mem
        have h1 := (abs_sub_abs_le_abs_sub (v₂ w_c) (v₂ y₀))
        nlinarith only [h1, hlip, hwd, hv_y₀_abs.2, hε_pos]
      -- Build the helical path `t ∈ I → Ψ₁ (liftLog w_c + (2π * t) * I)` from `σ₂ w_c` to `σ₁ w_c`!
      let arc : unitInterval → M := fun t => Ψ₁ (liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I))
      have harc_dom : ∀ t : unitInterval,
          liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I) ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ := by
        intro t
        have h0 := (hlift_ctrl w_c hw_c_mem).1
        have h1 := (hlift_ctrl w_c hw_c_mem).2.1
        refine ⟨by simpa using h0.1, by simpa using h0.2.1, ?_, ?_⟩
        · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
          have ht0 : 0 ≤ 2 * Real.pi * t.1 := mul_nonneg (by positivity) t.2.1
          linarith only [h0.2.2.1, ht0]
        · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
          have h1i := h1.2.2.2
          simp only [logarithmicGraphStep, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
            re_ofNat, im_ofNat, mul_one, mul_zero, add_zero, sub_zero] at h1i
          have ht1 : 2 * Real.pi * t.1 ≤ 2 * Real.pi := by nlinarith only [Real.pi_pos, t.2.2]
          linarith only [h1i, ht1]
      have harc_cont : Continuous arc := by
        have hline : Continuous (fun t : unitInterval => liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I)) :=
          continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const)
        exact mg₁.continuous.comp_continuous hline harc_dom
      have harc_mem : ∀ t : unitInterval,
          arc t ∈ V ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀) := by
        intro t
        refine ⟨hΨ₁_in_V _ (harc_dom t), ?_⟩
        rw [mem_preimage, Function.comp_apply, mem_ball, dist_zero_right]
        set zt : ℂ := liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I)
        have hYg := mg₁.graph zt (harc_dom t)
        change Y (arc t) = logarithmicGraph u₁ zt at hYg
        have hzt_re : zt.re = Real.log ((11 / 5 : ℝ) * r₀) := by simp [zt, hwc_lift]
        have hgap_t : |u₁ zt - u₁ (liftLog w_c)| ≤ 2 * Real.pi * (ε * ((11 / 5 : ℝ) * r₀)) := by
          have hg := hstep_gap (liftLog w_c) (hlift_ctrl w_c hw_c_mem).1 (hlift_ctrl w_c hw_c_mem).2.1
            (2 * Real.pi * t.1) ⟨mul_nonneg (by positivity) t.2.1, by nlinarith only [Real.pi_pos, t.2.2]⟩
          have hre0 : (liftLog w_c).re = Real.log ((11 / 5 : ℝ) * r₀) := by simp [hwc_lift]
          rw [hre0, Real.exp_log (by positivity)] at hg
          have ht_le : 2 * Real.pi * t.1 ≤ 2 * Real.pi := by nlinarith only [Real.pi_pos, t.2.2]
          have hmul : (2 * Real.pi * t.1) * (ε * ((11 / 5 : ℝ) * r₀)) ≤
              (2 * Real.pi) * (ε * ((11 / 5 : ℝ) * r₀)) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
          exact hg.trans hmul
        have hheight_t : |u₁ zt - z_mid| < r₀ / 2 := by
          have htri : |u₁ zt - z_mid| ≤ |u₁ zt - u₁ (liftLog w_c)| + |v₂ w_c| := by
            have := abs_add_le (u₁ zt - u₁ (liftLog w_c)) (u₁ (liftLog w_c) - z_mid)
            simpa [v₂] using this
          have hcoeff : (2 * Real.pi * (11 / 5 : ℝ) + (5 * Real.pi + 3)) * ε < 1 / 2 := by
            have hpi := Real.pi_lt_four
            nlinarith only [hpi, hε_milli, hε_pos]
          have hmul := mul_lt_mul_of_pos_right hcoeff hr₀_pos
          linarith only [htri, hgap_t, hv2_wc, hmul]
        have hsq : ‖coordinateToEuclidean (Y' (arc t))‖ ^ 2 =
            ((11 / 5 : ℝ) * r₀) ^ 2 + (u₁ zt - z_mid) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
            star_trivial]
          simp only [Y', shift, hYg, logarithmicGraph, Pi.sub_apply, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, sub_zero]
          have hexp_sq : (Complex.exp zt).re ^ 2 + (Complex.exp zt).im ^ 2 = ((11 / 5 : ℝ) * r₀) ^ 2 := by
            have h1 : (Complex.exp zt).re ^ 2 + (Complex.exp zt).im ^ 2 = ‖Complex.exp zt‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; ring
            rw [h1, Complex.norm_exp, hzt_re, Real.exp_log (by positivity)]
          nlinarith only [hexp_sq]
        have hlt2 : ‖coordinateToEuclidean (Y' (arc t))‖ ^ 2 < (3 * r₀) ^ 2 := by
          rw [hsq, ← sq_abs (u₁ zt - z_mid)]
          nlinarith only [hheight_t, abs_nonneg (u₁ zt - z_mid), hr₀_pos]
        nlinarith only [hlt2, norm_nonneg (coordinateToEuclidean (Y' (arc t))), hr₀_pos]
      refine ⟨σ₁ w_c, ⟨w_c, hw_c_mem, rfl⟩, σ₂ w_c, ⟨w_c, hw_c_mem, rfl⟩, ?_⟩
      let γ_path : Path (σ₂ w_c) (σ₁ w_c) :=
        { toFun := arc
          continuous_toFun := harc_cont
          source' := by simp [arc, σ₂]
          target' := by simp [arc, σ₁, logarithmicGraphStep] }
      exact JoinedIn.symm ⟨γ_path, harc_mem⟩
    -- Check `q` lies strictly between `v₁` and `v₂` in `ball (y₀, 0) r₀`:
    have hq_Y'_π : spatialGraphProjection 0 1 (Y' q) = y₀ := (hY'_π q).trans hπq
    have hq_bet : v₁ y₀ < Y' q 2 ∧ Y' q 2 < v₂ y₀ := by
      have hYq2 : Y' q 2 = z - z_mid := by simp [Y', shift, hYq_eq, otherHalfBandMap]
      rw [hYq2, hv1_y₀, hv2_y₀]
      dsimp [z_mid]; constructor <;> linarith only [hlo_z, hhi_z]
    have hq_dist : dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ := by
      have hsq : dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) ^ 2 =
          (z - z_mid) ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← map_sub, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial]
        have h0 : Y' q 0 = y₀.re := by
          have := congrArg Complex.re hq_Y'_π
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using this
        have h1 : Y' q 1 = y₀.im := by
          have := congrArg Complex.im hq_Y'_π
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using this
        have h2 : Y' q 2 = z - z_mid := by simp [Y', shift, hYq_eq, otherHalfBandMap]
        simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          h0, h1, h2, sub_self, sub_zero, zero_mul, zero_add]
        ring
      have hz_abs : |z - z_mid| < r₀ / 2 := by
        have h1 : |z - z_mid| < 5 * Real.pi * ε * r₀ := by
          dsimp [z_mid, r₀] at hgap_a ⊢; rw [abs_lt]; constructor <;> linarith only [hlo_z, hhi_z, hgap_a]
        have hcoeff : 5 * Real.pi * ε < 1 / 2 := by
          have hpi := Real.pi_lt_four
          nlinarith only [hpi, hε_milli, hε_pos]
        have h2 : 5 * Real.pi * ε * r₀ < 1 / 2 * r₀ := mul_lt_mul_of_pos_right hcoeff hr₀_pos
        linarith only [h1, h2]
      have hlt2 : dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) ^ 2 < r₀ ^ 2 := by
        rw [hsq, ← sq_abs]; nlinarith only [hz_abs, abs_nonneg (z - z_mid), hr₀_pos]
      nlinarith only [hlt2, dist_nonneg (x := coordinateToEuclidean (Y' q)) (y := coordinateToEuclidean ![y₀.re, y₀.im, 0]), hr₀_pos]
    -- Apply `CM1TheoremIII24Statement` (`hIII24`) to `(Y', V, r₀, y₀)`!
    obtain ⟨hK_inj, hK_reg⟩ := hIII24 M Y' hY'_emb hY'_reg hY'_min V r₀ y₀ openV hr₀_pos hy₀_norm
      ⟨H, hH⟩ hY'_fr σ₁ σ₂ v₁ v₂ hσ₁_cont hσ₂_cont
      (fun w hw =>
        let hs := hσ_spec w hw
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
         hs.2.2.2.2.2.2.2.1.trans (by linarith only [hε_d₂, hd₂_pos]),
         hs.2.2.2.2.2.2.2.2.trans (by linarith only [hε_d₂, hd₂_pos])⟩)
      hmeet₁ hmeet₂ hconn q hqV hq_dist (hq_Y'_π.symm ▸ hq_bet.1) (hq_Y'_π.symm ▸ hq_bet.2)
    -- Apply `thinSlab_cm1_thmIII24_component_covers_ball`!
    have hv_small : ∀ w ∈ ball y₀ (r₀ / 2), |v₁ w| < r₀ / 2 ∧ |v₂ w| < r₀ / 2 := by
      intro w hw
      have hw3 : w ∈ ball y₀ (3 * r₀) := ball_subset_ball (by linarith only [hr₀_pos]) hw
      have hlip₁ : |v₁ w - v₁ y₀| ≤ ε * ‖w - y₀‖ := by
        simpa only [Real.norm_eq_abs] using (convex_ball y₀ (3 * r₀)).norm_image_sub_le_of_norm_fderiv_le
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.1.differentiableAt (by simp))
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.2.2.1) hy₀_mem3 hw3
      have hlip₂ : |v₂ w - v₂ y₀| ≤ ε * ‖w - y₀‖ := by
        simpa only [Real.norm_eq_abs] using (convex_ball y₀ (3 * r₀)).norm_image_sub_le_of_norm_fderiv_le
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.2.1.differentiableAt (by simp))
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.2.2.2) hy₀_mem3 hw3
      have hwd : ‖w - y₀‖ < r₀ / 2 := by simpa only [mem_ball, dist_eq_norm] using hw
      have hcoeff : (5 * Real.pi + 1 / 2) * ε < 1 / 2 := by
        have hpi := Real.pi_lt_four
        nlinarith only [hpi, hε_milli, hε_pos]
      have hmul := mul_lt_mul_of_pos_right hcoeff hr₀_pos
      have hb1 := abs_sub_abs_le_abs_sub (v₁ w) (v₁ y₀)
      have hb2 := abs_sub_abs_le_abs_sub (v₂ w) (v₂ y₀)
      have hεw : ε * ‖w - y₀‖ < (1 / 2) * ε * r₀ := by nlinarith only [hwd, hε_pos]
      constructor
      · linarith only [hb1, hlip₁, hεw, hv_y₀_abs.1, hmul]
      · linarith only [hb2, hlip₂, hεw, hv_y₀_abs.2, hmul]
    obtain ⟨σ, hσ0, hσ_cont, hσ_w⟩ := thinSlab_cm1_thmIII24_component_covers_ball
      hY'_emb hY'_reg openV hV_comp hd₁ hr₀_pos hy₀_norm hY'_fr hσ₁_cont hσ₂_cont
      (fun w hw =>
        let hs := hσ_spec w hw
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
      hv_small hqV hq_Y'_π hq_bet hK_inj hK_reg
    -- Part A: Package `σ` on `ball (π q) ((1/10) * ‖π q‖) = ball y₀ (r₀ / 2)`!
    have hrad_eq : (1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖ = r₀ / 2 := by
      rw [hπq, hy₀_norm]; ring
    have hK_sub_V : connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
        ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q ⊆ V :=
      (connectedComponentIn_subset _ _).trans inter_subset_left
    have hloc_part : ∃ σ : ℂ → M,
        σ (spatialGraphProjection 0 1 (Y q)) = q ∧
        ContinuousOn σ (ball (spatialGraphProjection 0 1 (Y q))
          ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖)) ∧
        ∀ w ∈ ball (spatialGraphProjection 0 1 (Y q))
            ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖),
          σ w ∈ V ∧ spatialGraphProjection 0 1 (Y (σ w)) = w ∧
          LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w) := by
      refine ⟨σ, hπq.symm ▸ hσ0, by rw [hrad_eq, hπq]; exact hσ_cont, fun w hw => ?_⟩
      rw [hrad_eq, hπq] at hw
      obtain ⟨hwK, hwπ, hwloc⟩ := hσ_w w hw
      refine ⟨hK_sub_V hwK, (hY'_π (σ w)).symm.trans hwπ, ?_⟩
      have hfun_eq : (fun m => spatialGraphProjection 0 1 (Y m)) = (fun m => spatialGraphProjection 0 1 (Y' m)) :=
        funext fun m => (hY'_π m).symm
      rwa [hfun_eq]
    -- Part B: Nonvanishing vertical unit normal `N_V q 2 ≠ 0` from injectivity of horizontal tangent map at `q`!
    have hNV_ne : N_V q 2 ≠ 0 := by
      intro hN2
      have hqK : q ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
          ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q :=
        mem_connectedComponentIn ⟨hqV, hq_dist⟩
      have hπq_inj := hK_reg q hqK
      have hπq_surj : Function.Surjective
          (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
          (f := (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)).toLinearMap)).mp hπq_inj
      -- Since `N_V q` is a unit vector with `N_V q 2 = 0`, `w_n := N_V q 0 + i * N_V q 1 ≠ 0` lies in `ℂ`!
      obtain ⟨hN_norm, d_c, hd_reg, hq_src, hd_orth⟩ := hNV_unit q hqV
      let w_n : ℂ := ⟨N_V q 0, N_V q 1⟩
      have hwn_ne : w_n ≠ 0 := by
        intro hw0
        have h0 : N_V q 0 = 0 := congrArg Complex.re hw0
        have h1 : N_V q 1 = 0 := congrArg Complex.im hw0
        have hsq : ‖N_V q‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [star_trivial, dotProduct, Fin.sum_univ_three, h0, h1, hN2]
        rw [hN_norm] at hsq; norm_num at hsq
      -- By surjectivity, pick tangent vector `v` in `chartAt ℂ q` projecting to `w_n`!
      obtain ⟨v, hv⟩ := hπq_surj w_n
      -- Express `fderiv (Y ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) v` in `d_c` via the smooth chart transition!
      let c := chartAt ℂ q
      let z_c := c q
      have hqc : q ∈ c.source := mem_chart_source ℂ q
      have hzc : z_c ∈ c.target := c.map_source hqc
      let k := c.symm.trans d_c
      have hzc_k : z_c ∈ k.source := ⟨hzc, by change c.symm (c q) ∈ d_c.source; rwa [c.left_inv hqc]⟩
      have hk_diff : DifferentiableAt ℝ k z_c :=
        (regularImmersionChart_transition (regular q) hd_reg hzc_k).differentiableAt (by simp)
      have hgerm : Y ∘ c.symm =ᶠ[𝓝 z_c] (Y ∘ d_c.symm) ∘ k := by
        filter_upwards [k.open_source.mem_nhds hzc_k] with w hw
        exact (congrArg Y (d_c.left_inv hw.2)).symm
      have hk_val : k z_c = d_c q := congrArg d_c (c.left_inv hqc)
      have hYc_fd : fderiv ℝ (Y ∘ c.symm) z_c v = fderiv ℝ (Y ∘ d_c.symm) (d_c q) (fderiv ℝ k z_c v) := by
        have h1 : HasFDerivAt (Y ∘ c.symm) ((fderiv ℝ (Y ∘ d_c.symm) (k z_c)).comp (fderiv ℝ k z_c)) z_c :=
          (((hd_reg (k z_c) (hk_val.symm ▸ d_c.map_source hq_src)).1.differentiableAt (by simp)).hasFDerivAt.comp
            z_c hk_diff.hasFDerivAt).congr_of_eventuallyEq hgerm
        rw [h1.fderiv, ContinuousLinearMap.comp_apply, hk_val]
      -- Now `⟪N_V q, coordinateToEuclidean (fderiv (Y ∘ c.symm) z_c v)⟫ = 0`, yet it equals `N_V q 0 ^ 2 + N_V q 1 ^ 2 = 1`!
      have horth := hd_orth (fderiv ℝ k z_c v)
      have hcomp_euc : fderiv ℝ (coordinateToEuclidean ∘ Y ∘ d_c.symm) (d_c q) (fderiv ℝ k z_c v) =
          coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z_c v) := by
        rw [hYc_fd]
        have hd := (coordinateToEuclidean.hasFDerivAt.comp (d_c q)
          ((hd_reg (d_c q) (d_c.map_source hq_src)).1.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ d_c.symm)) (d_c q) _ = _
        rw [hd]; rfl
      rw [hcomp_euc] at horth
      have hπ_same : (spatialGraphProjection 0 1 ∘ Y') ∘ c.symm = spatialGraphProjection 0 1 ∘ (Y ∘ c.symm) :=
        funext fun w => hY'_π (c.symm w)
      rw [hπ_same] at hv
      have hπ_fd : fderiv ℝ (spatialGraphProjection 0 1 ∘ (Y ∘ c.symm)) z_c v =
          spatialGraphProjection 0 1 (fderiv ℝ (Y ∘ c.symm) z_c v) := by
        have hd := ((spatialGraphProjection 0 1).hasFDerivAt.comp z_c
          ((regular q z_c hzc).1.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hd]; rfl
      rw [hπ_fd] at hv
      have hv0 : fderiv ℝ (Y ∘ c.symm) z_c v 0 = N_V q 0 := by
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, w_n] using congrArg Complex.re hv
      have hv1 : fderiv ℝ (Y ∘ c.symm) z_c v 1 = N_V q 1 := by
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, w_n] using congrArg Complex.im hv
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
        hv0, hv1, hN2, mul_zero, add_zero] at horth
      have hsum_sq : N_V q 0 * N_V q 0 + N_V q 1 * N_V q 1 = 0 := horth
      have h0 : N_V q 0 = 0 := by nlinarith only [hsum_sq, sq_nonneg (N_V q 0), sq_nonneg (N_V q 1)]
      have h1 : N_V q 1 = 0 := by nlinarith only [hsum_sq, sq_nonneg (N_V q 0), sq_nonneg (N_V q 1)]
      exact hwn_ne (Complex.ext h0 h1)
    exact ⟨hloc_part, hNV_ne⟩
  exact ⟨OtherHalfLocalHorizGraph.of_proportional hr_in (by norm_num : (0 : ℝ) < 1 / 10)
    (fun q hqV hqE => (hpoint q hqV hqE).1),
    fun q hqV hqE => (hpoint q hqV hqE).2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_smooth_graph_image_isOpen
#print axioms TwoAxisHelicoid.thinSlab_cm1_thmIII24_component_covers_ball
#print axioms TwoAxisHelicoid.thinSlab_local_horiz_graph_of_cm1_thmIII24
