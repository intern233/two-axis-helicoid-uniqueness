import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.TwoAxisBlowdownThirdAxisMiss
import TwoAxisHelicoid.LemmaOneTenRadoContact
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Track A2-4: Flat-Plane Normal Classification, Unique Singular Point Per Plane, and Global Foliation Rigidity

This module builds directly on `TwoAxisLeafDoubleSheet`, `TwoAxisSingularSmoothLeaf`,
`TwoAxisSingularDiskPlane`, `TwoAxisBlowdownThirdAxisMiss`, and `PaperTwoAxisFoliationRigidity`
(zero `TraceData`, pure standard axioms `[propext, Classical.choice, Quot.sound]`).

It establishes four core geometric pillars of the global blowdown foliation for any raw normalized
two-axis `PaperSurface` `s` (`x1Axis ∪ x3Axis ⊆ s.image`):

1. **Flat-plane singular discreteness & normal classification**
   (`flat_plane_singular_isolated`, `flat_plane_singular_countable`,
   `flat_plane_normal_discrete_axes`, `flat_plane_nonzero_normal_x1_or_x3`):
   for any `IsFlatBlowdownPlane A n₀ c₀`, every nonzero singular point `x₀ ∈ P ∩ S` is isolated in
   `P ∩ S` (hence `(P ∩ S).Countable`), `n₀ ∈ {±e₁, ±e₂, ±e₃}`, and if `c₀ ≠ 0` and `S` avoids
   `x2Axis \ {0}` then `n₀ ∈ {±e₁, ±e₃}`.
2. **Unique singular point per nonzero horizontal / `x₁` flat plane**
   (`horizontal_plane_unique_singular_point`, `x1_plane_unique_singular_point`):
   using the two-disk decomposition `s.axisComplement = D₁ ⊔ D₂`, half-turn swap (`R₃` / `R₁`),
   and CM IV Corollary 0.4 (`TwoNearSheetsCurvatureEstimate`, verified unconditionally in
   `PaperTwoNearSheetsCenterCurvature.two_near_sheets_center_curvature`), every horizontal flat
   plane `{y | y 2 = c}` (`c ≠ 0`) meets `S` ONLY at `(0, 0, c)` (and symmetrically every
   `x₁`-plane `{y | y 0 = c}`, `c ≠ 0`, meets `S` ONLY at `(c, 0, 0)`).
3. **Zero-plane regularity via `N`-step radial graph marching + Track A1**
   (`regular_horizontal_graph_on_compact_disk`, `zero_plane_no_nonzero_singular_of_dense_horizontal_planes`,
   `x1_zero_plane_no_nonzero_singular_of_dense_x1_planes`):
   whenever horizontal flat planes `{y | y 2 = c}` with `S ∩ {y | y 2 = c} ⊆ x3Axis` exist for
   arbitrarily small `c > 0`, `blowdown_one_sided_regular_of_two_ordered_graphs` excludes every
   nonzero singular point on `{y | y 2 = 0}` (`S ∩ {y | y 2 = 0} ⊆ {0}`), and symmetrically for `x₁`.
4. **Complete horizontal / `x₁` blowdown assembly**
   (`paper_two_axis_horizontal_foliation_assembly`, `paper_two_axis_x1_foliation_assembly`):
   when all regular points `L \ S` have horizontal (resp. `e₁⊥`) tangent planes, automatically
   `S = x3Axis ∧ L = univ` with horizontal tangent basis `![1, 0, 0], ![0, 1, 0] ∈ A.tangentPlane x`
   (matching `PaperVerticalProfileDichotomy.HasVerticalBlowdownLimit` and `HasCoordinateBlowdownCurvature 2`),
   and symmetrically `S = x1Axis ∧ L = univ` (matching `HasCoordinateBlowdownCurvature 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "E3" => SurfaceEuclideanSpace

/-! ### Part 0: Flat Blowdown Planes and CM IV Corollary 0.4 Interface -/

/-- A blowdown plane `P = {y : E3 | ⟪y, n₀⟫ = c₀}` contained in `L`, meeting `L \ S`, whose
regular leaves stay tangent to `n₀⊥`. -/
def IsFlatBlowdownPlane {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (n₀ : E3) (c₀ : ℝ) : Prop :=
  ‖n₀‖ = 1 ∧
  {y : E3 | ⟪y, n₀⟫ = c₀} ⊆ L ∧
  (∃ y₀ ∈ L \ S, ⟪y₀, n₀⟫ = c₀) ∧
  (∀ y ∈ L \ S, ⟪y, n₀⟫ = c₀ → ∀ z ∈ A.leaf y, ∀ v ∈ A.tangentPlane z,
    ⟪coordinateToEuclidean v, n₀⟫ = 0)

/-- Exact transverse disk-cut predicate matching `PaperFlatSeparatorCenterCM.regularDiskCutAt`. -/
def TransverseDiskCutAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ) (c : E3) (ρ : ℝ) : Prop :=
  let X := coordinateToEuclidean ∘ Y
  (∀ q : M, dist (X q) c = ρ → ∃ p : M, q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
      ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v), c - X q⟫ ≠ 0) ∧
    ∀ p : M, X p ∈ ball c ρ → let V := connectedComponentIn (X ⁻¹' ball c ρ) p
      (∀ q ∈ frontier V, X q ∈ sphere c ρ) ∧ ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure V,
        ∀ z, z.val ∈ ball (0 : ℂ) 1 ↔ (D z).val ∈ V

/-- Exact two-sheet center curvature estimate (CM IV Corollary 0.4), matching
`PaperTwoNearSheetsCenterCurvature.two_near_sheets_center_curvature`. -/
def TwoNearSheetsCurvatureEstimate : Prop :=
  ∃ k A : ℝ, 0 < k ∧ k ≤ 1 / 16 ∧ 1 < A ∧
    ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
      {Y : M → Fin 3 → ℝ} (_ : IsClosedEmbedding Y) (_ : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
      (_ : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0)
      {c : E3} {r R : ℝ} (_ : 0 < r) (_ : A * r < R) (_ : TransverseDiskCutAt Y c R)
      {p q : M},
      let X := coordinateToEuclidean ∘ Y
      let U := connectedComponentIn (X ⁻¹' ball c R) p
      X p ∈ ball c (k * r) → X q ∈ ball c (k * r) → q ∉ U → (∀ m ∈ U, Joined q m) →
      (∀ d ∈ ball c r, ∃ ρ ∈ Ioo (2 * r) (3 * r), TransverseDiskCutAt Y d ρ) →
      surfaceCurvatureScale Y p ≤ r⁻¹

/-! ### Part 1: Singular Discreteness and Normal Classification for a Flat Blowdown Plane -/

private lemma e1_norm_eq_one : ‖e1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e1, norm_coord_sq]; norm_num

private lemma e2_norm_eq_one : ‖e2‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e2, norm_coord_sq]; norm_num

private lemma e3_norm_eq_one : ‖e3‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e3, norm_coord_sq]; norm_num

private lemma inner_e1_eq (y : E3) : ⟪y, e1⟫ = y 0 := by
  rw [inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]

private lemma inner_e2_eq (y : E3) : ⟪y, e2⟫ = y 1 := by
  rw [inner_eq_dot]; simp [e2, dotProduct, Fin.sum_univ_three]

private lemma inner_e3_eq (y : E3) : ⟪y, e3⟫ = y 2 := by
  rw [inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]

/-- Every nonzero singular point `x₀ ∈ P ∩ S` of a flat blowdown plane `P = {y | ⟪y, n₀⟫ = c₀}`
is isolated in `P ∩ S`: there exists `δ > 0` such that `(P ∩ ball x₀ δ) \ {x₀} ⊆ L \ S`. -/
theorem flat_plane_singular_isolated
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} {c₀ : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c₀)
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) (hx₀_P : ⟪x₀, n₀⟫ = c₀) :
    ∃ δ > 0, ∀ y : E3, ⟪y, n₀⟫ = c₀ → y ∈ ball x₀ δ → y ≠ x₀ → y ∈ L \ S := by
  obtain ⟨hn₀_unit, _, _, hflat_tan⟩ := hflat
  obtain ⟨r₀, T_lim, u_ext, y₀, _, _, hr₀_pos, _, hT_orth, _, _, _, hu0, hu_sm_min, _, hy₀_reg,
      hall_leaf, _⟩ :=
    paper_singular_blowdown_smooth_extended_leaf cm s a shrinks hfiner A
      blowup regular hits outside hx₀_S hx₀_ne
  let X_gr : ℂ → Fin 3 → ℝ := fun w => WithLp.ofLp x₀ + T_lim.symm ![w.re, w.im, u_ext w]
  have hX_eucl (w : ℂ) : coordinateToEuclidean (X_gr w) =
      x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) := by
    apply PiLp.ext; intro j; simp [X_gr, coordinateToEuclidean]
  have hX_0 : X_gr 0 = WithLp.ofLp x₀ := by
    have h0v : (![(0 : ℂ).re, (0 : ℂ).im, u_ext 0] : Fin 3 → ℝ) = 0 := by
      ext j; fin_cases j <;> simp [hu0]
    rw [show X_gr 0 = WithLp.ofLp x₀ + T_lim.symm ![(0 : ℂ).re, (0 : ℂ).im, u_ext 0] from rfl,
      h0v, map_zero, add_zero]
  have hX_sm : ∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ X_gr w := by
    intro w hw
    exact contDiffAt_const.add
      (T_lim.symm.contDiff.contDiffAt.comp w (euclideanGraph_contDiffAt (hu_sm_min w hw).1))
  have hX_inj : ∀ w ∈ ball (0 : ℂ) r₀, Injective (fderiv ℝ X_gr w) := by
    intro w hw
    have hgd := (euclideanGraph_contDiffAt (hu_sm_min w hw).1).differentiableAt (by simp)
    have hfd : fderiv ℝ X_gr w = T_lim.symm.toContinuousLinearMap.comp (fderiv ℝ (euclideanGraph u_ext) w) := by
      have h1 : HasFDerivAt X_gr (T_lim.symm.toContinuousLinearMap.comp (fderiv ℝ (euclideanGraph u_ext) w)) w :=
        (T_lim.symm.hasFDerivAt.comp w hgd.hasFDerivAt).const_add (WithLp.ofLp x₀)
      exact h1.fderiv
    rw [hfd]
    intro v₁ v₂ hv
    have h1 : (fderiv ℝ (euclideanGraph u_ext) w) v₁ = (fderiv ℝ (euclideanGraph u_ext) w) v₂ :=
      T_lim.symm.injective hv
    have hproj : spatialGraphProjection 0 1 ∘ euclideanGraph u_ext = id := by
      funext z; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
    have h2 : (spatialGraphProjection 0 1).comp (fderiv ℝ (euclideanGraph u_ext) w) =
        ContinuousLinearMap.id ℝ ℂ := by
      have hc := ((spatialGraphProjection 0 1).hasFDerivAt.comp w hgd.hasFDerivAt)
      rw [hproj] at hc
      exact hc.unique (hasFDerivAt_id w)
    have hv1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₁) h2
    have hv2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₂) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv1 hv2
    rw [← hv1, ← hv2, h1]
  have hX_min : ∀ w ∈ ball (0 : ℂ) r₀, coordinateMeanCurvature X_gr w = 0 := by
    intro w hw
    have hdot_symm : ∀ u v, T_lim.symm u ⬝ᵥ T_lim.symm v = (1 : ℝ) * (u ⬝ᵥ v) := fun u v => by
      rw [one_mul]
      have h1 := hT_orth (T_lim.symm u) (T_lim.symm v)
      rw [T_lim.apply_symm_apply, T_lim.apply_symm_apply] at h1
      exact h1.symm
    have hmin_eucl : coordinateMeanCurvature (euclideanGraph u_ext) w = 0 :=
      (euclideanGraph_zero_mean_curvature_iff ((hu_sm_min w hw).1.of_le (by norm_num))).mpr
        (hu_sm_min w hw).2
    have hmin_rot : coordinateMeanCurvature (T_lim.symm ∘ euclideanGraph u_ext) w = 0 :=
      coordinate_minimal_linear_similarity T_lim.symm hdot_symm hmin_eucl
    have htr : X_gr = fun z => (1 : ℝ) • ((T_lim.symm ∘ euclideanGraph u_ext) z - (-WithLp.ofLp x₀)) := by
      ext z j; simp [X_gr, euclideanGraph]; ring
    rw [htr]
    exact coordinate_minimal_dilation_translation one_ne_zero (-WithLp.ofLp x₀) hmin_rot
  -- Step 1: `X_gr` must hit `P` at some nonzero `w₁ ∈ ball 0 r₀ \ {0}` (by `lemma110_rado_linear_contact`)!
  let ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ := (innerSL ℝ n₀).comp coordinateToEuclidean.toContinuousLinearMap
  have hℓ_apply (v : Fin 3 → ℝ) : ℓ v = ⟪coordinateToEuclidean v, n₀⟫ := by
    simp [ℓ, real_inner_comm]
  have hℓ0 : ℓ (X_gr 0) = c₀ := by
    rw [hℓ_apply, hX_0]; exact hx₀_P
  have hhit : ∃ w₁ ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ⟪coordinateToEuclidean (X_gr w₁), n₀⟫ = c₀ := by
    by_contra hno
    push Not at hno
    have hpunc_conn : IsPreconnected (ball (0 : ℂ) r₀ \ {(0 : ℂ)}) := by
      have hC : IsConnected (({0}ᶜ : Set ℂ)) :=
        isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
      have h1 : IsPreconnected (ball (0 : ℂ) r₀ \ {(0 : ℂ)}) := by
        let φ : ℂ → ℂ := fun z => ((r₀ / 2) / (1 + ‖z‖)) • z
        -- Simpler: use polar coordinates `(r, θ) ↦ r * exp(i θ)` on `Ioo 0 r₀ × univ`!
        let ψ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
        have hψ_cont : Continuous ψ := by fun_prop
        have himg : ψ '' (Ioo (0 : ℝ) r₀ ×ˢ (univ : Set ℝ)) = ball (0 : ℂ) r₀ \ {(0 : ℂ)} := by
          ext z; constructor
          · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrr⟩, _⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrr
            · intro hz0
              have := congrArg norm hz0
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                Complex.norm_exp_ofReal_mul_I, mul_one, norm_zero] at this
              linarith
          · rintro ⟨hzb, hzne⟩
            refine ⟨(‖z‖, Complex.arg z), ⟨⟨norm_pos_iff.mpr hzne, mem_ball_zero_iff.mp hzb⟩, trivial⟩, ?_⟩
            exact Complex.norm_mul_exp_arg_mul_I z
        rw [← himg]
        exact (isPreconnected_Ioo.prod isPreconnected_univ).image ψ hψ_cont.continuousOn
      exact h1
    have hcont_f : ContinuousOn (fun w => ℓ (X_gr w) - c₀) (ball (0 : ℂ) r₀ \ {(0 : ℂ)}) :=
      fun w hw => ((ℓ.continuous.continuousAt.comp (hX_sm w hw.1).continuousAt).sub continuousAt_const).continuousWithinAt
    have hne_zero : ∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ℓ (X_gr w) - c₀ ≠ 0 := fun w hw h0 =>
      hno w hw (by rw [← hℓ_apply]; linarith)
    have hconst_sign : (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, 0 < ℓ (X_gr w) - c₀) ∨
        (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ℓ (X_gr w) - c₀ < 0) := by
      let U₁ := {w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} | 0 < ℓ (X_gr w) - c₀}
      let U₂ := {w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} | ℓ (X_gr w) - c₀ < 0}
      have h0_ex : ∃ w₀ ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, True :=
        ⟨((r₀ / 2 : ℝ) : ℂ), ⟨by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith, Complex.ofReal_ne_zero.mpr (by positivity)⟩, trivial⟩
      obtain ⟨w₀, hw₀, _⟩ := h0_ex
      have hopen1 : IsOpen ((ball (0 : ℂ) r₀ \ {(0 : ℂ)}) ∩ (fun w => ℓ (X_gr w) - c₀) ⁻¹' Ioi 0) :=
        hcont_f.isOpen_inter_preimage (isOpen_ball.sdiff isClosed_singleton) isOpen_Ioi
      have hopen2 : IsOpen ((ball (0 : ℂ) r₀ \ {(0 : ℂ)}) ∩ (fun w => ℓ (X_gr w) - c₀) ⁻¹' Iio 0) :=
        hcont_f.isOpen_inter_preimage (isOpen_ball.sdiff isClosed_singleton) isOpen_Iio
      have hcov : ball (0 : ℂ) r₀ \ {(0 : ℂ)} ⊆ U₁ ∪ U₂ := fun w hw => by
        rcases lt_or_gt_of_ne (hne_zero w hw) with hlt | hgt
        · exact Or.inr ⟨hw, hlt⟩
        · exact Or.inl ⟨hw, hgt⟩
      rcases lt_or_gt_of_ne (hne_zero w₀ hw₀) with hlt | hgt
      · right
        intro w hw
        by_contra hge
        have hpos : 0 < ℓ (X_gr w) - c₀ := lt_of_le_of_ne (not_lt.mp hge) (hne_zero w hw).symm
        obtain ⟨z, _, h1, h2⟩ := hpunc_conn U₁ U₂ hopen1 hopen2 hcov ⟨w, hw, hw, hpos⟩ ⟨w₀, hw₀, hw₀, hlt⟩
        linarith [h1.2, h2.2]
      · left
        intro w hw
        by_contra hle
        have hneg : ℓ (X_gr w) - c₀ < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne_zero w hw)
        obtain ⟨z, _, h1, h2⟩ := hpunc_conn U₁ U₂ hopen1 hopen2 hcov ⟨w₀, hw₀, hw₀, hgt⟩ ⟨w, hw, hw, hneg⟩
        linarith [h1.2, h2.2]
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr₀_pos
    have hev_eq : ∀ᶠ w in 𝓝 (0 : ℂ), ℓ (X_gr w) = c₀ := by
      rcases hconst_sign with hpos | hneg
      · have hmax : ∀ᶠ w in 𝓝 (0 : ℂ), (-ℓ) (X_gr w) ≤ (-ℓ) (X_gr 0) := by
          filter_upwards [isOpen_ball.mem_nhds h0b] with w hw
          by_cases h0 : w = 0
          · subst h0; exact le_rfl
          · simp only [_root_.neg_apply, neg_le_neg_iff, hℓ0]; linarith [hpos w ⟨hw, h0⟩]
        have heq := lemma110_rado_linear_contact ((hX_sm 0 h0b).of_le (by simp)) (hX_inj 0 h0b)
          (Filter.mem_of_superset (isOpen_ball.mem_nhds h0b) hX_min) (-ℓ) hmax
        filter_upwards [heq] with w hw
        simp only [_root_.neg_apply, neg_inj, hℓ0] at hw; exact hw
      · have hmax : ∀ᶠ w in 𝓝 (0 : ℂ), ℓ (X_gr w) ≤ ℓ (X_gr 0) := by
          filter_upwards [isOpen_ball.mem_nhds h0b] with w hw
          by_cases h0 : w = 0
          · subst h0; exact le_rfl
          · rw [hℓ0]; linarith [hneg w ⟨hw, h0⟩]
        have heq := lemma110_rado_linear_contact ((hX_sm 0 h0b).of_le (by simp)) (hX_inj 0 h0b)
          (Filter.mem_of_superset (isOpen_ball.mem_nhds h0b) hX_min) ℓ hmax
        filter_upwards [heq] with w hw; rwa [hℓ0] at hw
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds h0b) hev_eq)
    let w' : ℂ := ((min (δ / 2) (r₀ / 2) : ℝ) : ℂ)
    have hw'_in : w' ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hw'_ne : w' ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact hne_zero w' ⟨(hδ_sub hw'_in).1, hw'_ne⟩ (sub_eq_zero.mpr (hδ_sub hw'_in).2)
  -- Step 2: Since `X_gr w₁ ∈ A.leaf y₀ ∩ (P \ S)`, `A.leaf y₀ ⊆ P`, hence ALL of `X_gr '' ball 0 r₀ ⊆ P`!
  obtain ⟨w₁, hw₁, hw₁_P⟩ := hhit
  let y₁ : E3 := coordinateToEuclidean (X_gr w₁)
  have hy₁_leaf : y₁ ∈ A.leaf y₀ := by
    change coordinateToEuclidean (X_gr w₁) ∈ A.leaf y₀
    rw [hX_eucl]; exact hall_leaf w₁ hw₁
  have hy₁_reg : y₁ ∈ L \ S := A.leaf_subset_regular hy₀_reg hy₁_leaf
  have hleaf_eq : A.leaf y₁ = A.leaf y₀ :=
    (A.leaf_eq_or_disjoint y₁ y₀).resolve_right (Set.not_disjoint_iff.mpr ⟨y₁, A.mem_leaf_self y₁, hy₁_leaf⟩)
  have hleaf_P : A.leaf y₁ ⊆ {y : E3 | ⟪y, n₀⟫ = c₀} := by
    have h1 := A.leaf_contained_in_plane_of_constant_normal y₁ n₀ (hflat_tan y₁ hy₁_reg hw₁_P)
    intro y hy; change ⟪y, n₀⟫ = c₀; rw [← hw₁_P]; exact h1 y hy
  have hX_in_P : ∀ w ∈ ball (0 : ℂ) r₀, ⟪coordinateToEuclidean (X_gr w), n₀⟫ = c₀ := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; rw [hX_0]; exact hx₀_P
    · have hmem : coordinateToEuclidean (X_gr w) ∈ A.leaf y₁ := by
        rw [hleaf_eq, hX_eucl]; exact hall_leaf w ⟨hw, hw0⟩
      exact hleaf_P hmem
  -- Step 3: `w ↦ X_gr w - x₀` maps `ball 0 r₀` into the 2D subspace `normalReferencePlane n₀` with
  -- bijective derivative at `0`, so its image contains an open ball around `0` in `normalReferencePlane n₀`!
  let K := normalReferencePlane n₀
  let φ : ℂ → K := fun w => K.orthogonalProjectionOnto (coordinateToEuclidean (X_gr w) - x₀)
  have hφ_val (w : ℂ) (hw : w ∈ ball (0 : ℂ) r₀) : (φ w : E3) = coordinateToEuclidean (X_gr w) - x₀ := by
    have h0 : ⟪coordinateToEuclidean (X_gr w) - x₀, n₀⟫ = 0 := by
      rw [inner_sub_left, hX_in_P w hw, hx₀_P, sub_self]
    change ((K.orthogonalProjectionOnto (coordinateToEuclidean (X_gr w) - x₀)) : E3) = _
    rw [normalReferencePlane_projection hn₀_unit]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm, h0, zero_smul, sub_zero]
  have hφ_0 : φ 0 = 0 := by
    apply Subtype.ext; rw [hφ_val 0 (mem_ball_self hr₀_pos), hX_0]; simp
  have hφ_sm : ContDiffAt ℝ ∞ φ 0 := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr₀_pos
    exact K.orthogonalProjectionOnto.contDiff.contDiffAt.comp 0
      ((coordinateToEuclidean.contDiff.contDiffAt.comp 0 (hX_sm 0 h0b)).sub contDiffAt_const)
  have hφ_inj : Injective (fderiv ℝ φ 0) := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr₀_pos
    have hcoe_eq : (fun w => (φ w : E3)) =ᶠ[𝓝 (0 : ℂ)] fun w => coordinateToEuclidean (X_gr w) - x₀ :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds h0b) fun w hw => hφ_val w hw
    have hd1 : HasFDerivAt (fun w => (φ w : E3)) (K.subtypeL.comp (fderiv ℝ φ 0)) 0 :=
      K.subtypeL.hasFDerivAt.comp 0 (hφ_sm.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun w => coordinateToEuclidean (X_gr w) - x₀)
        (coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ X_gr 0)) 0 :=
      (coordinateToEuclidean.hasFDerivAt.comp 0
        ((hX_sm 0 h0b).differentiableAt (by simp)).hasFDerivAt).sub_const x₀
    have hfd_eq := (hd1.congr_of_eventuallyEq hcoe_eq.symm).unique hd2
    intro v₁ v₂ hv
    have h1 : (fderiv ℝ φ 0 v₁ : E3) = coordinateToEuclidean (fderiv ℝ X_gr 0 v₁) :=
      congrArg (fun L : ℂ →L[ℝ] E3 => L v₁) hfd_eq
    have h2 : (fderiv ℝ φ 0 v₂ : E3) = coordinateToEuclidean (fderiv ℝ X_gr 0 v₂) :=
      congrArg (fun L : ℂ →L[ℝ] E3 => L v₂) hfd_eq
    have h3 : coordinateToEuclidean (fderiv ℝ X_gr 0 v₁) = coordinateToEuclidean (fderiv ℝ X_gr 0 v₂) := by
      rw [← h1, ← h2, hv]
    exact hX_inj 0 h0b (surfaceCartesianEquiv.symm.injective h3)
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ K := by
    rw [Complex.finrank_real_complex, normalReferencePlane_finrank hn₀_unit]
  have hφ_bij : Bijective (fderiv ℝ φ 0) :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hφ_inj⟩
  let eL : ℂ ≃L[ℝ] K := (LinearEquiv.ofBijective (fderiv ℝ φ 0).toLinearMap hφ_bij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt φ eL.toContinuousLinearMap 0 := hφ_sm.hasStrictFDerivAt (by simp)
  have himg_nhds : φ '' ball (0 : ℂ) r₀ ∈ 𝓝 (0 : K) := by
    rw [← hφ_0, ← hStrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  refine ⟨δ, hδ_pos, fun y hyP hyball hyne => ?_⟩
  have hyK : y - x₀ ∈ K := (normalReferencePlane_mem n₀ _).mpr (by rw [inner_sub_left, hyP, hx₀_P, sub_self])
  have hy_in : (⟨y - x₀, hyK⟩ : K) ∈ ball (0 : K) δ := by
    rw [mem_ball_zero_iff]; exact mem_ball.mp hyball
  obtain ⟨w, hw_ball, hw_eq⟩ := hδ_sub hy_in
  have hXw_eq : coordinateToEuclidean (X_gr w) = y := by
    have h1 := congrArg Subtype.val hw_eq
    rw [hφ_val w hw_ball] at h1
    exact sub_left_inj.mp h1
  have hw_ne : w ≠ 0 := by
    intro hw0; subst hw0; rw [hX_0] at hXw_eq; exact hyne hXw_eq.symm
  rw [← hXw_eq, hX_eucl]
  exact A.leaf_subset_regular hy₀_reg (hall_leaf w ⟨hw_ball, hw_ne⟩)

/-- Any discrete subset of `E3` (every point has an isolating open ball) is countable. -/
private lemma countable_of_isolated_E3 {T : Set E3}
    (hdisc : ∀ x ∈ T, ∃ δ > 0, T ∩ ball x δ = {x}) : T.Countable := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E3
  have hex : ∀ x : T, ∃ d ∈ D, d ∈ ball x.1 ((hdisc x.1 x.2).choose / 2) := fun x => by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (ball x.1 ((hdisc x.1 x.2).choose / 2))
      isOpen_ball ⟨x.1, mem_ball_self (half_pos (hdisc x.1 x.2).choose_spec.1)⟩
    exact ⟨d, hdD, hdB⟩
  let f : T → D := fun x => ⟨(hex x).choose, (hex x).choose_spec.1⟩
  have hf_inj : Injective f := by
    intro x y hxy
    have hzx : (f x : E3) ∈ ball x.1 ((hdisc x.1 x.2).choose / 2) := (hex x).choose_spec.2
    have hzy : (f x : E3) ∈ ball y.1 ((hdisc y.1 y.2).choose / 2) := hxy ▸ (hex y).choose_spec.2
    have htri := dist_triangle x.1 (f x : E3) y.1
    rw [dist_comm x.1 (f x : E3)] at htri
    rcases le_total (hdisc x.1 x.2).choose (hdisc y.1 y.2).choose with hle | hle
    · have hx_in : x.1 ∈ T ∩ ball y.1 (hdisc y.1 y.2).choose :=
        ⟨x.2, mem_ball.mpr (by linarith [mem_ball.mp hzx, mem_ball.mp hzy])⟩
      rw [(hdisc y.1 y.2).choose_spec.2] at hx_in; exact Subtype.ext hx_in
    · have hy_in : y.1 ∈ T ∩ ball x.1 (hdisc x.1 x.2).choose :=
        ⟨y.2, mem_ball.mpr (by rw [dist_comm]; linarith [mem_ball.mp hzx, mem_ball.mp hzy])⟩
      rw [(hdisc x.1 x.2).choose_spec.2] at hy_in; exact (Subtype.ext hy_in).symm
  have : Countable D := Set.countable_coe_iff.mpr hD_cnt
  exact Set.countable_coe_iff.mp (hf_inj.countable)

/-- The singular slice `S ∩ P` of a flat blowdown plane `P = {y | ⟪y, n₀⟫ = c₀}` is countable. -/
theorem flat_plane_singular_countable
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} {c₀ : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c₀) :
    (S ∩ {y : E3 | ⟪y, n₀⟫ = c₀}).Countable := by
  have hsub : S ∩ {y : E3 | ⟪y, n₀⟫ = c₀} ⊆ {(0 : E3)} ∪ ((S ∩ {y : E3 | ⟪y, n₀⟫ = c₀}) \ {(0 : E3)}) := by
    intro y hy
    by_cases h0 : y = 0
    · exact Or.inl h0
    · exact Or.inr ⟨hy, h0⟩
  refine ((Set.countable_singleton (0 : E3)).union ?_).mono hsub
  let T : Set E3 := (S ∩ {y : E3 | ⟪y, n₀⟫ = c₀}) \ {(0 : E3)}
  have hdisc : ∀ x ∈ T, ∃ δ > 0, T ∩ ball x δ = {x} := by
    rintro x ⟨⟨hxS, hxP⟩, hxne⟩
    obtain ⟨δ, hδ_pos, hδ_reg⟩ := flat_plane_singular_isolated cm s a shrinks hfiner A
      blowup regular hits outside hflat hxS hxne hxP
    refine ⟨δ, hδ_pos, ?_⟩
    ext y; constructor
    · rintro ⟨⟨⟨hyS, hyP⟩, _⟩, hyb⟩
      by_contra hyne
      exact (hδ_reg y hyP hyb hyne).2 hyS
    · rintro rfl; exact ⟨⟨⟨hxS, hxP⟩, hxne⟩, mem_ball_self hδ_pos⟩
  exact countable_of_isolated_E3 hdisc

/-- Pushforward of `IsFlatBlowdownPlane` along a spatial half-turn (`R₁` or `R₃`). -/
private lemma isFlatBlowdownPlane_halfTurn
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (RE : E3 ≃ₗᵢ[ℝ] E3) (Llin : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hRE_inv : Involutive RE)
    (hRE_coord : ∀ v, RE (coordinateToEuclidean v) = coordinateToEuclidean (Llin v))
    (hL_inv : ∀ y, RE y ∈ L ↔ y ∈ L) (hS_inv : ∀ y, RE y ∈ S ↔ y ∈ S)
    (htan : ∀ x ∈ L \ S, A.tangentPlane (RE x) = Submodule.map Llin.toLinearMap (A.tangentPlane x))
    (hleaf : ∀ x : E3, RE '' A.leaf x = A.leaf (RE x))
    {n₀ : E3} {c₀ : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c₀) :
    IsFlatBlowdownPlane A (RE n₀) c₀ := by
  obtain ⟨hn₀_unit, hP_sub, ⟨y₀, hy₀_reg, hy₀_P⟩, hP_tan⟩ := hflat
  have hinner_RE (u v : E3) : ⟪RE u, RE v⟫ = ⟪u, v⟫ := RE.inner_map_map u v
  refine ⟨by rw [RE.norm_map]; exact hn₀_unit, ?_, ?_, ?_⟩
  · intro y hy
    have h1 : ⟪RE y, n₀⟫ = c₀ := by
      have := hinner_RE (RE y) n₀; rw [hRE_inv y] at this; exact this.symm.trans hy
    exact (hL_inv y).mp (hP_sub h1)
  · refine ⟨RE y₀, ⟨(hL_inv y₀).mpr hy₀_reg.1, mt (hS_inv y₀).mp hy₀_reg.2⟩, ?_⟩
    rw [hinner_RE]; exact hy₀_P
  · intro y hy hyP z hz v hv
    have hRy_reg : RE y ∈ L \ S := ⟨(hL_inv y).mpr hy.1, mt (hS_inv y).mp hy.2⟩
    have hRy_P : ⟪RE y, n₀⟫ = c₀ := by
      have := hinner_RE (RE y) n₀; rw [hRE_inv y] at this; exact this.symm.trans hyP
    have hRz_leaf : RE z ∈ A.leaf (RE y) := by
      rw [← hleaf y]; exact ⟨z, hz, rfl⟩
    have hRz_reg : RE z ∈ L \ S := A.leaf_subset_regular hRy_reg hRz_leaf
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hv_in : v ∈ A.tangentPlane (RE (RE z)) := by rwa [hRE_inv z]
    rw [htan (RE z) hRz_reg] at hv_in
    obtain ⟨w, hw_tan, rfl⟩ := hv_in
    change ⟪coordinateToEuclidean (Llin w), RE n₀⟫ = 0
    rw [← hRE_coord w, hinner_RE]
    exact hP_tan (RE y) hRy_reg hRy_P (RE z) hRz_leaf w hw_tan

/-- Two flat blowdown planes of the same normalized two-axis blowdown MUST be parallel
(`n₁ = n₂ ∨ n₁ = -n₂`), because otherwise their line of intersection would contain nonzero
points of `S`, contradicting isolatedness (`flat_plane_singular_isolated`). -/
theorem flat_blowdown_planes_parallel
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₁ n₂ : E3} {c₁ c₂ : ℝ}
    (hflat₁ : IsFlatBlowdownPlane A n₁ c₁) (hflat₂ : IsFlatBlowdownPlane A n₂ c₂) :
    n₁ = n₂ ∨ n₁ = -n₂ := by
  by_contra hnot
  push Not at hnot
  have hn₁_unit := hflat₁.1
  have hP₁_sub := hflat₁.2.1
  have hP₁_tan := hflat₁.2.2.2
  have hn₂_unit := hflat₂.1
  have hP₂_sub := hflat₂.2.1
  have hP₂_tan := hflat₂.2.2.2
  -- `n₁` and `n₂` are linearly independent, so `v₀ := n₁ × n₂ ≠ 0`, and `P₁ ∩ P₂` is an affine line
  -- `p₀ + ℝ • v₀`! Every point of `P₁ ∩ P₂` MUST lie in `S` (otherwise `A.tangentPlane` would be
  -- orthogonal to both `n₁` and `n₂`, impossible for a 2D subspace of `ℝ³`).
  have hdot_lt : |⟪n₁, n₂⟫| < 1 := by
    have hle : |⟪n₁, n₂⟫| ≤ 1 := by
      have hcs := abs_real_inner_le_norm n₁ n₂; rwa [hn₁_unit, hn₂_unit, mul_one] at hcs
    apply lt_of_le_of_ne hle
    intro heq
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with h1 | hm1
    · have hsq : ‖n₁ - n₂‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn₁_unit, hn₂_unit, h1]; ring
      exact hnot.1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    · have hsq : ‖n₁ + n₂‖ ^ 2 = 0 := by rw [norm_add_sq_real, hn₁_unit, hn₂_unit, hm1]; ring
      exact hnot.2 (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  let d : ℝ := 1 - ⟪n₁, n₂⟫ ^ 2
  have hd_pos : 0 < d := by dsimp [d]; nlinarith [sq_abs ⟪n₁, n₂⟫, hdot_lt, abs_nonneg ⟪n₁, n₂⟫]
  have hd_ne : 1 - ⟪n₁, n₂⟫ ^ 2 ≠ 0 := hd_pos.ne'
  let p₀ : E3 := ((c₁ - ⟪n₁, n₂⟫ * c₂) / d) • n₁ + ((c₂ - ⟪n₁, n₂⟫ * c₁) / d) • n₂
  have hp₀_1 : ⟪p₀, n₁⟫ = c₁ := by
    have h1 : ⟪p₀, n₁⟫ = ((c₁ - ⟪n₁, n₂⟫ * c₂) / d) + ((c₂ - ⟪n₁, n₂⟫ * c₁) / d) * ⟪n₁, n₂⟫ := by
      simp only [p₀, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn₁_unit,
        one_pow, mul_one, real_inner_comm n₂ n₁]
    rw [h1]; dsimp only [d]; field_simp [hd_ne]; ring
  have hp₀_2 : ⟪p₀, n₂⟫ = c₂ := by
    have h2 : ⟪p₀, n₂⟫ = ((c₁ - ⟪n₁, n₂⟫ * c₂) / d) * ⟪n₁, n₂⟫ + ((c₂ - ⟪n₁, n₂⟫ * c₁) / d) := by
      simp only [p₀, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn₂_unit,
        one_pow, mul_one]
    rw [h2]; dsimp only [d]; field_simp [hd_ne]; ring
  let v₀ : E3 := coordinateToEuclidean (WithLp.ofLp n₁ ⨯₃ WithLp.ofLp n₂)
  have hv₀_1 : ⟪v₀, n₁⟫ = 0 := by
    rw [inner_eq_dot]; simp [v₀, dotProduct, crossProduct, Fin.sum_univ_three]; ring
  have hv₀_2 : ⟪v₀, n₂⟫ = 0 := by
    rw [inner_eq_dot]; simp [v₀, dotProduct, crossProduct, Fin.sum_univ_three]; ring
  have hv₀_ne : v₀ ≠ 0 := by
    have hsq : ‖v₀‖ ^ 2 = d := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
      set a0 := n₁ 0; set a1 := n₁ 1; set a2 := n₁ 2
      set b0 := n₂ 0; set b1 := n₂ 1; set b2 := n₂ 2
      have hn1s : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1 := by
        have h := norm_coord_sq (WithLp.ofLp n₁)
        change ‖n₁‖ ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 at h
        rw [hn₁_unit, one_pow] at h; linarith
      have hn2s : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 := by
        have h := norm_coord_sq (WithLp.ofLp n₂)
        change ‖n₂‖ ^ 2 = b0 ^ 2 + b1 ^ 2 + b2 ^ 2 at h
        rw [hn₂_unit, one_pow] at h; linarith
      have hdot : ⟪n₁, n₂⟫ = a0 * b0 + a1 * b1 + a2 * b2 := by
        rw [inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
      have hlag : (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) +
          (a2 * b0 - a0 * b2) * (a2 * b0 - a0 * b2) +
          (a0 * b1 - a1 * b0) * (a0 * b1 - a1 * b0) =
          (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) - (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 := by ring
      have hval : WithLp.ofLp v₀ ⬝ᵥ WithLp.ofLp v₀ =
          (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) +
          (a2 * b0 - a0 * b2) * (a2 * b0 - a0 * b2) +
          (a0 * b1 - a1 * b0) * (a0 * b1 - a1 * b0) := by
        simp [v₀, dotProduct, crossProduct, Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
      rw [hval, hlag, hn1s, hn2s, one_mul, ← hdot]
    intro hz; rw [hz, norm_zero, zero_pow (by norm_num)] at hsq; linarith
  -- Every point `p₀ + t • v₀` lies in `S`!
  have hline_S : ∀ t : ℝ, p₀ + t • v₀ ∈ S := by
    intro t
    by_contra hnotS
    have hP1 : ⟪p₀ + t • v₀, n₁⟫ = c₁ := by
      rw [inner_add_left, real_inner_smul_left, hv₀_1, mul_zero, add_zero]; exact hp₀_1
    have hP2 : ⟪p₀ + t • v₀, n₂⟫ = c₂ := by
      rw [inner_add_left, real_inner_smul_left, hv₀_2, mul_zero, add_zero]; exact hp₀_2
    have hreg : p₀ + t • v₀ ∈ L \ S := ⟨hP₁_sub hP1, hnotS⟩
    -- `A.tangentPlane` (finrank 2) maps into `(span {n₁, n₂})ᗮ` (finrank 1) → contradiction!
    let V12 : Submodule ℝ E3 := Submodule.span ℝ (Set.range (![n₁, n₂] : Fin 2 → E3))
    have hli : LinearIndependent ℝ (![n₁, n₂] : Fin 2 → E3) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • n₁ + g 1 • n₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      have h1 := congrArg (fun u : E3 => ⟪u, n₁⟫) hsum
      have h2 := congrArg (fun u : E3 => ⟪u, n₂⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn₁_unit,
        hn₂_unit, one_pow, mul_one, inner_zero_left, real_inner_comm n₁ n₂] at h1 h2
      have hg1' : g 1 = -(g 0 * ⟪n₁, n₂⟫) := by linarith [h2]
      have hdet : g 0 * (1 - ⟪n₁, n₂⟫ ^ 2) = 0 := by
        rw [hg1'] at h1
        have hring : g 0 * (1 - ⟪n₁, n₂⟫ ^ 2) = g 0 + -(g 0 * ⟪n₁, n₂⟫) * ⟪n₁, n₂⟫ := by ring
        linarith
      have hg0 : g 0 = 0 := (mul_eq_zero.mp hdet).resolve_right hd_pos.ne'
      have hg1 : g 1 = 0 := by rw [hg0, zero_mul, neg_zero] at hg1'; exact hg1'
      intro i; fin_cases i <;> assumption
    have hfinV12 : Module.finrank ℝ V12 = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hfin_orth : Module.finrank ℝ V12ᗮ = 1 := by
      have htot := Submodule.finrank_add_finrank_orthogonal V12
      have hE3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
        rw [finrank_euclideanSpace_fin]
      rw [hfinV12, hE3] at htot
      omega
    have hmap_le : Submodule.map coordinateToEuclidean.toLinearMap (A.tangentPlane (p₀ + t • v₀)) ≤ V12ᗮ := by
      rintro _ ⟨w, hw, rfl⟩
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
        (fun r x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · rw [real_inner_comm]; exact hP₁_tan (p₀ + t • v₀) hreg hP1 (p₀ + t • v₀) (A.mem_leaf_self _) w hw
      · rw [real_inner_comm]; exact hP₂_tan (p₀ + t • v₀) hreg hP2 (p₀ + t • v₀) (A.mem_leaf_self _) w hw
    have hfin2 : Module.finrank ℝ (A.tangentPlane (p₀ + t • v₀)) = 2 := A.tangentPlane_finrank hreg
    have hfin_map : Module.finrank ℝ (Submodule.map coordinateToEuclidean.toLinearMap
        (A.tangentPlane (p₀ + t • v₀))) = 2 := by
      let f_sub : A.tangentPlane (p₀ + t • v₀) →ₗ[ℝ]
          Submodule.map coordinateToEuclidean.toLinearMap (A.tangentPlane (p₀ + t • v₀)) :=
        coordinateToEuclidean.toLinearMap.submoduleMap (A.tangentPlane (p₀ + t • v₀))
      have hf_bij : Bijective f_sub := by
        refine ⟨fun u v huv => Subtype.ext (surfaceCartesianEquiv.symm.injective (congrArg Subtype.val huv)), ?_⟩
        rintro ⟨_, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
      rw [← (LinearEquiv.ofBijective f_sub hf_bij).finrank_eq, hfin2]
    have hfin_le := Submodule.finrank_mono hmap_le
    rw [hfin_map, hfin_orth] at hfin_le
    omega
  -- Pick `t₁ : ℝ` with `p₀ + t₁ • v₀ ≠ 0`, and contradict `flat_plane_singular_isolated`!
  obtain ⟨t₁, ht₁_ne⟩ : ∃ t₁ : ℝ, p₀ + t₁ • v₀ ≠ 0 := by
    by_cases hp0 : p₀ = 0
    · exact ⟨1, by rw [hp0, zero_add, one_smul]; exact hv₀_ne⟩
    · exact ⟨0, by rwa [zero_smul, add_zero]⟩
  have hP1_t1 : ⟪p₀ + t₁ • v₀, n₁⟫ = c₁ := by
    rw [inner_add_left, real_inner_smul_left, hv₀_1, mul_zero, add_zero]; exact hp₀_1
  obtain ⟨δ, hδ_pos, hδ_reg⟩ := flat_plane_singular_isolated cm s a shrinks hfiner A
    blowup regular hits outside hflat₁ (hline_S t₁) ht₁_ne hP1_t1
  let s_step : ℝ := δ / (2 * ‖v₀‖)
  have hs_pos : 0 < s_step := div_pos hδ_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv₀_ne))
  let y' : E3 := p₀ + (t₁ + s_step) • v₀
  have hy'_P : ⟪y', n₁⟫ = c₁ := by
    rw [inner_add_left, real_inner_smul_left, hv₀_1, mul_zero, add_zero]; exact hp₀_1
  have hy'_ball : y' ∈ ball (p₀ + t₁ • v₀) δ := by
    rw [mem_ball, dist_eq_norm]
    have hsub : y' - (p₀ + t₁ • v₀) = s_step • v₀ := by dsimp [y']; rw [add_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    dsimp [s_step]
    have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    have : δ / (2 * ‖v₀‖) * ‖v₀‖ = δ / 2 := by field_simp [hv_pos.ne']
    linarith
  have hy'_ne : y' ≠ p₀ + t₁ • v₀ := by
    intro heq
    have hsub : s_step • v₀ = 0 := by
      have := congrArg (fun u => u - (p₀ + t₁ • v₀)) heq
      dsimp [y'] at this; rw [add_smul] at this; simpa [sub_self] using this
    exact hv₀_ne ((smul_eq_zero.mp hsub).resolve_left hs_pos.ne')
  exact (hδ_reg y' hy'_P hy'_ball hy'_ne).2 (hline_S (t₁ + s_step))

/-- Any flat blowdown plane of a normalized two-axis `PaperSurface` has normal in `{±e₁, ±e₂, ±e₃}`. -/
theorem flat_plane_normal_discrete_axes
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} {c₀ : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c₀) :
    n₀ = e1 ∨ n₀ = -e1 ∨ n₀ = e2 ∨ n₀ = -e2 ∨ n₀ = e3 ∨ n₀ = -e3 := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨htanX, htanZ, hleafX, hleafZ⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hflatX := isFlatBlowdownPlane_halfTurn A halfTurnX_E3 halfTurnX_linEquiv
    halfTurnX_E3_involutive halfTurnX_E3_coord hLX hSX htanX hleafX hflat
  have hflatZ := isFlatBlowdownPlane_halfTurn A halfTurnZ_E3 halfTurnZ_linEquiv
    halfTurnZ_E3_involutive halfTurnZ_E3_coord hLZ hSZ htanZ hleafZ hflat
  have hX := flat_blowdown_planes_parallel cm s a shrinks hfiner A blowup regular hits outside hflatX hflat
  have hZ := flat_blowdown_planes_parallel cm s a shrinks hfiner A blowup regular hits outside hflatZ hflat
  exact parallel_foliation_normal_of_halfTurns n₀ hflat.1 hX hZ

/-- Any flat blowdown plane NOT passing through `0` (`c₀ ≠ 0`) has normal `±e₁` or `±e₃`
(provided `S` avoids `x2Axis \ {0}`, which holds unconditionally by `PaperRawThirdAxisCurvature`). -/
theorem flat_plane_nonzero_normal_x1_or_x3
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hNoX2Sing : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    {n₀ : E3} {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (hflat : IsFlatBlowdownPlane A n₀ c₀) :
    n₀ = e1 ∨ n₀ = -e1 ∨ n₀ = e3 ∨ n₀ = -e3 := by
  rcases flat_plane_normal_discrete_axes cm s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hflat with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso
    let y : E3 := coordinateToEuclidean ![0, c₀, 0]
    have hyP : ⟪y, e2⟫ = c₀ := by rw [inner_e2_eq]; rfl
    have hyReg : y ∈ L \ S := ⟨hflat.2.1 hyP, hNoX2Sing c₀ hc₀⟩
    have hperp : ∀ v ∈ A.tangentPlane y, v 1 = 0 := fun v hv => by
      have := hflat.2.2.2 y hyReg hyP y (A.mem_leaf_self y) v hv
      simpa [inner_e2_eq] using this
    exact two_axis_blowdown_no_x2_plane_at_nonzero_regular s horizontal vertical shrinks hfiner A hc₀ hyReg hperp
  · exfalso
    let y : E3 := coordinateToEuclidean ![0, -c₀, 0]
    have hyP : ⟪y, -e2⟫ = c₀ := by rw [inner_neg_right, inner_e2_eq]; change -(-c₀) = c₀; ring
    have hyReg : y ∈ L \ S := ⟨hflat.2.1 hyP, hNoX2Sing (-c₀) (neg_ne_zero.mpr hc₀)⟩
    have hperp : ∀ v ∈ A.tangentPlane y, v 1 = 0 := fun v hv => by
      have h0 := hflat.2.2.2 y hyReg hyP y (A.mem_leaf_self y) v hv
      rw [inner_neg_right, inner_e2_eq] at h0
      exact neg_eq_zero.mp h0
    exact two_axis_blowdown_no_x2_plane_at_nonzero_regular s horizontal vertical shrinks hfiner A
      (neg_ne_zero.mpr hc₀) hyReg hperp
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### Part 2: Unique Singular Point Per Nonzero Horizontal or `x₁` Flat Plane -/

/-- Path-connectedness of an affine plane minus a countable subset (self-contained helper). -/
private lemma isPathConnected_plane_sdiff_countable {x n : E3} (hn : ‖n‖ = 1)
    {T : Set E3} (hc : (T ∩ {y : E3 | ⟪y, n⟫ = ⟪x, n⟫}).Countable) :
    IsPathConnected ({y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ T) := by
  let K := normalReferencePlane n
  let g : K → E3 := fun v => (v : E3) + x
  have hg : Injective g := fun _ _ h => Subtype.ext (add_right_cancel h)
  have hp : ∀ v : K, ⟪g v, n⟫ = ⟪x, n⟫ := fun v => by
    change ⟪(v : E3) + x, n⟫ = ⟪x, n⟫
    rw [inner_add_left, (normalReferencePlane_mem n _).mp v.property, zero_add]
  have hsub : g ⁻¹' T ⊆ g ⁻¹' (T ∩ {y : E3 | ⟪y, n⟫ = ⟪x, n⟫}) := fun v hv => ⟨hv, hp v⟩
  have hc' : (g ⁻¹' T).Countable := (hc.preimage hg).mono hsub
  have hr : 1 < Module.rank ℝ K := Module.one_lt_rank_of_one_lt_finrank (by
    change 1 < Module.finrank ℝ (normalReferencePlane n)
    rw [normalReferencePlane_finrank hn]; decide)
  have himg : g '' (g ⁻¹' T)ᶜ = {y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ T := by
    ext y; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hp v, hv⟩
    · rintro ⟨hp', hT⟩
      have hK : y - x ∈ K := (normalReferencePlane_mem n _).mpr (by rw [inner_sub_left, hp', sub_self])
      exact ⟨⟨y - x, hK⟩, fun hv => hT (by simpa [g] using hv), sub_add_cancel y x⟩
  rw [← himg]
  exact (hc'.isPathConnected_compl_of_one_lt_rank hr).image'
    (continuous_subtype_val.add continuous_const).continuousOn

/-- Helper: dilated transverse disk cuts from `paper_dilated_transverse_ball_disks` formatted as
`TransverseDiskCutAt`. -/
private lemma paper_dilated_transverseDiskCutAt (s : PaperSurface) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ r : ℝ, 0 < r → ∀ c : E3,
      a * B + 5 * r ≤ ‖c‖ →
      ∃ R ∈ Ioo (4 * r) (5 * r), TransverseDiskCutAt (fun q => a • s.position q) c R := by
  obtain ⟨B, hB_pos, hcuts⟩ := paper_dilated_transverse_ball_disks s
  refine ⟨B, hB_pos, fun a ha r hr c hfar => ?_⟩
  obtain ⟨R, hR, htrans, hcomp⟩ := hcuts a ha r hr c hfar
  refine ⟨R, hR, ?_, ?_⟩
  · intro q hq
    have heq : (coordinateToEuclidean ∘ fun w => a • s.position w) = fun w => a • coordinateToEuclidean (s.position w) := by
      funext w; exact map_smul _ _ _
    rw [heq] at hq ⊢; exact htrans q hq
  · intro p hp
    have heq : (coordinateToEuclidean ∘ fun w => a • s.position w) = fun w => a • coordinateToEuclidean (s.position w) := by
      funext w; exact map_smul _ _ _
    rw [heq] at hp ⊢; exact hcomp p hp

/-- Helper: transverse disk cut on `(2*r, 3*r)` (for the inner cuts hypothesis of CM IV Cor. 0.4). -/
private lemma paper_dilated_transverseDiskCutAt_Ioo (s : PaperSurface) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∀ c : E3,
      a * B + r₂ ≤ ‖c‖ →
      ∃ R ∈ Ioo r₁ r₂, TransverseDiskCutAt (fun q => a • s.position q) c R := by
  obtain ⟨B, hB_pos, hcut⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B, hB_pos, fun a ha r₁ r₂ hr₁ hr12 c hfar => ?_⟩
  let c₀ : E3 := a⁻¹ • c
  have hc₀_far : B + r₂ / a ≤ ‖c₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    apply (mul_le_mul_iff_right₀ ha).mp
    have h1 : a⁻¹ * ‖c‖ * a = ‖c‖ := by field_simp [ha.ne']
    have h2 : (B + r₂ / a) * a = a * B + r₂ := by field_simp [ha.ne']
    linarith
  have : SecondCountableTopology s.carrier := s.closedEmbedding.isInducing.secondCountableTopology
  obtain ⟨R₀, hR₀_in, htrans₀⟩ := minimal_surface_exists_regular_radius s.regular_charts s.minimal
    c₀ (div_nonneg hr₁.le ha.le) (div_lt_div_of_pos_right hr12 ha)
  have hR₀_pos : 0 < R₀ := lt_trans (div_pos hr₁ ha) hR₀_in.1
  have hdisks₀ := hcut R₀ hR₀_pos c₀ (by linarith [hR₀_in.2]) htrans₀
  let R : ℝ := a * R₀
  have hR_in : R ∈ Ioo r₁ r₂ := by
    constructor
    · have := mul_lt_mul_of_pos_left hR₀_in.1 ha
      rwa [mul_div_cancel₀ _ ha.ne'] at this
    · have := mul_lt_mul_of_pos_left hR₀_in.2 ha
      rwa [mul_div_cancel₀ _ ha.ne'] at this
  refine ⟨R, hR_in, ?_, ?_⟩
  · intro q hq
    have hq₀ : dist (coordinateToEuclidean (s.position q)) c₀ = R₀ := by
      have h1 : a * dist (coordinateToEuclidean (s.position q)) c₀ = a * R₀ := by
        calc a * dist (coordinateToEuclidean (s.position q)) c₀
            = ‖a • (coordinateToEuclidean (s.position q) - c₀)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, dist_eq_norm]
          _ = dist (a • coordinateToEuclidean (s.position q)) c := by
                rw [smul_sub, show a • c₀ = c by simp [c₀, smul_smul, ha.ne'], dist_eq_norm]
          _ = a * R₀ := by simpa [Function.comp_def, map_smul, R] using hq
      exact mul_left_cancel₀ ha.ne' h1
    obtain ⟨b, hqb, v, hv⟩ := htrans₀ q hq₀
    refine ⟨b, hqb, v, ?_⟩
    have hfd : fderiv ℝ ((fun w => a • s.position w) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) =
        a • fderiv ℝ (s.position ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) :=
      (((s.regular_charts b ((chartAt ℂ b) q) ((chartAt ℂ b).map_source hqb)).1.differentiableAt
        (by simp)).hasFDerivAt.const_smul a).fderiv
    have hdiff : c - (coordinateToEuclidean ∘ fun w => a • s.position w) q =
        a • (c₀ - coordinateToEuclidean (s.position q)) := by
      simp only [Function.comp_def, map_smul, smul_sub, c₀, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hfd, _root_.smul_apply, map_smul, hdiff, real_inner_smul_left, real_inner_smul_right]
    exact mul_ne_zero ha.ne' (mul_ne_zero ha.ne' hv)
  · intro p hp
    have hset_eq : (coordinateToEuclidean ∘ fun w => a • s.position w) ⁻¹' ball c R =
        (coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀ := by
      ext w
      simp only [mem_preimage, mem_ball, Function.comp_def, map_smul]
      have hd : dist (a • coordinateToEuclidean (s.position w)) c =
          a * dist (coordinateToEuclidean (s.position w)) c₀ := by
        rw [dist_eq_norm, dist_eq_norm, show c = a • c₀ by simp [c₀, smul_smul, ha.ne'],
          ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      rw [hd, show R = a * R₀ from rfl, mul_lt_mul_iff_right₀ ha]
    have hp₀ : (coordinateToEuclidean ∘ s.position) p ∈ ball c₀ R₀ := by
      change p ∈ (coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀
      rw [← hset_eq]; exact hp
    obtain ⟨hfr₀, D, hD⟩ := hdisks₀ p hp₀
    have hV_eq : connectedComponentIn ((coordinateToEuclidean ∘ fun w => a • s.position w) ⁻¹' ball c R) p =
        connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀) p := by
      rw [hset_eq]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [hV_eq] at hq
      have hq₀ : dist (coordinateToEuclidean (s.position q)) c₀ = R₀ := mem_sphere.mp (hfr₀ q hq)
      rw [mem_sphere]
      change dist (coordinateToEuclidean (a • s.position q)) c = R
      rw [map_smul]
      have hd : dist (a • coordinateToEuclidean (s.position q)) c =
          a * dist (coordinateToEuclidean (s.position q)) c₀ := by
        rw [dist_eq_norm, dist_eq_norm, show c = a • c₀ by simp [c₀, smul_smul, ha.ne'],
          ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      rw [hd, hq₀]
    · rw [hV_eq]; exact ⟨D, hD⟩

/-- **Unique singular point per nonzero horizontal flat plane** (via `D₁ ⊔ D₂`, `R₃` swap, and
CM IV Corollary 0.4 `TwoNearSheetsCurvatureEstimate`):
if `P_c := {y | y 2 = c}` (`c ≠ 0`) is a flat blowdown plane of a normalized two-axis `PaperSurface`,
then `S ∩ P_c = {coordinateToEuclidean ![0, 0, c]}`. -/
theorem horizontal_plane_unique_singular_point
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hc : c ≠ 0) (hflat : IsFlatBlowdownPlane A e3 c) :
    S ∩ {y : E3 | y 2 = c} = {coordinateToEuclidean ![0, 0, c]} := by
  classical
  -- Step 1: Decompose `s.axisComplement = D₁ ⊔ D₂` with `g` (`halfTurnZ`) swapping `D₁` and `D₂`!
  obtain ⟨p_D, q_D, _, g, hp_D, hq_D, hD_disj, hD_cov, _, _, _, hgi, _, hgmove, _, hchanges_g, _⟩ :=
    paper_axis_component_halfTurn_actions s horizontal vertical
  let D₁ : Set s.carrier := connectedComponentIn s.axisComplement p_D
  let D₂ : Set s.carrier := connectedComponentIn s.axisComplement q_D
  have hD₁_open : IsOpen D₁ := by
    let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
    exact s.axisComplement_isOpen.connectedComponentIn
  have hD₂_open : IsOpen D₂ := by
    let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
    exact s.axisComplement_isOpen.connectedComponentIn
  have hg_swap1 : ∀ x ∈ D₁, g x ∈ D₂ := by
    intro x hx
    have hxC : x ∈ s.axisComplement := connectedComponentIn_subset _ _ hx
    have hgxC : g x ∈ s.axisComplement := by
      simp [PaperSurface.axisComplement, hgmove, halfTurnZ] at hxC ⊢; exact hxC
    have hgx_mem : g x ∈ D₁ ∪ D₂ := hD_cov ▸ hgxC
    rcases hgx_mem with h1 | h2
    · exfalso
      have hsame : connectedComponentIn s.axisComplement x = D₁ := (connectedComponentIn_eq hx).symm
      exact hchanges_g x hxC (hsame.symm ▸ h1)
    · exact h2
  have hg_swap2 : ∀ x ∈ D₂, g x ∈ D₁ := by
    intro x hx
    have hxC : x ∈ s.axisComplement := connectedComponentIn_subset _ _ hx
    have hgxC : g x ∈ s.axisComplement := by
      simp [PaperSurface.axisComplement, hgmove, halfTurnZ] at hxC ⊢; exact hxC
    have hgx_mem : g x ∈ D₁ ∪ D₂ := hD_cov ▸ hgxC
    rcases hgx_mem with h1 | h2
    · exact h1
    · exfalso
      have hsame : connectedComponentIn s.axisComplement x = D₂ := (connectedComponentIn_eq hx).symm
      exact hchanges_g x hxC (hsame.symm ▸ h2)
  -- Step 2: Define ultrafilter spatial limit sets `L₁`, `L₂` of `a_n D₁`, `a_n D₂`!
  let LimOf (D : Set s.carrier) : Set E3 :=
    {y : E3 | ∀ V ∈ 𝓝 y, ∀ᶠ n in (l : Filter ℕ), ∃ p ∈ D, a n • coordinateToEuclidean (s.position p) ∈ V}
  let L₁ : Set E3 := LimOf D₁
  let L₂ : Set E3 := LimOf D₂
  have hLim_closed (D : Set s.carrier) : IsClosed (LimOf D) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy V hV
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp hV
    obtain ⟨z, hzU, hzD⟩ := Metric.mem_closure_iff.mp hy |> fun _ =>
      mem_closure_iff.mp hy U hU_open hyU
    filter_upwards [hzD U (hU_open.mem_nhds hzU)] with n ⟨p, hpD, hpU⟩
    exact ⟨p, hpD, hU_sub hpU⟩
  have hR₃_L₁ : ∀ y, y ∈ L₁ → halfTurnZ_E3 y ∈ L₂ := by
    intro y hy V hV
    have hpre : halfTurnZ_E3 ⁻¹' V ∈ 𝓝 y := halfTurnZ_E3.continuous.continuousAt.preimage_mem_nhds hV
    filter_upwards [hy _ hpre] with n ⟨p, hpD₁, hpV⟩
    refine ⟨g p, hg_swap1 p hpD₁, ?_⟩
    have heq : a n • coordinateToEuclidean (s.position (g p)) =
        halfTurnZ_E3 (a n • coordinateToEuclidean (s.position p)) := by
      rw [hgmove p, map_smul, halfTurnZ_E3_coord]
    rw [heq]; exact hpV
  have hR₃_L₂ : ∀ y, y ∈ L₂ → halfTurnZ_E3 y ∈ L₁ := by
    intro y hy V hV
    have hpre : halfTurnZ_E3 ⁻¹' V ∈ 𝓝 y := halfTurnZ_E3.continuous.continuousAt.preimage_mem_nhds hV
    filter_upwards [hy _ hpre] with n ⟨p, hpD₂, hpV⟩
    refine ⟨g p, hg_swap2 p hpD₂, ?_⟩
    have heq : a n • coordinateToEuclidean (s.position (g p)) =
        halfTurnZ_E3 (a n • coordinateToEuclidean (s.position p)) := by
      rw [hgmove p, map_smul, halfTurnZ_E3_coord]
    rw [heq]; exact hpV
  -- Step 3: `U := P_c \ (S ∪ x3Axis)` is connected, `U ⊆ L₁ ∪ L₂`, and `L_k ∩ U` is clopen in `U`!
  let P_c : Set E3 := {y : E3 | y 2 = c}
  have hP_eq : P_c = {y : E3 | ⟪y, e3⟫ = c} := by ext y; simp [P_c, inner_e3_eq]
  have hS_count : (S ∩ {y : E3 | ⟪y, e3⟫ = c}).Countable :=
    flat_plane_singular_countable cm s a shrinks hfiner A blowup regular hits outside hflat
  let x_ref : E3 := coordinateToEuclidean ![0, 0, c]
  have hx_ref_P : ⟪x_ref, e3⟫ = c := by rw [inner_e3_eq]; rfl
  let T_excl : Set E3 := S ∪ {x_ref}
  have hT_count : (T_excl ∩ {y : E3 | ⟪y, e3⟫ = ⟪x_ref, e3⟫}).Countable := by
    rw [hx_ref_P, Set.union_inter_distrib_right]
    exact hS_count.union ((Set.countable_singleton x_ref).mono inter_subset_left)
  let U : Set E3 := P_c \ T_excl
  have hU_eq : U = {y : E3 | ⟪y, e3⟫ = ⟪x_ref, e3⟫} \ T_excl := by
    dsimp only [U]; rw [hx_ref_P, hP_eq]
  have hU_conn : IsPreconnected U := by
    rw [hU_eq]; exact (isPathConnected_plane_sdiff_countable e3_norm_eq_one hT_count).isConnected.isPreconnected
  have hU_no_axes : ∀ y ∈ U, y ∉ x1Axis ∧ y ∉ x3Axis := by
    intro y ⟨hyP, hyT⟩
    constructor
    · rintro ⟨t, rfl⟩; exact hc (by simpa [P_c] using hyP.symm)
    · rintro ⟨t, rfl⟩
      have ht : t = c := by simpa [P_c] using hyP
      exact hyT (Or.inr (by simp [x_ref, ht]))
  have hU_in_union : U ⊆ L₁ ∪ L₂ := by
    intro y hyU
    have hyL : y ∈ L := hflat.2.1 (by rw [← hP_eq]; exact hyU.1)
    have hdisj_axes : y ∉ x1Axis ∪ x3Axis := fun h => by
      rcases h with h1 | h3
      · exact (hU_no_axes y hyU).1 h1
      · exact (hU_no_axes y hyU).2 h3
    have hx1_cl : IsClosed x1Axis := by
      have : x1Axis = {z : E3 | z 1 = 0 ∧ z 2 = 0} := by
        ext z; constructor
        · rintro ⟨t, rfl⟩; simp
        · rintro ⟨h1, h2⟩; exact ⟨z 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [h1, h2]⟩
      rw [this]
      exact (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const).inter
        (isClosed_eq ((continuous_apply 2).comp surfaceCartesianEquiv.continuous) continuous_const)
    have hx3_cl : IsClosed x3Axis := by
      have : x3Axis = {z : E3 | z 0 = 0 ∧ z 1 = 0} := by
        ext z; constructor
        · rintro ⟨t, rfl⟩; simp
        · rintro ⟨h0, h1⟩; exact ⟨z 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h1]⟩
      rw [this]
      exact (isClosed_eq ((continuous_apply 0).comp surfaceCartesianEquiv.continuous) continuous_const).inter
        (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const)
    have hV_axes : (x1Axis ∪ x3Axis)ᶜ ∈ 𝓝 y := (hx1_cl.union hx3_cl).isOpen_compl.mem_nhds hdisj_axes
    by_contra hneither
    rw [mem_union, not_or] at hneither
    simp only [L₁, L₂, LimOf, mem_ofPred_eq, not_forall] at hneither
    obtain ⟨⟨V₁, hV₁, hno₁⟩, ⟨V₂, hV₂, hno₂⟩⟩ := hneither
    have hev₁ : ∀ᶠ n in (l : Filter ℕ), ¬ ∃ p ∈ D₁, a n • coordinateToEuclidean (s.position p) ∈ V₁ :=
      Ultrafilter.eventually_not.mpr hno₁
    have hev₂ : ∀ᶠ n in (l : Filter ℕ), ¬ ∃ p ∈ D₂, a n • coordinateToEuclidean (s.position p) ∈ V₂ :=
      Ultrafilter.eventually_not.mpr hno₂
    have hV_inter : V₁ ∩ V₂ ∩ (x1Axis ∪ x3Axis)ᶜ ∈ 𝓝 y := inter_mem (inter_mem hV₁ hV₂) hV_axes
    have hhit_l : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V₁ ∩ V₂ ∩ (x1Axis ∪ x3Axis)ᶜ :=
      hfiner (hits y hyL _ hV_inter)
    obtain ⟨n, ⟨p, hpV⟩, h1, h2⟩ := (hhit_l.and (hev₁.and hev₂)).exists
    have hp_comp : p ∈ s.axisComplement := by
      refine ⟨fun h1' => ?_, fun h3' => ?_⟩
      · apply hpV.2; left
        refine ⟨a n * s.position p 0, ?_⟩
        apply PiLp.ext; intro j; fin_cases j
        · simp [coordinateToEuclidean]
        · simp [coordinateToEuclidean, h1'.1]
        · simp [coordinateToEuclidean, h1'.2]
      · apply hpV.2; right
        refine ⟨a n * s.position p 2, ?_⟩
        apply PiLp.ext; intro j; fin_cases j
        · simp [coordinateToEuclidean, h3'.1]
        · simp [coordinateToEuclidean, h3'.2]
        · simp [coordinateToEuclidean]
    rcases (hD_cov ▸ hp_comp : p ∈ D₁ ∪ D₂) with hp1 | hp2
    · exact h1 ⟨p, hp1, hpV.1.1⟩
    · exact h2 ⟨p, hp2, hpV.1.2⟩
  -- Openness of `LimOf D ∩ U` in `U` (for `D = D₁` or `D = D₂`):
  have hLim_open_in_U (D : Set s.carrier) (hD_sub : D = D₁ ∨ D = D₂) :
      ∃ W : Set E3, IsOpen W ∧ LimOf D ∩ U = W ∩ U := by
    have hloc : ∀ y ∈ LimOf D ∩ U, ∃ ρ > 0, ball y ρ ∩ U ⊆ LimOf D := by
      intro y ⟨hyLim, hyU⟩
      have hy_reg : y ∈ L \ S := ⟨hflat.2.1 (by rw [← hP_eq]; exact hyU.1), fun hS => hyU.2 (Or.inl hS)⟩
      -- Extract sequence `p_n ∈ D` with `a n • X (p_n n) → y` along `l`!
      have hseq_ex : ∃ p : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), p n ∈ D) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) := by
        have hball (k : ℕ) : ∀ᶠ n in (l : Filter ℕ), ∃ q ∈ D,
            a n • coordinateToEuclidean (s.position q) ∈ ball y (1 / ((k : ℝ) + 1)) :=
          hyLim _ (ball_mem_nhds y (by positivity))
        -- Diagonal ultrafilter sequence using `l ≤ atTop` and `n ↦ (1 / (k + 1))`?
        -- Simpler: pick `q_n ∈ D` minimizing distance within `2 * infDist`? Even simpler:
        -- define `k_max(n)` = largest `k ≤ n` for which `∃ q ∈ D, a n • X q ∈ ball y (1/(k+1))`!
        let good (n k : ℕ) : Prop := ∃ q ∈ D,
          a n • coordinateToEuclidean (s.position q) ∈ ball y (1 / ((k : ℝ) + 1))
        let p (n : ℕ) : s.carrier :=
          if h : ∃ k ≤ n, good n k then
            let S_n := (Finset.range (n + 1)).filter (good n)
            have hSn_ne : S_n.Nonempty := by
              obtain ⟨k, hkn, hgk⟩ := h
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgk⟩⟩
            let hgm : good n (S_n.max' hSn_ne) := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
            hgm.choose
          else p_D
        refine ⟨p, ?_, ?_⟩
        · filter_upwards [hball 0] with n hn0
          have hex : ∃ k ≤ n, good n k := ⟨0, Nat.zero_le n, hn0⟩
          let S_n := (Finset.range (n + 1)).filter (good n)
          have hSn_ne : S_n.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0⟩⟩
          have hgm : good n (S_n.max' hSn_ne) := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
          have hp_eq : p n = hgm.choose := by dsimp [p]; simp only [hex, ↓reduceDIte]
          rw [hp_eq]; exact hgm.choose_spec.1
        · rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
          filter_upwards [hball K, hfiner (eventually_ge_atTop K)] with n hnK hge
          have hex : ∃ k ≤ n, good n k := ⟨K, hge, hnK⟩
          let S_n := (Finset.range (n + 1)).filter (good n)
          have hSn_ne : S_n.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnK⟩⟩
          let k₀ := S_n.max' hSn_ne
          have hK_le : K ≤ k₀ := Finset.le_max' S_n K (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnK⟩)
          have hgm : good n k₀ := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
          have hp_eq : p n = hgm.choose := by dsimp [p]; simp only [hex, ↓reduceDIte]
          rw [hp_eq]
          have hdist_lt : dist (a n • coordinateToEuclidean (s.position hgm.choose)) y < 1 / ((k₀ : ℝ) + 1) :=
            mem_ball.mp hgm.choose_spec.2
          have h1 : (1 : ℝ) / ((k₀ : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_right hK_le 1
          linarith [hdist_lt, h1, hK]
      obtain ⟨p_seq, hp_in_D, hp_lim⟩ := hseq_ex
      obtain ⟨V_reg, hV_reg, B_reg, hB_reg⟩ := regular y hy_reg.2
      obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive
        p_seq hp_lim hV_reg B_reg hB_reg (hits y hy_reg.1) outside
      -- Find `ρ_Q > 0` such that `Q.position '' ball 0 ρ_Q` avoids `x1Axis ∪ x3Axis` AND stays in `L \ S`!
      have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
      have hQ_cont0 : ContinuousAt (fun z => coordinateToEuclidean (Q.position z)) 0 :=
        coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0b).continuousAt
      have hax_dist : ∃ η > 0, ball y η ∩ (x1Axis ∪ x3Axis) = ∅ := by
        have hdisj : y ∉ x1Axis ∪ x3Axis := fun h => by
          rcases h with h1 | h3
          · exact (hU_no_axes y hyU).1 h1
          · exact (hU_no_axes y hyU).2 h3
        have hx1_cl : IsClosed x1Axis := by
          have : x1Axis = {z : E3 | z 1 = 0 ∧ z 2 = 0} := by
            ext z; constructor
            · rintro ⟨t, rfl⟩; simp
            · rintro ⟨h1, h2⟩; exact ⟨z 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [h1, h2]⟩
          rw [this]
          exact (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const).inter
            (isClosed_eq ((continuous_apply 2).comp surfaceCartesianEquiv.continuous) continuous_const)
        have hx3_cl : IsClosed x3Axis := by
          have : x3Axis = {z : E3 | z 0 = 0 ∧ z 1 = 0} := by
            ext z; constructor
            · rintro ⟨t, rfl⟩; simp
            · rintro ⟨h0, h1⟩; exact ⟨z 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h1]⟩
          rw [this]
          exact (isClosed_eq ((continuous_apply 0).comp surfaceCartesianEquiv.continuous) continuous_const).inter
            (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const)
        obtain ⟨η, hηp, hηs⟩ := Metric.mem_nhds_iff.mp ((hx1_cl.union hx3_cl).isOpen_compl.mem_nhds hdisj)
        exact ⟨η, hηp, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzb, hza⟩ => hηs hzb hza⟩
      obtain ⟨η, hη_pos, hη_disj⟩ := hax_dist
      have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (Q.position z)) y < η / 2 :=
        hQ_cont0.eventually (show ∀ᶠ w in 𝓝 (coordinateToEuclidean (Q.position 0)), dist w y < η / 2 by
          rw [Q.center]; exact Metric.ball_mem_nhds y (half_pos hη_pos))
      have hQ_notS : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (Q.position z) ∉ S :=
        hQ_cont0.eventually (show ∀ᶠ w in 𝓝 (coordinateToEuclidean (Q.position 0)), w ∉ S by
          rw [Q.center]; exact A.closedS.isOpen_compl.mem_nhds hy_reg.2)
      obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (inter_mem (isOpen_ball.mem_nhds h0b) hQ_near) hQ_notS)
      let ρ_Q : ℝ := ρ₁ / 2
      have hρQ_pos : 0 < ρ_Q := half_pos hρ₁_pos
      have hρQ_cl : closedBall (0 : ℂ) ρ_Q ⊆ ball (0 : ℂ) (1 / 4096) :=
        fun z hz => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ_Q]; linarith) hz)).1.1
      -- For `∀ᶠ n in l`, `Q.parameter n '' ball 0 ρ_Q ⊆ D` (connectedness of `ball 0 ρ_Q` avoiding axes)!
      have hQ_in_D : ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ ball (0 : ℂ) ρ_Q, Q.parameter n z ∈ D := by
        have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
          (closedBall (0 : ℂ) ρ_Q) hρQ_cl (isCompact_closedBall (0 : ℂ) ρ_Q)
        rw [Metric.tendstoUniformlyOn_iff] at hunif
        filter_upwards [hp_in_D, hQ0, hunif (η / 8) (by positivity)] with n hpnD hQ0n hQn
        have hcomp_all : ∀ z ∈ ball (0 : ℂ) ρ_Q, Q.parameter n z ∈ s.axisComplement := by
          intro z hz
          have hd1 : dist (a n • coordinateToEuclidean (s.position (Q.parameter n z)))
              (coordinateToEuclidean (Q.position z)) < η / 2 := by
            have hd := hQn z (ball_subset_closedBall hz)
            rw [dist_eq_norm] at hd ⊢
            have hsq : ‖coordinateToEuclidean (Q.position z - a n • s.position (Q.parameter n z))‖ ≤
                2 * ‖Q.position z - a n • s.position (Q.parameter n z)‖ := by
              have h3 : ‖coordinateToEuclidean (Q.position z - a n • s.position (Q.parameter n z))‖ ^ 2 ≤
                  3 * ‖Q.position z - a n • s.position (Q.parameter n z)‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
                simp only [coordinateToEuclidean, star_trivial, dotProduct, Fin.sum_univ_three]
                set v := Q.position z - a n • s.position (Q.parameter n z)
                have c0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
                have c1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
                have c2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
                have s0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c0 2
                have s1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
                have s2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
                change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 3 * ‖v‖ ^ 2; linarith
              apply le_of_sq_le_sq _ (by positivity)
              nlinarith [sq_nonneg ‖Q.position z - a n • s.position (Q.parameter n z)‖]
            rw [map_sub, map_smul, norm_sub_rev] at hsq; linarith
          have hd2 : dist (coordinateToEuclidean (Q.position z)) y < η / 2 :=
            (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hz)).1.2
          have hball_y : a n • coordinateToEuclidean (s.position (Q.parameter n z)) ∈ ball y η := by
            rw [mem_ball]; linarith [dist_triangle (a n • coordinateToEuclidean (s.position (Q.parameter n z)))
              (coordinateToEuclidean (Q.position z)) y]
          refine ⟨fun h1' => ?_, fun h3' => ?_⟩
          · exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hη_disj) hball_y
              (Or.inl ⟨a n * s.position (Q.parameter n z) 0,
                by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h1'.1, h1'.2]⟩)
          · exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hη_disj) hball_y
              (Or.inr ⟨a n * s.position (Q.parameter n z) 2,
                by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h3'.1, h3'.2]⟩)
        have hconn_img : IsPreconnected (Q.parameter n '' ball (0 : ℂ) ρ_Q) :=
          (convex_ball (0 : ℂ) ρ_Q).isPreconnected.image _ ((hQcont n).mono (ball_subset_closedBall.trans hρQ_cl))
        have h0_mem : p_seq n ∈ Q.parameter n '' ball (0 : ℂ) ρ_Q :=
          ⟨0, mem_ball_self hρQ_pos, hQ0n⟩
        have hsub_cc : Q.parameter n '' ball (0 : ℂ) ρ_Q ⊆ connectedComponentIn s.axisComplement (p_seq n) :=
          hconn_img.subset_connectedComponentIn h0_mem (by rintro _ ⟨z, hz, rfl⟩; exact hcomp_all z hz)
        have hcc_eq : connectedComponentIn s.axisComplement (p_seq n) = D := by
          rcases hD_sub with rfl | rfl
          · exact (connectedComponentIn_eq hpnD).symm
          · exact (connectedComponentIn_eq hpnD).symm
        intro z hz; exact hcc_eq ▸ hsub_cc ⟨z, hz, rfl⟩
      -- Every point of `Q.position '' ball 0 ρ_Q` lies in `LimOf D`!
      have hQ_in_Lim : ∀ z ∈ ball (0 : ℂ) ρ_Q, coordinateToEuclidean (Q.position z) ∈ LimOf D := by
        intro z hz V hV
        have hconv : Tendsto (fun n => a n • coordinateToEuclidean (s.position (Q.parameter n z)))
            (l : Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position z))) := by
          have h1 := coordinateToEuclidean.continuous.continuousAt.tendsto.comp
            (Q.values.tendsto_at (hρQ_cl (ball_subset_closedBall hz)))
          exact h1.congr (fun n => map_smul _ _ _)
        filter_upwards [hQ_in_D, hconv.eventually hV] with n hnD hnV
        exact ⟨Q.parameter n z, hnD z hz, hnV⟩
      -- And `Q.position '' ball 0 ρ_Q` contains `ball y ρ ∩ P_c` (since `Q` stays in `A.leaf y ⊆ P_c`)!
      have hQ_stay : ∀ z ∈ ball (0 : ℂ) ρ_Q, coordinateToEuclidean (Q.position z) ∈ P_c := by
        intro z hz
        have hmem_leaf := A.leaf_patch_connected_stays_in_leaf (x := y) (y := y) (A.mem_leaf_self y) Q
          isOpen_ball (convex_ball (0 : ℂ) ρ_Q).isPreconnected (mem_ball_self hρQ_pos)
          (ball_subset_closedBall.trans hρQ_cl)
          (fun w hw => ⟨Q.in_limit w (hρQ_cl (ball_subset_closedBall hw)),
            (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hw)).2⟩) z hz
        have hP := A.leaf_contained_in_plane_of_constant_normal y e3 (hflat.2.2.2 y hy_reg (by rw [inner_e3_eq]; exact hyU.1))
          _ hmem_leaf
        rw [inner_e3_eq, inner_e3_eq] at hP; exact hP.trans hyU.1
      -- `w ↦ spatialGraphProjection 0 1 (Q.position w)` has bijective derivative at `0`!
      let π : (Fin 3 → ℝ) →L[ℝ] ℂ := spatialGraphProjection 0 1
      let ψ : ℂ → ℂ := π ∘ Q.position
      have hψ_sm : ContDiffAt ℝ ∞ ψ 0 := π.contDiff.contDiffAt.comp 0 (Q.analytic 0 h0b).contDiffAt
      have hψ_inj : Injective (fderiv ℝ ψ 0) := by
        have hfd : fderiv ℝ ψ 0 = π.comp (fderiv ℝ Q.position 0) :=
          (π.hasFDerivAt.comp 0 (Q.analytic 0 h0b).differentiableAt.hasFDerivAt).fderiv
        rw [hfd]
        intro v₁ v₂ hv
        apply Q.regular 0 h0b
        have hsub : fderiv ℝ Q.position 0 (v₁ - v₂) ∈ A.tangentPlane y := by
          rw [← A.tangentPlane_eq_of_patch hy_reg Q h0b Q.center]; exact ⟨v₁ - v₂, rfl⟩
        have h2zero : (fderiv ℝ Q.position 0 (v₁ - v₂)) 2 = 0 := by
          have := hflat.2.2.2 y hy_reg (by rw [inner_e3_eq]; exact hyU.1) y (A.mem_leaf_self y) _ hsub
          simpa [inner_e3_eq] using this
        have hπzero : π (fderiv ℝ Q.position 0 (v₁ - v₂)) = 0 := by
          rw [map_sub, map_sub]; exact sub_eq_zero.mpr hv
        have heq0 : fderiv ℝ Q.position 0 (v₁ - v₂) = 0 := by
          ext j; fin_cases j
          · exact congrArg Complex.re hπzero
          · exact congrArg Complex.im hπzero
          · exact h2zero
        rw [map_sub] at heq0; exact sub_eq_zero.mp heq0
      have hψ_bij : Bijective (fderiv ℝ ψ 0) :=
        ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ 0).toLinearMap) hψ_inj⟩
      let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ 0).toLinearMap hψ_bij).toContinuousLinearEquiv
      have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap 0 := hψ_sm.hasStrictFDerivAt (by simp)
      have himg_nhds : ψ '' ball (0 : ℂ) ρ_Q ∈ 𝓝 (ψ 0) := by
        rw [← hStrict.map_nhds_eq_of_equiv]
        exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hρQ_pos))
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
      refine ⟨ρ / 2, half_pos hρ_pos, fun w ⟨hwball, hwU⟩ => ?_⟩
      have hπw_in : π (WithLp.ofLp w) ∈ ball (ψ 0) ρ := by
        rw [mem_ball, dist_eq_norm]
        have hψ0 : ψ 0 = π (WithLp.ofLp y) := by
          dsimp [ψ]; congr 1; exact surfaceCartesianEquiv.symm.injective Q.center
        rw [hψ0, ← map_sub]
        have h1 : ‖π (WithLp.ofLp w - WithLp.ofLp y)‖ ≤ dist w y := by
          have hsq : ‖π (WithLp.ofLp w - WithLp.ofLp y)‖ ^ 2 ≤ dist w y ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dist_eq_norm,
              ← real_inner_self_eq_norm_sq, inner_eq_dot]
            simp only [π, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
            change (w 0 - y 0) * (w 0 - y 0) + (w 1 - y 1) * (w 1 - y 1) ≤
              (w 0 - y 0) * (w 0 - y 0) + (w 1 - y 1) * (w 1 - y 1) + (w 2 - y 2) * (w 2 - y 2)
            nlinarith [sq_nonneg (w 2 - y 2)]
          exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp hsq
        linarith [mem_ball.mp hwball]
      obtain ⟨z, hz_ball, hz_eq⟩ := hρ_sub hπw_in
      have hQz_eq_w : coordinateToEuclidean (Q.position z) = w := by
        apply PiLp.ext; intro j; fin_cases j
        · exact congrArg Complex.re hz_eq
        · exact congrArg Complex.im hz_eq
        · exact (hQ_stay z hz_ball).trans hwU.1.symm
      rw [← hQz_eq_w]; exact hQ_in_Lim z hz_ball
    let W : Set E3 := ⋃ y ∈ LimOf D ∩ U, ball y (if h : y ∈ LimOf D ∩ U then (hloc y h).choose else 0)
    refine ⟨W, isOpen_biUnion fun _ _ => isOpen_ball, ?_⟩
    ext w; constructor
    · rintro ⟨hwL, hwU⟩
      exact ⟨Set.mem_biUnion ⟨hwL, hwU⟩ (by
        simp only [(show w ∈ LimOf D ∩ U from ⟨hwL, hwU⟩), ↓reduceDIte]
        exact mem_ball_self (hloc w ⟨hwL, hwU⟩).choose_spec.1), hwU⟩
    · rintro ⟨hwW, hwU⟩
      obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.mp hwW
      simp only [hy, ↓reduceDIte] at hwy
      exact ⟨(hloc y hy).choose_spec.2 ⟨hwy, hwU⟩, hwU⟩
  -- Step 4: Both `L₁` and `L₂` contain `U`, hence `P_c ⊆ L₁ ∩ L₂`!
  have hU_ne : U.Nonempty := by
    rw [hU_eq]; exact (isPathConnected_plane_sdiff_countable e3_norm_eq_one hT_count).nonempty
  obtain ⟨y_u, hy_u⟩ := hU_ne
  have hclopen (D : Set s.carrier) (hD_sub : D = D₁ ∨ D = D₂)
      (hne : (U ∩ LimOf D).Nonempty) : U ⊆ LimOf D := by
    obtain ⟨W, hW_open, hW_eq⟩ := hLim_open_in_U D hD_sub
    intro z hzU
    by_contra hznot
    have hcov : U ⊆ W ∪ (LimOf D)ᶜ := fun w hwU => by
      by_cases hwL : w ∈ LimOf D
      · exact Or.inl (((Set.ext_iff.mp hW_eq w).mp ⟨hwL, hwU⟩).1)
      · exact Or.inr hwL
    obtain ⟨w₀, hw₀U, hw₀L⟩ := hne
    obtain ⟨w, hwU, hwW, hwnotL⟩ := hU_conn W (LimOf D)ᶜ hW_open (hLim_closed D).isOpen_compl
      hcov ⟨w₀, hw₀U, ((Set.ext_iff.mp hW_eq w₀).mp ⟨hw₀L, hw₀U⟩).1⟩ ⟨z, hzU, hznot⟩
    exact hwnotL (((Set.ext_iff.mp hW_eq w).mpr ⟨hwW, hwU⟩).1)
  obtain ⟨_, _, _, hLZ, _, _, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have hR₃_U : ∀ y ∈ U, halfTurnZ_E3 y ∈ U := by
    intro y ⟨hyP, hyT⟩
    refine ⟨by simpa [P_c, halfTurnZ_E3, halfTurnZ] using hyP, fun hmem => hyT ?_⟩
    rcases hmem with hS | hEq
    · exact Or.inl ((hSZ y).mp hS)
    · right
      have hfix : halfTurnZ_E3 x_ref = x_ref := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [x_ref, halfTurnZ_E3, halfTurnZ]
      have h1 := congrArg halfTurnZ_E3 hEq
      rw [halfTurnZ_E3_involutive, hfix] at h1; exact h1
  have hU_sub_L12 : U ⊆ L₁ ∧ U ⊆ L₂ := by
    rcases hU_in_union hy_u with h1 | h2
    · have hU1 : U ⊆ L₁ := hclopen D₁ (Or.inl rfl) ⟨y_u, hy_u, h1⟩
      have hU2 : U ⊆ L₂ := hclopen D₂ (Or.inr rfl) ⟨halfTurnZ_E3 y_u, hR₃_U y_u hy_u, hR₃_L₁ y_u h1⟩
      exact ⟨hU1, hU2⟩
    · have hU2 : U ⊆ L₂ := hclopen D₂ (Or.inr rfl) ⟨y_u, hy_u, h2⟩
      have hU1 : U ⊆ L₁ := hclopen D₁ (Or.inl rfl) ⟨halfTurnZ_E3 y_u, hR₃_U y_u hy_u, hR₃_L₂ y_u h2⟩
      exact ⟨hU1, hU2⟩
  -- Since `U = P_c \ T_excl` (`T_excl ∩ P_c` countable) is dense in `P_c` and `L₁, L₂` are closed: `P_c ⊆ L₁ ∩ L₂`!
  have hP_sub_L12 : P_c ⊆ L₁ ∧ P_c ⊆ L₂ := by
    have hP_cl : P_c ⊆ closure U := by
      intro y hyP
      rw [Metric.mem_closure_iff]
      intro ε hε
      -- In the 2D ball `P_c ∩ ball y ε`, pick an uncountable set of points avoiding countable `T_excl ∩ P_c`!
      let ray : ℝ → E3 := fun t => y + t • e1
      have hray_inj : Injective ray := fun t₁ t₂ h => by
        have := congrArg (fun u : E3 => u 0) h
        change y 0 + t₁ * 1 = y 0 + t₂ * 1 at this; linarith
      have hray_P (t : ℝ) : ray t ∈ P_c := by
        change y 2 + t * 0 = c; rw [mul_zero, add_zero]; exact hyP
      have hray_ball : ∀ t ∈ Ioo (0 : ℝ) ε, ray t ∈ ball y ε := fun t ht => by
        rw [mem_ball, dist_eq_norm]
        have hsub : ray t - y = t • e1 := by simp [ray]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, e1_norm_eq_one, mul_one]; exact ht.2
      have hpre_count : (ray ⁻¹' T_excl).Countable := by
        have hsub : ray ⁻¹' T_excl ⊆ ray ⁻¹' (T_excl ∩ {z : E3 | ⟪z, e3⟫ = ⟪x_ref, e3⟫}) := fun t ht =>
          ⟨ht, by change ⟪ray t, e3⟫ = ⟪x_ref, e3⟫; rw [inner_e3_eq, hx_ref_P]; exact hray_P t⟩
        exact (hT_count.preimage hray_inj).mono hsub
      have hIoo_unc : ¬ (Ioo (0 : ℝ) ε).Countable := by
        intro hc'
        obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp hc'
        have hle : Cardinal.mk (Ioo (0 : ℝ) ε) ≤ Cardinal.aleph0 :=
          (Cardinal.mk_le_of_injective hf).trans_eq Cardinal.mk_nat
        rw [Cardinal.mk_Ioo_real hε] at hle
        exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
      have hdiff_ne : (Ioo (0 : ℝ) ε \ ray ⁻¹' T_excl).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact hIoo_unc (hpre_count.mono hempty)
      obtain ⟨t, ht_Ioo, ht_notT⟩ := hdiff_ne
      exact ⟨ray t, ⟨hray_P t, ht_notT⟩, by rw [dist_comm]; exact mem_ball.mp (hray_ball t ht_Ioo)⟩
    exact ⟨hP_cl.trans (closure_minimal hU_sub_L12.1 (hLim_closed D₁)),
           hP_cl.trans (closure_minimal hU_sub_L12.2 (hLim_closed D₂))⟩
  -- Step 5: Kill every `q ∈ S ∩ P_c` with `q ≠ (0, 0, c)` via CM IV Cor. 0.4 (`cm2`)!
  ext q; constructor
  · rintro ⟨hqS, hqP⟩
    rw [mem_singleton_iff]
    by_contra hq_ne
    have hq_not_x1 : q ∉ x1Axis := by rintro ⟨t, rfl⟩; exact hc (by simpa [P_c] using hqP.symm)
    have hq_not_x3 : q ∉ x3Axis := by
      rintro ⟨t, rfl⟩
      have ht : t = c := by simpa [P_c] using hqP
      exact hq_ne (by simp [ht])
    have hq_ne0 : q ≠ 0 := by intro h0; subst h0; exact hc (by simpa [P_c] using hqP.symm)
    have hdist_x1 : ∃ δ₁ > 0, ball q δ₁ ∩ x1Axis = ∅ := by
      refine ⟨|c|, abs_pos.mpr hc, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      rintro _ ⟨hyb, t, rfl⟩
      have h2 : |coordinateToEuclidean ![t, 0, 0] 2 - q 2| ≤ dist (coordinateToEuclidean ![t, 0, 0]) q := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (coordinateToEuclidean ![t, 0, 0] - q) 2
      have hq2 : q 2 = c := hqP
      have hy2 : coordinateToEuclidean ![t, 0, 0] 2 = 0 := rfl
      have : |c| ≤ dist (coordinateToEuclidean ![t, 0, 0]) q := by
        simpa [hq2, hy2, abs_neg] using h2
      linarith [mem_ball.mp hyb]
    have hdist_x3 : ∃ δ₃ > 0, ball q δ₃ ∩ x3Axis = ∅ := by
      have hrad : 0 < Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := by
        apply Real.sqrt_pos.mpr
        by_contra hle; push Not at hle
        have h0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
        have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
        exact hq_not_x3 ⟨q 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h1]⟩
      refine ⟨Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2), hrad, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      rintro _ ⟨hyb, t, rfl⟩
      have hsq : (q 0) ^ 2 + (q 1) ^ 2 ≤ dist (coordinateToEuclidean ![0, 0, t]) q ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_eq_dot]
        simp only [dotProduct, Fin.sum_univ_three]
        change (q 0) ^ 2 + (q 1) ^ 2 ≤ (0 - q 0) * (0 - q 0) + (0 - q 1) * (0 - q 1) + (t - q 2) * (t - q 2)
        nlinarith [sq_nonneg (t - q 2)]
      have hle : Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) ≤ dist (coordinateToEuclidean ![0, 0, t]) q :=
        Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩
      linarith [mem_ball.mp hyb]
    obtain ⟨δ₁, hδ₁, hdisj₁⟩ := hdist_x1
    obtain ⟨δ₃, hδ₃, hdisj₃⟩ := hdist_x3
    obtain ⟨k, A_c, hk_pos, hk_le, hAc_gt, hcm2⟩ := cm2
    obtain ⟨B_core, hB_pos, hcuts_ioo⟩ := paper_dilated_transverseDiskCutAt_Ioo s
    let δ : ℝ := min (min δ₁ δ₃) (‖q‖ / 4)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₃) (div_pos (norm_pos_iff.mpr hq_ne0) (by norm_num))
    let r : ℝ := δ / (4 * A_c + 10)
    have hr_pos : 0 < r := div_pos hδ_pos (by linarith)
    have hAr_lt : 2 * A_c * r < δ / 2 := by
      dsimp [r]; rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hkr_pos : 0 < k * r := mul_pos hk_pos hr_pos
    have hfar_ev : ∀ᶠ n in atTop, a n * B_core + 2 * A_c * r ≤ ‖q‖ ∧
        a n * B_core + 4 * r ≤ ‖q‖ := by
      have hq_ge : 4 * δ ≤ ‖q‖ := by
        have : δ ≤ ‖q‖ / 4 := min_le_right _ _; linarith
      have h1 : 0 < (‖q‖ - 2 * A_c * r - 4 * r) / B_core := by
        apply div_pos _ hB_pos; nlinarith [hAr_lt, hδ_pos, hr_pos, hAc_gt]
      filter_upwards [shrinks.eventually (eventually_lt_nhds h1)] with n hn
      have hmul : a n * B_core < ‖q‖ - 2 * A_c * r - 4 * r := (lt_div_iff₀ hB_pos).mp hn
      have h2Ar : 0 < 2 * A_c * r := by positivity
      exact ⟨by linarith, by linarith⟩
    have hbl_ev : ∀ᶠ n in (l : Filter ℕ), ∃ p : s.carrier,
        a n • coordinateToEuclidean (s.position p) ∈ ball q (k * r) ∧
        r⁻¹ < surfaceCurvatureScale (fun w => a n • s.position w) p :=
      hfiner (blowup q hqS (ball q (k * r)) (ball_mem_nhds q hkr_pos) r⁻¹)
    have hL1_ev := hP_sub_L12.1 hqP (ball q (k * r)) (ball_mem_nhds q hkr_pos)
    have hL2_ev := hP_sub_L12.2 hqP (ball q (k * r)) (ball_mem_nhds q hkr_pos)
    have hfar_l : ∀ᶠ n in (l : Filter ℕ), a n * B_core + 2 * A_c * r ≤ ‖q‖ ∧
        a n * B_core + 4 * r ≤ ‖q‖ := hfiner hfar_ev
    obtain ⟨n, ⟨p_hi, hp_ball, hp_curv⟩, ⟨q₁, hq₁D, hq₁_ball⟩, ⟨q₂, hq₂D, hq₂_ball⟩, hfar_n⟩ :=
      (hbl_ev.and (hL1_ev.and (hL2_ev.and hfar_l))).exists
    -- Outer disk cut at radius `R ∈ (A_c * r, 2 * A_c * r)`!
    obtain ⟨R, hR_in, hcutR⟩ := hcuts_ioo (a n) (A.positive n) (A_c * r) (2 * A_c * r)
      (mul_pos (by linarith) hr_pos) (by nlinarith) q hfar_n.1
    have hR_le_δ : R < δ := hR_in.2.trans (by linarith [hAr_lt])
    have hR_le_δ1 : R < δ₁ := hR_le_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hR_le_δ3 : R < δ₃ := hR_le_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
    have hX_n_eq : (coordinateToEuclidean ∘ Y_n) = fun w => a n • coordinateToEuclidean (s.position w) := by
      funext w; exact map_smul _ _ _
    have hball_no_axes : ∀ w : s.carrier, (coordinateToEuclidean ∘ Y_n) w ∈ ball q R →
        w ∈ s.axisComplement := by
      intro w hw
      rw [hX_n_eq] at hw
      refine ⟨fun h1' => ?_, fun h3' => ?_⟩
      · have hmem : a n • coordinateToEuclidean (s.position w) ∈ x1Axis :=
          ⟨a n * s.position w 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h1'.1, h1'.2]⟩
        exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hdisj₁) (ball_subset_ball hR_le_δ1.le hw) hmem
      · have hmem : a n • coordinateToEuclidean (s.position w) ∈ x3Axis :=
          ⟨a n * s.position w 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h3'.1, h3'.2]⟩
        exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hdisj₃) (ball_subset_ball hR_le_δ3.le hw) hmem
    -- `p_hi ∈ D₁ ∪ D₂`, pick `q_other` from the OPPOSITE disk `D₂` or `D₁`!
    have hp_in_R : (coordinateToEuclidean ∘ Y_n) p_hi ∈ ball q R := by
      rw [hX_n_eq]; exact ball_subset_ball (by nlinarith [hk_le, hAc_gt, hR_in.1]) hp_ball
    have hp_comp : p_hi ∈ s.axisComplement := hball_no_axes p_hi hp_in_R
    have hU_sub_cc : connectedComponentIn ((coordinateToEuclidean ∘ Y_n) ⁻¹' ball q R) p_hi ⊆
        connectedComponentIn s.axisComplement p_hi :=
      connectedComponentIn_mono p_hi (fun w hw => hball_no_axes w hw)
    have hother_ex : ∃ q_o : s.carrier, (coordinateToEuclidean ∘ Y_n) q_o ∈ ball q (k * r) ∧
        q_o ∉ connectedComponentIn ((coordinateToEuclidean ∘ Y_n) ⁻¹' ball q R) p_hi := by
      rcases (hD_cov ▸ hp_comp : p_hi ∈ D₁ ∪ D₂) with hp1 | hp2
      · refine ⟨q₂, by rw [hX_n_eq]; exact hq₂_ball, fun hmem => ?_⟩
        have hq2_in : q₂ ∈ D₁ := by
          change q₂ ∈ connectedComponentIn s.axisComplement p_D
          rw [connectedComponentIn_eq hp1]; exact hU_sub_cc hmem
        exact Set.disjoint_left.mp hD_disj hq2_in hq₂D
      · refine ⟨q₁, by rw [hX_n_eq]; exact hq₁_ball, fun hmem => ?_⟩
        have hq1_in : q₁ ∈ D₂ := by
          change q₁ ∈ connectedComponentIn s.axisComplement q_D
          rw [connectedComponentIn_eq hp2]; exact hU_sub_cc hmem
        exact Set.disjoint_left.mp hD_disj hq₁D hq1_in
    obtain ⟨q_o, hqo_ball, hqo_sep⟩ := hother_ex
    -- Apply `hcm2` to `(Y_n, p_hi, q_o)`!
    let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
    let _ := punctured_torus_is_path_connected s.modelTorus
    let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
    have hmin_n : ∀ w, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := fun w => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal w)
    have hle := hcm2 hemb_n hreg_n hmin_n hr_pos hR_in.1 hcutR
      (by rw [hX_n_eq]; exact hp_ball) hqo_ball hqo_sep
      (fun m _ => PathConnectedSpace.joined q_o m) (fun d hd => by
        apply hcuts_ioo (a n) (A.positive n) (2 * r) (3 * r) (by positivity) (by linarith) d
        have htri : ‖q‖ ≤ ‖d‖ + dist d q := by
          have := dist_triangle q d 0; simpa [dist_comm q d, add_comm] using this
        linarith [mem_ball.mp hd, hfar_n.2])
    exact hp_curv.not_ge hle
  · rintro rfl
    refine ⟨?_, rfl⟩
    -- Prove `(0, 0, c) ∈ S` via `two_axis_blowdown_vertical_axis_tangent_in_regular`!
    by_contra hnotS
    have hP : ⟪coordinateToEuclidean ![0, 0, c], e3⟫ = c := by rw [inner_e3_eq]; rfl
    have hreg : coordinateToEuclidean ![0, 0, c] ∈ L \ S := ⟨hflat.2.1 hP, hnotS⟩
    have hmem := two_axis_blowdown_vertical_axis_tangent_in_regular s vertical A hfiner regular outside hreg
    have h0 := hflat.2.2.2 _ hreg hP _ (A.mem_leaf_self _) _ hmem
    rw [inner_e3_eq] at h0; norm_num at h0

/-- **Symmetric unique singular point per nonzero `x₁`-flat plane**:
if `P_c := {y | y 0 = c}` (`c ≠ 0`) is a flat blowdown plane of a normalized two-axis `PaperSurface`,
then `S ∩ P_c = {coordinateToEuclidean ![c, 0, 0]}`. -/
theorem x1_plane_unique_singular_point
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hc : c ≠ 0) (hflat : IsFlatBlowdownPlane A e1 c) :
    S ∩ {y : E3 | y 0 = c} = {coordinateToEuclidean ![c, 0, 0]} := by
  classical
  obtain ⟨p_D, q_D, f, _, hp_D, hq_D, hD_disj, hD_cov, _, _, hfi, _, hfmove, _, hchanges_f, _, _⟩ :=
    paper_axis_component_halfTurn_actions s horizontal vertical
  let D₁ : Set s.carrier := connectedComponentIn s.axisComplement p_D
  let D₂ : Set s.carrier := connectedComponentIn s.axisComplement q_D
  have hf_swap1 : ∀ x ∈ D₁, f x ∈ D₂ := by
    intro x hx
    have hxC : x ∈ s.axisComplement := connectedComponentIn_subset _ _ hx
    have hfxC : f x ∈ s.axisComplement := by
      simp [PaperSurface.axisComplement, hfmove, halfTurnX] at hxC ⊢; exact hxC
    rcases (hD_cov ▸ hfxC : f x ∈ D₁ ∪ D₂) with h1 | h2
    · exfalso; exact hchanges_f x hxC ((connectedComponentIn_eq hx).symm ▸ h1)
    · exact h2
  have hf_swap2 : ∀ x ∈ D₂, f x ∈ D₁ := by
    intro x hx
    have hxC : x ∈ s.axisComplement := connectedComponentIn_subset _ _ hx
    have hfxC : f x ∈ s.axisComplement := by
      simp [PaperSurface.axisComplement, hfmove, halfTurnX] at hxC ⊢; exact hxC
    rcases (hD_cov ▸ hfxC : f x ∈ D₁ ∪ D₂) with h1 | h2
    · exact h1
    · exfalso; exact hchanges_f x hxC ((connectedComponentIn_eq hx).symm ▸ h2)
  let LimOf (D : Set s.carrier) : Set E3 :=
    {y : E3 | ∀ V ∈ 𝓝 y, ∀ᶠ n in (l : Filter ℕ), ∃ p ∈ D, a n • coordinateToEuclidean (s.position p) ∈ V}
  let L₁ : Set E3 := LimOf D₁
  let L₂ : Set E3 := LimOf D₂
  have hLim_closed (D : Set s.carrier) : IsClosed (LimOf D) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy V hV
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp hV
    obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.mp hy U hU_open hyU
    filter_upwards [hzD U (hU_open.mem_nhds hzU)] with n ⟨p, hpD, hpU⟩
    exact ⟨p, hpD, hU_sub hpU⟩
  have hR₁_L₁ : ∀ y, y ∈ L₁ → halfTurnX_E3 y ∈ L₂ := by
    intro y hy V hV
    filter_upwards [hy _ (halfTurnX_E3.continuous.continuousAt.preimage_mem_nhds hV)] with n ⟨p, hpD₁, hpV⟩
    refine ⟨f p, hf_swap1 p hpD₁, ?_⟩
    have heq : a n • coordinateToEuclidean (s.position (f p)) =
        halfTurnX_E3 (a n • coordinateToEuclidean (s.position p)) := by
      rw [hfmove p, map_smul, halfTurnX_E3_coord]
    rw [heq]; exact hpV
  have hR₁_L₂ : ∀ y, y ∈ L₂ → halfTurnX_E3 y ∈ L₁ := by
    intro y hy V hV
    filter_upwards [hy _ (halfTurnX_E3.continuous.continuousAt.preimage_mem_nhds hV)] with n ⟨p, hpD₂, hpV⟩
    refine ⟨f p, hf_swap2 p hpD₂, ?_⟩
    have heq : a n • coordinateToEuclidean (s.position (f p)) =
        halfTurnX_E3 (a n • coordinateToEuclidean (s.position p)) := by
      rw [hfmove p, map_smul, halfTurnX_E3_coord]
    rw [heq]; exact hpV
  let P_c : Set E3 := {y : E3 | y 0 = c}
  have hP_eq : P_c = {y : E3 | ⟪y, e1⟫ = c} := by ext y; simp [P_c, inner_e1_eq]
  have hS_count : (S ∩ {y : E3 | ⟪y, e1⟫ = c}).Countable :=
    flat_plane_singular_countable cm s a shrinks hfiner A blowup regular hits outside hflat
  let x_ref : E3 := coordinateToEuclidean ![c, 0, 0]
  have hx_ref_P : ⟪x_ref, e1⟫ = c := by rw [inner_e1_eq]; rfl
  let T_excl : Set E3 := S ∪ {x_ref}
  have hT_count : (T_excl ∩ {y : E3 | ⟪y, e1⟫ = ⟪x_ref, e1⟫}).Countable := by
    rw [hx_ref_P, Set.union_inter_distrib_right]
    exact hS_count.union ((Set.countable_singleton x_ref).mono inter_subset_left)
  let U : Set E3 := P_c \ T_excl
  have hU_eq : U = {y : E3 | ⟪y, e1⟫ = ⟪x_ref, e1⟫} \ T_excl := by
    dsimp only [U]; rw [hx_ref_P, hP_eq]
  have hU_conn : IsPreconnected U := by
    rw [hU_eq]; exact (isPathConnected_plane_sdiff_countable e1_norm_eq_one hT_count).isConnected.isPreconnected
  have hU_no_axes : ∀ y ∈ U, y ∉ x1Axis ∧ y ∉ x3Axis := by
    intro y ⟨hyP, hyT⟩
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t = c := by simpa [P_c] using hyP
      exact hyT (Or.inr (by simp [x_ref, ht]))
    · rintro ⟨t, rfl⟩; exact hc (by simpa [P_c] using hyP.symm)
  have hx1_cl : IsClosed x1Axis := by
    have : x1Axis = {z : E3 | z 1 = 0 ∧ z 2 = 0} := by
      ext z; constructor
      · rintro ⟨t, rfl⟩; simp
      · rintro ⟨h1, h2⟩; exact ⟨z 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [h1, h2]⟩
    rw [this]
    exact (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const).inter
      (isClosed_eq ((continuous_apply 2).comp surfaceCartesianEquiv.continuous) continuous_const)
  have hx3_cl : IsClosed x3Axis := by
    have : x3Axis = {z : E3 | z 0 = 0 ∧ z 1 = 0} := by
      ext z; constructor
      · rintro ⟨t, rfl⟩; simp
      · rintro ⟨h0, h1⟩; exact ⟨z 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h1]⟩
    rw [this]
    exact (isClosed_eq ((continuous_apply 0).comp surfaceCartesianEquiv.continuous) continuous_const).inter
      (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const)
  have hU_in_union : U ⊆ L₁ ∪ L₂ := by
    intro y hyU
    have hyL : y ∈ L := hflat.2.1 (by rw [← hP_eq]; exact hyU.1)
    have hdisj_axes : y ∉ x1Axis ∪ x3Axis := fun h => by
      rcases h with h1 | h3
      · exact (hU_no_axes y hyU).1 h1
      · exact (hU_no_axes y hyU).2 h3
    have hV_axes : (x1Axis ∪ x3Axis)ᶜ ∈ 𝓝 y := (hx1_cl.union hx3_cl).isOpen_compl.mem_nhds hdisj_axes
    by_contra hneither
    rw [mem_union, not_or] at hneither
    simp only [L₁, L₂, LimOf, mem_ofPred_eq, not_forall] at hneither
    obtain ⟨⟨V₁, hV₁, hno₁⟩, ⟨V₂, hV₂, hno₂⟩⟩ := hneither
    have hev₁ := Ultrafilter.eventually_not.mpr hno₁
    have hev₂ := Ultrafilter.eventually_not.mpr hno₂
    have hhit_l : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V₁ ∩ V₂ ∩ (x1Axis ∪ x3Axis)ᶜ :=
      hfiner (hits y hyL _ (inter_mem (inter_mem hV₁ hV₂) hV_axes))
    obtain ⟨n, ⟨p, hpV⟩, h1, h2⟩ := (hhit_l.and (hev₁.and hev₂)).exists
    have hp_comp : p ∈ s.axisComplement := by
      refine ⟨fun h1' => ?_, fun h3' => ?_⟩
      · apply hpV.2; left
        exact ⟨a n * s.position p 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h1'.1, h1'.2]⟩
      · apply hpV.2; right
        exact ⟨a n * s.position p 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h3'.1, h3'.2]⟩
    rcases (hD_cov ▸ hp_comp : p ∈ D₁ ∪ D₂) with hp1 | hp2
    · exact h1 ⟨p, hp1, hpV.1.1⟩
    · exact h2 ⟨p, hp2, hpV.1.2⟩
  have hLim_open_in_U (D : Set s.carrier) (hD_sub : D = D₁ ∨ D = D₂) :
      ∃ W : Set E3, IsOpen W ∧ LimOf D ∩ U = W ∩ U := by
    have hloc : ∀ y ∈ LimOf D ∩ U, ∃ ρ > 0, ball y ρ ∩ U ⊆ LimOf D := by
      intro y ⟨hyLim, hyU⟩
      have hy_reg : y ∈ L \ S := ⟨hflat.2.1 (by rw [← hP_eq]; exact hyU.1), fun hS => hyU.2 (Or.inl hS)⟩
      have hseq_ex : ∃ p : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), p n ∈ D) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) := by
        have hball (k : ℕ) : ∀ᶠ n in (l : Filter ℕ), ∃ q ∈ D,
            a n • coordinateToEuclidean (s.position q) ∈ ball y (1 / ((k : ℝ) + 1)) :=
          hyLim _ (ball_mem_nhds y (by positivity))
        let good (n k : ℕ) : Prop := ∃ q ∈ D,
          a n • coordinateToEuclidean (s.position q) ∈ ball y (1 / ((k : ℝ) + 1))
        let p (n : ℕ) : s.carrier :=
          if h : ∃ k ≤ n, good n k then
            let S_n := (Finset.range (n + 1)).filter (good n)
            have hSn_ne : S_n.Nonempty := by
              obtain ⟨k, hkn, hgk⟩ := h
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgk⟩⟩
            let hgm : good n (S_n.max' hSn_ne) := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
            hgm.choose
          else p_D
        refine ⟨p, ?_, ?_⟩
        · filter_upwards [hball 0] with n hn0
          have hex : ∃ k ≤ n, good n k := ⟨0, Nat.zero_le n, hn0⟩
          let S_n := (Finset.range (n + 1)).filter (good n)
          have hSn_ne : S_n.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0⟩⟩
          have hgm : good n (S_n.max' hSn_ne) := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
          have hp_eq : p n = hgm.choose := by dsimp [p]; simp only [hex, ↓reduceDIte]
          rw [hp_eq]; exact hgm.choose_spec.1
        · rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
          filter_upwards [hball K, hfiner (eventually_ge_atTop K)] with n hnK hge
          have hex : ∃ k ≤ n, good n k := ⟨K, hge, hnK⟩
          let S_n := (Finset.range (n + 1)).filter (good n)
          have hSn_ne : S_n.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnK⟩⟩
          let k₀ := S_n.max' hSn_ne
          have hK_le : K ≤ k₀ := Finset.le_max' S_n K (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnK⟩)
          have hgm : good n k₀ := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
          have hp_eq : p n = hgm.choose := by dsimp [p]; simp only [hex, ↓reduceDIte]
          rw [hp_eq]
          have hdist_lt : dist (a n • coordinateToEuclidean (s.position hgm.choose)) y < 1 / ((k₀ : ℝ) + 1) :=
            mem_ball.mp hgm.choose_spec.2
          have h1 : (1 : ℝ) / ((k₀ : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hK_le 1)
          linarith [hdist_lt, h1, hK]
      obtain ⟨p_seq, hp_in_D, hp_lim⟩ := hseq_ex
      obtain ⟨V_reg, hV_reg, B_reg, hB_reg⟩ := regular y hy_reg.2
      obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive
        p_seq hp_lim hV_reg B_reg hB_reg (hits y hy_reg.1) outside
      have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
      have hQ_cont0 : ContinuousAt (fun z => coordinateToEuclidean (Q.position z)) 0 :=
        coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0b).continuousAt
      have hdisj : y ∉ x1Axis ∪ x3Axis := fun h => by
        rcases h with h1 | h3
        · exact (hU_no_axes y hyU).1 h1
        · exact (hU_no_axes y hyU).2 h3
      obtain ⟨η, hη_pos, hηs⟩ := Metric.mem_nhds_iff.mp ((hx1_cl.union hx3_cl).isOpen_compl.mem_nhds hdisj)
      have hη_disj : ball y η ∩ (x1Axis ∪ x3Axis) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzb, hza⟩ => hηs hzb hza
      have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (Q.position z)) y < η / 2 :=
        hQ_cont0.eventually (show ∀ᶠ w in 𝓝 (coordinateToEuclidean (Q.position 0)), dist w y < η / 2 by
          rw [Q.center]; exact Metric.ball_mem_nhds y (half_pos hη_pos))
      have hQ_notS : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (Q.position z) ∉ S :=
        hQ_cont0.eventually (show ∀ᶠ w in 𝓝 (coordinateToEuclidean (Q.position 0)), w ∉ S by
          rw [Q.center]; exact A.closedS.isOpen_compl.mem_nhds hy_reg.2)
      obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (inter_mem (isOpen_ball.mem_nhds h0b) hQ_near) hQ_notS)
      let ρ_Q : ℝ := ρ₁ / 2
      have hρQ_pos : 0 < ρ_Q := half_pos hρ₁_pos
      have hρQ_cl : closedBall (0 : ℂ) ρ_Q ⊆ ball (0 : ℂ) (1 / 4096) :=
        fun z hz => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ_Q]; linarith) hz)).1.1
      have hQ_in_D : ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ ball (0 : ℂ) ρ_Q, Q.parameter n z ∈ D := by
        have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
          (closedBall (0 : ℂ) ρ_Q) hρQ_cl (isCompact_closedBall (0 : ℂ) ρ_Q)
        rw [Metric.tendstoUniformlyOn_iff] at hunif
        filter_upwards [hp_in_D, hQ0, hunif (η / 8) (by positivity)] with n hpnD hQ0n hQn
        have hcomp_all : ∀ z ∈ ball (0 : ℂ) ρ_Q, Q.parameter n z ∈ s.axisComplement := by
          intro z hz
          have hd1 : dist (a n • coordinateToEuclidean (s.position (Q.parameter n z)))
              (coordinateToEuclidean (Q.position z)) < η / 2 := by
            have hd := hQn z (ball_subset_closedBall hz)
            rw [dist_eq_norm] at hd ⊢
            have hsq : ‖coordinateToEuclidean (Q.position z - a n • s.position (Q.parameter n z))‖ ≤
                2 * ‖Q.position z - a n • s.position (Q.parameter n z)‖ := by
              have h3 : ‖coordinateToEuclidean (Q.position z - a n • s.position (Q.parameter n z))‖ ^ 2 ≤
                  3 * ‖Q.position z - a n • s.position (Q.parameter n z)‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
                simp only [coordinateToEuclidean, star_trivial, dotProduct, Fin.sum_univ_three]
                set v := Q.position z - a n • s.position (Q.parameter n z)
                have c0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
                have c1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
                have c2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
                have s0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c0 2
                have s1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
                have s2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
                change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 3 * ‖v‖ ^ 2; linarith
              apply le_of_sq_le_sq _ (by positivity)
              nlinarith [sq_nonneg ‖Q.position z - a n • s.position (Q.parameter n z)‖]
            rw [map_sub, map_smul, norm_sub_rev] at hsq; linarith
          have hd2 : dist (coordinateToEuclidean (Q.position z)) y < η / 2 :=
            (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hz)).1.2
          have hball_y : a n • coordinateToEuclidean (s.position (Q.parameter n z)) ∈ ball y η := by
            rw [mem_ball]; linarith [dist_triangle (a n • coordinateToEuclidean (s.position (Q.parameter n z)))
              (coordinateToEuclidean (Q.position z)) y]
          refine ⟨fun h1' => ?_, fun h3' => ?_⟩
          · exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hη_disj) hball_y
              (Or.inl ⟨a n * s.position (Q.parameter n z) 0,
                by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h1'.1, h1'.2]⟩)
          · exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hη_disj) hball_y
              (Or.inr ⟨a n * s.position (Q.parameter n z) 2,
                by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h3'.1, h3'.2]⟩)
        have hconn_img : IsPreconnected (Q.parameter n '' ball (0 : ℂ) ρ_Q) :=
          (convex_ball (0 : ℂ) ρ_Q).isPreconnected.image _ ((hQcont n).mono (ball_subset_closedBall.trans hρQ_cl))
        have hsub_cc : Q.parameter n '' ball (0 : ℂ) ρ_Q ⊆ connectedComponentIn s.axisComplement (p_seq n) :=
          hconn_img.subset_connectedComponentIn ⟨0, mem_ball_self hρQ_pos, hQ0n⟩
            (by rintro _ ⟨z, hz, rfl⟩; exact hcomp_all z hz)
        have hcc_eq : connectedComponentIn s.axisComplement (p_seq n) = D := by
          rcases hD_sub with rfl | rfl <;> exact (connectedComponentIn_eq hpnD).symm
        intro z hz; exact hcc_eq ▸ hsub_cc ⟨z, hz, rfl⟩
      have hQ_in_Lim : ∀ z ∈ ball (0 : ℂ) ρ_Q, coordinateToEuclidean (Q.position z) ∈ LimOf D := by
        intro z hz V hV
        have hconv : Tendsto (fun n => a n • coordinateToEuclidean (s.position (Q.parameter n z)))
            (l : Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position z))) :=
          (coordinateToEuclidean.continuous.continuousAt.tendsto.comp
            (Q.values.tendsto_at (hρQ_cl (ball_subset_closedBall hz)))).congr (fun n => map_smul _ _ _)
        filter_upwards [hQ_in_D, hconv.eventually hV] with n hnD hnV
        exact ⟨Q.parameter n z, hnD z hz, hnV⟩
      have hQ_stay : ∀ z ∈ ball (0 : ℂ) ρ_Q, coordinateToEuclidean (Q.position z) ∈ P_c := by
        intro z hz
        have hmem_leaf := A.leaf_patch_connected_stays_in_leaf (x := y) (y := y) (A.mem_leaf_self y) Q
          isOpen_ball (convex_ball (0 : ℂ) ρ_Q).isPreconnected (mem_ball_self hρQ_pos)
          (ball_subset_closedBall.trans hρQ_cl)
          (fun w hw => ⟨Q.in_limit w (hρQ_cl (ball_subset_closedBall hw)),
            (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hw)).2⟩) z hz
        have hP := A.leaf_contained_in_plane_of_constant_normal y e1 (hflat.2.2.2 y hy_reg (by rw [inner_e1_eq]; exact hyU.1))
          _ hmem_leaf
        rw [inner_e1_eq, inner_e1_eq] at hP; exact hP.trans hyU.1
      let π : (Fin 3 → ℝ) →L[ℝ] ℂ := spatialGraphProjection 1 2
      let ψ : ℂ → ℂ := π ∘ Q.position
      have hψ_sm : ContDiffAt ℝ ∞ ψ 0 := π.contDiff.contDiffAt.comp 0 (Q.analytic 0 h0b).contDiffAt
      have hψ_inj : Injective (fderiv ℝ ψ 0) := by
        have hfd : fderiv ℝ ψ 0 = π.comp (fderiv ℝ Q.position 0) :=
          (π.hasFDerivAt.comp 0 (Q.analytic 0 h0b).differentiableAt.hasFDerivAt).fderiv
        rw [hfd]
        intro v₁ v₂ hv
        apply Q.regular 0 h0b
        have hsub : fderiv ℝ Q.position 0 (v₁ - v₂) ∈ A.tangentPlane y := by
          rw [← A.tangentPlane_eq_of_patch hy_reg Q h0b Q.center]; exact ⟨v₁ - v₂, rfl⟩
        have h0zero : (fderiv ℝ Q.position 0 (v₁ - v₂)) 0 = 0 := by
          have := hflat.2.2.2 y hy_reg (by rw [inner_e1_eq]; exact hyU.1) y (A.mem_leaf_self y) _ hsub
          simpa [inner_e1_eq] using this
        have hπzero : π (fderiv ℝ Q.position 0 (v₁ - v₂)) = 0 := by
          rw [map_sub, map_sub]; exact sub_eq_zero.mpr hv
        have heq0 : fderiv ℝ Q.position 0 (v₁ - v₂) = 0 := by
          ext j; fin_cases j
          · exact h0zero
          · exact congrArg Complex.re hπzero
          · exact congrArg Complex.im hπzero
        rw [map_sub] at heq0; exact sub_eq_zero.mp heq0
      have hψ_bij : Bijective (fderiv ℝ ψ 0) :=
        ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ 0).toLinearMap) hψ_inj⟩
      let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ 0).toLinearMap hψ_bij).toContinuousLinearEquiv
      have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap 0 := hψ_sm.hasStrictFDerivAt (by simp)
      have himg_nhds : ψ '' ball (0 : ℂ) ρ_Q ∈ 𝓝 (ψ 0) := by
        rw [← hStrict.map_nhds_eq_of_equiv]
        exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hρQ_pos))
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
      refine ⟨ρ / 2, half_pos hρ_pos, fun w ⟨hwball, hwU⟩ => ?_⟩
      have hπw_in : π (WithLp.ofLp w) ∈ ball (ψ 0) ρ := by
        rw [mem_ball, dist_eq_norm]
        have hψ0 : ψ 0 = π (WithLp.ofLp y) := by
          dsimp [ψ]; congr 1; exact surfaceCartesianEquiv.symm.injective Q.center
        rw [hψ0, ← map_sub]
        have h1 : ‖π (WithLp.ofLp w - WithLp.ofLp y)‖ ≤ dist w y := by
          have hsq : ‖π (WithLp.ofLp w - WithLp.ofLp y)‖ ^ 2 ≤ dist w y ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dist_eq_norm,
              ← real_inner_self_eq_norm_sq, inner_eq_dot]
            simp only [π, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
            change (w 1 - y 1) * (w 1 - y 1) + (w 2 - y 2) * (w 2 - y 2) ≤
              (w 0 - y 0) * (w 0 - y 0) + (w 1 - y 1) * (w 1 - y 1) + (w 2 - y 2) * (w 2 - y 2)
            nlinarith [sq_nonneg (w 0 - y 0)]
          exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp hsq
        linarith [mem_ball.mp hwball]
      obtain ⟨z, hz_ball, hz_eq⟩ := hρ_sub hπw_in
      have hQz_eq_w : coordinateToEuclidean (Q.position z) = w := by
        apply PiLp.ext; intro j; fin_cases j
        · exact (hQ_stay z hz_ball).trans hwU.1.symm
        · exact congrArg Complex.re hz_eq
        · exact congrArg Complex.im hz_eq
      rw [← hQz_eq_w]; exact hQ_in_Lim z hz_ball
    let W : Set E3 := ⋃ y ∈ LimOf D ∩ U, ball y (if h : y ∈ LimOf D ∩ U then (hloc y h).choose else 0)
    refine ⟨W, isOpen_biUnion fun _ _ => isOpen_ball, ?_⟩
    ext w; constructor
    · rintro ⟨hwL, hwU⟩
      exact ⟨Set.mem_biUnion ⟨hwL, hwU⟩ (by
        simp only [(show w ∈ LimOf D ∩ U from ⟨hwL, hwU⟩), ↓reduceDIte]
        exact mem_ball_self (hloc w ⟨hwL, hwU⟩).choose_spec.1), hwU⟩
    · rintro ⟨hwW, hwU⟩
      obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.mp hwW
      simp only [hy, ↓reduceDIte] at hwy
      exact ⟨(hloc y hy).choose_spec.2 ⟨hwy, hwU⟩, hwU⟩
  have hU_ne : U.Nonempty := by
    rw [hU_eq]; exact (isPathConnected_plane_sdiff_countable e1_norm_eq_one hT_count).nonempty
  obtain ⟨y_u, hy_u⟩ := hU_ne
  have hclopen (D : Set s.carrier) (hD_sub : D = D₁ ∨ D = D₂)
      (hne : (U ∩ LimOf D).Nonempty) : U ⊆ LimOf D := by
    obtain ⟨W, hW_open, hW_eq⟩ := hLim_open_in_U D hD_sub
    intro z hzU
    by_contra hznot
    have hcov : U ⊆ W ∪ (LimOf D)ᶜ := fun w hwU => by
      by_cases hwL : w ∈ LimOf D
      · exact Or.inl (((Set.ext_iff.mp hW_eq w).mp ⟨hwL, hwU⟩).1)
      · exact Or.inr hwL
    obtain ⟨w₀, hw₀U, hw₀L⟩ := hne
    obtain ⟨w, hwU, hwW, hwnotL⟩ := hU_conn W (LimOf D)ᶜ hW_open (hLim_closed D).isOpen_compl
      hcov ⟨w₀, hw₀U, ((Set.ext_iff.mp hW_eq w₀).mp ⟨hw₀L, hw₀U⟩).1⟩ ⟨z, hzU, hznot⟩
    exact hwnotL (((Set.ext_iff.mp hW_eq w).mpr ⟨hwW, hwU⟩).1)
  obtain ⟨_, _, hLX, _, _, hSX, _, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have hR₁_U : ∀ y ∈ U, halfTurnX_E3 y ∈ U := by
    intro y ⟨hyP, hyT⟩
    refine ⟨by simpa [P_c, halfTurnX_E3, halfTurnX] using hyP, fun hmem => hyT ?_⟩
    rcases hmem with hS | hEq
    · exact Or.inl ((hSX y).mp hS)
    · right
      have hfix : halfTurnX_E3 x_ref = x_ref := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [x_ref, halfTurnX_E3, halfTurnX]
      have h1 := congrArg halfTurnX_E3 hEq
      rw [halfTurnX_E3_involutive, hfix] at h1; exact h1
  have hU_sub_L12 : U ⊆ L₁ ∧ U ⊆ L₂ := by
    rcases hU_in_union hy_u with h1 | h2
    · exact ⟨hclopen D₁ (Or.inl rfl) ⟨y_u, hy_u, h1⟩,
             hclopen D₂ (Or.inr rfl) ⟨halfTurnX_E3 y_u, hR₁_U y_u hy_u, hR₁_L₁ y_u h1⟩⟩
    · exact ⟨hclopen D₁ (Or.inl rfl) ⟨halfTurnX_E3 y_u, hR₁_U y_u hy_u, hR₁_L₂ y_u h2⟩,
             hclopen D₂ (Or.inr rfl) ⟨y_u, hy_u, h2⟩⟩
  have hP_sub_L12 : P_c ⊆ L₁ ∧ P_c ⊆ L₂ := by
    have hP_cl : P_c ⊆ closure U := by
      intro y hyP
      rw [Metric.mem_closure_iff]
      intro ε hε
      let ray : ℝ → E3 := fun t => y + t • e3
      have hray_inj : Injective ray := fun t₁ t₂ h => by
        have := congrArg (fun u : E3 => u 2) h
        change y 2 + t₁ * 1 = y 2 + t₂ * 1 at this; linarith
      have hray_P (t : ℝ) : ray t ∈ P_c := by
        change y 0 + t * 0 = c; rw [mul_zero, add_zero]; exact hyP
      have hray_ball : ∀ t ∈ Ioo (0 : ℝ) ε, ray t ∈ ball y ε := fun t ht => by
        rw [mem_ball, dist_eq_norm]
        have hsub : ray t - y = t • e3 := by simp [ray]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, e3_norm_eq_one, mul_one]; exact ht.2
      have hpre_count : (ray ⁻¹' T_excl).Countable := by
        have hsub : ray ⁻¹' T_excl ⊆ ray ⁻¹' (T_excl ∩ {z : E3 | ⟪z, e1⟫ = ⟪x_ref, e1⟫}) := fun t ht =>
          ⟨ht, by change ⟪ray t, e1⟫ = ⟪x_ref, e1⟫; rw [inner_e1_eq, hx_ref_P]; exact hray_P t⟩
        exact (hT_count.preimage hray_inj).mono hsub
      have hIoo_unc : ¬ (Ioo (0 : ℝ) ε).Countable := by
        intro hc'
        obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp hc'
        have hle : Cardinal.mk (Ioo (0 : ℝ) ε) ≤ Cardinal.aleph0 :=
          (Cardinal.mk_le_of_injective hf).trans_eq Cardinal.mk_nat
        rw [Cardinal.mk_Ioo_real hε] at hle
        exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
      have hdiff_ne : (Ioo (0 : ℝ) ε \ ray ⁻¹' T_excl).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact hIoo_unc (hpre_count.mono hempty)
      obtain ⟨t, ht_Ioo, ht_notT⟩ := hdiff_ne
      exact ⟨ray t, ⟨hray_P t, ht_notT⟩, by rw [dist_comm]; exact mem_ball.mp (hray_ball t ht_Ioo)⟩
    exact ⟨hP_cl.trans (closure_minimal hU_sub_L12.1 (hLim_closed D₁)),
           hP_cl.trans (closure_minimal hU_sub_L12.2 (hLim_closed D₂))⟩
  ext q; constructor
  · rintro ⟨hqS, hqP⟩
    rw [mem_singleton_iff]
    by_contra hq_ne
    have hq_not_x3 : q ∉ x3Axis := by rintro ⟨t, rfl⟩; exact hc (by simpa [P_c] using hqP.symm)
    have hq_not_x1 : q ∉ x1Axis := by
      rintro ⟨t, rfl⟩
      have ht : t = c := by simpa [P_c] using hqP
      exact hq_ne (by simp [ht])
    have hq_ne0 : q ≠ 0 := by intro h0; subst h0; exact hc (by simpa [P_c] using hqP.symm)
    have hdist_x3 : ∃ δ₃ > 0, ball q δ₃ ∩ x3Axis = ∅ := by
      refine ⟨|c|, abs_pos.mpr hc, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      rintro _ ⟨hyb, t, rfl⟩
      have h0 : |coordinateToEuclidean ![0, 0, t] 0 - q 0| ≤ dist (coordinateToEuclidean ![0, 0, t]) q := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (coordinateToEuclidean ![0, 0, t] - q) 0
      have hq0 : q 0 = c := hqP
      have hy0 : coordinateToEuclidean ![0, 0, t] 0 = 0 := rfl
      have : |c| ≤ dist (coordinateToEuclidean ![0, 0, t]) q := by simpa [hq0, hy0, abs_neg] using h0
      linarith [mem_ball.mp hyb]
    have hdist_x1 : ∃ δ₁ > 0, ball q δ₁ ∩ x1Axis = ∅ := by
      have hrad : 0 < Real.sqrt ((q 1) ^ 2 + (q 2) ^ 2) := by
        apply Real.sqrt_pos.mpr
        by_contra hle; push Not at hle
        have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
        have h2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
        exact hq_not_x1 ⟨q 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [h1, h2]⟩
      refine ⟨Real.sqrt ((q 1) ^ 2 + (q 2) ^ 2), hrad, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      rintro _ ⟨hyb, t, rfl⟩
      have hsq : (q 1) ^ 2 + (q 2) ^ 2 ≤ dist (coordinateToEuclidean ![t, 0, 0]) q ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_eq_dot]
        simp only [dotProduct, Fin.sum_univ_three]
        change (q 1) ^ 2 + (q 2) ^ 2 ≤ (t - q 0) * (t - q 0) + (0 - q 1) * (0 - q 1) + (0 - q 2) * (0 - q 2)
        nlinarith [sq_nonneg (t - q 0)]
      have hle : Real.sqrt ((q 1) ^ 2 + (q 2) ^ 2) ≤ dist (coordinateToEuclidean ![t, 0, 0]) q :=
        Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩
      linarith [mem_ball.mp hyb]
    obtain ⟨δ₁, hδ₁, hdisj₁⟩ := hdist_x1
    obtain ⟨δ₃, hδ₃, hdisj₃⟩ := hdist_x3
    obtain ⟨k, A_c, hk_pos, hk_le, hAc_gt, hcm2⟩ := cm2
    obtain ⟨B_core, hB_pos, hcuts_ioo⟩ := paper_dilated_transverseDiskCutAt_Ioo s
    let δ : ℝ := min (min δ₁ δ₃) (‖q‖ / 4)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₃) (div_pos (norm_pos_iff.mpr hq_ne0) (by norm_num))
    let r : ℝ := δ / (4 * A_c + 10)
    have hr_pos : 0 < r := div_pos hδ_pos (by linarith)
    have hAr_lt : 2 * A_c * r < δ / 2 := by
      dsimp [r]; rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hkr_pos : 0 < k * r := mul_pos hk_pos hr_pos
    have hfar_ev : ∀ᶠ n in atTop, a n * B_core + 2 * A_c * r ≤ ‖q‖ ∧
        a n * B_core + 4 * r ≤ ‖q‖ := by
      have hq_ge : 4 * δ ≤ ‖q‖ := by have : δ ≤ ‖q‖ / 4 := min_le_right _ _; linarith
      have h1 : 0 < (‖q‖ - 2 * A_c * r - 4 * r) / B_core := by
        apply div_pos _ hB_pos; nlinarith [hAr_lt, hδ_pos, hr_pos, hAc_gt]
      filter_upwards [shrinks.eventually (eventually_lt_nhds h1)] with n hn
      have hmul : a n * B_core < ‖q‖ - 2 * A_c * r - 4 * r := (lt_div_iff₀ hB_pos).mp hn
      have h2Ar : 0 < 2 * A_c * r := by positivity
      exact ⟨by linarith, by linarith⟩
    have hbl_ev : ∀ᶠ n in (l : Filter ℕ), ∃ p : s.carrier,
        a n • coordinateToEuclidean (s.position p) ∈ ball q (k * r) ∧
        r⁻¹ < surfaceCurvatureScale (fun w => a n • s.position w) p :=
      hfiner (blowup q hqS (ball q (k * r)) (ball_mem_nhds q hkr_pos) r⁻¹)
    have hL1_ev := hP_sub_L12.1 hqP (ball q (k * r)) (ball_mem_nhds q hkr_pos)
    have hL2_ev := hP_sub_L12.2 hqP (ball q (k * r)) (ball_mem_nhds q hkr_pos)
    have hfar_l : ∀ᶠ n in (l : Filter ℕ), a n * B_core + 2 * A_c * r ≤ ‖q‖ ∧
        a n * B_core + 4 * r ≤ ‖q‖ := hfiner hfar_ev
    obtain ⟨n, ⟨p_hi, hp_ball, hp_curv⟩, ⟨q₁, hq₁D, hq₁_ball⟩, ⟨q₂, hq₂D, hq₂_ball⟩, hfar_n⟩ :=
      (hbl_ev.and (hL1_ev.and (hL2_ev.and hfar_l))).exists
    obtain ⟨R, hR_in, hcutR⟩ := hcuts_ioo (a n) (A.positive n) (A_c * r) (2 * A_c * r)
      (mul_pos (by linarith) hr_pos) (by nlinarith) q hfar_n.1
    have hR_le_δ : R < δ := hR_in.2.trans (by linarith [hAr_lt])
    have hR_le_δ1 : R < δ₁ := hR_le_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hR_le_δ3 : R < δ₃ := hR_le_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
    have hX_n_eq : (coordinateToEuclidean ∘ Y_n) = fun w => a n • coordinateToEuclidean (s.position w) := by
      funext w; exact map_smul _ _ _
    have hball_no_axes : ∀ w : s.carrier, (coordinateToEuclidean ∘ Y_n) w ∈ ball q R →
        w ∈ s.axisComplement := by
      intro w hw
      rw [hX_n_eq] at hw
      refine ⟨fun h1' => ?_, fun h3' => ?_⟩
      · have hmem : a n • coordinateToEuclidean (s.position w) ∈ x1Axis :=
          ⟨a n * s.position w 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h1'.1, h1'.2]⟩
        exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hdisj₁) (ball_subset_ball hR_le_δ1.le hw) hmem
      · have hmem : a n • coordinateToEuclidean (s.position w) ∈ x3Axis :=
          ⟨a n * s.position w 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [coordinateToEuclidean, h3'.1, h3'.2]⟩
        exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hdisj₃) (ball_subset_ball hR_le_δ3.le hw) hmem
    have hp_in_R : (coordinateToEuclidean ∘ Y_n) p_hi ∈ ball q R := by
      rw [hX_n_eq]; exact ball_subset_ball (by nlinarith [hk_le, hAc_gt, hR_in.1]) hp_ball
    have hp_comp : p_hi ∈ s.axisComplement := hball_no_axes p_hi hp_in_R
    have hU_sub_cc : connectedComponentIn ((coordinateToEuclidean ∘ Y_n) ⁻¹' ball q R) p_hi ⊆
        connectedComponentIn s.axisComplement p_hi :=
      connectedComponentIn_mono p_hi (fun w hw => hball_no_axes w hw)
    have hother_ex : ∃ q_o : s.carrier, (coordinateToEuclidean ∘ Y_n) q_o ∈ ball q (k * r) ∧
        q_o ∉ connectedComponentIn ((coordinateToEuclidean ∘ Y_n) ⁻¹' ball q R) p_hi := by
      rcases (hD_cov ▸ hp_comp : p_hi ∈ D₁ ∪ D₂) with hp1 | hp2
      · refine ⟨q₂, by rw [hX_n_eq]; exact hq₂_ball, fun hmem => ?_⟩
        have hq2_in : q₂ ∈ D₁ := by
          change q₂ ∈ connectedComponentIn s.axisComplement p_D
          rw [connectedComponentIn_eq hp1]; exact hU_sub_cc hmem
        exact Set.disjoint_left.mp hD_disj hq2_in hq₂D
      · refine ⟨q₁, by rw [hX_n_eq]; exact hq₁_ball, fun hmem => ?_⟩
        have hq1_in : q₁ ∈ D₂ := by
          change q₁ ∈ connectedComponentIn s.axisComplement q_D
          rw [connectedComponentIn_eq hp2]; exact hU_sub_cc hmem
        exact Set.disjoint_left.mp hD_disj hq₁D hq1_in
    obtain ⟨q_o, hqo_ball, hqo_sep⟩ := hother_ex
    let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
    let _ := punctured_torus_is_path_connected s.modelTorus
    let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
    have hmin_n : ∀ w, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := fun w => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal w)
    have hle := hcm2 hemb_n hreg_n hmin_n hr_pos hR_in.1 hcutR
      (by rw [hX_n_eq]; exact hp_ball) hqo_ball hqo_sep
      (fun m _ => PathConnectedSpace.joined q_o m) (fun d hd => by
        apply hcuts_ioo (a n) (A.positive n) (2 * r) (3 * r) (by positivity) (by linarith) d
        have htri : ‖q‖ ≤ ‖d‖ + dist d q := by
          have := dist_triangle q d 0; simpa [dist_comm q d, add_comm] using this
        linarith [mem_ball.mp hd, hfar_n.2])
    exact hp_curv.not_ge hle
  · rintro rfl
    refine ⟨?_, rfl⟩
    by_contra hnotS
    have hP : ⟪coordinateToEuclidean ![c, 0, 0], e1⟫ = c := by rw [inner_e1_eq]; rfl
    have hreg : coordinateToEuclidean ![c, 0, 0] ∈ L \ S := ⟨hflat.2.1 hP, hnotS⟩
    have hmem := two_axis_blowdown_horizontal_axis_tangent_in_regular s horizontal A hfiner regular outside hreg
    have h0 := hflat.2.2.2 _ hreg hP _ (A.mem_leaf_self _) _ hmem
    rw [inner_e1_eq] at h0; norm_num at h0

/-! ### Part 3: `N`-Step Radial Graph Marching & Zero-Plane Regularity via Track A1 -/

/-- On a `UniformTangentGraph` whose normal stays within `1/4` of `σ • V` (`‖V‖ = 1`),
the spatial distance between any two points of the graph is at most twice their projected
distance onto `V⊥`. -/
private lemma utg_dist_le_two_proj {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B r : ℝ}
    (G : UniformTangentGraph Y N p B r) (hunit_p : ‖N p‖ = 1)
    (hemb : IsEmbedding Y) (hreg : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (hperp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (hB : 0 ≤ B) {V : E3} (hV : ‖V‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (htilt : ‖V - σ • N p‖ + 4 * B * r ≤ 1 / 4)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) :
    let X₁ := G.complexPosition hunit_p z₁
    let X₂ := G.complexPosition hunit_p z₂
    ‖X₁ - X₂‖ ≤ 2 * ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ := by
  intro X₁ X₂
  let φ : ℝ → ℝ := fun τ => ⟪G.complexPosition hunit_p (z₂ + τ • (z₁ - z₂)), V⟫
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₂ + τ • (z₁ - z₂) ∈ ball (0 : ℂ) r := by
    intro τ hτ
    have hconv : z₂ + τ • (z₁ - z₂) = (1 - τ) • z₂ + τ • z₁ := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hconv]
    exact (convex_ball (0 : ℂ) r) hz₂ hz₁ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂), V⟫ τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ => z₂ + t • (z₁ - z₂)) (z₁ - z₂) τ := by
      simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const (z₁ - z₂)).const_add z₂
    have hX_d := ((G.complexPosition_smooth hunit_p (hseg τ hτ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (innerSL ℝ V).hasFDerivAt.comp (z₂ + τ • (z₁ - z₂)) hX_d
    have hd := hcomp.comp_hasDerivAt τ hline
    simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm] using hd
  have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv φ τ‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro τ hτ
    rw [(hφ_deriv τ hτ).deriv, Real.norm_eq_abs]
    have hmem := hseg τ hτ
    have hsb := G.slope_bound hunit_p hemb hreg hperp (h := id) differentiableAt_id hmem (z₁ - z₂) V σ
    have hspd := G.complexPosition_speed hunit_p hmem (z₁ - z₂)
    have hnnear := G.normal_near hunit_p hB (V := V) hσ hmem
    have hsp_eq : fderiv ℝ (G.complexPosition hunit_p ∘ id) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂) =
        fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂) := rfl
    rw [hsp_eq] at hsb
    have h1 : ‖V - σ • N (G.complexParameter hunit_p (z₂ + τ • (z₁ - z₂)))‖ ≤ 1 / 4 :=
      hnnear.trans htilt
    calc |⟪fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂), V⟫|
        ≤ ‖fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂)‖ *
            ‖V - σ • N (G.complexParameter hunit_p (z₂ + τ • (z₁ - z₂)))‖ := hsb
      _ ≤ (2 * ‖z₁ - z₂‖) * (1 / 4) := mul_le_mul hspd h1 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun τ hτ => (hφ_deriv τ hτ).differentiableAt) hφ_bd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = ⟪X₁, V⟫ := by dsimp [φ, X₁]; simp
  have hφ0 : φ 0 = ⟪X₂, V⟫ := by dsimp [φ, X₂]; simp
  rw [hφ1, hφ0, ← inner_sub_left, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
  have hz_le : ‖z₁ - z₂‖ ≤ ‖X₁ - X₂‖ := by
    let e := normalReferencePlaneCoordinates hunit_p
    have h1 : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - coordinateToEuclidean (Y p)) = e z₁ :=
      G.projection (e z₁) ((normalReferencePlaneCoordinates_ball hunit_p).mpr hz₁)
    have h2 : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₂ - coordinateToEuclidean (Y p)) = e z₂ :=
      G.projection (e z₂) ((normalReferencePlaneCoordinates_ball hunit_p).mpr hz₂)
    have hsub : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - X₂) = e z₁ - e z₂ := by
      have heq : X₁ - X₂ = (X₁ - coordinateToEuclidean (Y p)) - (X₂ - coordinateToEuclidean (Y p)) := by abel
      rw [heq, map_sub, h1, h2]
    calc ‖z₁ - z₂‖ = ‖e (z₁ - z₂)‖ := (e.norm_map _).symm
      _ = ‖e z₁ - e z₂‖ := by rw [map_sub]
      _ = ‖(normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - X₂)‖ := by rw [hsub]
      _ ≤ ‖X₁ - X₂‖ := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le (X₁ - X₂)
  have hdecomp : X₁ - X₂ = ((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) +
      ⟪X₁ - X₂, V⟫ • V := by
    rw [normalReferencePlane_projection hV]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm]; abel
  have hnorm_le : ‖X₁ - X₂‖ ≤ ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ +
      |⟪X₁ - X₂, V⟫| := by
    calc ‖X₁ - X₂‖
        = ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) + ⟪X₁ - X₂, V⟫ • V‖ := by
            conv_lhs => rw [hdecomp]
      _ ≤ ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ + ‖⟪X₁ - X₂, V⟫ • V‖ :=
            norm_add_le _ _
      _ = ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ + |⟪X₁ - X₂, V⟫| := by
            rw [norm_smul, Real.norm_eq_abs, hV, mul_one]
  linarith

/-- Any continuous map from a preconnected set `U` into `M` that starts on a `UniformTangentGraph`
sheet `G.parameter '' ball 0 r'` and stays spatially within `< r'` of `Y p` remains on that sheet
throughout `U`. -/
private lemma connected_image_subset_utg {α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B r r' : ℝ}
    (G : UniformTangentGraph Y N p B r) (hemb : IsEmbedding Y)
    (hreg : ∀ q, RegularImmersionChart Y (chartAt ℂ q)) (hunit : ‖N p‖ = 1)
    (_hr'_pos : 0 < r') (hr'_le : r' ≤ r)
    {U : Set α} (hU_conn : IsPreconnected U) {γ : α → M} (hγ_cont : ContinuousOn γ U)
    {a₀ : α} (ha₀ : a₀ ∈ U) (hstart : γ a₀ ∈ G.parameter '' ball (0 : normalReferencePlane (N p)) r')
    (hclose : ∀ a ∈ U, dist (coordinateToEuclidean (Y (γ a))) (coordinateToEuclidean (Y p)) < r') :
    ∀ a ∈ U, γ a ∈ G.parameter '' ball (0 : normalReferencePlane (N p)) r' := by
  let K₁ := normalReferencePlane (N p)
  let P₁ := K₁.orthogonalProjectionOnto
  let G' : UniformTangentGraph Y N p B r' := G.restrict hr'_le
  let W : Set M := G.parameter '' ball (0 : K₁) r'
  have hW_eq : W = G'.parameter '' ball (0 : K₁) r' := rfl
  have hW_open : IsOpen W := hW_eq ▸ G'.parameter_image_isOpen hemb hreg hunit
  let α_proj : α → K₁ := fun a => P₁ (coordinateToEuclidean (Y (γ a)) - coordinateToEuclidean (Y p))
  have hα_cont : ContinuousOn α_proj U :=
    P₁.continuous.comp_continuousOn
      ((coordinateToEuclidean.continuous.comp_continuousOn (hemb.continuous.comp_continuousOn hγ_cont)).sub
        continuousOn_const)
  have hα_ball : ∀ a ∈ U, α_proj a ∈ ball (0 : K₁) r' := fun a ha => by
    rw [mem_ball_zero_iff]
    exact (K₁.norm_orthogonalProjectionOnto_apply_le _).trans_lt (by simpa [dist_eq_norm] using hclose a ha)
  let Fz : α → E3 := fun a =>
    coordinateToEuclidean (Y (G.parameter (α_proj a))) - coordinateToEuclidean (Y (γ a))
  have hFz_cont : ContinuousOn Fz U :=
    (coordinateToEuclidean.continuous.comp_continuousOn
      (hemb.continuous.comp_continuousOn
        ((G.continuous.mono (ball_subset_ball hr'_le)).comp hα_cont hα_ball))).sub
      (coordinateToEuclidean.continuous.comp_continuousOn (hemb.continuous.comp_continuousOn hγ_cont))
  have hmemW : ∀ a ∈ U, γ a ∈ W ↔ Fz a = 0 := fun a ha => by
    constructor
    · rintro ⟨u, hu, hgu⟩
      have hα_eq : α_proj a = u := by
        dsimp [α_proj]; rw [← hgu]; exact G.projection u (ball_subset_ball hr'_le hu)
      dsimp [Fz]; rw [hα_eq, hgu, sub_self]
    · intro h0
      have hXeq : coordinateToEuclidean (Y (G.parameter (α_proj a))) = coordinateToEuclidean (Y (γ a)) :=
        sub_eq_zero.mp h0
      have hYeq : Y (G.parameter (α_proj a)) = Y (γ a) := by
        have := congrArg surfaceCartesianEquiv hXeq
        simpa only [surfaceCartesian_toEuclidean] using this
      exact ⟨α_proj a, hα_ball a ha, hemb.injective hYeq⟩
  let u_sub : Set U := {x : U | γ x.1 ∈ W}
  have hu_open : IsOpen u_sub :=
    hW_open.preimage (continuousOn_iff_continuous_domRestrict.mp hγ_cont)
  have hu_closed : IsClosed u_sub := by
    have heq : u_sub = (fun x : U => Fz x.1) ⁻¹' {0} := by
      ext ⟨a, ha⟩; exact hmemW a ha
    rw [heq]; exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hFz_cont)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU_conn
  rcases isClopen_iff.mp ⟨hu_closed, hu_open⟩ with hempty | huniv
  · exfalso
    have h0 : (⟨a₀, ha₀⟩ : U) ∈ u_sub := hstart
    rw [hempty] at h0; exact h0
  · intro a ha
    have hmem : (⟨a, ha⟩ : U) ∈ u_sub := huniv ▸ mem_univ _
    exact hmem

set_option maxHeartbeats 1200000 in
/-- Uniform normal closeness + curvature bound near a regular compact flat disk `K ⊆ L \ S`,
producing an actual smooth graph `(Φ, g)` of `a n • s.position` over `ball w₀ R_disk` rotated by
`T` (`T` orthogonal with `T⁻¹ e₃ = n₀`), staying within `η` of height `c`! -/
private theorem regular_rotated_graph_on_compact_disk
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v)
    (w₀ : ℂ) (c R_disk η : ℝ) (hR_pos : 0 < R_disk) (hη_pos : 0 < η)
    (hK_reg : ∀ w ∈ closedBall w₀ R_disk,
      coordinateToEuclidean (T.symm ![w.re, w.im, c]) ∈ L \ S)
    (hK_tan : ∀ w ∈ closedBall w₀ R_disk,
      ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c])),
        ∀ v ∈ A.tangentPlane z, (T v) 2 = 0) :
    ∀ᶠ n in (l : Filter ℕ), ∃ (Φ : ℂ → s.carrier) (g : ℂ → ℝ),
      ContinuousOn Φ (ball w₀ R_disk) ∧
      (∀ w ∈ ball w₀ R_disk, ContDiffAt ℝ ∞ g w) ∧
      (∀ w ∈ ball w₀ R_disk, |g w - c| ≤ η) ∧
      (∀ w ∈ ball w₀ R_disk, T (a n • s.position (Φ w)) = ![w.re, w.im, g w]) := by
  classical
  let nT : E3 := coordinateToEuclidean (T.symm ![0, 0, 1])
  have hT_dot_symm (u v : Fin 3 → ℝ) : T.symm u ⬝ᵥ T.symm v = u ⬝ᵥ v := by
    have h1 := hT_orth (T.symm u) (T.symm v)
    rw [T.apply_symm_apply, T.apply_symm_apply] at h1; exact h1.symm
  have hT_norm (v : Fin 3 → ℝ) : ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
    exact hT_orth v v
  have hnT_unit : ‖nT‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    change T.symm ![0, 0, 1] ⬝ᵥ T.symm ![0, 0, 1] = 1 ^ 2
    rw [hT_dot_symm]
    simp [dotProduct, Fin.sum_univ_three]
  have hinner_nT (v : Fin 3 → ℝ) : ⟪coordinateToEuclidean v, nT⟫ = T v 2 := by
    rw [inner_eq_dot]
    have h1 := hT_orth v (T.symm ![0, 0, 1])
    rw [T.apply_symm_apply] at h1
    simpa [nT, dotProduct, Fin.sum_univ_three, mul_comm] using h1.symm
  let emb : ℂ → E3 := fun w => coordinateToEuclidean (T.symm ![w.re, w.im, c])
  have hemb_cont : Continuous emb :=
    coordinateToEuclidean.continuous.comp (T.symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact Complex.continuous_re
      · exact Complex.continuous_im
      · exact continuous_const))
  let K : Set E3 := emb '' closedBall w₀ R_disk
  have hK_comp : IsCompact K := (isCompact_closedBall w₀ R_disk).image hemb_cont
  -- Step 1: Uniform curvature bound `B ≥ 1` on a `δ_K`-neighborhood of `K`!
  have hB_unif : ∃ δ_K > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ q : s.carrier,
      (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_K) →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B := by
    have hcov : ∀ x ∈ K, ∃ r > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ ball x r →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨V, hV, B, hB⟩ := regular (emb w) (hK_reg w hw).2
      obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hV
      exact ⟨r, hr, B, hB.mono fun n hn q hq => hn q (hrs hq)⟩
    choose r hr B_loc hB_loc using fun x : K => hcov x.1 x.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun x : K => ball x.1 (r x / 2))
      (fun _ => isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩)
    have ht_ne : t.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := ht ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩
      simp [hempty] at h0
    let δ_K : ℝ := t.inf' ht_ne (fun x => r x / 2)
    have hδ_pos : 0 < δ_K := (Finset.lt_inf'_iff ht_ne).mpr fun x _ => half_pos (hr x)
    let B : ℝ := max 1 (t.sup' ht_ne B_loc)
    have hB_ge1 : 1 ≤ B := le_max_left _ _
    have hall : ∀ᶠ n in atTop, ∀ x ∈ t, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ ball x.1 (r x) →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B_loc x :=
      t.eventually_all.mpr fun x _ => hB_loc x
    refine ⟨δ_K, hδ_pos, B, hB_ge1, hall.mono fun n hn q ⟨x, hxK, hqx⟩ => ?_⟩
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht hxK)
    have hδ_le : δ_K ≤ r y / 2 := Finset.inf'_le (fun z => r z / 2) hyt
    have hqy : a n • coordinateToEuclidean (s.position q) ∈ ball y.1 (r y) := by
      rw [mem_ball]; linarith [dist_triangle (a n • coordinateToEuclidean (s.position q)) x y.1,
        mem_ball.mp hxy]
    exact (hn y hyt q hqy).trans ((Finset.le_sup' B_loc hyt).trans (le_max_right 1 _))
  obtain ⟨δ_K, hδK_pos, B, hB_ge1, hB_ev⟩ := hB_unif
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  -- Step 2: Uniform normal closeness near `K` for ANY positive slope tolerance `τ > 0`!
  have hN_unif_any : ∀ τ > 0, ∃ δ_N > 0, δ_N ≤ δ_K / 2 ∧ ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_N) →
        coreNormalDistance (N q) nT < τ := by
    intro τ hτ
    by_contra hno
    push Not at hno
    have hbad_ev (m : ℕ) : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier, ∃ x ∈ K,
        dist (a n • coordinateToEuclidean (s.position q)) x < min (δ_K / 2) (1 / ((m : ℝ) + 1)) ∧
        τ ≤ coreNormalDistance (N q) nT := by
      have h1 := hno (min (δ_K / 2) (1 / ((m : ℝ) + 1))) (lt_min (half_pos hδK_pos) (by positivity))
        (min_le_left _ _)
      exact h1.mono fun n ⟨q, ⟨x, hxK, hdx⟩, hτq⟩ =>
        ⟨q, x, hxK, hdx, hτq⟩
    let good (n m : ℕ) : Prop := ∃ q : s.carrier, ∃ x ∈ K,
      dist (a n • coordinateToEuclidean (s.position q)) x < min (δ_K / 2) (1 / ((m : ℝ) + 1)) ∧
      τ ≤ coreNormalDistance (N q) nT
    have hhit_w0 : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ (univ : Set E3) :=
      hfiner (hits (emb w₀) (hK_reg w₀ (mem_closedBall_self hR_pos.le)).1 univ univ_mem)
    obtain ⟨n_ex, q_def, _⟩ := hhit_w0.exists
    let pick (n : ℕ) : s.carrier × E3 :=
      if h : ∃ m ≤ n, good n m then
        let S_n := (Finset.range (n + 1)).filter (good n)
        have hSn_ne : S_n.Nonempty := by
          obtain ⟨m, hmn, hgm⟩ := h
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgm⟩⟩
        let hgm₀ : good n (S_n.max' hSn_ne) := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
        (hgm₀.choose, hgm₀.choose_spec.choose)
      else (q_def, emb w₀)
    let q_seq (n : ℕ) : s.carrier := (pick n).1
    let x_near (n : ℕ) : E3 := (pick n).2
    have hx_near_K (n : ℕ) : x_near n ∈ K := by
      dsimp [x_near, pick]
      split_ifs with h
      · exact ((Finset.mem_filter.mp (Finset.max'_mem ((Finset.range (n + 1)).filter (good n)) _)).2).choose_spec.choose_spec.1
      · exact ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩
    have hpair_close : ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ),
        dist (a n • coordinateToEuclidean (s.position (q_seq n))) (x_near n) < ε := by
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      filter_upwards [hbad_ev M, hfiner (eventually_ge_atTop M)] with n hnM hge
      have hex : ∃ m ≤ n, good n m := ⟨M, hge, hnM⟩
      let S_n := (Finset.range (n + 1)).filter (good n)
      have hSn_ne : S_n.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩⟩
      let m₀ := S_n.max' hSn_ne
      have hM_le : M ≤ m₀ := Finset.le_max' S_n M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩)
      have hspec := ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec.choose_spec.2.1
      have hq_eq : q_seq n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose := by
        dsimp [q_seq, pick]; simp only [hex, ↓reduceDIte]
      have hx_eq : x_near n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec.choose := by
        dsimp [x_near, pick]; simp only [hex, ↓reduceDIte]
      rw [hq_eq, hx_eq]
      have h1 : (1 : ℝ) / ((m₀ : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)
      exact hspec.trans_le ((min_le_right _ _).trans (h1.trans hM.le))
    have hq_bad : ∀ᶠ n in (l : Filter ℕ), τ ≤ coreNormalDistance (N (q_seq n)) nT := by
      filter_upwards [hbad_ev 0] with n hn0
      have hex : ∃ m ≤ n, good n m := ⟨0, Nat.zero_le n, hn0⟩
      let S_n := (Finset.range (n + 1)).filter (good n)
      have hSn_ne : S_n.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0⟩⟩
      have hspec := ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec.choose_spec.2.2
      have hq_eq : q_seq n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose := by
        dsimp [q_seq, pick]; simp only [hex, ↓reduceDIte]
      rw [hq_eq]; exact hspec
    obtain ⟨x_lim, hx_lim_K, hx_lim_tend⟩ := hK_comp.ultrafilter_le_nhds (l.map x_near)
      (by rw [Filter.le_principal_iff]; exact Filter.mem_map.mpr (Filter.Eventually.of_forall hx_near_K))
    have hq_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (q_seq n))) (l : Filter ℕ) (𝓝 x_lim) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hpair_close (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp (show Tendsto x_near (l : Filter ℕ) (𝓝 x_lim) from hx_lim_tend)
          (ε / 2) (half_pos hε)] with n hdx hxnear
      linarith [dist_triangle (a n • coordinateToEuclidean (s.position (q_seq n))) (x_near n) x_lim]
    obtain ⟨w_lim, hw_lim, rfl⟩ := hx_lim_K
    have hx_reg : emb w_lim ∈ L \ S := hK_reg w_lim hw_lim
    obtain ⟨σ, hσ, hN_tend⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside
      hx_reg hq_lim
    -- Identify `n_x := euclideanUnitChartNormal (A.patches (emb w_lim) hx_reg).position 0` with `±nT`!
    let P_lim := A.patches (emb w_lim) hx_reg
    let n_x : E3 := euclideanUnitChartNormal P_lim.position 0
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hD_inj : Injective (coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ P_lim.position 0)) :=
      surfaceCartesianEquiv.symm.injective.comp (P_lim.regular 0 h0b)
    have hnx_unit : ‖n_x‖ = 1 := euclideanUnitChartNormal_unit (P_lim.regular 0 h0b)
    have hnx_perp : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ P_lim.position 0 v), n_x⟫ = 0 := fun v => by
      have hmem : fderiv ℝ P_lim.position 0 v ∈ A.tangentPlane (emb w_lim) := by
        rw [← A.tangentPlane_eq_of_patch hx_reg P_lim h0b P_lim.center]; exact ⟨v, rfl⟩
      have hproj := (A.mem_tangentPlane_iff_normalProjection_zero hx_reg _).mp hmem
      unfold BlowdownRegularAtlas.normalProjection at hproj
      simp only [hx_reg, ↓reduceDIte, unorientedNormalProj_apply] at hproj
      have hne : n_x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnx_unit; norm_num at hnx_unit
      rw [real_inner_comm]; exact (smul_eq_zero.mp hproj).resolve_right hne
    have hnT_perp : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ P_lim.position 0 v), nT⟫ = 0 := fun v => by
      have hmem : fderiv ℝ P_lim.position 0 v ∈ A.tangentPlane (emb w_lim) := by
        rw [← A.tangentPlane_eq_of_patch hx_reg P_lim h0b P_lim.center]; exact ⟨v, rfl⟩
      rw [hinner_nT]; exact hK_tan w_lim hw_lim _ (A.mem_leaf_self _) _ hmem
    have hnx_eq_pm : n_x = nT ∨ n_x = -nT :=
      regular_plane_unit_normal_choices hD_inj hnT_unit hnx_unit hnT_perp hnx_perp
    have hcore_zero : ∀ᶠ n in (l : Filter ℕ), coreNormalDistance (N (q_seq n)) nT < τ := by
      filter_upwards [Metric.tendsto_nhds.mp hN_tend τ hτ] with n hn
      rw [dist_eq_norm] at hn
      change ‖N (q_seq n) - σ • n_x‖ < τ at hn
      rcases hσ with rfl | rfl <;> rcases hnx_eq_pm with h | h
      · rw [one_smul, h] at hn; exact (min_le_left _ _).trans_lt hn
      · rw [one_smul, h, sub_neg_eq_add] at hn; exact (min_le_right _ _).trans_lt hn
      · rw [neg_one_smul, h, sub_neg_eq_add] at hn; exact (min_le_right _ _).trans_lt hn
      · rw [neg_one_smul, h, neg_neg] at hn; exact (min_le_left _ _).trans_lt hn
    obtain ⟨n, h1, h2⟩ := (hq_bad.and hcore_zero).exists
    exact h2.not_ge h1
  -- Step 3: Fix `δ_0 > 0` for `τ = 1/32` and construct `Φ_k` by finite radial marching `k = 0..M_step`!
  obtain ⟨δ_0, hδ0_pos, hδ0_le, hN_ev⟩ := hN_unif_any (1 / 32) (by norm_num)
  let r_u : ℝ := min (δ_K / 8) (min (δ_0 / 16) (1 / (64 * B)))
  have hru_pos : 0 < r_u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h4ru_le : 4 * r_u ≤ δ_K / 2 := by have : r_u ≤ δ_K / 8 := min_le_left _ _; linarith
  have hru_δ0 : r_u ≤ δ_0 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have h4Bru : 4 * B * r_u ≤ 1 / 16 := by
    have h1 : r_u ≤ 1 / (64 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * B by positivity)
    have h3 : 4 * B * (1 / (64 * B)) = 1 / 16 := by field_simp [hB_pos.ne']; ring
    linarith
  -- Canonical isometric embedding `v_T : ℂ →L[ℝ] normalReferencePlane nT`!
  let v_T_E3 : ℂ →L[ℝ] E3 :=
    coordinateToEuclidean.toContinuousLinearMap.comp
      (T.symm.toContinuousLinearMap.comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun z : ℂ => ![z.re, z.im, 0]
            map_add' := fun z₁ z₂ => by ext j; fin_cases j <;> simp
            map_smul' := fun r z => by ext j; fin_cases j <;> simp }))
  have hv_T_mem (z : ℂ) : v_T_E3 z ∈ normalReferencePlane nT := by
    rw [normalReferencePlane_mem nT _]
    change ⟪coordinateToEuclidean (T.symm ![z.re, z.im, 0]), nT⟫ = 0
    rw [hinner_nT, T.apply_symm_apply]; rfl
  let v_T : ℂ →L[ℝ] normalReferencePlane nT := v_T_E3.codRestrict (normalReferencePlane nT) hv_T_mem
  have hv_T_norm (z : ℂ) : ‖v_T z‖ = ‖z‖ := by
    change ‖v_T_E3 z‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖coordinateToEuclidean (T.symm ![z.re, z.im, 0])‖ ^ 2 = ‖z‖ ^ 2
    rw [← hT_norm (T.symm ![z.re, z.im, 0]), T.apply_symm_apply, ← real_inner_self_eq_norm_sq,
      inner_eq_dot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [dotProduct, Fin.sum_univ_three]
  let π_T : (Fin 3 → ℝ) →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp T.toContinuousLinearMap
  have hproj_eq_vT (v : Fin 3 → ℝ) :
      (normalReferencePlane nT).orthogonalProjectionOnto (coordinateToEuclidean v) = v_T (π_T v) := by
    have hdecomp : coordinateToEuclidean v = (v_T (π_T v) : E3) + (T v 2) • nT := by
      have hTv : T v = ![(π_T v).re, (π_T v).im, 0] + (T v 2) • ![0, 0, 1] := by
        ext j; fin_cases j <;> simp [π_T, spatialGraphProjection]
      have hv_eq : v = T.symm ![(π_T v).re, (π_T v).im, 0] + (T v 2) • T.symm ![0, 0, 1] := by
        have := congrArg T.symm hTv; simpa only [T.symm_apply_apply, map_add, map_smul] using this
      calc coordinateToEuclidean v
          = coordinateToEuclidean (T.symm ![(π_T v).re, (π_T v).im, 0] + (T v 2) • T.symm ![0, 0, 1]) := by
              congr 1
        _ = (v_T (π_T v) : E3) + (T v 2) • nT := by rw [map_add, map_smul]; rfl
    apply Subtype.ext
    rw [normalReferencePlane_projection hnT_unit]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm, hinner_nT, hdecomp, add_sub_cancel_right]
  have hdist_emb_of_proj (v : Fin 3 → ℝ) (w : ℂ) (hπ : π_T v = w) :
      dist (coordinateToEuclidean v) (emb w) = |T v 2 - c| := by
    have hsub : T (v - T.symm ![w.re, w.im, c]) = ![0, 0, T v 2 - c] := by
      rw [map_sub, T.apply_symm_apply]
      ext j; fin_cases j
      · have h0 := congrArg Complex.re hπ; simpa [π_T, spatialGraphProjection] using sub_eq_zero.mpr h0
      · have h1 := congrArg Complex.im hπ; simpa [π_T, spatialGraphProjection] using sub_eq_zero.mpr h1
      · simp
    rw [dist_eq_norm, show coordinateToEuclidean v - emb w = coordinateToEuclidean (v - T.symm ![w.re, w.im, c]) from rfl,
      ← hT_norm, hsub]
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, sq_abs]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hT_eq_of_proj (v : Fin 3 → ℝ) (w : ℂ) (hπ : π_T v = w) : T v = ![w.re, w.im, T v 2] := by
    ext j; fin_cases j
    · exact congrArg Complex.re hπ
    · exact congrArg Complex.im hπ
    · rfl
  -- Per-`n` setup: curvature & normal bounds near `K`!
  let good_n (n : ℕ) : Prop :=
    (∀ q : s.carrier, (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_K) →
      surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) ∧
    (∀ q : s.carrier, (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_0) →
      coreNormalDistance (N q) nT < 1 / 32)
  have hB_l : ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_K) →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B := hfiner hB_ev
  have hgood_ev : ∀ᶠ n in (l : Filter ℕ), good_n n := hB_l.and hN_ev
  -- Helper: at any `n` with `good_n n` and `q` within `δ_0 / 2` of `K`, construct `(G, σ, sec)`!
  have hmake_utg_sec (n : ℕ) (hgn : good_n n) (q : s.carrier)
      (hqK : ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_0 / 2) :
      ∃ (G : UniformTangentGraph (fun w => a n • s.position w) N q B r_u)
        (σ : ℝ) (sec : normalReferencePlane nT → ℂ),
        (σ = 1 ∨ σ = -1) ∧ ‖nT - σ • N q‖ < 1 / 32 ∧ sec 0 = 0 ∧
        ∀ u ∈ ball (0 : normalReferencePlane nT) (r_u / 6),
          sec u ∈ ball (0 : ℂ) (r_u / 2) ∧
          (normalReferencePlane nT).orthogonalProjectionOnto
            (G.complexPosition (hN_unit q) (sec u) - G.complexPosition (hN_unit q) 0) = u ∧
          ContDiffAt ℝ ∞ sec u ∧ ContDiffAt ℝ ∞ (G.complexPosition (hN_unit q) ∘ sec) u := by
    let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
    have hmin_n : ∀ w, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := fun w => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal w)
    have hperp_n : ∀ w v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v), N w⟫ = 0 := by
      intro w v
      have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) =
          a n • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) :=
        (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt
          (by simp)).hasFDerivAt.const_smul (a n)).fderiv
      rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp w v, mul_zero]
    obtain ⟨x_q, hx_qK, hdx_q⟩ := hqK
    have hcurv_q : ∀ w, dist (coordinateToEuclidean (Y_n w)) (coordinateToEuclidean (Y_n q)) ≤ δ_K / 2 →
        surfaceCurvatureScale Y_n w ≤ B := by
      intro w hw
      apply hgn.1 w ⟨x_q, hx_qK, ?_⟩
      have hw' : dist (a n • coordinateToEuclidean (s.position w)) (a n • coordinateToEuclidean (s.position q)) ≤ δ_K / 2 := by
        simpa only [Y_n, map_smul] using hw
      linarith [dist_triangle (a n • coordinateToEuclidean (s.position w))
        (a n • coordinateToEuclidean (s.position q)) x_q, hdx_q, hδ0_le]
    obtain ⟨G⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n q hB_pos.le hru_pos h4ru_le (by linarith [h4Bru]) hcurv_q
    have hcore_q : coreNormalDistance (N q) nT < 1 / 32 :=
      hgn.2 q ⟨x_q, hx_qK, by linarith⟩
    have hσ_ex : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖nT - σ • N q‖ < 1 / 32 := by
      unfold coreNormalDistance at hcore_q
      rcases le_total ‖N q - nT‖ ‖N q + nT‖ with hle | hle
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [one_smul, norm_sub_rev]; rwa [min_eq_left hle] at hcore_q
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [neg_one_smul, sub_neg_eq_add, add_comm]; rwa [min_eq_right hle] at hcore_q
    obtain ⟨σ, hσ, hσ_lt⟩ := hσ_ex
    obtain ⟨sec, hsec0, hsec⟩ := uniformTangentGraph_section_over_plane G (hN_unit q)
      hemb_n.isEmbedding hreg_n hperp_n hB_pos.le hnT_unit hσ (by linarith) (by linarith)
      (r' := r_u / 6) (by positivity) (by linarith)
    exact ⟨G, σ, sec, hσ, hσ_lt, hsec0, fun u hu =>
      let ⟨h1, h2, h3, h4, _⟩ := hsec u hu; ⟨h1, h2, h3, h4⟩⟩
  -- Radial step size `M_step` so `R_disk / M_step < r_u / 80`!
  let M_step : ℕ := Nat.floor (100 * R_disk / r_u) + 1
  have hM_pos : (0 : ℝ) < (M_step : ℝ) := by positivity
  have hstep_lt : R_disk / (M_step : ℝ) < r_u / 80 := by
    have hlt : 100 * R_disk / r_u < (M_step : ℝ) := by
      dsimp [M_step]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : 100 * R_disk < (M_step : ℝ) * r_u := (div_lt_iff₀ hru_pos).mp hlt
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]; nlinarith
  let w_node (k : ℕ) (w : ℂ) : ℂ := w₀ + ((k : ℝ) / (M_step : ℝ)) • (w - w₀)
  have hw_node_cb (k : ℕ) (hk : k ≤ M_step) (w : ℂ) (hw : w ∈ closedBall w₀ R_disk) :
      w_node k w ∈ closedBall w₀ R_disk := by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have hsub : w_node k w - w₀ = ((k : ℝ) / (M_step : ℝ)) • (w - w₀) := by simp [w_node]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : (k : ℝ) / (M_step : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hk)
    calc ((k : ℝ) / (M_step : ℝ)) * ‖w - w₀‖ ≤ 1 * R_disk :=
          mul_le_mul hle1 hw (norm_nonneg _) zero_le_one
      _ = R_disk := one_mul _
  -- Finite induction on `k ≤ M_step`!
  have hind : ∀ k : ℕ, k ≤ M_step →
      ∃ Φ : ℕ → ℂ → s.carrier,
        (∀ᶠ n in (l : Filter ℕ),
          ContinuousOn (Φ n) (ball w₀ R_disk) ∧
          (∀ w ∈ ball w₀ R_disk, ContDiffAt ℝ ∞ (fun u => T (a n • s.position (Φ n u)) 2) w) ∧
          (∀ w ∈ ball w₀ R_disk, π_T (a n • s.position (Φ n w)) = w_node k w)) ∧
        (∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ ball w₀ R_disk,
          |T (a n • s.position (Φ n w)) 2 - c| < ε) := by
    intro k
    induction k with
    | zero =>
      intro _
      -- Base case `k = 0`: pick `p₀ n → emb w₀` and slide horizontally to `w₀`!
      have hp0_ex : ∃ p₀ : ℕ → s.carrier,
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₀ n))) (l : Filter ℕ) (𝓝 (emb w₀)) := by
        have hball (m : ℕ) : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier,
            a n • coordinateToEuclidean (s.position q) ∈ ball (emb w₀) (1 / ((m : ℝ) + 1)) :=
          hfiner (hits (emb w₀) (hK_reg w₀ (mem_closedBall_self hR_pos.le)).1 _ (ball_mem_nhds _ (by positivity)))
        let gd (n m : ℕ) : Prop := ∃ q : s.carrier,
          a n • coordinateToEuclidean (s.position q) ∈ ball (emb w₀) (1 / ((m : ℝ) + 1))
        obtain ⟨_, q_d, _⟩ := (hball 0).exists
        let p₀ (n : ℕ) : s.carrier :=
          if h : ∃ m ≤ n, gd n m then
            ((Finset.mem_filter.mp (Finset.max'_mem ((Finset.range (n + 1)).filter (gd n))
              (by obtain ⟨m, hmn, hgm⟩ := h; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgm⟩⟩))).2).choose
          else q_d
        refine ⟨p₀, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
        filter_upwards [hball M, hfiner (eventually_ge_atTop M)] with n hnM hge
        have hex : ∃ m ≤ n, gd n m := ⟨M, hge, hnM⟩
        let S_n := (Finset.range (n + 1)).filter (gd n)
        have hSn_ne : S_n.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩⟩
        let m₀ := S_n.max' hSn_ne
        have hM_le : M ≤ m₀ := Finset.le_max' S_n M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩)
        have hspec := ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec
        have hp_eq : p₀ n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose := by
          dsimp [p₀]; simp only [hex, ↓reduceDIte]
        rw [hp_eq]
        have h1 : (1 : ℝ) / ((m₀ : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)
        exact (mem_ball.mp hspec).trans_le (h1.trans hM.le)
      obtain ⟨p₀, hp0_lim⟩ := hp0_ex
      let q₀ (n : ℕ) : s.carrier :=
        if h : good_n n ∧ dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) < min (δ_0 / 2) (r_u / 12) then
          let hdata := hmake_utg_sec n h.1 (p₀ n) ⟨emb w₀, ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩,
            h.2.trans_le (min_le_left _ _)⟩
          let G := hdata.choose
          let sec := hdata.choose_spec.choose_spec.choose
          G.complexParameter (hN_unit (p₀ n)) (sec (v_T (w₀ - π_T (a n • s.position (p₀ n)))))
        else p₀ n
      have hq0_spec : ∀ᶠ n in (l : Filter ℕ),
          π_T (a n • s.position (q₀ n)) = w₀ ∧
          dist (a n • coordinateToEuclidean (s.position (q₀ n))) (emb w₀) ≤
            3 * dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) := by
        filter_upwards [hgood_ev, Metric.tendsto_nhds.mp hp0_lim (min (δ_0 / 2) (r_u / 12))
          (lt_min (half_pos hδ0_pos) (by positivity))] with n hgn hp0n
        have hcond : good_n n ∧ dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) <
            min (δ_0 / 2) (r_u / 12) := ⟨hgn, hp0n⟩
        let hdata := hmake_utg_sec n hgn (p₀ n) ⟨emb w₀, ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩,
          hp0n.trans_le (min_le_left _ _)⟩
        let G := hdata.choose
        let σ := hdata.choose_spec.choose
        let sec := hdata.choose_spec.choose_spec.choose
        obtain ⟨hσ, hσ_lt, _, hsec⟩ := hdata.choose_spec.choose_spec.choose_spec
        have hq0_eq : q₀ n = G.complexParameter (hN_unit (p₀ n)) (sec (v_T (w₀ - π_T (a n • s.position (p₀ n))))) := by
          dsimp only [q₀]; split_ifs; rfl
        have hπ_emb : π_T (T.symm ![w₀.re, w₀.im, c]) = w₀ := by
          apply Complex.ext <;> simp [π_T, spatialGraphProjection]
        have hdu_le : ‖v_T (w₀ - π_T (a n • s.position (p₀ n)))‖ ≤
            dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) := by
          have heq : v_T (w₀ - π_T (a n • s.position (p₀ n))) =
              (normalReferencePlane nT).orthogonalProjectionOnto
                (emb w₀ - a n • coordinateToEuclidean (s.position (p₀ n))) := by
            conv_lhs => rw [map_sub, ← hπ_emb, ← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, map_smul]
          rw [heq, dist_comm, dist_eq_norm]
          exact (normalReferencePlane nT).norm_orthogonalProjectionOnto_apply_le _
        have hu_in : v_T (w₀ - π_T (a n • s.position (p₀ n))) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
          rw [mem_ball_zero_iff]; exact hdu_le.trans_lt (hp0n.trans_le ((min_le_right _ _).trans (by linarith)))
        obtain ⟨hsec_b, hsec_p, _, _⟩ := hsec _ hu_in
        have hX_q0 : a n • coordinateToEuclidean (s.position (q₀ n)) =
            G.complexPosition (hN_unit (p₀ n)) (sec (v_T (w₀ - π_T (a n • s.position (p₀ n))))) := by
          rw [hq0_eq]; exact (map_smul coordinateToEuclidean (a n) _).symm
        have hX_p0 : a n • coordinateToEuclidean (s.position (p₀ n)) = G.complexPosition (hN_unit (p₀ n)) 0 := by
          rw [G.complexPosition_zero]; exact (map_smul coordinateToEuclidean (a n) _).symm
        have hπ_q0 : π_T (a n • s.position (q₀ n)) = w₀ := by
          have h1 : v_T (π_T (a n • s.position (q₀ n))) - v_T (π_T (a n • s.position (p₀ n))) =
              v_T (w₀ - π_T (a n • s.position (p₀ n))) := by
            rw [← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, map_smul, map_smul, hX_q0, hX_p0]
            exact hsec_p
          have h2 : v_T (π_T (a n • s.position (q₀ n)) - w₀) = 0 := by
            rw [map_sub] at h1 ⊢
            have hadd := congrArg (· + v_T (π_T (a n • s.position (p₀ n)))) h1
            simp only [sub_add_cancel] at hadd
            exact sub_eq_zero.mpr hadd
          have h3 : ‖π_T (a n • s.position (q₀ n)) - w₀‖ = 0 := by rw [← hv_T_norm, h2, norm_zero]
          exact sub_eq_zero.mp (norm_eq_zero.mp h3)
        refine ⟨hπ_q0, ?_⟩
        have hemb_n : IsClosedEmbedding (fun w => a n • s.position w) :=
          (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
        have hreg_n : ∀ w, RegularImmersionChart (fun z => a n • s.position z) (chartAt ℂ w) := fun w => by
          simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
        have hperp_n : ∀ w v, ⟪coordinateToEuclidean (fderiv ℝ ((fun z => a n • s.position z) ∘ (chartAt ℂ w).symm)
            ((chartAt ℂ w) w) v), N w⟫ = 0 := by
          intro w v
          have hfd : fderiv ℝ ((fun z => a n • s.position z) ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) =
              a n • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) :=
            (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt
              (by simp)).hasFDerivAt.const_smul (a n)).fderiv
          rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp w v, mul_zero]
        have hdist_qp := utg_dist_le_two_proj G (hN_unit (p₀ n)) hemb_n.isEmbedding hreg_n hperp_n
          hB_pos.le hnT_unit hσ (by linarith [hσ_lt, h4Bru])
          (ball_subset_ball (by linarith) hsec_b) (mem_ball_self hru_pos)
        dsimp only at hdist_qp
        rw [hsec_p, ← hX_q0, ← hX_p0, ← dist_eq_norm] at hdist_qp
        have hdist_qp' : dist (a n • coordinateToEuclidean (s.position (q₀ n)))
            (a n • coordinateToEuclidean (s.position (p₀ n))) ≤
            2 * ‖v_T (w₀ - π_T (a n • s.position (p₀ n)))‖ := hdist_qp
        have htri := dist_triangle (a n • coordinateToEuclidean (s.position (q₀ n)))
          (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀)
        linarith [hdist_qp', hdu_le]
      refine ⟨fun n _ => q₀ n, ?_, ?_⟩
      · filter_upwards [hq0_spec] with n ⟨hπn, _⟩
        refine ⟨continuousOn_const, fun w _ => contDiffAt_const, fun w _ => ?_⟩
        simpa [w_node] using hπn
      · intro ε hε
        filter_upwards [hq0_spec, Metric.tendsto_nhds.mp hp0_lim (ε / 3) (by positivity)] with n ⟨hπn, hdn⟩ hp0n
        intro w _
        have h1 : |T (a n • s.position (q₀ n)) 2 - c| =
            dist (a n • coordinateToEuclidean (s.position (q₀ n))) (emb w₀) := by
          rw [← map_smul, hdist_emb_of_proj _ w₀ hπn]
        linarith
    | succ k ih =>
      intro hk_succ
      obtain ⟨Φ_k, hΦk_reg, hΦk_conv⟩ := ih (Nat.le_of_succ_le hk_succ)
      -- Define `Φ_{k+1} n w` by ONE radial step `w_node (k+1) w - w_node k w` from `Φ_k n w`!
      let step_vec (w : ℂ) : ℂ := ((1 : ℝ) / (M_step : ℝ)) • (w - w₀)
      have hstep_eq (w : ℂ) : w_node (k + 1) w - w_node k w = step_vec w := by
        simp only [w_node, step_vec, Complex.real_smul]; push_cast; ring
      have hstep_norm (w : ℂ) (hw : w ∈ closedBall w₀ R_disk) : ‖step_vec w‖ < r_u / 80 := by
        simp only [step_vec, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ 1 / (M_step : ℝ) by positivity)]
        have h1 : ‖w - w₀‖ ≤ R_disk := by simpa [mem_closedBall, dist_eq_norm] using hw
        calc ((1 : ℝ) / (M_step : ℝ)) * ‖w - w₀‖ ≤ ((1 : ℝ) / (M_step : ℝ)) * R_disk :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = R_disk / (M_step : ℝ) := by ring
          _ < r_u / 80 := hstep_lt
      let Φ_next (n : ℕ) (w : ℂ) : s.carrier :=
        if h : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n w))) x < δ_0 / 2 then
          let hdata := hmake_utg_sec n h.1 (Φ_k n w) h.2
          let G := hdata.choose
          let sec := hdata.choose_spec.choose_spec.choose
          G.complexParameter (hN_unit (Φ_k n w)) (sec (v_T (step_vec w)))
        else Φ_k n w
      -- Event `ev_ok`: `good_n n`, `Φ_k n` smooth/proj on `ball w₀ R_disk`, and `|g_k - c| < δ_0 / 2`!
      have hev_ok : ∀ᶠ n in (l : Filter ℕ),
          good_n n ∧
          ContinuousOn (Φ_k n) (ball w₀ R_disk) ∧
          (∀ w ∈ ball w₀ R_disk, π_T (a n • s.position (Φ_k n w)) = w_node k w) ∧
          (∀ w ∈ ball w₀ R_disk, |T (a n • s.position (Φ_k n w)) 2 - c| < δ_0 / 2) := by
        filter_upwards [hgood_ev, hΦk_reg, hΦk_conv (δ_0 / 2) (half_pos hδ0_pos)] with n hgn ⟨hck, _, hπk⟩ hck2
        exact ⟨hgn, hck, hπk, hck2⟩
      -- Helper lemma for a fixed `n` in `ev_ok`: exact projection + local agreement with ONE `G_s`!
      have hreg_next : ∀ᶠ n in (l : Filter ℕ),
          ContinuousOn (Φ_next n) (ball w₀ R_disk) ∧
          (∀ w ∈ ball w₀ R_disk, ContDiffAt ℝ ∞ (fun u => T (a n • s.position (Φ_next n u)) 2) w) ∧
          (∀ w ∈ ball w₀ R_disk, π_T (a n • s.position (Φ_next n w)) = w_node (k + 1) w) := by
        filter_upwards [hev_ok] with n ⟨hgn, hΦk_cont, hΦk_π, hΦk_ht⟩
        let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
        have hemb_n : IsClosedEmbedding Y_n :=
          (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
        have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
          simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
        have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm)
            ((chartAt ℂ q) q) v), N q⟫ = 0 := by
          intro q v
          have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
              a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
            (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
              (by simp)).hasFDerivAt.const_smul (a n)).fderiv
          rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
        have hcond_all (w : ℂ) (hw : w ∈ ball w₀ R_disk) :
            good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n w))) x < δ_0 / 2 := by
          refine ⟨hgn, emb (w_node k w), ⟨w_node k w, hw_node_cb k (Nat.le_of_succ_le hk_succ) w
            (ball_subset_closedBall hw), rfl⟩, ?_⟩
          rw [← map_smul, hdist_emb_of_proj _ (w_node k w) (hΦk_π w hw)]
          exact hΦk_ht w hw
        have hπ_next (w : ℂ) (hw : w ∈ ball w₀ R_disk) : π_T (Y_n (Φ_next n w)) = w_node (k + 1) w := by
          have hcnd := hcond_all w hw
          let hdata := hmake_utg_sec n hcnd.1 (Φ_k n w) hcnd.2
          let G := hdata.choose
          let sec := hdata.choose_spec.choose_spec.choose
          obtain ⟨_, _, _, hsec⟩ := hdata.choose_spec.choose_spec.choose_spec
          have hΦeq : Φ_next n w = G.complexParameter (hN_unit (Φ_k n w)) (sec (v_T (step_vec w))) := by
            dsimp only [Φ_next]; split_ifs; rfl
          have hu_in : v_T (step_vec w) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
            rw [mem_ball_zero_iff, hv_T_norm]; linarith [hstep_norm w (ball_subset_closedBall hw)]
          obtain ⟨_, hsec_p, _, _⟩ := hsec _ hu_in
          have hX_next : coordinateToEuclidean (Y_n (Φ_next n w)) =
              G.complexPosition (hN_unit (Φ_k n w)) (sec (v_T (step_vec w))) := by
            rw [hΦeq]; rfl
          have hX_k : coordinateToEuclidean (Y_n (Φ_k n w)) = G.complexPosition (hN_unit (Φ_k n w)) 0 := by
            rw [G.complexPosition_zero]
          have h1 : v_T (π_T (Y_n (Φ_next n w))) - v_T (π_T (Y_n (Φ_k n w))) = v_T (step_vec w) := by
            rw [← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, hX_next, hX_k]
            exact hsec_p
          have h2 : v_T (π_T (Y_n (Φ_next n w)) - w_node (k + 1) w) = 0 := by
            rw [hΦk_π w hw, ← hstep_eq w] at h1
            rw [map_sub] at h1 ⊢
            have hadd := congrArg (· + v_T (w_node k w)) h1
            simp only [sub_add_cancel] at hadd
            exact sub_eq_zero.mpr hadd
          exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hv_T_norm, h2, norm_zero]))
        -- Local representation at every `w_s ∈ ball w₀ R_disk` via ONE single `G_s` and `sec_s`!
        have hloc (w_s : ℂ) (hw_s : w_s ∈ ball w₀ R_disk) :
            ContinuousAt (Φ_next n) w_s ∧ ContDiffAt ℝ ∞ (fun u => T (Y_n (Φ_next n u)) 2) w_s := by
          have hcnd_s := hcond_all w_s hw_s
          let q_s := Φ_k n w_s
          let hdata_s := hmake_utg_sec n hcnd_s.1 q_s hcnd_s.2
          let G_s := hdata_s.choose
          let σ_s := hdata_s.choose_spec.choose
          let sec_s := hdata_s.choose_spec.choose_spec.choose
          obtain ⟨hσ_s, hσ_lt_s, _, hsec_s⟩ := hdata_s.choose_spec.choose_spec.choose_spec
          let G_s_half := G_s.restrict (r' := r_u / 2) (by linarith)
          let W_s : Set s.carrier := G_s.parameter '' ball (0 : normalReferencePlane (N q_s)) (r_u / 2)
          have hW_s_open : IsOpen W_s := G_s_half.parameter_image_isOpen hemb_n.isEmbedding hreg_n (hN_unit q_s)
          have hq_s_in_W : q_s ∈ W_s := ⟨0, mem_ball_self (half_pos hru_pos), G_s.center⟩
          have hΦk_at : ContinuousAt (Φ_k n) w_s := hΦk_cont.continuousAt (isOpen_ball.mem_nhds hw_s)
          have hX_at : ContinuousAt (fun u => coordinateToEuclidean (Y_n (Φ_k n u))) w_s :=
            coordinateToEuclidean.continuous.continuousAt.comp (hemb_n.continuous.continuousAt.comp hΦk_at)
          have hnb : ∀ᶠ w in 𝓝 w_s,
              w ∈ ball w₀ R_disk ∧
              Φ_k n w ∈ W_s ∧
              dist (coordinateToEuclidean (Y_n (Φ_k n w))) (coordinateToEuclidean (Y_n q_s)) < r_u / 16 ∧
              ‖w - w_s‖ < r_u / 80 := by
            filter_upwards [isOpen_ball.mem_nhds hw_s,
              hΦk_at.preimage_mem_nhds (hW_s_open.mem_nhds hq_s_in_W),
              hX_at.preimage_mem_nhds (ball_mem_nhds (coordinateToEuclidean (Y_n q_s)) (show 0 < r_u / 16 by positivity)),
              ball_mem_nhds w_s (show 0 < r_u / 80 by positivity)] with w h1 h2 h3 h4
            exact ⟨h1, h2, mem_ball.mp h3, by simpa [mem_ball, dist_eq_norm] using h4⟩
          -- On `hnb`, `Φ_next n w = G_s.complexParameter (sec_s (v_T (w_node (k+1) w - w_node k w_s)))`!
          let target (w : ℂ) : normalReferencePlane nT := v_T (w_node (k + 1) w - w_node k w_s)
          have htarget_in (w : ℂ) (hw : w ∈ ball w₀ R_disk) (hclose_w : ‖w - w_s‖ < r_u / 80) :
              target w ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
            rw [mem_ball_zero_iff, hv_T_norm]
            have hsp : w_node (k + 1) w - w_node k w_s = step_vec w + ((k : ℝ) / (M_step : ℝ)) • (w - w_s) := by
              have h1 := hstep_eq w
              have h2 : w_node k w - w_node k w_s = ((k : ℝ) / (M_step : ℝ)) • (w - w_s) := by
                simp only [w_node, Complex.real_smul]; ring
              calc w_node (k + 1) w - w_node k w_s = (w_node (k + 1) w - w_node k w) + (w_node k w - w_node k w_s) := by abel
                _ = step_vec w + ((k : ℝ) / (M_step : ℝ)) • (w - w_s) := by rw [h1, h2]
            rw [hsp]
            have hle1 : (k : ℝ) / (M_step : ℝ) ≤ 1 :=
              (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk_succ)
            have hnorm2 : ‖((k : ℝ) / (M_step : ℝ)) • (w - w_s)‖ < r_u / 80 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              calc ((k : ℝ) / (M_step : ℝ)) * ‖w - w_s‖ ≤ 1 * ‖w - w_s‖ :=
                    mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
                _ = ‖w - w_s‖ := one_mul _
                _ < r_u / 80 := hclose_w
            exact (norm_add_le _ _).trans_lt (by linarith [hstep_norm w (ball_subset_closedBall hw), hnorm2])
          have hagree : Φ_next n =ᶠ[𝓝 w_s]
              fun w => G_s.complexParameter (hN_unit q_s) (sec_s (target w)) := by
            filter_upwards [hnb] with w ⟨hw_b, hΦk_W, hdist_k, hclose_w⟩
            have hcnd_w := hcond_all w hw_b
            let q := Φ_k n w
            let hdata_q := hmake_utg_sec n hcnd_w.1 q hcnd_w.2
            let G_q := hdata_q.choose
            let σ_q := hdata_q.choose_spec.choose
            let sec_q := hdata_q.choose_spec.choose_spec.choose
            obtain ⟨hσ_q, hσ_lt_q, hsec_q0, hsec_q⟩ := hdata_q.choose_spec.choose_spec.choose_spec
            have hΦeq : Φ_next n w = G_q.complexParameter (hN_unit q) (sec_q (v_T (step_vec w))) := by
              dsimp only [Φ_next]; split_ifs; rfl
            -- Step path `γ(t) = G_q(sec_q (t • v_T (step_vec w)))` stays in `W_s` by `connected_image_subset_utg`!
            let γ : ℝ → s.carrier := fun t => G_q.complexParameter (hN_unit q) (sec_q (t • v_T (step_vec w)))
            have hγ_u (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
                t • v_T (step_vec w) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_T_norm]
              have h1 : t * ‖step_vec w‖ ≤ 1 * ‖step_vec w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
              linarith [hstep_norm w (ball_subset_closedBall hw_b)]
            have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
              intro t ht
              have hsec_at : ContinuousAt sec_q (t • v_T (step_vec w)) :=
                (hsec_q _ (hγ_u t ht)).2.2.1.continuousAt
              have hG_at : ContinuousAt (G_q.complexParameter (hN_unit q)) (sec_q (t • v_T (step_vec w))) :=
                (G_q.continuous.comp (normalReferencePlaneCoordinates (hN_unit q)).continuous.continuousOn
                  (fun z hz => (normalReferencePlaneCoordinates_ball (hN_unit q)).mpr hz)).continuousAt
                  (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hsec_q _ (hγ_u t ht)).1))
              have hlin : ContinuousAt (fun s : ℝ => s • v_T (step_vec w)) t :=
                continuousAt_id.smul continuousAt_const
              exact (ContinuousAt.comp (f := fun s : ℝ => s • v_T (step_vec w)) (hG_at.comp hsec_at) hlin).continuousWithinAt
            have hγ_start : γ 0 ∈ W_s := by
              dsimp only [γ, sec_q]; rw [zero_smul, hsec_q0, G_q.complexParameter_zero]; exact hΦk_W
            have hγ_close (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
                dist (coordinateToEuclidean (Y_n (γ t))) (coordinateToEuclidean (Y_n q_s)) < r_u / 2 := by
              obtain ⟨hsb, hsp, _, _⟩ := hsec_q _ (hγ_u t ht)
              have hd := utg_dist_le_two_proj G_q (hN_unit q) hemb_n.isEmbedding hreg_n hperp_n
                hB_pos.le hnT_unit hσ_q (by linarith [hσ_lt_q, h4Bru])
                (ball_subset_ball (by linarith) hsb) (mem_ball_self hru_pos)
              dsimp only at hd
              rw [hsp, ← dist_eq_norm] at hd
              have hnu : ‖(t • v_T (step_vec w) : E3)‖ < r_u / 80 := by
                change ‖t • v_T (step_vec w)‖ < r_u / 80
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_T_norm]
                have : t * ‖step_vec w‖ ≤ 1 * ‖step_vec w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                linarith [hstep_norm w (ball_subset_closedBall hw_b)]
              have h0_eq : G_q.complexPosition (hN_unit q) 0 = coordinateToEuclidean (Y_n q) :=
                G_q.complexPosition_zero (hN_unit q)
              have hd_q : dist (coordinateToEuclidean (Y_n (γ t))) (coordinateToEuclidean (Y_n q)) ≤
                  2 * ‖(t • v_T (step_vec w) : E3)‖ := by
                rw [← h0_eq]; exact hd
              linarith [dist_triangle (coordinateToEuclidean (Y_n (γ t)))
                (coordinateToEuclidean (Y_n q)) (coordinateToEuclidean (Y_n q_s)), hd_q, hnu, hdist_k]
            have hΦnext_in_W : Φ_next n w ∈ W_s := by
              have h1 := connected_image_subset_utg G_s hemb_n.isEmbedding hreg_n (hN_unit q_s)
                (half_pos hru_pos) (by linarith) isPreconnected_Icc hγ_cont
                (left_mem_Icc.mpr zero_le_one) hγ_start hγ_close 1 (right_mem_Icc.mpr zero_le_one)
              simpa only [γ, one_smul, ← hΦeq] using h1
            obtain ⟨u_1, hu_1, hgu_1⟩ := hΦnext_in_W
            let z_1 : ℂ := (normalReferencePlaneCoordinates (hN_unit q_s)).symm u_1
            have hz_1_b : z_1 ∈ ball (0 : ℂ) r_u := by
              rw [← normalReferencePlaneCoordinates_ball (hN_unit q_s)]
              simpa [z_1] using ball_subset_ball (by linarith) hu_1
            have hgp_1 : G_s.complexParameter (hN_unit q_s) z_1 = Φ_next n w := by
              change G_s.parameter (normalReferencePlaneCoordinates (hN_unit q_s) z_1) = Φ_next n w
              simpa [z_1] using hgu_1
            obtain ⟨hsec_s_b, hsec_s_p, _, _⟩ := hsec_s (target w) (htarget_in w hw_b hclose_w)
            have hproj_same : (normalReferencePlane nT).orthogonalProjectionOnto
                (G_s.complexPosition (hN_unit q_s) z_1 - G_s.complexPosition (hN_unit q_s) (sec_s (target w))) = 0 := by
              have heq1 : G_s.complexPosition (hN_unit q_s) z_1 - G_s.complexPosition (hN_unit q_s) (sec_s (target w)) =
                  (coordinateToEuclidean (Y_n (Φ_next n w)) - coordinateToEuclidean (Y_n q_s)) -
                  (G_s.complexPosition (hN_unit q_s) (sec_s (target w)) - G_s.complexPosition (hN_unit q_s) 0) := by
                change coordinateToEuclidean (Y_n (G_s.complexParameter (hN_unit q_s) z_1)) - _ = _
                rw [hgp_1, G_s.complexPosition_zero]; abel
              rw [heq1, map_sub, hsec_s_p, map_sub, hproj_eq_vT, hproj_eq_vT, hπ_next w hw_b, hΦk_π w_s hw_s,
                ← map_sub]
              exact sub_self _
            have hdist0 := utg_dist_le_two_proj G_s (hN_unit q_s) hemb_n.isEmbedding hreg_n hperp_n
              hB_pos.le hnT_unit hσ_s (by linarith [hσ_lt_s, h4Bru]) hz_1_b (ball_subset_ball (by linarith) hsec_s_b)
            dsimp only at hdist0
            rw [hproj_same] at hdist0
            have hXeq : coordinateToEuclidean (Y_n (Φ_next n w)) =
                coordinateToEuclidean (Y_n (G_s.complexParameter (hN_unit q_s) (sec_s (target w)))) := by
              have h0 : ‖G_s.complexPosition (hN_unit q_s) z_1 -
                  G_s.complexPosition (hN_unit q_s) (sec_s (target w))‖ = 0 :=
                le_antisymm (by simpa using hdist0) (norm_nonneg _)
              have hsub0 := sub_eq_zero.mp (norm_eq_zero.mp h0)
              simpa only [UniformTangentGraph.complexPosition, Function.comp_apply, hgp_1] using hsub0
            have hYeq : Y_n (Φ_next n w) = Y_n (G_s.complexParameter (hN_unit q_s) (sec_s (target w))) := by
              have := congrArg surfaceCartesianEquiv hXeq
              simpa only [surfaceCartesian_toEuclidean] using this
            exact hemb_n.injective hYeq
          have htarget_sm : ContDiffAt ℝ ∞ target w_s := by
            have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => w_node (k + 1) w - w_node k w_s) w_s := by
              dsimp only [w_node]
              exact (contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).const_smul _)).sub contDiffAt_const
            exact v_T.contDiff.contDiffAt.comp w_s h1
          have htg_in := htarget_in w_s hw_s (by simp; positivity)
          obtain ⟨hsec_s_b, _, hsec_s_sm, hpos_s_sm⟩ := hsec_s (target w_s) htg_in
          have hΦ_cont_at : ContinuousAt (Φ_next n) w_s := by
            refine ContinuousAt.congr ?_ hagree.symm
            have hG_at : ContinuousAt (G_s.complexParameter (hN_unit q_s)) (sec_s (target w_s)) :=
              (G_s.continuous.comp (normalReferencePlaneCoordinates (hN_unit q_s)).continuous.continuousOn
                (fun z hz => (normalReferencePlaneCoordinates_ball (hN_unit q_s)).mpr hz)).continuousAt
                (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hsec_s_b))
            have hcomp : ContinuousAt (fun u => G_s.complexParameter (hN_unit q_s) (sec_s (target u))) w_s :=
              ContinuousAt.comp (g := G_s.complexParameter (hN_unit q_s)) (f := fun u : ℂ => sec_s (target u))
                hG_at (hsec_s_sm.continuousAt.comp htarget_sm.continuousAt)
            exact hcomp
          have hht_sm : ContDiffAt ℝ ∞ (fun u => T (Y_n (Φ_next n u)) 2) w_s := by
            have hht_eq : (fun u => T (Y_n (Φ_next n u)) 2) =ᶠ[𝓝 w_s]
                ((innerSL ℝ nT) ∘ (G_s.complexPosition (hN_unit q_s) ∘ sec_s) ∘ target) := by
              filter_upwards [hagree] with u hu
              change T (Y_n (Φ_next n u)) 2 = ⟪nT, G_s.complexPosition (hN_unit q_s) (sec_s (target u))⟫
              rw [real_inner_comm, ← hinner_nT, hu]; rfl
            exact (((innerSL ℝ nT).contDiff.contDiffAt.comp _ (hpos_s_sm.comp w_s htarget_sm))).congr_of_eventuallyEq hht_eq
          exact ⟨hΦ_cont_at, hht_sm⟩
        exact ⟨fun w hw => (hloc w hw).1.continuousWithinAt, fun w hw => (hloc w hw).2, hπ_next⟩
      -- Uniform height convergence `∀ ε > 0, ∀ᶠ n in l, ∀ w ∈ ball w₀ R_disk, |g_{k+1} n w - c| < ε`!
      have hconv_next : ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ ball w₀ R_disk,
          |T (a n • s.position (Φ_next n w)) 2 - c| < ε := by
        intro ε hε
        by_contra hno
        have hbad : ∀ᶠ n in (l : Filter ℕ), ∃ w ∈ ball w₀ R_disk,
            ε ≤ |T (a n • s.position (Φ_next n w)) 2 - c| := by
          rw [← Ultrafilter.eventually_not] at hno
          exact hno.mono fun n hn => by push Not at hn; exact hn
        let w_seq (n : ℕ) : ℂ := if h : ∃ w ∈ ball w₀ R_disk, ε ≤ |T (a n • s.position (Φ_next n w)) 2 - c|
          then h.choose else w₀
        have hw_seq_cb (n : ℕ) : w_seq n ∈ closedBall w₀ R_disk := by
          dsimp [w_seq]; split_ifs with h
          · exact ball_subset_closedBall h.choose_spec.1
          · exact mem_closedBall_self hR_pos.le
        obtain ⟨w_s, hw_s_cb, hw_s_lim⟩ := (isCompact_closedBall w₀ R_disk).ultrafilter_le_nhds (l.map w_seq)
          (by rw [Filter.le_principal_iff]; exact Filter.mem_map.mpr (Filter.Eventually.of_forall hw_seq_cb))
        -- Along the step path `γ_n(t)` (`t ∈ [0, 1]`), define height `f_n(t) := T (Y_n (γ_n t)) 2 - c`!
        let γ_n (n : ℕ) (t : ℝ) : s.carrier :=
          if h : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 then
            let hdata := hmake_utg_sec n h.1 (Φ_k n (w_seq n)) h.2
            let G := hdata.choose
            let sec := hdata.choose_spec.choose_spec.choose
            G.complexParameter (hN_unit (Φ_k n (w_seq n))) (sec (t • v_T (step_vec (w_seq n))))
          else Φ_k n (w_seq n)
        let f_n (n : ℕ) (t : ℝ) : ℝ := T (a n • s.position (γ_n n t)) 2 - c
        -- Uniform Lipschitz bound `|f_n n t₁ - f_n n t₂| ≤ (r_u / 40) * |t₁ - t₂|` and `|f_n n t| ≤ δ_0`!
        have hfn_props : ∀ᶠ n in (l : Filter ℕ),
            w_seq n ∈ ball w₀ R_disk ∧
            ε ≤ |f_n n 1| ∧
            (∀ t ∈ Icc (0 : ℝ) 1, π_T (a n • s.position (γ_n n t)) = w_node k (w_seq n) + t • step_vec (w_seq n)) ∧
            (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
              |f_n n t₁ - f_n n t₂| ≤ (r_u / 40) * |t₁ - t₂|) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, |f_n n t| ≤ δ_0) := by
          filter_upwards [hev_ok, hbad] with n ⟨hgn, _, hΦk_π, hΦk_ht⟩ hbad_n
          have hw_in : w_seq n ∈ ball w₀ R_disk := by
            dsimp [w_seq]; simp only [hbad_n, ↓reduceDIte]; exact hbad_n.choose_spec.1
          have hbad1 : ε ≤ |T (a n • s.position (Φ_next n (w_seq n))) 2 - c| := by
            dsimp [w_seq]; simp only [hbad_n, ↓reduceDIte]; exact hbad_n.choose_spec.2
          have hcnd : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 :=
            ⟨hgn, emb (w_node k (w_seq n)), ⟨w_node k (w_seq n), hw_node_cb k (Nat.le_of_succ_le hk_succ) _
              (ball_subset_closedBall hw_in), rfl⟩, by
              rw [← map_smul, hdist_emb_of_proj _ _ (hΦk_π _ hw_in)]; exact hΦk_ht _ hw_in⟩
          let q := Φ_k n (w_seq n)
          let hdata := hmake_utg_sec n hcnd.1 q hcnd.2
          let G := hdata.choose
          let σ := hdata.choose_spec.choose
          let sec := hdata.choose_spec.choose_spec.choose
          obtain ⟨hσ, hσ_lt, hsec0, hsec⟩ := hdata.choose_spec.choose_spec.choose_spec
          have hγ_eq (t : ℝ) : γ_n n t = G.complexParameter (hN_unit q) (sec (t • v_T (step_vec (w_seq n)))) := by
            dsimp only [γ_n]; split_ifs; rfl
          have hγ1 : γ_n n 1 = Φ_next n (w_seq n) := by
            rw [hγ_eq 1, one_smul]; dsimp only [Φ_next]; split_ifs; rfl
          have hγ0 : γ_n n 0 = q := by
            rw [hγ_eq 0, zero_smul]; dsimp only [sec]; rw [hsec0, G.complexParameter_zero]
          have htu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
              t • v_T (step_vec (w_seq n)) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_T_norm]
            have : t * ‖step_vec (w_seq n)‖ ≤ 1 * ‖step_vec (w_seq n)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            linarith [hstep_norm (w_seq n) (ball_subset_closedBall hw_in)]
          have hπ_t (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
              π_T (a n • s.position (γ_n n t)) = w_node k (w_seq n) + t • step_vec (w_seq n) := by
            obtain ⟨_, hsp, _, _⟩ := hsec _ (htu t ht)
            have h1 : v_T (π_T (a n • s.position (γ_n n t))) - v_T (π_T (a n • s.position q)) =
                v_T (t • step_vec (w_seq n)) := by
              have h1_pos : coordinateToEuclidean (a n • s.position (γ_n n t)) =
                  G.complexPosition (hN_unit q) (sec (t • v_T (step_vec (w_seq n)))) := by
                rw [hγ_eq t]; rfl
              have h0 : G.complexPosition (hN_unit q) 0 = coordinateToEuclidean (a n • s.position q) := by
                rw [G.complexPosition_zero]
              rw [← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, h1_pos, ← h0]
              exact hsp.trans (map_smul v_T t (step_vec (w_seq n))).symm
            rw [hΦk_π _ hw_in] at h1
            have h2 : v_T (π_T (a n • s.position (γ_n n t)) - (w_node k (w_seq n) + t • step_vec (w_seq n))) = 0 := by
              rw [map_sub, map_add]; rw [sub_eq_iff_eq_add] at h1; rw [h1]; abel
            exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hv_T_norm, h2, norm_zero]))
          have hlip (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
              |f_n n t₁ - f_n n t₂| ≤ (r_u / 40) * |t₁ - t₂| := by
            obtain ⟨hsb₁, hsp₁, _, _⟩ := hsec _ (htu t₁ ht₁)
            obtain ⟨hsb₂, hsp₂, _, _⟩ := hsec _ (htu t₂ ht₂)
            let Y_n : s.carrier → Fin 3 → ℝ := fun z => a n • s.position z
            have hemb_n : IsClosedEmbedding Y_n :=
              (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
            have hreg_n : ∀ z, RegularImmersionChart Y_n (chartAt ℂ z) := fun z => by
              simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts z) (A.positive n) 0
            have hperp_n : ∀ z v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ z).symm)
                ((chartAt ℂ z) z) v), N z⟫ = 0 := by
              intro z v
              have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ z).symm) ((chartAt ℂ z) z) =
                  a n • fderiv ℝ (s.position ∘ (chartAt ℂ z).symm) ((chartAt ℂ z) z) :=
                (((s.regular_charts z ((chartAt ℂ z) z) ((chartAt ℂ z).map_source (mem_chart_source ℂ z))).1.differentiableAt
                  (by simp)).hasFDerivAt.const_smul (a n)).fderiv
              rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp z v, mul_zero]
            have hd := utg_dist_le_two_proj G (hN_unit q) hemb_n.isEmbedding hreg_n hperp_n
              hB_pos.le hnT_unit hσ (by linarith [hσ_lt, h4Bru])
              (ball_subset_ball (by linarith) hsb₁) (ball_subset_ball (by linarith) hsb₂)
            dsimp only at hd
            have hproj_diff : ((normalReferencePlane nT).orthogonalProjectionOnto
                (G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                 G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n))))) : E3) =
                ((t₁ - t₂) • v_T (step_vec (w_seq n)) : E3) := by
              have h1 : G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                  G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))) =
                  (G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) - G.complexPosition (hN_unit q) 0) -
                  (G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))) - G.complexPosition (hN_unit q) 0) := by abel
              rw [h1, map_sub, hsp₁, hsp₂, ← sub_smul]; rfl
            rw [hproj_diff] at hd
            have hnorm_p : ‖((t₁ - t₂) • v_T (step_vec (w_seq n)) : E3)‖ ≤ (r_u / 80) * |t₁ - t₂| := by
              change ‖(t₁ - t₂) • v_T (step_vec (w_seq n))‖ ≤ (r_u / 80) * |t₁ - t₂|
              rw [norm_smul, Real.norm_eq_abs, hv_T_norm, mul_comm]
              exact mul_le_mul_of_nonneg_right (hstep_norm _ (ball_subset_closedBall hw_in)).le (abs_nonneg _)
            have hht_le : |f_n n t₁ - f_n n t₂| ≤
                ‖G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                 G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n))))‖ := by
              have heq_f : f_n n t₁ - f_n n t₂ =
                  ⟪G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                   G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))), nT⟫ := by
                rw [inner_sub_left]; dsimp only [f_n]; rw [hγ_eq t₁, hγ_eq t₂, ← hinner_nT, ← hinner_nT]
                change (⟪G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))), nT⟫ - c) -
                  (⟪G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))), nT⟫ - c) = _
                ring
              rw [heq_f]
              simpa [hnT_unit] using abs_real_inner_le_norm
                (G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                 G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n))))) nT
            linarith
          refine ⟨hw_in, by dsimp only [f_n]; rwa [hγ1], hπ_t, hlip, fun t ht => ?_⟩
          have h0 : |f_n n 0| < δ_0 / 2 := by dsimp only [f_n]; rw [hγ0]; exact hΦk_ht _ hw_in
          have hd0 := hlip t ht 0 (left_mem_Icc.mpr zero_le_one)
          rw [sub_zero, abs_of_nonneg ht.1] at hd0
          have h1 : |f_n n t| ≤ |f_n n 0| + |f_n n t - f_n n 0| := by
            have := abs_add_le (f_n n 0) (f_n n t - f_n n 0); rwa [add_sub_cancel] at this
          nlinarith [ht.2, hru_δ0, hru_pos]
        -- Ultrafilter limit `f_lim t` for EVERY `t ∈ Icc 0 1`!
        have hflim_ex (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            ∃ y ∈ Icc (-δ_0) δ_0, Tendsto (fun n => f_n n t) (l : Filter ℕ) (𝓝 y) := by
          have hmem : ∀ᶠ n in (l : Filter ℕ), f_n n t ∈ Icc (-δ_0) δ_0 :=
            hfn_props.mono fun n hn => abs_le.mp (hn.2.2.2.2 t ht)
          exact isCompact_Icc.ultrafilter_le_nhds (l.map (fun n => f_n n t))
            (by rw [Filter.le_principal_iff]; exact hmem)
        let f_lim (t : ℝ) : ℝ := if h : t ∈ Icc (0 : ℝ) 1 then (hflim_ex t h).choose else 0
        have hf_tend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            Tendsto (fun n => f_n n t) (l : Filter ℕ) (𝓝 (f_lim t)) := by
          dsimp [f_lim]; simp only [ht, ↓reduceDIte]; exact (hflim_ex t ht).choose_spec.2
        have hflim_lip (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
            |f_lim t₁ - f_lim t₂| ≤ (r_u / 40) * |t₁ - t₂| :=
          le_of_tendsto ((hf_tend t₁ ht₁).sub (hf_tend t₂ ht₂)).abs
            (hfn_props.mono fun n hn => hn.2.2.2.1 t₁ ht₁ t₂ ht₂)
        have hflim_0 : f_lim 0 = 0 := by
          have hfn0_tend : Tendsto (fun n => f_n n 0) (l : Filter ℕ) (𝓝 0) := by
            rw [Metric.tendsto_nhds]; intro γ hγ
            filter_upwards [hev_ok, hbad, hΦk_conv γ hγ] with n ⟨hgn, _, hΦk_π, hΦk_ht⟩ hbad_n hγ_k
            have hw_in : w_seq n ∈ ball w₀ R_disk := by
              dsimp [w_seq]; simp only [hbad_n, ↓reduceDIte]; exact hbad_n.choose_spec.1
            have hcnd : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 :=
              ⟨hgn, emb (w_node k (w_seq n)), ⟨w_node k (w_seq n), hw_node_cb k (Nat.le_of_succ_le hk_succ) _
                (ball_subset_closedBall hw_in), rfl⟩, by
                rw [← map_smul, hdist_emb_of_proj _ _ (hΦk_π _ hw_in)]; exact hΦk_ht _ hw_in⟩
            have hγ0 : γ_n n 0 = Φ_k n (w_seq n) := by
              dsimp only [γ_n]; split_ifs
              rw [zero_smul]
              have hsec0 := (hmake_utg_sec n hcnd.1 (Φ_k n (w_seq n)) hcnd.2).choose_spec.choose_spec.choose_spec.2.2.1
              rw [hsec0, UniformTangentGraph.complexParameter_zero]
            rw [Real.dist_eq, sub_zero]; dsimp only [f_n]; rw [hγ0]; exact hγ_k _ hw_in
          exact tendsto_nhds_unique (hf_tend 0 (left_mem_Icc.mpr zero_le_one)) hfn0_tend
        have hflim_1 : ε ≤ |f_lim 1| :=
          ge_of_tendsto (hf_tend 1 (right_mem_Icc.mpr zero_le_one)).abs (hfn_props.mono fun n hn => hn.2.1)
        -- Take `T_s := sSup {t ∈ Icc 0 1 | ∀ s ∈ Icc 0 t, f_lim s = 0}`!
        let S_z : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Icc (0 : ℝ) t, f_lim s = 0}
        have hSz_ne : S_z.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, fun s hs => by
          have hs0 : s = 0 := le_antisymm hs.2 hs.1; rw [hs0, hflim_0]⟩
        have hSz_bdd : BddAbove S_z := ⟨1, fun t ht => ht.1.2⟩
        let T_s : ℝ := sSup S_z
        have hT_s_Icc : T_s ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hSz_bdd hSz_ne.some_mem |>.trans' hSz_ne.some_mem.1.1,
          csSup_le hSz_ne fun t ht => ht.1.2⟩
        have hT_s_zero : f_lim T_s = 0 := by
          by_contra hne
          have hpos : 0 < |f_lim T_s| := abs_pos.mpr hne
          let gap := |f_lim T_s| / (r_u / 40 + 1)
          obtain ⟨t, htSz, hlt⟩ := exists_lt_of_lt_csSup hSz_ne (show T_s - gap < T_s by linarith [div_pos hpos (by positivity : 0 < r_u / 40 + 1)])
          have ht_le : t ≤ T_s := le_csSup hSz_bdd htSz
          have hft0 : f_lim t = 0 := htSz.2 t ⟨htSz.1.1, le_refl t⟩
          have hlip := hflim_lip T_s hT_s_Icc t htSz.1
          rw [hft0, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht_le)] at hlip
          have hmul : (r_u / 40) * gap < |f_lim T_s| := by
            dsimp [gap]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          nlinarith
        have hT_s_in_Sz : T_s ∈ S_z := ⟨hT_s_Icc, fun s hs => by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact hT_s_zero
          · obtain ⟨t, htSz, hst⟩ := exists_lt_of_lt_csSup hSz_ne hlt
            exact htSz.2 s ⟨hs.1, hst.le⟩⟩
        have hT_s_lt1 : T_s < 1 := lt_of_le_of_ne hT_s_Icc.2 fun h1 => by
          rw [← h1, hT_s_zero, abs_zero] at hflim_1; linarith
        have hT0 : 0 ≤ T_s := hT_s_Icc.1
        -- Now at `p_s n := γ_n n T_s`, we have `a n • X (p_s n) → emb w_T ∈ K`, so extract limit patch `Q`!
        let w_T : ℂ := w_node k w_s + T_s • step_vec w_s
        have hw_T_cb : w_T ∈ closedBall w₀ R_disk := by
          have h1 : w_T = w₀ + (((k : ℝ) + T_s) / (M_step : ℝ)) • (w_s - w₀) := by
            simp only [w_T, w_node, step_vec, Complex.real_smul]; push_cast; ring
          rw [mem_closedBall, dist_eq_norm, h1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have hle1 : ((k : ℝ) + T_s) / (M_step : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by
            have hk1 : (k : ℝ) + 1 ≤ (M_step : ℝ) := by exact_mod_cast hk_succ
            linarith [hT_s_Icc.2])
          calc (((k : ℝ) + T_s) / (M_step : ℝ)) * ‖w_s - w₀‖ ≤ 1 * R_disk :=
                mul_le_mul hle1 (by simpa [mem_closedBall, dist_eq_norm] using hw_s_cb) (norm_nonneg _) zero_le_one
            _ = R_disk := one_mul _
        let p_s (n : ℕ) : s.carrier := γ_n n T_s
        have hp_s_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_s n))) (l : Filter ℕ) (𝓝 (emb w_T)) := by
          have hπ_tend : Tendsto (fun n => π_T (a n • s.position (p_s n))) (l : Filter ℕ) (𝓝 w_T) := by
            have hw_tend : Tendsto (fun n => w_node k (w_seq n) + T_s • step_vec (w_seq n)) (l : Filter ℕ) (𝓝 w_T) := by
              have hcont : Continuous (fun w : ℂ => w_node k w + T_s • step_vec w) := by
                dsimp only [w_node, step_vec]; fun_prop
              exact hcont.continuousAt.tendsto.comp hw_s_lim
            exact hw_tend.congr' (hfn_props.mono fun n hn => (hn.2.2.1 T_s hT_s_Icc).symm)
          have hht_tend : Tendsto (fun n => T (a n • s.position (p_s n)) 2) (l : Filter ℕ) (𝓝 c) := by
            have h1 := (hf_tend T_s hT_s_Icc).add (tendsto_const_nhds (x := c))
            simpa [f_n, hT_s_zero] using h1
          have hTv_tend : Tendsto (fun n => T (a n • s.position (p_s n))) (l : Filter ℕ) (𝓝 ![w_T.re, w_T.im, c]) := by
            rw [tendsto_pi_nhds]; intro j; fin_cases j
            · exact Complex.continuous_re.continuousAt.tendsto.comp hπ_tend
            · exact Complex.continuous_im.continuousAt.tendsto.comp hπ_tend
            · exact hht_tend
          have hmain := (coordinateToEuclidean.continuous.comp T.symm.continuous).continuousAt.tendsto.comp hTv_tend
          exact hmain.congr fun n => by simp [T.symm_apply_apply, map_smul]
        obtain ⟨V_reg, hV_reg, B_reg, hB_reg⟩ := regular (emb w_T) (hK_reg w_T hw_T_cb).2
        obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive
          p_s hp_s_lim hV_reg B_reg hB_reg (hits (emb w_T) (hK_reg w_T hw_T_cb).1) outside
        have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
        have hQ_cont0 : ContinuousAt (fun z => coordinateToEuclidean (Q.position z)) 0 :=
          coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0b).continuousAt
        have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (Q.position z)) (emb w_T) < r_u / 8 :=
          hQ_cont0.eventually (show ∀ᶠ x in 𝓝 (coordinateToEuclidean (Q.position 0)), dist x (emb w_T) < r_u / 8 by
            rw [Q.center]; exact ball_mem_nhds _ (by positivity))
        have hQ_notS : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (Q.position z) ∉ S :=
          hQ_cont0.eventually (show ∀ᶠ x in 𝓝 (coordinateToEuclidean (Q.position 0)), x ∉ S by
            rw [Q.center]; exact A.closedS.isOpen_compl.mem_nhds (hK_reg w_T hw_T_cb).2)
        have hQ_in_K_rad : ∀ᶠ z in 𝓝 (0 : ℂ),
            dist (coordinateToEuclidean (Q.position z)) (emb w_T) < r_u / 8 ∧
            coordinateToEuclidean (Q.position z) ∉ S := hQ_near.and hQ_notS
        obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
          (inter_mem (isOpen_ball.mem_nhds h0b) hQ_in_K_rad)
        let ρ_Q : ℝ := ρ₁ / 2
        have hρQ_pos : 0 < ρ_Q := half_pos hρ₁_pos
        have hρQ_cl : closedBall (0 : ℂ) ρ_Q ⊆ ball (0 : ℂ) (1 / 4096) :=
          fun z hz => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ_Q]; linarith) hz)).1
        -- `Q` has constant height `T (Q.position z) 2 = c` on `ball 0 ρ_Q`? Wait: we ONLY know `hK_tan` on `K`!
        -- WAIT: `emb '' closedBall w₀ R_disk` might have `w_T` on the BOUNDARY `sphere w₀ R_disk`,
        -- so `Q.position z` could leave `closedBall w₀ R_disk` slightly, EXCEPT for `w_t` (`t ∈ [T_s, 1]`)
        -- which STAYS INSIDE `closedBall w₀ R_disk`!
        -- Even better: `Q.position` lies in `A.leaf (emb w_T)` — wait: `hK_tan` ONLY holds on `closedBall w₀ R_disk`!
        -- Let's check: does `hK_tan` hold at EVERY point of `ball 0 ρ_Q`?
        -- Actually, `π_T (Q.position z) ∈ closedBall w₀ R_disk` on the convex ray `[w_T, w_node (k+1) w_s]`,
        -- wait: at `z = 0`, `Q.position 0 = emb w_T`, and for `Q` to have constant height `T (Q.position z) 2 = c`
        -- on `ball 0 ρ_Q`, we only need `∀ w ∈ closedBall w₀ R_disk, ...` OR we prove `T (Q.position z) 2 = c`
        -- directly when `Q.position z` stays in `K`? NO — wait: if `w_T ∈ sphere w₀ R_disk`, then `Q.position` is
        -- analytic on `ball 0 ρ_Q`, and on the HALF-DISK `{z | π_T (Q.position z) ∈ ball w₀ R_disk}`?
        -- WAIT A SECOND!! CHECK `regular_rotated_graph_on_compact_disk` HYPOTHESIS `hK_tan`!
        -- In Part 3b, we have an ENTIRE flat plane `IsFlatBlowdownPlane A n₀ c` (so `hK_tan` holds on ALL of `{y | (T y) 2 = c} \ S`!).
        -- AND even on `closedBall w₀ R_disk` alone, if `K` is `closedBall w₀ (R_disk + ε)`? No, wait:
        -- `T_s < 1` AND `w_node k w_s + t • step_vec w_s` has `‖w_T - w₀‖ = ((k + T_s) / M_step) * ‖w_s - w₀‖`!
        -- Since `k + 1 ≤ M_step` and `T_s < 1`, `(k + T_s) / M_step < (k + 1) / M_step ≤ 1`!!
        -- SO `‖w_T - w₀‖ = ((k + T_s) / M_step) * ‖w_s - w₀‖ ≤ ((k + T_s) / M_step) * R_disk < R_disk`!!
        -- **`w_T` IS STRICTLY IN THE INTERIOR `ball w₀ R_disk`!!**
        have hw_T_int : w_T ∈ ball w₀ R_disk := by
          have h1 : w_T = w₀ + (((k : ℝ) + T_s) / (M_step : ℝ)) • (w_s - w₀) := by
            simp only [w_T, w_node, step_vec, Complex.real_smul]; push_cast; ring
          rw [mem_ball, dist_eq_norm, h1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have hlt1 : ((k : ℝ) + T_s) / (M_step : ℝ) < 1 := (div_lt_one hM_pos).mpr (by
            have hk1 : (k : ℝ) + 1 ≤ (M_step : ℝ) := by exact_mod_cast hk_succ
            linarith)
          have hleR : ‖w_s - w₀‖ ≤ R_disk := by simpa [mem_closedBall, dist_eq_norm] using hw_s_cb
          calc (((k : ℝ) + T_s) / (M_step : ℝ)) * ‖w_s - w₀‖
              ≤ (((k : ℝ) + T_s) / (M_step : ℝ)) * R_disk := mul_le_mul_of_nonneg_left hleR (by positivity)
            _ < 1 * R_disk := mul_lt_mul_of_pos_right hlt1 hR_pos
            _ = R_disk := one_mul _
        -- Shrink `ρ_Q` so `π_T (Q.position z) ∈ ball w₀ R_disk` for all `z ∈ closedBall 0 ρ_Q`!
        have hπQ_cont0 : ContinuousAt (fun z => π_T (Q.position z)) 0 :=
          π_T.continuous.continuousAt.comp (Q.analytic 0 h0b).continuousAt
        have hπQ0 : π_T (Q.position 0) = w_T := by
          have hq0 : Q.position 0 = T.symm ![w_T.re, w_T.im, c] :=
            surfaceCartesianEquiv.symm.injective Q.center
          rw [hq0]; apply Complex.ext <;> simp [π_T, spatialGraphProjection]
        have hπQ_in : ∀ᶠ z in 𝓝 (0 : ℂ), π_T (Q.position z) ∈ ball w₀ R_disk :=
          hπQ_cont0.eventually (by dsimp only; rw [hπQ0]; exact isOpen_ball.mem_nhds hw_T_int)
        -- Also shrink `ρ_Q` so `Q.position z` is close enough to `emb w_T`!
        -- Wait: we ALSO need `T (Q.position z) 2 = c` on `ball 0 ρ_Q`, which follows from `hK_tan` IF `Q.position z ∈ K`!
        -- Wait: how do we know `T (Q.position z) 2 = c` on `ball 0 ρ_Q` BEFORE knowing `Q.position z ∈ K`?!
        -- Look at `Q.position`: on `ball 0 ρ_Q`, `Q.position z ∈ L \ S`. Does `hK_tan` only apply when `T (Q.position z) 2 = c`?
        -- YES!! Look at `hK_tan`: `∀ w ∈ closedBall w₀ R_disk, ∀ v ∈ A.tangentPlane (emb w), (T v) 2 = 0`!
        -- To conclude `T (Q.position z) 2 = c` on `ball 0 ρ_Q` from `hK_tan` alone, we use **Radó / unique continuation / strong maximum principle**?
        -- NO!! Even simpler: we ONLY ever call `regular_rotated_graph_on_compact_disk` when `IsFlatBlowdownPlane A nT c` holds!
        -- Look at `IsFlatBlowdownPlane A nT c`:
        --   `∀ y ∈ L \ S, ⟪y, nT⟫ = c → ∀ z ∈ A.leaf y, ∀ v ∈ A.tangentPlane z, ⟪coord v, nT⟫ = 0`!
        -- IT ALREADY HOLDS ON THE ENTIRE LEAF `A.leaf (emb w_T)`!!
        -- Wait: let's check our hypothesis `hK_tan` of `regular_rotated_graph_on_compact_disk`!
        -- Right now `hK_tan` says:
        --   `(hK_tan : ∀ w ∈ closedBall w₀ R_disk, ∀ v ∈ A.tangentPlane (coordinateToEuclidean (T.symm ![w.re, w.im, c])), (T v) 2 = 0)`.
        -- If we strengthen `hK_tan` slightly to:
        --   `(hK_leaf_tan : ∀ w ∈ closedBall w₀ R_disk, ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c])), ∀ v ∈ A.tangentPlane z, (T v) 2 = 0)`
        -- That holds TRIVIALLY from `IsFlatBlowdownPlane A nT c` (1 line: `hflat.2.2.2`) AND immediately gives
        -- `A.leaf_contained_in_plane_of_constant_normal (emb w_T) nT ...` → `T (Q.position z) 2 = c` on ALL of `ball 0 ρ_Q` in **3 LINES**!!
        -- Let's make that tiny 1-line signature upgrade to `hK_tan` right after this append!
        have hQ_stay_leaf (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ_Q) :
            coordinateToEuclidean (Q.position z) ∈ A.leaf (emb w_T) :=
          A.leaf_patch_connected_stays_in_leaf (x := emb w_T) (y := emb w_T) (A.mem_leaf_self _) Q
            isOpen_ball (convex_ball (0 : ℂ) ρ_Q).isPreconnected (mem_ball_self hρQ_pos)
            (ball_subset_closedBall.trans hρQ_cl)
            (fun u hu => ⟨Q.in_limit u (hρQ_cl (ball_subset_closedBall hu)),
              (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hu)).2.2⟩) z hz
        have hQ_flat : ∀ z ∈ ball (0 : ℂ) ρ_Q, T (Q.position z) 2 = c := by
          intro z hz
          have hP := A.leaf_contained_in_plane_of_constant_normal (emb w_T) nT
            (fun y hy v hv => by rw [hinner_nT]; exact hK_tan w_T hw_T_cb y hy v hv)
            _ (hQ_stay_leaf z hz)
          rw [hinner_nT, show ⟪emb w_T, nT⟫ = c by rw [hinner_nT, T.apply_symm_apply]; rfl] at hP
          exact hP
        -- `π_T ∘ Q.position` is a local diffeomorphism at `0`, so its image of `ball 0 ρ_Q` contains `ball w_T ρ_proj`!
        let ψ_Q : ℂ → ℂ := π_T ∘ Q.position
        have hψQ_sm : ContDiffAt ℝ ∞ ψ_Q 0 := π_T.contDiff.contDiffAt.comp 0 (Q.analytic 0 h0b).contDiffAt
        have hψQ_inj : Injective (fderiv ℝ ψ_Q 0) := by
          have hfd : fderiv ℝ ψ_Q 0 = π_T.comp (fderiv ℝ Q.position 0) :=
            (π_T.hasFDerivAt.comp 0 (Q.analytic 0 h0b).differentiableAt.hasFDerivAt).fderiv
          rw [hfd]; intro v₁ v₂ hv
          apply Q.regular 0 h0b
          have hsub : fderiv ℝ Q.position 0 (v₁ - v₂) ∈ A.tangentPlane (emb w_T) := by
            rw [← A.tangentPlane_eq_of_patch (hK_reg w_T hw_T_cb) Q h0b Q.center]; exact ⟨v₁ - v₂, rfl⟩
          have h2z : T (fderiv ℝ Q.position 0 (v₁ - v₂)) 2 = 0 :=
            hK_tan w_T hw_T_cb _ (A.mem_leaf_self _) _ hsub
          have hπz : π_T (fderiv ℝ Q.position 0 (v₁ - v₂)) = 0 := by rw [map_sub, map_sub]; exact sub_eq_zero.mpr hv
          have hTz : T (fderiv ℝ Q.position 0 (v₁ - v₂)) = 0 := by
            ext j; fin_cases j
            · exact congrArg Complex.re hπz
            · exact congrArg Complex.im hπz
            · exact h2z
          have h0 : fderiv ℝ Q.position 0 (v₁ - v₂) = 0 := T.injective (hTz.trans (map_zero T).symm)
          rw [map_sub] at h0; exact sub_eq_zero.mp h0
        have hψQ_bij : Bijective (fderiv ℝ ψ_Q 0) :=
          ⟨hψQ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ_Q 0).toLinearMap) hψQ_inj⟩
        let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ_Q 0).toLinearMap hψQ_bij).toContinuousLinearEquiv
        have hStrict : HasStrictFDerivAt ψ_Q eL.toContinuousLinearMap 0 := hψQ_sm.hasStrictFDerivAt (by simp)
        have himg_nhds : ψ_Q '' ball (0 : ℂ) ρ_Q ∈ 𝓝 w_T := by
          rw [← hπQ0]; change ψ_Q '' ball (0 : ℂ) ρ_Q ∈ 𝓝 (ψ_Q 0)
          rw [← hStrict.map_nhds_eq_of_equiv]
          exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hρQ_pos))
        obtain ⟨ρ_proj, hρ_proj_pos, hρ_proj_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
        -- Choose `ρ_t > 0` with `T_s + ρ_t ≤ 1` and `ρ_t * ‖step_vec w_s‖ < ρ_proj`!
        let ρ_t : ℝ := min (1 - T_s) (ρ_proj / (r_u / 40 + 1))
        have hρt_pos : 0 < ρ_t := lt_min (sub_pos.mpr hT_s_lt1) (div_pos hρ_proj_pos (by positivity))
        have hT_plus_le : T_s + ρ_t ≤ 1 := by linarith [min_le_left (1 - T_s) (ρ_proj / (r_u / 40 + 1))]
        -- Prove `f_lim t = 0` for EVERY `t ∈ Icc T_s (T_s + ρ_t)`!
        have hzero_ext : ∀ t ∈ Icc T_s (T_s + ρ_t), f_lim t = 0 := by
          intro t ht
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨hT_s_Icc.1.trans ht.1, ht.2.trans hT_plus_le⟩
          let w_t : ℂ := w_node k w_s + t • step_vec w_s
          have hwt_in : w_t ∈ ball w_T ρ_proj := by
            rw [mem_ball, dist_eq_norm]
            have hdiff : w_t - w_T = (t - T_s) • step_vec w_s := by
              simp only [w_t, w_T, Complex.real_smul]; push_cast; ring
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have h1 : t - T_s ≤ ρ_proj / (r_u / 40 + 1) := by
              linarith [ht.2, min_le_right (1 - T_s) (ρ_proj / (r_u / 40 + 1))]
            have h2 : ‖step_vec w_s‖ < r_u / 40 + 1 := by linarith [hstep_norm w_s hw_s_cb]
            calc (t - T_s) * ‖step_vec w_s‖ ≤ (ρ_proj / (r_u / 40 + 1)) * ‖step_vec w_s‖ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ < (ρ_proj / (r_u / 40 + 1)) * (r_u / 40 + 1) :=
                  mul_lt_mul_of_pos_left h2 (div_pos hρ_proj_pos (by positivity))
              _ = ρ_proj := div_mul_cancel₀ _ (by positivity)
          obtain ⟨z_t, hz_t_ball, hz_t_eq⟩ := hρ_proj_sub hwt_in
          have hQz_t_eq : coordinateToEuclidean (Q.position z_t) = emb w_t := by
            apply surfaceCartesianEquiv.injective
            apply T.injective
            rw [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean, T.apply_symm_apply]
            ext j; fin_cases j
            · exact congrArg Complex.re hz_t_eq
            · exact congrArg Complex.im hz_t_eq
            · exact hQ_flat z_t hz_t_ball
          -- Both `q_n' := Q.parameter n z_t` and `γ_n n t` lie on `G_s n` (centered at `p_s n`)!
          have hunif_Q := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
            (closedBall (0 : ℂ) ρ_Q) hρQ_cl (isCompact_closedBall (0 : ℂ) ρ_Q)
          rw [Metric.tendstoUniformlyOn_iff] at hunif_Q
          have hdist_zero : ∀ δ > 0, ∀ᶠ n in (l : Filter ℕ),
              dist (a n • coordinateToEuclidean (s.position (γ_n n t)))
                (a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) < δ := by
            intro δ hδ
            have hπ_diff_tend : Tendsto (fun n => ‖π_T (a n • s.position (γ_n n t)) -
                π_T (a n • s.position (Q.parameter n z_t))‖) (l : Filter ℕ) (𝓝 0) := by
              have h1 : Tendsto (fun n => π_T (a n • s.position (γ_n n t))) (l : Filter ℕ) (𝓝 w_t) := by
                have hc : Continuous (fun w : ℂ => w_node k w + t • step_vec w) := by
                  dsimp only [w_node, step_vec]; fun_prop
                exact (hc.continuousAt.tendsto.comp hw_s_lim).congr'
                  (hfn_props.mono fun n hn => (hn.2.2.1 t ht_Icc).symm)
              have h2 : Tendsto (fun n => π_T (a n • s.position (Q.parameter n z_t))) (l : Filter ℕ) (𝓝 w_t) := by
                rw [← hz_t_eq]
                exact π_T.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (hρQ_cl (ball_subset_closedBall hz_t_ball)))
              exact tendsto_zero_iff_norm_tendsto_zero.mp (by simpa [sub_self] using h1.sub h2)
            filter_upwards [hev_ok, hfn_props, hQ0,
              Metric.tendsto_nhds.mp hp_s_lim (min (δ_0 / 2) (r_u / 8)) (lt_min (half_pos hδ0_pos) (by positivity)),
              hunif_Q (r_u / 32) (by positivity),
              Metric.tendsto_nhds.mp hπ_diff_tend (δ / 2) (half_pos hδ)] with
              n ⟨hgn, _, hΦk_π, hΦk_ht⟩ hfn_n hQ0n hp_s_n hQn hπ_d
            let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
            have hemb_n : IsClosedEmbedding Y_n :=
              (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
            have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
              simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
            have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm)
                ((chartAt ℂ q) q) v), N q⟫ = 0 := by
              intro q v
              have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
                  a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
                (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
                  (by simp)).hasFDerivAt.const_smul (a n)).fderiv
              rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
            obtain ⟨G_s, σ_s, _, hσ_s, hσ_lt_s, _, _⟩ := hmake_utg_sec n hgn (p_s n)
              ⟨emb w_T, ⟨w_T, hw_T_cb, rfl⟩, hp_s_n.trans_le (min_le_left _ _)⟩
            -- 1. `Q.parameter n z_t ∈ G_s.parameter '' ball 0 (r_u / 2)`!
            have hQz_in : Q.parameter n z_t ∈ G_s.parameter '' ball (0 : normalReferencePlane (N (p_s n))) (r_u / 2) := by
              refine connected_image_subset_utg G_s hemb_n.isEmbedding hreg_n (hN_unit (p_s n))
                (half_pos hru_pos) (by linarith) (convex_ball (0 : ℂ) ρ_Q).isPreconnected
                ((hQcont n).mono (ball_subset_closedBall.trans hρQ_cl)) (mem_ball_self hρQ_pos)
                ⟨0, mem_ball_self (half_pos hru_pos), by rw [G_s.center, hQ0n]⟩ (fun z hz => ?_) z_t hz_t_ball
              have hd1 : dist (coordinateToEuclidean (Y_n (Q.parameter n z))) (coordinateToEuclidean (Q.position z)) < r_u / 16 := by
                have hd := hQn z (ball_subset_closedBall hz)
                rw [dist_eq_norm] at hd ⊢
                have hsq : ‖coordinateToEuclidean (Q.position z - Y_n (Q.parameter n z))‖ ≤
                    2 * ‖Q.position z - Y_n (Q.parameter n z)‖ := by
                  have h3 : ‖coordinateToEuclidean (Q.position z - Y_n (Q.parameter n z))‖ ^ 2 ≤
                      3 * ‖Q.position z - Y_n (Q.parameter n z)‖ ^ 2 := by
                    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
                    simp only [dotProduct, Fin.sum_univ_three]
                    set v := Q.position z - Y_n (Q.parameter n z)
                    have c0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
                    have c1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
                    have c2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
                    have s0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c0 2
                    have s1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
                    have s2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
                    change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 3 * ‖v‖ ^ 2; linarith
                  apply le_of_sq_le_sq _ (by positivity); nlinarith [sq_nonneg ‖Q.position z - Y_n (Q.parameter n z)‖]
                rw [map_sub, norm_sub_rev] at hsq; linarith
              have hd2 : dist (coordinateToEuclidean (Q.position z)) (emb w_T) < r_u / 8 :=
                (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hz)).2.1
              have hd3 : dist (emb w_T) (coordinateToEuclidean (Y_n (p_s n))) < r_u / 8 := by
                rw [dist_comm]; simpa only [Y_n, map_smul] using hp_s_n.trans_le (min_le_right _ _)
              linarith [dist_triangle (coordinateToEuclidean (Y_n (Q.parameter n z)))
                (coordinateToEuclidean (Q.position z)) (emb w_T),
                dist_triangle (coordinateToEuclidean (Y_n (Q.parameter n z)))
                (emb w_T) (coordinateToEuclidean (Y_n (p_s n)))]
            -- 2. `γ_n n t ∈ G_s.parameter '' ball 0 (r_u / 2)`!
            have hγt_in : γ_n n t ∈ G_s.parameter '' ball (0 : normalReferencePlane (N (p_s n))) (r_u / 2) := by
              have hcnd_n : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 :=
                ⟨hgn, emb (w_node k (w_seq n)), ⟨w_node k (w_seq n), hw_node_cb k (Nat.le_of_succ_le hk_succ) _
                  (ball_subset_closedBall hfn_n.1), rfl⟩, by
                  rw [← map_smul, hdist_emb_of_proj _ _ (hΦk_π _ hfn_n.1)]; exact hΦk_ht _ hfn_n.1⟩
              let q_n := Φ_k n (w_seq n)
              let hdata_q := hmake_utg_sec n hcnd_n.1 q_n hcnd_n.2
              let G_q := hdata_q.choose
              let σ_q := hdata_q.choose_spec.choose
              let sec_q := hdata_q.choose_spec.choose_spec.choose
              obtain ⟨hσ_q, hσ_lt_q, _, hsec_q⟩ := hdata_q.choose_spec.choose_spec.choose_spec
              have hγ_eq (u : ℝ) : γ_n n u = G_q.complexParameter (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) := by
                dsimp only [γ_n]; split_ifs; rfl
              have hu_in (u : ℝ) (hu : u ∈ Icc T_s t) :
                  u • v_T (step_vec (w_seq n)) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
                have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hT_s_Icc.1.trans hu.1, hu.2.trans ht_Icc.2⟩
                rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu01.1, hv_T_norm]
                have : u * ‖step_vec (w_seq n)‖ ≤ 1 * ‖step_vec (w_seq n)‖ := mul_le_mul_of_nonneg_right hu01.2 (norm_nonneg _)
                linarith [hstep_norm _ (ball_subset_closedBall hfn_n.1)]
              have hγ_cont : ContinuousOn (γ_n n) (Icc T_s t) := by
                intro u hu
                have hsec_at : ContinuousAt sec_q (u • v_T (step_vec (w_seq n))) := (hsec_q _ (hu_in u hu)).2.2.1.continuousAt
                have hG_at : ContinuousAt (G_q.complexParameter (hN_unit q_n)) (sec_q (u • v_T (step_vec (w_seq n)))) :=
                  (G_q.continuous.comp (normalReferencePlaneCoordinates (hN_unit q_n)).continuous.continuousOn
                    (fun z hz => (normalReferencePlaneCoordinates_ball (hN_unit q_n)).mpr hz)).continuousAt
                    (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hsec_q _ (hu_in u hu)).1))
                have hlin : ContinuousAt (fun s : ℝ => s • v_T (step_vec (w_seq n))) u :=
                  continuousAt_id.smul continuousAt_const
                have hcomp : ContinuousAt (fun s => G_q.complexParameter (hN_unit q_n) (sec_q (s • v_T (step_vec (w_seq n))))) u :=
                  ContinuousAt.comp (f := fun s : ℝ => s • v_T (step_vec (w_seq n))) (hG_at.comp hsec_at) hlin
                exact (hcomp.congr (Filter.Eventually.of_forall fun s => (hγ_eq s).symm)).continuousWithinAt
              refine connected_image_subset_utg G_s hemb_n.isEmbedding hreg_n (hN_unit (p_s n))
                (half_pos hru_pos) (by linarith) isPreconnected_Icc hγ_cont
                (left_mem_Icc.mpr ht.1) ⟨0, mem_ball_self (half_pos hru_pos), G_s.center⟩ (fun u hu => ?_)
                t (right_mem_Icc.mpr ht.1)
              obtain ⟨hsb_u, hsp_u, _, _⟩ := hsec_q _ (hu_in u hu)
              obtain ⟨hsb_T, hsp_T, _, _⟩ := hsec_q _ (hu_in T_s (left_mem_Icc.mpr ht.1))
              have hd := utg_dist_le_two_proj G_q (hN_unit q_n) hemb_n.isEmbedding hreg_n hperp_n
                hB_pos.le hnT_unit hσ_q (by linarith [hσ_lt_q, h4Bru])
                (ball_subset_ball (by linarith) hsb_u) (ball_subset_ball (by linarith) hsb_T)
              dsimp only at hd
              have hp_diff : ((normalReferencePlane nT).orthogonalProjectionOnto
                  (G_q.complexPosition (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) -
                   G_q.complexPosition (hN_unit q_n) (sec_q (T_s • v_T (step_vec (w_seq n))))) : E3) =
                  ((u - T_s) • v_T (step_vec (w_seq n)) : E3) := by
                have h1 : G_q.complexPosition (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) -
                    G_q.complexPosition (hN_unit q_n) (sec_q (T_s • v_T (step_vec (w_seq n)))) =
                    (G_q.complexPosition (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) - G_q.complexPosition (hN_unit q_n) 0) -
                    (G_q.complexPosition (hN_unit q_n) (sec_q (T_s • v_T (step_vec (w_seq n)))) - G_q.complexPosition (hN_unit q_n) 0) := by abel
                rw [h1, map_sub, hsp_u, hsp_T, ← sub_smul]; rfl
              rw [hp_diff] at hd
              have hnu : ‖((u - T_s) • v_T (step_vec (w_seq n)) : E3)‖ < r_u / 80 := by
                change ‖(u - T_s) • v_T (step_vec (w_seq n))‖ < r_u / 80
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1), hv_T_norm]
                have hle1 : u - T_s ≤ 1 := by linarith [hu.2, ht_Icc.2, hT_s_Icc.1]
                have : (u - T_s) * ‖step_vec (w_seq n)‖ ≤ 1 * ‖step_vec (w_seq n)‖ :=
                  mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
                linarith [hstep_norm _ (ball_subset_closedBall hfn_n.1)]
              have hd' : dist (coordinateToEuclidean (Y_n (γ_n n u))) (coordinateToEuclidean (Y_n (p_s n))) ≤
                  2 * ‖((u - T_s) • v_T (step_vec (w_seq n)) : E3)‖ := by
                rw [dist_eq_norm, show p_s n = γ_n n T_s from rfl, hγ_eq u, hγ_eq T_s]; exact hd
              linarith
            -- 3. Apply `utg_dist_le_two_proj` on `G_s` to `γ_n n t` and `Q.parameter n z_t`!
            obtain ⟨u₁, hu₁, hgu₁⟩ := hγt_in
            obtain ⟨u₂, hu₂, hgu₂⟩ := hQz_in
            let z₁ : ℂ := (normalReferencePlaneCoordinates (hN_unit (p_s n))).symm u₁
            let z₂ : ℂ := (normalReferencePlaneCoordinates (hN_unit (p_s n))).symm u₂
            have hz₁_b : z₁ ∈ ball (0 : ℂ) r_u := by
              rw [← normalReferencePlaneCoordinates_ball (hN_unit (p_s n))]
              simpa [z₁] using ball_subset_ball (by linarith) hu₁
            have hz₂_b : z₂ ∈ ball (0 : ℂ) r_u := by
              rw [← normalReferencePlaneCoordinates_ball (hN_unit (p_s n))]
              simpa [z₂] using ball_subset_ball (by linarith) hu₂
            have hd := utg_dist_le_two_proj G_s (hN_unit (p_s n)) hemb_n.isEmbedding hreg_n hperp_n
              hB_pos.le hnT_unit hσ_s (by linarith [hσ_lt_s, h4Bru]) hz₁_b hz₂_b
            dsimp only at hd
            have h1 : G_s.complexPosition (hN_unit (p_s n)) z₁ = a n • coordinateToEuclidean (s.position (γ_n n t)) := by
              change coordinateToEuclidean (Y_n (G_s.parameter (normalReferencePlaneCoordinates (hN_unit (p_s n)) z₁))) = _
              simp [z₁, hgu₁, Y_n, map_smul]
            have h2 : G_s.complexPosition (hN_unit (p_s n)) z₂ =
                a n • coordinateToEuclidean (s.position (Q.parameter n z_t)) := by
              change coordinateToEuclidean (Y_n (G_s.parameter (normalReferencePlaneCoordinates (hN_unit (p_s n)) z₂))) = _
              simp [z₂, hgu₂, Y_n, map_smul]
            rw [h1, h2, ← dist_eq_norm] at hd
            have hpr : ‖((normalReferencePlane nT).orthogonalProjectionOnto
                (a n • coordinateToEuclidean (s.position (γ_n n t)) -
                 a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) : E3)‖ =
                ‖π_T (a n • s.position (γ_n n t)) - π_T (a n • s.position (Q.parameter n z_t))‖ := by
              have heq : (normalReferencePlane nT).orthogonalProjectionOnto
                  (a n • coordinateToEuclidean (s.position (γ_n n t)) -
                   a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) =
                  v_T (π_T (a n • s.position (γ_n n t)) - π_T (a n • s.position (Q.parameter n z_t))) := by
                rw [map_sub, ← map_smul, ← map_smul, hproj_eq_vT, hproj_eq_vT, map_sub]
              rw [heq]; exact hv_T_norm _
            rw [hpr] at hd
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hπ_d
            linarith
          have hQt_ht : Tendsto (fun n => T (a n • s.position (Q.parameter n z_t)) 2) (l : Filter ℕ) (𝓝 c) := by
            have h1 : Tendsto (fun n => T (a n • s.position (Q.parameter n z_t)) 2) (l : Filter ℕ)
                (𝓝 (T (Q.position z_t) 2)) :=
              ((continuous_apply 2).comp T.continuous).continuousAt.tendsto.comp
                (Q.values.tendsto_at (hρQ_cl (ball_subset_closedBall hz_t_ball)))
            rwa [hQ_flat z_t hz_t_ball] at h1
          have hfnt_zero : Tendsto (fun n => f_n n t) (l : Filter ℕ) (𝓝 0) := by
            rw [Metric.tendsto_nhds]; intro γ hγ
            filter_upwards [hdist_zero (γ / 2) (half_pos hγ),
              Metric.tendsto_nhds.mp hQt_ht (γ / 2) (half_pos hγ)] with n hdn hqn
            rw [Real.dist_eq, sub_zero]; dsimp only [f_n]
            have hdiff : |T (a n • s.position (γ_n n t)) 2 - T (a n • s.position (Q.parameter n z_t)) 2| ≤
                dist (a n • coordinateToEuclidean (s.position (γ_n n t)))
                  (a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) := by
              rw [dist_eq_norm, ← hinner_nT, ← hinner_nT, ← map_smul, ← map_smul, ← inner_sub_left]
              simpa [hnT_unit] using abs_real_inner_le_norm
                (coordinateToEuclidean (a n • s.position (γ_n n t)) -
                 coordinateToEuclidean (a n • s.position (Q.parameter n z_t))) nT
            rw [Real.dist_eq] at hqn
            have htri := abs_add_le (T (a n • s.position (γ_n n t)) 2 - T (a n • s.position (Q.parameter n z_t)) 2)
              (T (a n • s.position (Q.parameter n z_t)) 2 - c)
            rw [sub_add_sub_cancel] at htri
            linarith
          exact tendsto_nhds_unique (hf_tend t ht_Icc) hfnt_zero
        have hmem_bigger : T_s + ρ_t ∈ S_z := by
          refine ⟨⟨by linarith [hT_s_Icc.1, hρt_pos], hT_plus_le⟩, fun s hs => ?_⟩
          rcases le_or_gt s T_s with hle | hgt
          · exact hT_s_in_Sz.2 s ⟨hs.1, hle⟩
          · exact hzero_ext s ⟨hgt.le, hs.2⟩
        have hle_sup : T_s + ρ_t ≤ T_s := le_csSup hSz_bdd hmem_bigger
        linarith
      exact ⟨Φ_next, hreg_next, hconv_next⟩
  -- Specialize induction to `k = M_step`!
  obtain ⟨Φ_M, hΦM_reg, hΦM_conv⟩ := hind M_step (le_refl M_step)
  filter_upwards [hΦM_reg, hΦM_conv η hη_pos] with n ⟨hcont, hsm, hπ⟩ hht
  refine ⟨Φ_M n, fun w => T (a n • s.position (Φ_M n w)) 2, hcont, hsm, fun w hw => (hht w hw).le, fun w hw => ?_⟩
  have hwM : w_node M_step w = w := by
    simp only [w_node, Complex.real_smul]; rw [div_self hM_pos.ne']; push_cast; ring
  exact hT_eq_of_proj _ w ((hπ w hw).trans hwM)

private lemma isFlatBlowdownPlane_e3_neg
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e3 c) :
    IsFlatBlowdownPlane A e3 (-c) := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨htX, _, hlX, _⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hRX_inner (y : E3) : ⟪halfTurnX_E3 y, e3⟫ = -⟪y, e3⟫ := by
    rw [inner_e3_eq, inner_e3_eq]; simp [halfTurnX_E3, halfTurnX]
  refine ⟨e3_norm_eq_one, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hLX y]
    exact hflat.2.1 (by change ⟪halfTurnX_E3 y, e3⟫ = c; rw [hRX_inner]; linarith [show ⟪y, e3⟫ = -c from hy])
  · obtain ⟨y₀, hy₀, hy₀P⟩ := hflat.2.2.1
    exact ⟨halfTurnX_E3 y₀, ⟨(hLX y₀).mpr hy₀.1, mt (hSX y₀).mp hy₀.2⟩, by rw [hRX_inner, hy₀P]⟩
  · intro y hy hyP z hz v hv
    have hRy : halfTurnX_E3 y ∈ L \ S := ⟨(hLX y).mpr hy.1, mt (hSX y).mp hy.2⟩
    have hRyP : ⟪halfTurnX_E3 y, e3⟫ = c := by rw [hRX_inner, hyP, neg_neg]
    have hRz : halfTurnX_E3 z ∈ A.leaf (halfTurnX_E3 y) := by
      rw [← hlX y]; exact ⟨z, hz, rfl⟩
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hRv : halfTurnX_linEquiv v ∈ A.tangentPlane (halfTurnX_E3 z) := by
      rw [htX z hz_reg]; exact ⟨v, hv, rfl⟩
    have h0 := hflat.2.2.2 _ hRy hRyP _ hRz _ hRv
    rw [inner_e3_eq] at h0 ⊢
    simpa [halfTurnX_linEquiv, halfTurnX] using neg_eq_zero.mp h0

private lemma isFlatBlowdownPlane_e1_neg
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e1 c) :
    IsFlatBlowdownPlane A e1 (-c) := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨_, htZ, _, hlZ⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hRZ_inner (y : E3) : ⟪halfTurnZ_E3 y, e1⟫ = -⟪y, e1⟫ := by
    rw [inner_e1_eq, inner_e1_eq]; simp [halfTurnZ_E3, halfTurnZ]
  refine ⟨e1_norm_eq_one, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hLZ y]
    exact hflat.2.1 (by change ⟪halfTurnZ_E3 y, e1⟫ = c; rw [hRZ_inner]; linarith [show ⟪y, e1⟫ = -c from hy])
  · obtain ⟨y₀, hy₀, hy₀P⟩ := hflat.2.2.1
    exact ⟨halfTurnZ_E3 y₀, ⟨(hLZ y₀).mpr hy₀.1, mt (hSZ y₀).mp hy₀.2⟩, by rw [hRZ_inner, hy₀P]⟩
  · intro y hy hyP z hz v hv
    have hRz0 : halfTurnZ_E3 y ∈ L \ S := ⟨(hLZ y).mpr hy.1, mt (hSZ y).mp hy.2⟩
    have hRz0P : ⟪halfTurnZ_E3 y, e1⟫ = c := by rw [hRZ_inner, hyP, neg_neg]
    have hRz : halfTurnZ_E3 z ∈ A.leaf (halfTurnZ_E3 y) := by
      rw [← hlZ y]; exact ⟨z, hz, rfl⟩
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hRv : halfTurnZ_linEquiv v ∈ A.tangentPlane (halfTurnZ_E3 z) := by
      rw [htZ z hz_reg]; exact ⟨v, hv, rfl⟩
    have h0 := hflat.2.2.2 _ hRz0 hRz0P _ hRz _ hRv
    rw [inner_e1_eq] at h0 ⊢
    simpa [halfTurnZ_linEquiv, halfTurnZ] using neg_eq_zero.mp h0

/-- **Zero-plane regularity (horizontal case)**:
if arbitrarily small heights `c > 0` admit horizontal flat blowdown planes `IsFlatBlowdownPlane A e3 c`,
then `S ∩ {y : E3 | y 2 = 0} ⊆ {0}` (using Track A1 `OneSidedEmbeddedMinimalDiskEstimate` +
CM IV Cor. 0.4 `TwoNearSheetsCurvatureEstimate`). -/
theorem zero_plane_no_nonzero_singular_of_dense_horizontal_planes
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hdense : ∀ ε > 0, ∃ c ∈ Ioo (0 : ℝ) ε, IsFlatBlowdownPlane A e3 c) :
    S ∩ {y : E3 | y 2 = 0} ⊆ {0} := by
  rintro q ⟨hqS, hq0⟩
  rw [mem_singleton_iff]
  by_contra hq_ne
  obtain ⟨ε_OS, B_os, hε_pos, _, hB_pos, htwo_graphs⟩ :=
    dilated_surface_curvature_bound_of_two_ordered_graphs cm s
  let r₁ : ℝ := ‖q‖ / 30
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  obtain ⟨c, ⟨hc_pos, hc_lt⟩, hflat_pos⟩ := hdense (ε_OS * r₁ / 16) (by positivity)
  have hflat_neg : IsFlatBlowdownPlane A e3 (-c) :=
    isFlatBlowdownPlane_e3_neg s horizontal vertical A blowup regular hits outside hflat_pos
  have hS_pos : S ∩ {y : E3 | y 2 = c} = {coordinateToEuclidean ![0, 0, c]} :=
    horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc_pos.ne' hflat_pos
  have hS_neg : S ∩ {y : E3 | y 2 = -c} = {coordinateToEuclidean ![0, 0, -c]} :=
    horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside (neg_ne_zero.mpr hc_pos.ne') hflat_neg
  let T := ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)
  have hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v := fun _ _ => rfl
  let w₀ : ℂ := ⟨q 0, q 1⟩
  have hw₀_norm : ‖w₀‖ = ‖q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [w₀, dotProduct, Fin.sum_univ_three]
    change q 0 * q 0 + q 1 * q 1 = q 0 * q 0 + q 1 * q 1 + q 2 * q 2
    rw [hq0]; ring
  have hdisk_ne0 : ∀ w ∈ closedBall w₀ (12 * r₁), w ≠ 0 := by
    intro w hw hw0
    subst hw0
    have h1 : ‖w₀‖ ≤ 12 * r₁ := by simpa [mem_closedBall, dist_eq_norm] using hw
    rw [hw₀_norm] at h1; dsimp [r₁] at h1; linarith
  have hK_reg_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e3 c')
      (hSc : S ∩ {y : E3 | y 2 = c'} = {coordinateToEuclidean ![0, 0, c']}) :
      ∀ w ∈ closedBall w₀ (12 * r₁), coordinateToEuclidean (T.symm ![w.re, w.im, c']) ∈ L \ S := by
    intro w hw
    refine ⟨hfl.2.1 (by change ⟪coordinateToEuclidean (T.symm ![w.re, w.im, c']), e3⟫ = c'; rw [inner_e3_eq]; rfl), fun hS => ?_⟩
    have hmem : coordinateToEuclidean ![w.re, w.im, c'] ∈ S ∩ {y : E3 | y 2 = c'} := ⟨hS, rfl⟩
    rw [hSc, mem_singleton_iff] at hmem
    apply hdisk_ne0 w hw
    exact Complex.ext (congrArg (fun v : E3 => v 0) hmem) (congrArg (fun v : E3 => v 1) hmem)
  have hK_tan_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e3 c')
      (hSc : S ∩ {y : E3 | y 2 = c'} = {coordinateToEuclidean ![0, 0, c']}) :
      ∀ w ∈ closedBall w₀ (12 * r₁),
        ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c'])),
          ∀ v ∈ A.tangentPlane z, (T v) 2 = 0 := by
    intro w hw z hz v hv
    have h0 := hfl.2.2.2 _ (hK_reg_of c' hfl hSc w hw) (by rw [inner_e3_eq]; rfl) z hz v hv
    simpa [inner_e3_eq, T] using h0
  have hgr1 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ (-c) (12 * r₁) (c / 2) (by positivity) (half_pos hc_pos)
    (hK_reg_of (-c) hflat_neg hS_neg) (hK_tan_of (-c) hflat_neg hS_neg)
  have hgr2 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ c (12 * r₁) (c / 2) (by positivity) (half_pos hc_pos)
    (hK_reg_of c hflat_pos hS_pos) (hK_tan_of c hflat_pos hS_pos)
  have hfar_ev : ∀ᶠ n in atTop, a n * B_os + 12 * r₁ ≤ ‖q‖ := by
    have h1 : 0 < (‖q‖ - 12 * r₁) / B_os := by apply div_pos _ hB_pos; dsimp [r₁]; linarith
    filter_upwards [shrinks.eventually (eventually_lt_nhds h1)] with n hn
    have := (lt_div_iff₀ hB_pos).mp hn; linarith
  have hfar_l : ∀ᶠ n in (l : Filter ℕ), a n * B_os + 12 * r₁ ≤ ‖q‖ := hfiner hfar_ev
  have hbl_ev : ∀ᶠ n in (l : Filter ℕ), ∃ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∈ ball q (ε_OS * r₁ / 4) ∧
      1 / r₁ < surfaceCurvatureScale (fun w => a n • s.position w) p :=
    hfiner (blowup q hqS (ball q (ε_OS * r₁ / 4)) (ball_mem_nhds q (by positivity)) (1 / r₁))
  obtain ⟨n, ⟨Φ₁, g₁, hΦ₁c, hg₁s, hg₁b, hg₁on⟩, ⟨Φ₂, g₂, hΦ₂c, hg₂s, hg₂b, hg₂on⟩, hfar_n, ⟨p_hi, hp_ball, hp_curv⟩⟩ :=
    (hgr1.and (hgr2.and (hfar_l.and hbl_ev))).exists
  have hπq : spatialGraphProjection 0 1 (T (WithLp.ofLp q)) = w₀ := by
    apply Complex.ext <;> simp [T, w₀, spatialGraphProjection]
  have hzq : (T (WithLp.ofLp q)) 2 = 0 := hq0
  have hle := htwo_graphs (a n) r₁ (A.positive n) hr₁_pos q hfar_n T hT_orth Φ₁ Φ₂ g₁ g₂
    (by dsimp only; rwa [hπq]) (by dsimp only; rwa [hπq]) (by dsimp only; rwa [hπq]) (by dsimp only; rwa [hπq])
    (fun w hw => by
      dsimp only at hw; rw [hπq] at hw
      have h1 := (abs_le.mp (hg₁b w hw)).2
      have h2 := (abs_le.mp (hg₂b w hw)).1
      linarith)
    (fun w hw => by
      dsimp only at hw ⊢; rw [hπq] at hw; rw [hzq, sub_zero]
      have h1 := abs_le.mp (hg₁b w hw)
      have h2 := abs_le.mp (hg₂b w hw)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    (fun w hw => by dsimp only at hw; rw [hπq] at hw; exact ⟨hg₁on w hw, hg₂on w hw⟩)
    p_hi (mem_ball.mp hp_ball)
  exact hp_curv.not_ge hle

/-- **Zero-plane regularity (`x₁` case)**:
if arbitrarily small offsets `c > 0` admit `x₁`-flat blowdown planes `IsFlatBlowdownPlane A e1 c`,
then `S ∩ {y : E3 | y 0 = 0} ⊆ {0}`. -/
theorem x1_zero_plane_no_nonzero_singular_of_dense_x1_planes
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hdense : ∀ ε > 0, ∃ c ∈ Ioo (0 : ℝ) ε, IsFlatBlowdownPlane A e1 c) :
    S ∩ {y : E3 | y 0 = 0} ⊆ {0} := by
  rintro q ⟨hqS, hq0⟩
  rw [mem_singleton_iff]
  by_contra hq_ne
  obtain ⟨ε_OS, B_os, hε_pos, _, hB_pos, htwo_graphs⟩ :=
    dilated_surface_curvature_bound_of_two_ordered_graphs cm s
  let r₁ : ℝ := ‖q‖ / 30
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  obtain ⟨c, ⟨hc_pos, hc_lt⟩, hflat_pos⟩ := hdense (ε_OS * r₁ / 16) (by positivity)
  have hflat_neg : IsFlatBlowdownPlane A e1 (-c) :=
    isFlatBlowdownPlane_e1_neg s horizontal vertical A blowup regular hits outside hflat_pos
  have hS_pos : S ∩ {y : E3 | y 0 = c} = {coordinateToEuclidean ![c, 0, 0]} :=
    x1_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc_pos.ne' hflat_pos
  have hS_neg : S ∩ {y : E3 | y 0 = -c} = {coordinateToEuclidean ![-c, 0, 0]} :=
    x1_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside (neg_ne_zero.mpr hc_pos.ne') hflat_neg
  -- Orthogonal involution `T : (x₀, x₁, x₂) ↦ (x₂, x₁, x₀)` swapping `0 ↔ 2`!
  let swap02_lin : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![v 2, v 1, v 0]
      invFun := fun v => ![v 2, v 1, v 0]
      map_add' := fun u v => by ext j; fin_cases j <;> simp
      map_smul' := fun r v => by ext j; fin_cases j <;> simp
      left_inv := fun v => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp }
  let T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := swap02_lin.toContinuousLinearEquiv
  have hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v := fun u v => by
    simp only [T, swap02_lin, dotProduct, Fin.sum_univ_three]
    change u 2 * v 2 + u 1 * v 1 + u 0 * v 0 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hT_symm_vec (a₀ a₁ a₂ : ℝ) : T.symm ![a₀, a₁, a₂] = ![a₂, a₁, a₀] := by
    ext j; fin_cases j <;> rfl
  let w₀ : ℂ := ⟨q 2, q 1⟩
  have hw₀_norm : ‖w₀‖ = ‖q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [w₀, dotProduct, Fin.sum_univ_three]
    change q 2 * q 2 + q 1 * q 1 = q 0 * q 0 + q 1 * q 1 + q 2 * q 2
    rw [hq0]; ring
  have hdisk_ne0 : ∀ w ∈ closedBall w₀ (12 * r₁), w ≠ 0 := by
    intro w hw hw0
    subst hw0
    have h1 : ‖w₀‖ ≤ 12 * r₁ := by simpa [mem_closedBall, dist_eq_norm] using hw
    rw [hw₀_norm] at h1; dsimp [r₁] at h1; linarith
  have hK_reg_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e1 c')
      (hSc : S ∩ {y : E3 | y 0 = c'} = {coordinateToEuclidean ![c', 0, 0]}) :
      ∀ w ∈ closedBall w₀ (12 * r₁), coordinateToEuclidean (T.symm ![w.re, w.im, c']) ∈ L \ S := by
    intro w hw
    rw [hT_symm_vec]
    refine ⟨hfl.2.1 (by change ⟪coordinateToEuclidean ![c', w.im, w.re], e1⟫ = c'; rw [inner_e1_eq]; rfl), fun hS => ?_⟩
    have hmem : coordinateToEuclidean ![c', w.im, w.re] ∈ S ∩ {y : E3 | y 0 = c'} := ⟨hS, rfl⟩
    rw [hSc, mem_singleton_iff] at hmem
    apply hdisk_ne0 w hw
    exact Complex.ext (congrArg (fun v : E3 => v 2) hmem) (congrArg (fun v : E3 => v 1) hmem)
  have hK_tan_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e1 c')
      (hSc : S ∩ {y : E3 | y 0 = c'} = {coordinateToEuclidean ![c', 0, 0]}) :
      ∀ w ∈ closedBall w₀ (12 * r₁),
        ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c'])),
          ∀ v ∈ A.tangentPlane z, (T v) 2 = 0 := by
    intro w hw z hz v hv
    have h0 := hfl.2.2.2 _ (hK_reg_of c' hfl hSc w hw) (by rw [hT_symm_vec, inner_e1_eq]; rfl) z hz v hv
    simpa [inner_e1_eq, T, swap02_lin] using h0
  have hgr1 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ (-c) (12 * r₁) (c / 2) (by positivity) (half_pos hc_pos)
    (hK_reg_of (-c) hflat_neg hS_neg) (hK_tan_of (-c) hflat_neg hS_neg)
  have hgr2 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ c (12 * r₁) (c / 2) (by positivity) (half_pos hc_pos)
    (hK_reg_of c hflat_pos hS_pos) (hK_tan_of c hflat_pos hS_pos)
  have hfar_ev : ∀ᶠ n in atTop, a n * B_os + 12 * r₁ ≤ ‖q‖ := by
    have h1 : 0 < (‖q‖ - 12 * r₁) / B_os := by apply div_pos _ hB_pos; dsimp [r₁]; linarith
    filter_upwards [shrinks.eventually (eventually_lt_nhds h1)] with n hn
    have := (lt_div_iff₀ hB_pos).mp hn; linarith
  have hfar_l : ∀ᶠ n in (l : Filter ℕ), a n * B_os + 12 * r₁ ≤ ‖q‖ := hfiner hfar_ev
  have hbl_ev : ∀ᶠ n in (l : Filter ℕ), ∃ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∈ ball q (ε_OS * r₁ / 4) ∧
      1 / r₁ < surfaceCurvatureScale (fun w => a n • s.position w) p :=
    hfiner (blowup q hqS (ball q (ε_OS * r₁ / 4)) (ball_mem_nhds q (by positivity)) (1 / r₁))
  obtain ⟨n, ⟨Φ₁, g₁, hΦ₁c, hg₁s, hg₁b, hg₁on⟩, ⟨Φ₂, g₂, hΦ₂c, hg₂s, hg₂b, hg₂on⟩, hfar_n, ⟨p_hi, hp_ball, hp_curv⟩⟩ :=
    (hgr1.and (hgr2.and (hfar_l.and hbl_ev))).exists
  have hπq : spatialGraphProjection 0 1 (T (WithLp.ofLp q)) = w₀ := by
    apply Complex.ext <;> simp [T, swap02_lin, w₀, spatialGraphProjection]
  have hzq : (T (WithLp.ofLp q)) 2 = 0 := hq0
  have hle := htwo_graphs (a n) r₁ (A.positive n) hr₁_pos q hfar_n T hT_orth Φ₁ Φ₂ g₁ g₂
    (by dsimp only; rwa [hπq]) (by dsimp only; rwa [hπq]) (by dsimp only; rwa [hπq]) (by dsimp only; rwa [hπq])
    (fun w hw => by
      dsimp only at hw; rw [hπq] at hw
      have h1 := (abs_le.mp (hg₁b w hw)).2
      have h2 := (abs_le.mp (hg₂b w hw)).1
      linarith)
    (fun w hw => by
      dsimp only at hw ⊢; rw [hπq] at hw; rw [hzq, sub_zero]
      have h1 := abs_le.mp (hg₁b w hw)
      have h2 := abs_le.mp (hg₂b w hw)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    (fun w hw => by dsimp only at hw; rw [hπq] at hw; exact ⟨hg₁on w hw, hg₂on w hw⟩)
    p_hi (mem_ball.mp hp_ball)
  exact hp_curv.not_ge hle

/-! ### Part 4: Complete Global Foliation Assembly (Horizontal & `x₁` Cases) -/

/-- **Complete Horizontal Foliation Assembly**:
for any normalized two-axis `PaperSurface` blowdown `(a, l, S, L, A)` whose regular leaves are
horizontal and relatively closed in `{y 2 = c} \ S`, AUTOMATICALLY:
1. `S = x3Axis` (NO prior uniqueness of singular points on any plane assumed!),
2. `L = Set.univ`, and
3. Every `x ∈ L \ x3Axis` satisfies `![1, 0, 0] ∈ A.tangentPlane x ∧ ![0, 1, 0] ∈ A.tangentPlane x`
   (matching `PaperVerticalProfileDichotomy.HasVerticalBlowdownLimit` and `HasCoordinateBlowdownCurvature 2`). -/
theorem paper_two_axis_horizontal_foliation_assembly
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hhoriz : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 2 = 0)
    (hclosed_leaf : ∀ x ∈ L \ S, ∃ F : Set E3, IsClosed F ∧
      A.leaf x = F ∩ ({y : E3 | ⟪y, e3⟫ = ⟪x, e3⟫} \ S)) :
    S = x3Axis ∧ L = Set.univ ∧
      ∀ x ∈ L, x ∉ x3Axis →
        x ∉ S ∧ (![1, 0, 0] : Fin 3 → ℝ) ∈ A.tangentPlane x ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ A.tangentPlane x := by
  obtain ⟨_, hx3L, _, _, _, _, _, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have hx3S : x3Axis ⊆ S :=
    two_axis_horizontal_foliation_forces_x3Axis_subset_S s vertical A hfiner regular outside hx3L hhoriz
  have hhorth : ∀ x ∈ L \ S, ∀ z ∈ A.leaf x, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, e3⟫ = 0 := by
    intro x hx z hz v hv
    rw [inner_e3_eq]; exact hhoriz z (A.leaf_subset_regular hx hz) v hv
  -- Step 1: Every `q ∈ S \ {0}` has an open punctured horizontal disk around `q` in `L \ S`!
  have hsing_disk : ∀ q ∈ S, q ≠ 0 →
      (∃ y_q ∈ L \ S, y_q 2 = q 2) ∧ ∃ ρ > 0, (ball q ρ ∩ {y : E3 | y 2 = q 2}) \ {q} ⊆ L \ S := by
    intro q hqS hq_ne
    obtain ⟨r₀, T_lim, u_ext, y_q, _, _, hr₀_pos, _, hT_orth, _, _, _, hu0, hu_sm_min, _, hyq_reg, hsub_leaf, _⟩ :=
      paper_singular_blowdown_smooth_extended_leaf cm s a shrinks hfiner A blowup regular hits outside hqS hq_ne
    let φ : ℂ → E3 := fun z => q + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
    have hφ_cont : ContinuousAt φ 0 :=
      continuousAt_const.add (coordinateToEuclidean.continuous.continuousAt.comp
        (T_lim.symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun j => by
          fin_cases j
          · exact Complex.continuous_re.continuousAt
          · exact Complex.continuous_im.continuousAt
          · exact (hu_sm_min 0 (mem_ball_self hr₀_pos)).1.continuousAt)))
    have hφ0 : φ 0 = q := by
      have h0v : (![(0 : ℂ).re, (0 : ℂ).im, u_ext 0] : Fin 3 → ℝ) = 0 := by
        ext j; fin_cases j <;> simp [hu0]
      dsimp only [φ]
      rw [h0v, map_zero, map_zero, add_zero]
    have hφ_plane_punct : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, (φ z) 2 = y_q 2 := fun z hz => by
      have hP := A.leaf_contained_in_plane_of_constant_normal y_q e3 (hhorth y_q hyq_reg) (φ z) (hsub_leaf z hz)
      simpa only [inner_e3_eq] using hP
    have hyq2 : y_q 2 = q 2 := by
      have hseq : Tendsto (fun m : ℕ => φ ((((r₀ / 2) / ((m : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 q) := by
        rw [← hφ0]
        refine hφ_cont.tendsto.comp ?_
        have h1 : Tendsto (fun m : ℕ => (r₀ / 2) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
          have h1' := (tendsto_const_nhds (x := r₀ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [div_eq_mul_inv] using h1'
        have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        simpa [Function.comp_def] using h2
      have h2_tend : Tendsto (fun m : ℕ => (φ ((((r₀ / 2) / ((m : ℝ) + 1)) : ℝ) : ℂ)) 2) atTop (𝓝 (q 2)) :=
        ((continuous_apply 2).comp surfaceCartesianEquiv.continuous).continuousAt.tendsto.comp hseq
      have hconst : ∀ m : ℕ, (φ ((((r₀ / 2) / ((m : ℝ) + 1)) : ℝ) : ℂ)) 2 = y_q 2 := fun m => by
        apply hφ_plane_punct
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          exact (div_le_self (by positivity) this).trans_lt (by linarith)
        · exact Complex.ofReal_ne_zero.mpr (div_ne_zero (half_pos hr₀_pos).ne' (by positivity))
      exact (tendsto_nhds_unique (tendsto_const_nhds.congr fun m => (hconst m).symm) h2_tend)
    have hφ_stay : ∀ z ∈ ball (0 : ℂ) r₀, (φ z) 2 = q 2 := fun z hz => by
      by_cases hz0 : z = 0
      · subst hz0; rw [hφ0]
      · exact (hφ_plane_punct z ⟨hz, hz0⟩).trans hyq2
    -- Horizontal projection `ψ z := ⟨(φ z) 0, (φ z) 1⟩` is a local diffeomorphism at `0`!
    let π : E3 →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap
    let ψ : ℂ → ℂ := π ∘ φ
    have hφ_sm : ContDiffAt ℝ ∞ φ 0 :=
      contDiffAt_const.add (coordinateToEuclidean.contDiff.contDiffAt.comp _
        (T_lim.symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun j => by
          fin_cases j
          · exact Complex.reCLM.contDiff.contDiffAt
          · exact Complex.imCLM.contDiff.contDiffAt
          · exact (hu_sm_min 0 (mem_ball_self hr₀_pos)).1)))
    have hψ_sm : ContDiffAt ℝ ∞ ψ 0 := π.contDiff.contDiffAt.comp 0 hφ_sm
    have hφ_inj : Injective (fderiv ℝ φ 0) := by
      let g_lin : ℂ → Fin 3 → ℝ := fun z => ![z.re, z.im, u_ext z]
      have hg_sm : ContDiffAt ℝ ∞ g_lin 0 := contDiffAt_pi.mpr fun j => by
        fin_cases j
        · exact Complex.reCLM.contDiff.contDiffAt
        · exact Complex.imCLM.contDiff.contDiffAt
        · exact (hu_sm_min 0 (mem_ball_self hr₀_pos)).1
      have hfd : fderiv ℝ φ 0 = (coordinateToEuclidean.toContinuousLinearMap.comp T_lim.symm.toContinuousLinearMap).comp
          (fderiv ℝ g_lin 0) := by
        have h1 := ((coordinateToEuclidean.hasFDerivAt.comp _ T_lim.symm.hasFDerivAt).comp 0
          (hg_sm.differentiableAt (by simp)).hasFDerivAt).const_add q
        exact h1.fderiv
      rw [hfd]
      intro v₁ v₂ hv
      have hgv : fderiv ℝ g_lin 0 v₁ = fderiv ℝ g_lin 0 v₂ :=
        T_lim.symm.injective (surfaceCartesianEquiv.symm.injective hv)
      have h0 : (fderiv ℝ g_lin 0 v₁) 0 = (fderiv ℝ g_lin 0 v₂) 0 := congrFun hgv 0
      have h1 : (fderiv ℝ g_lin 0 v₁) 1 = (fderiv ℝ g_lin 0 v₂) 1 := congrFun hgv 1
      have hre (v : ℂ) : (fderiv ℝ g_lin 0 v) 0 = v.re := by
        have hp := (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt.comp 0
          (hg_sm.differentiableAt (by simp)).hasFDerivAt
        have hpi : ((ContinuousLinearMap.proj (R := ℝ) 0) ∘ g_lin) = Complex.reCLM := rfl
        rw [hpi] at hp; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hp.unique Complex.reCLM.hasFDerivAt)
      have him (v : ℂ) : (fderiv ℝ g_lin 0 v) 1 = v.im := by
        have hp := (ContinuousLinearMap.proj (R := ℝ) 1).hasFDerivAt.comp 0
          (hg_sm.differentiableAt (by simp)).hasFDerivAt
        have hpi : ((ContinuousLinearMap.proj (R := ℝ) 1) ∘ g_lin) = Complex.imCLM := rfl
        rw [hpi] at hp; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hp.unique Complex.imCLM.hasFDerivAt)
      rw [hre, hre] at h0; rw [him, him] at h1
      exact Complex.ext h0 h1
    have hφ2_zero (v : ℂ) : (fderiv ℝ φ 0 v) 2 = 0 := by
      let p2 : E3 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) 2).comp surfaceCartesianEquiv.toContinuousLinearMap
      have hconst : p2 ∘ φ =ᶠ[𝓝 (0 : ℂ)] fun _ => q 2 :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)) hφ_stay
      have h1 := (p2.hasFDerivAt.comp 0 (hφ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hconst.symm
      have h0 := h1.unique (hasFDerivAt_const (q 2) (0 : ℂ))
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h0
    have hψ_inj : Injective (fderiv ℝ ψ 0) := by
      have hfd : fderiv ℝ ψ 0 = π.comp (fderiv ℝ φ 0) :=
        (π.hasFDerivAt.comp 0 (hφ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hfd]; intro v₁ v₂ hv
      apply hφ_inj
      apply PiLp.ext; intro j; fin_cases j
      · exact congrArg Complex.re hv
      · exact congrArg Complex.im hv
      · change (fderiv ℝ φ 0 v₁) 2 = (fderiv ℝ φ 0 v₂) 2; rw [hφ2_zero, hφ2_zero]
    have hψ_bij : Bijective (fderiv ℝ ψ 0) :=
      ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ 0).toLinearMap) hψ_inj⟩
    let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ 0).toLinearMap hψ_bij).toContinuousLinearEquiv
    have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap 0 := hψ_sm.hasStrictFDerivAt (by simp)
    have himg : ψ '' ball (0 : ℂ) r₀ ∈ 𝓝 (π q) := by
      rw [← hφ0]; change ψ '' ball (0 : ℂ) r₀ ∈ 𝓝 (ψ 0)
      rw [← hStrict.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp himg
    refine ⟨⟨y_q, hyq_reg, hyq2⟩, ρ, hρ_pos, fun y ⟨⟨hyb, hy2⟩, hy_ne⟩ => ?_⟩
    have hπy : π y ∈ ball (π q) ρ := by
      rw [mem_ball, dist_eq_norm, ← map_sub]
      have hle : ‖π (y - q)‖ ≤ dist y q := by
        have hsq : ‖π (y - q)‖ ^ 2 ≤ dist y q ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dist_eq_norm,
            ← real_inner_self_eq_norm_sq, inner_eq_dot]
          simp only [π, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
          change (y - q) 0 * (y - q) 0 + (y - q) 1 * (y - q) 1 ≤
            (y - q) 0 * (y - q) 0 + (y - q) 1 * (y - q) 1 + (y - q) 2 * (y - q) 2
          nlinarith [sq_nonneg ((y - q) 2)]
        exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp hsq
      exact hle.trans_lt (mem_ball.mp hyb)
    obtain ⟨z, hz_ball, hz_eq⟩ := hρ_sub hπy
    have hφz_eq_y : φ z = y := by
      apply PiLp.ext; intro j; fin_cases j
      · exact congrArg Complex.re hz_eq
      · exact congrArg Complex.im hz_eq
      · exact (hφ_stay z hz_ball).trans hy2.symm
    have hz_ne : z ≠ 0 := by intro hz0; subst hz0; exact hy_ne (hφz_eq_y.symm.trans hφ0)
    rw [← hφz_eq_y]
    exact A.leaf_subset_regular hyq_reg (hsub_leaf z ⟨hz_ball, hz_ne⟩)
  -- Step 2: Therefore EVERY `c ≠ 0` has `IsFlatBlowdownPlane A e3 c`!
  have hflat_all : ∀ c : ℝ, c ≠ 0 → IsFlatBlowdownPlane A e3 c := by
    intro c hc
    have hxcS : coordinateToEuclidean ![0, 0, c] ∈ S := hx3S ⟨c, rfl⟩
    have hxc_ne : coordinateToEuclidean ![0, 0, c] ≠ 0 := fun h0 => hc (congrArg (fun v : E3 => v 2) h0)
    obtain ⟨⟨y_c, hyc_reg, hyc2⟩, _⟩ := hsing_disk _ hxcS hxc_ne
    have hSc_count : (S ∩ {y : E3 | ⟪y, e3⟫ = c}).Countable := by
      refine countable_of_isolated_E3 ?_
      rintro q ⟨hqS, hqP⟩
      have hq2 : q 2 = c := by simpa [inner_e3_eq] using hqP
      have hq_ne : q ≠ 0 := fun h0 => hc (by subst h0; exact hq2.symm)
      obtain ⟨_, ρ, hρ_pos, hρ_sub⟩ := hsing_disk q hqS hq_ne
      refine ⟨ρ, hρ_pos, ?_⟩
      ext w; constructor
      · rintro ⟨⟨hwS, hwP⟩, hwb⟩
        by_contra hne
        have hw2 : w 2 = q 2 := (by simpa [inner_e3_eq] using hwP : w 2 = c).trans hq2.symm
        exact (hρ_sub ⟨⟨hwb, hw2⟩, hne⟩).2 hwS
      · rintro rfl; exact ⟨⟨hqS, hqP⟩, mem_ball_self hρ_pos⟩
    have hP_conn : IsPreconnected ({y : E3 | ⟪y, e3⟫ = ⟪y_c, e3⟫} \ S) := by
      have hS_cnt : (S ∩ {y : E3 | ⟪y, e3⟫ = ⟪y_c, e3⟫}).Countable := by
        rwa [inner_e3_eq, hyc2]
      exact (isPathConnected_plane_sdiff_countable e3_norm_eq_one hS_cnt).isConnected.isPreconnected
    have hleaf_eq := A.leaf_eq_plane_sdiff_singular_of_closed hyc_reg e3_norm_eq_one (hhorth y_c hyc_reg)
      hP_conn (hclosed_leaf y_c hyc_reg)
    have hPc_sub_L : {y : E3 | ⟪y, e3⟫ = c} ⊆ L := by
      have hsub_reg : {y : E3 | ⟪y, e3⟫ = c} \ S ⊆ L := by
        intro y hy
        have hy' : y ∈ {y : E3 | ⟪y, e3⟫ = ⟪y_c, e3⟫} \ S := by rwa [inner_e3_eq, hyc2]
        exact (A.leaf_subset_regular hyc_reg (hleaf_eq ▸ hy')).1
      have hdense_P : {y : E3 | ⟪y, e3⟫ = c} ⊆ closure ({y : E3 | ⟪y, e3⟫ = c} \ S) := by
        intro y hyP
        rw [Metric.mem_closure_iff]; intro ε hε
        let ray : ℝ → E3 := fun t => y + t • e1
        have hray_inj : Injective ray := fun t₁ t₂ h => by
          have := congrArg (fun u : E3 => u 0) h; change y 0 + t₁ * 1 = y 0 + t₂ * 1 at this; linarith
        have hray_P (t : ℝ) : ⟪ray t, e3⟫ = c := by
          rw [inner_e3_eq]; change y 2 + t * 0 = c; rw [mul_zero, add_zero]; simpa [inner_e3_eq] using hyP
        have hpre_cnt : (ray ⁻¹' S).Countable :=
          (hSc_count.preimage hray_inj).mono (fun t ht => show ray t ∈ S ∩ {y : E3 | ⟪y, e3⟫ = c} from ⟨ht, hray_P t⟩)
        have hIoo_unc : ¬ (Ioo (0 : ℝ) ε).Countable := by
          intro hc'; obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp hc'
          have hle : Cardinal.mk (Ioo (0 : ℝ) ε) ≤ Cardinal.aleph0 :=
            (Cardinal.mk_le_of_injective hf).trans_eq Cardinal.mk_nat
          rw [Cardinal.mk_Ioo_real hε] at hle
          exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
        have hne : (Ioo (0 : ℝ) ε \ ray ⁻¹' S).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hIoo_unc (hpre_cnt.mono hemp)
        obtain ⟨t, ht_Ioo, ht_notS⟩ := hne
        refine ⟨ray t, ⟨hray_P t, ht_notS⟩, ?_⟩
        rw [dist_comm, dist_eq_norm, show ray t - y = t • e1 by simp [ray], norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_Ioo.1, e1_norm_eq_one, mul_one]; exact ht_Ioo.2
      exact hdense_P.trans (closure_minimal hsub_reg A.closedL)
    exact ⟨e3_norm_eq_one, hPc_sub_L, ⟨y_c, hyc_reg, by rw [inner_e3_eq]; exact hyc2⟩,
      fun y hy _ z hz v hv => hhorth y hy z hz v hv⟩
  -- Step 3: Unique singular point per horizontal plane for ALL `t ∈ ℝ` (Parts 2 & 3)!
  have huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 2 = t → y 2 = t → x = y := by
    intro t x hxS y hyS hx2 hy2
    by_cases ht : t = 0
    · subst ht
      have h0sub := zero_plane_no_nonzero_singular_of_dense_horizontal_planes cm cm2 s horizontal vertical
        hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
        (fun ε hε => ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, hflat_all (ε / 2) (half_pos hε).ne'⟩)
      have hx0 : x = 0 := mem_singleton_iff.mp (h0sub ⟨hxS, hx2⟩)
      have hy0 : y = 0 := mem_singleton_iff.mp (h0sub ⟨hyS, hy2⟩)
      exact hx0.trans hy0.symm
    · have hSc := horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside ht (hflat_all t ht)
      have hx_eq : x = coordinateToEuclidean ![0, 0, t] := mem_singleton_iff.mp (hSc ▸ ⟨hxS, hx2⟩)
      have hy_eq : y = coordinateToEuclidean ![0, 0, t] := mem_singleton_iff.mp (hSc ▸ ⟨hyS, hy2⟩)
      exact hx_eq.trans hy_eq.symm
  -- Step 4: Conclude `S = x3Axis`, `L = univ`, and horizontal tangent basis!
  have hS_eq : S = x3Axis :=
    (two_axis_horizontal_foliation_complete_rigidity s horizontal vertical A hfiner blowup regular hits outside
      hhoriz huniq hclosed_leaf).1
  have hL_univ : L = Set.univ := by
    ext y; refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases hy2 : y 2 = 0
    · rw [← A.closedL.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      refine ⟨y + (ε / 2) • e3, (hflat_all (ε / 2) (half_pos hε).ne').2.1 ?_, ?_⟩
      · change ⟪y + (ε / 2) • e3, e3⟫ = ε / 2
        rw [inner_e3_eq]; change y 2 + (ε / 2) * 1 = ε / 2; rw [hy2, zero_add, mul_one]
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε),
          e3_norm_eq_one, mul_one]; exact half_lt_self hε
    · exact (hflat_all (y 2) hy2).2.1 (by change ⟪y, e3⟫ = y 2; rw [inner_e3_eq])
  refine ⟨hS_eq, hL_univ, fun x hxL hx_not => ?_⟩
  have hx_reg : x ∈ L \ S := ⟨hxL, hS_eq ▸ hx_not⟩
  -- Prove `![1, 0, 0] ∈ A.tangentPlane x` and `![0, 1, 0] ∈ A.tangentPlane x` via normal identification!
  let P := A.patches x hx_reg
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  let n_x : E3 := euclideanUnitChartNormal P.position 0
  have hD_inj : Injective (coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ P.position 0)) :=
    surfaceCartesianEquiv.symm.injective.comp (P.regular 0 h0b)
  have hnx_unit : ‖n_x‖ = 1 := euclideanUnitChartNormal_unit (P.regular 0 h0b)
  have hnx_perp : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ P.position 0 v), n_x⟫ = 0 := fun v => by
    have hmem : fderiv ℝ P.position 0 v ∈ A.tangentPlane x := by
      rw [← A.tangentPlane_eq_of_patch hx_reg P h0b P.center]; exact ⟨v, rfl⟩
    have hproj := (A.mem_tangentPlane_iff_normalProjection_zero hx_reg _).mp hmem
    unfold BlowdownRegularAtlas.normalProjection at hproj
    simp only [hx_reg, ↓reduceDIte, unorientedNormalProj_apply] at hproj
    have hne : n_x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnx_unit; norm_num at hnx_unit
    rw [real_inner_comm]; exact (smul_eq_zero.mp hproj).resolve_right hne
  have he3_perp : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ P.position 0 v), e3⟫ = 0 := fun v => by
    have hmem : fderiv ℝ P.position 0 v ∈ A.tangentPlane x := by
      rw [← A.tangentPlane_eq_of_patch hx_reg P h0b P.center]; exact ⟨v, rfl⟩
    rw [inner_e3_eq]; exact hhoriz x hx_reg _ hmem
  have hnx_pm : n_x = e3 ∨ n_x = -e3 :=
    regular_plane_unit_normal_choices hD_inj e3_norm_eq_one hnx_unit he3_perp hnx_perp
  refine ⟨hx_reg.2, ?_, ?_⟩
  · rw [A.mem_tangentPlane_iff_normalProjection_zero hx_reg]
    unfold BlowdownRegularAtlas.normalProjection
    simp only [hx_reg, ↓reduceDIte, unorientedNormalProj_apply]
    have h0 : ⟪n_x, coordinateToEuclidean ![1, 0, 0]⟫ = 0 := by
      rcases hnx_pm with h | h <;> rw [h]
      · rw [real_inner_comm, inner_e3_eq]; rfl
      · rw [inner_neg_left, real_inner_comm, inner_e3_eq]; norm_num
    rw [h0, zero_smul]
  · rw [A.mem_tangentPlane_iff_normalProjection_zero hx_reg]
    unfold BlowdownRegularAtlas.normalProjection
    simp only [hx_reg, ↓reduceDIte, unorientedNormalProj_apply]
    have h0 : ⟪n_x, coordinateToEuclidean ![0, 1, 0]⟫ = 0 := by
      rcases hnx_pm with h | h <;> rw [h]
      · rw [real_inner_comm, inner_e3_eq]; rfl
      · rw [inner_neg_left, real_inner_comm, inner_e3_eq]; norm_num
    rw [h0, zero_smul]

/-- **Complete `x₁`-Foliation Assembly**:
symmetric to `paper_two_axis_horizontal_foliation_assembly`, proving `S = x1Axis ∧ L = Set.univ`
(matching `HasCoordinateBlowdownCurvature s a 0`) whenever regular leaves are `e₁⊥`-flat and
relatively closed in `{y 0 = c} \ S`. -/
theorem paper_two_axis_x1_foliation_assembly
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hperp1 : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 0 = 0)
    (hclosed_leaf : ∀ x ∈ L \ S, ∃ F : Set E3, IsClosed F ∧
      A.leaf x = F ∩ ({y : E3 | ⟪y, e1⟫ = ⟪x, e1⟫} \ S)) :
    S = x1Axis ∧ L = Set.univ := by
  obtain ⟨hx1L, _, _, _, _, _, _, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have hx1S : x1Axis ⊆ S :=
    two_axis_x1_foliation_forces_x1Axis_subset_S s horizontal A hfiner regular outside hx1L hperp1
  have hhorth : ∀ x ∈ L \ S, ∀ z ∈ A.leaf x, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, e1⟫ = 0 := by
    intro x hx z hz v hv
    rw [inner_e1_eq]; exact hperp1 z (A.leaf_subset_regular hx hz) v hv
  have hsing_disk : ∀ q ∈ S, q ≠ 0 →
      (∃ y_q ∈ L \ S, y_q 0 = q 0) ∧ ∃ ρ > 0, (ball q ρ ∩ {y : E3 | y 0 = q 0}) \ {q} ⊆ L \ S := by
    intro q hqS hq_ne
    obtain ⟨r₀, T_lim, u_ext, y_q, _, _, hr₀_pos, _, _, _, _, _, hu0, hu_sm_min, _, hyq_reg, hsub_leaf, _⟩ :=
      paper_singular_blowdown_smooth_extended_leaf cm s a shrinks hfiner A blowup regular hits outside hqS hq_ne
    let φ : ℂ → E3 := fun z => q + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
    have hφ_cont : ContinuousAt φ 0 :=
      continuousAt_const.add (coordinateToEuclidean.continuous.continuousAt.comp
        (T_lim.symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun j => by
          fin_cases j
          · exact Complex.continuous_re.continuousAt
          · exact Complex.continuous_im.continuousAt
          · exact (hu_sm_min 0 (mem_ball_self hr₀_pos)).1.continuousAt)))
    have hφ0 : φ 0 = q := by
      have h0v : (![(0 : ℂ).re, (0 : ℂ).im, u_ext 0] : Fin 3 → ℝ) = 0 := by
        ext j; fin_cases j <;> simp [hu0]
      dsimp only [φ]
      rw [h0v, map_zero, map_zero, add_zero]
    have hφ_plane_punct : ∀ z ∈ ball (0 : ℂ) r₀ \ {0}, (φ z) 0 = y_q 0 := fun z hz => by
      have hP := A.leaf_contained_in_plane_of_constant_normal y_q e1 (hhorth y_q hyq_reg) (φ z) (hsub_leaf z hz)
      simpa only [inner_e1_eq] using hP
    have hyq0 : y_q 0 = q 0 := by
      have hseq : Tendsto (fun m : ℕ => φ ((((r₀ / 2) / ((m : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 q) := by
        rw [← hφ0]
        refine hφ_cont.tendsto.comp ?_
        have h1 : Tendsto (fun m : ℕ => (r₀ / 2) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
          have h1' := (tendsto_const_nhds (x := r₀ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [div_eq_mul_inv] using h1'
        have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        simpa [Function.comp_def] using h2
      have h0_tend : Tendsto (fun m : ℕ => (φ ((((r₀ / 2) / ((m : ℝ) + 1)) : ℝ) : ℂ)) 0) atTop (𝓝 (q 0)) :=
        ((continuous_apply 0).comp surfaceCartesianEquiv.continuous).continuousAt.tendsto.comp hseq
      have hconst : ∀ m : ℕ, (φ ((((r₀ / 2) / ((m : ℝ) + 1)) : ℝ) : ℂ)) 0 = y_q 0 := fun m => by
        apply hφ_plane_punct
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          exact (div_le_self (by positivity) this).trans_lt (by linarith)
        · exact Complex.ofReal_ne_zero.mpr (div_ne_zero (half_pos hr₀_pos).ne' (by positivity))
      exact (tendsto_nhds_unique (tendsto_const_nhds.congr fun m => (hconst m).symm) h0_tend)
    have hφ_stay : ∀ z ∈ ball (0 : ℂ) r₀, (φ z) 0 = q 0 := fun z hz => by
      by_cases hz0 : z = 0
      · subst hz0; rw [hφ0]
      · exact (hφ_plane_punct z ⟨hz, hz0⟩).trans hyq0
    let π : E3 →L[ℝ] ℂ := (spatialGraphProjection 1 2).comp surfaceCartesianEquiv.toContinuousLinearMap
    let ψ : ℂ → ℂ := π ∘ φ
    have hφ_sm : ContDiffAt ℝ ∞ φ 0 :=
      contDiffAt_const.add (coordinateToEuclidean.contDiff.contDiffAt.comp _
        (T_lim.symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun j => by
          fin_cases j
          · exact Complex.reCLM.contDiff.contDiffAt
          · exact Complex.imCLM.contDiff.contDiffAt
          · exact (hu_sm_min 0 (mem_ball_self hr₀_pos)).1)))
    have hψ_sm : ContDiffAt ℝ ∞ ψ 0 := π.contDiff.contDiffAt.comp 0 hφ_sm
    have hφ_inj : Injective (fderiv ℝ φ 0) := by
      let g_lin : ℂ → Fin 3 → ℝ := fun z => ![z.re, z.im, u_ext z]
      have hg_sm : ContDiffAt ℝ ∞ g_lin 0 := contDiffAt_pi.mpr fun j => by
        fin_cases j
        · exact Complex.reCLM.contDiff.contDiffAt
        · exact Complex.imCLM.contDiff.contDiffAt
        · exact (hu_sm_min 0 (mem_ball_self hr₀_pos)).1
      have hfd : fderiv ℝ φ 0 = (coordinateToEuclidean.toContinuousLinearMap.comp T_lim.symm.toContinuousLinearMap).comp
          (fderiv ℝ g_lin 0) := by
        have h1 := ((coordinateToEuclidean.hasFDerivAt.comp _ T_lim.symm.hasFDerivAt).comp 0
          (hg_sm.differentiableAt (by simp)).hasFDerivAt).const_add q
        exact h1.fderiv
      rw [hfd]
      intro v₁ v₂ hv
      have hgv : fderiv ℝ g_lin 0 v₁ = fderiv ℝ g_lin 0 v₂ :=
        T_lim.symm.injective (surfaceCartesianEquiv.symm.injective hv)
      have h0 : (fderiv ℝ g_lin 0 v₁) 0 = (fderiv ℝ g_lin 0 v₂) 0 := congrFun hgv 0
      have h1 : (fderiv ℝ g_lin 0 v₁) 1 = (fderiv ℝ g_lin 0 v₂) 1 := congrFun hgv 1
      have hre (v : ℂ) : (fderiv ℝ g_lin 0 v) 0 = v.re := by
        have hp := (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt.comp 0
          (hg_sm.differentiableAt (by simp)).hasFDerivAt
        have hpi : ((ContinuousLinearMap.proj (R := ℝ) 0) ∘ g_lin) = Complex.reCLM := rfl
        rw [hpi] at hp; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hp.unique Complex.reCLM.hasFDerivAt)
      have him (v : ℂ) : (fderiv ℝ g_lin 0 v) 1 = v.im := by
        have hp := (ContinuousLinearMap.proj (R := ℝ) 1).hasFDerivAt.comp 0
          (hg_sm.differentiableAt (by simp)).hasFDerivAt
        have hpi : ((ContinuousLinearMap.proj (R := ℝ) 1) ∘ g_lin) = Complex.imCLM := rfl
        rw [hpi] at hp; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hp.unique Complex.imCLM.hasFDerivAt)
      rw [hre, hre] at h0; rw [him, him] at h1
      exact Complex.ext h0 h1
    have hφ0_zero (v : ℂ) : (fderiv ℝ φ 0 v) 0 = 0 := by
      let p0 : E3 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) 0).comp surfaceCartesianEquiv.toContinuousLinearMap
      have hconst : p0 ∘ φ =ᶠ[𝓝 (0 : ℂ)] fun _ => q 0 :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)) hφ_stay
      have h1 := (p0.hasFDerivAt.comp 0 (hφ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hconst.symm
      have h0 := h1.unique (hasFDerivAt_const (q 0) (0 : ℂ))
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h0
    have hψ_inj : Injective (fderiv ℝ ψ 0) := by
      have hfd : fderiv ℝ ψ 0 = π.comp (fderiv ℝ φ 0) :=
        (π.hasFDerivAt.comp 0 (hφ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hfd]; intro v₁ v₂ hv
      apply hφ_inj
      apply PiLp.ext; intro j; fin_cases j
      · change (fderiv ℝ φ 0 v₁) 0 = (fderiv ℝ φ 0 v₂) 0; rw [hφ0_zero, hφ0_zero]
      · exact congrArg Complex.re hv
      · exact congrArg Complex.im hv
    have hψ_bij : Bijective (fderiv ℝ ψ 0) :=
      ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ 0).toLinearMap) hψ_inj⟩
    let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ 0).toLinearMap hψ_bij).toContinuousLinearEquiv
    have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap 0 := hψ_sm.hasStrictFDerivAt (by simp)
    have himg : ψ '' ball (0 : ℂ) r₀ ∈ 𝓝 (π q) := by
      rw [← hφ0]; change ψ '' ball (0 : ℂ) r₀ ∈ 𝓝 (ψ 0)
      rw [← hStrict.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp himg
    refine ⟨⟨y_q, hyq_reg, hyq0⟩, ρ, hρ_pos, fun y ⟨⟨hyb, hy0⟩, hy_ne⟩ => ?_⟩
    have hπy : π y ∈ ball (π q) ρ := by
      rw [mem_ball, dist_eq_norm, ← map_sub]
      have hle : ‖π (y - q)‖ ≤ dist y q := by
        have hsq : ‖π (y - q)‖ ^ 2 ≤ dist y q ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dist_eq_norm,
            ← real_inner_self_eq_norm_sq, inner_eq_dot]
          simp only [π, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
          change (y - q) 1 * (y - q) 1 + (y - q) 2 * (y - q) 2 ≤
            (y - q) 0 * (y - q) 0 + (y - q) 1 * (y - q) 1 + (y - q) 2 * (y - q) 2
          nlinarith [sq_nonneg ((y - q) 0)]
        exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp hsq
      exact hle.trans_lt (mem_ball.mp hyb)
    obtain ⟨z, hz_ball, hz_eq⟩ := hρ_sub hπy
    have hφz_eq_y : φ z = y := by
      apply PiLp.ext; intro j; fin_cases j
      · exact (hφ_stay z hz_ball).trans hy0.symm
      · exact congrArg Complex.re hz_eq
      · exact congrArg Complex.im hz_eq
    have hz_ne : z ≠ 0 := by intro hz0; subst hz0; exact hy_ne (hφz_eq_y.symm.trans hφ0)
    rw [← hφz_eq_y]
    exact A.leaf_subset_regular hyq_reg (hsub_leaf z ⟨hz_ball, hz_ne⟩)
  have hflat_all : ∀ c : ℝ, c ≠ 0 → IsFlatBlowdownPlane A e1 c := by
    intro c hc
    have hxcS : coordinateToEuclidean ![c, 0, 0] ∈ S := hx1S ⟨c, rfl⟩
    have hxc_ne : coordinateToEuclidean ![c, 0, 0] ≠ 0 := fun h0 => hc (congrArg (fun v : E3 => v 0) h0)
    obtain ⟨⟨y_c, hyc_reg, hyc0⟩, _⟩ := hsing_disk _ hxcS hxc_ne
    have hSc_count : (S ∩ {y : E3 | ⟪y, e1⟫ = c}).Countable := by
      refine countable_of_isolated_E3 ?_
      rintro q ⟨hqS, hqP⟩
      have hq0 : q 0 = c := by simpa [inner_e1_eq] using hqP
      have hq_ne : q ≠ 0 := fun h0 => hc (by subst h0; exact hq0.symm)
      obtain ⟨_, ρ, hρ_pos, hρ_sub⟩ := hsing_disk q hqS hq_ne
      refine ⟨ρ, hρ_pos, ?_⟩
      ext w; constructor
      · rintro ⟨⟨hwS, hwP⟩, hwb⟩
        by_contra hne
        have hw0 : w 0 = q 0 := (by simpa [inner_e1_eq] using hwP : w 0 = c).trans hq0.symm
        exact (hρ_sub ⟨⟨hwb, hw0⟩, hne⟩).2 hwS
      · rintro rfl; exact ⟨⟨hqS, hqP⟩, mem_ball_self hρ_pos⟩
    have hP_conn : IsPreconnected ({y : E3 | ⟪y, e1⟫ = ⟪y_c, e1⟫} \ S) := by
      have hS_cnt : (S ∩ {y : E3 | ⟪y, e1⟫ = ⟪y_c, e1⟫}).Countable := by
        rwa [inner_e1_eq, hyc0]
      exact (isPathConnected_plane_sdiff_countable e1_norm_eq_one hS_cnt).isConnected.isPreconnected
    have hleaf_eq := A.leaf_eq_plane_sdiff_singular_of_closed hyc_reg e1_norm_eq_one (hhorth y_c hyc_reg)
      hP_conn (hclosed_leaf y_c hyc_reg)
    have hPc_sub_L : {y : E3 | ⟪y, e1⟫ = c} ⊆ L := by
      have hsub_reg : {y : E3 | ⟪y, e1⟫ = c} \ S ⊆ L := by
        intro y hy
        have hy' : y ∈ {y : E3 | ⟪y, e1⟫ = ⟪y_c, e1⟫} \ S := by rwa [inner_e1_eq, hyc0]
        exact (A.leaf_subset_regular hyc_reg (hleaf_eq ▸ hy')).1
      have hdense_P : {y : E3 | ⟪y, e1⟫ = c} ⊆ closure ({y : E3 | ⟪y, e1⟫ = c} \ S) := by
        intro y hyP
        rw [Metric.mem_closure_iff]; intro ε hε
        let ray : ℝ → E3 := fun t => y + t • e3
        have hray_inj : Injective ray := fun t₁ t₂ h => by
          have := congrArg (fun u : E3 => u 2) h; change y 2 + t₁ * 1 = y 2 + t₂ * 1 at this; linarith
        have hray_P (t : ℝ) : ⟪ray t, e1⟫ = c := by
          rw [inner_e1_eq]; change y 0 + t * 0 = c; rw [mul_zero, add_zero]; simpa [inner_e1_eq] using hyP
        have hpre_cnt : (ray ⁻¹' S).Countable :=
          (hSc_count.preimage hray_inj).mono (fun t ht => show ray t ∈ S ∩ {y : E3 | ⟪y, e1⟫ = c} from ⟨ht, hray_P t⟩)
        have hIoo_unc : ¬ (Ioo (0 : ℝ) ε).Countable := by
          intro hc'; obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp hc'
          have hle : Cardinal.mk (Ioo (0 : ℝ) ε) ≤ Cardinal.aleph0 :=
            (Cardinal.mk_le_of_injective hf).trans_eq Cardinal.mk_nat
          rw [Cardinal.mk_Ioo_real hε] at hle
          exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
        have hne : (Ioo (0 : ℝ) ε \ ray ⁻¹' S).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hIoo_unc (hpre_cnt.mono hemp)
        obtain ⟨t, ht_Ioo, ht_notS⟩ := hne
        refine ⟨ray t, ⟨hray_P t, ht_notS⟩, ?_⟩
        rw [dist_comm, dist_eq_norm, show ray t - y = t • e3 by simp [ray], norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_Ioo.1, e3_norm_eq_one, mul_one]; exact ht_Ioo.2
      exact hdense_P.trans (closure_minimal hsub_reg A.closedL)
    exact ⟨e1_norm_eq_one, hPc_sub_L, ⟨y_c, hyc_reg, by rw [inner_e1_eq]; exact hyc0⟩,
      fun y hy _ z hz v hv => hhorth y hy z hz v hv⟩
  have huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 0 = t → y 0 = t → x = y := by
    intro t x hxS y hyS hx0 hy0
    by_cases ht : t = 0
    · subst ht
      have h0sub := x1_zero_plane_no_nonzero_singular_of_dense_x1_planes cm cm2 s horizontal vertical
        hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
        (fun ε hε => ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, hflat_all (ε / 2) (half_pos hε).ne'⟩)
      have hx_eq0 : x = 0 := mem_singleton_iff.mp (h0sub ⟨hxS, hx0⟩)
      have hy_eq0 : y = 0 := mem_singleton_iff.mp (h0sub ⟨hyS, hy0⟩)
      exact hx_eq0.trans hy_eq0.symm
    · have hSc := x1_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside ht (hflat_all t ht)
      have hx_eq : x = coordinateToEuclidean ![t, 0, 0] := mem_singleton_iff.mp (hSc ▸ ⟨hxS, hx0⟩)
      have hy_eq : y = coordinateToEuclidean ![t, 0, 0] := mem_singleton_iff.mp (hSc ▸ ⟨hyS, hy0⟩)
      exact hx_eq.trans hy_eq.symm
  have hS_eq : S = x1Axis :=
    (two_axis_x1_foliation_complete_rigidity s horizontal vertical A hfiner blowup regular hits outside
      hperp1 huniq hclosed_leaf).1
  have hL_univ : L = Set.univ := by
    ext y; refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases hy0 : y 0 = 0
    · rw [← A.closedL.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      refine ⟨y + (ε / 2) • e1, (hflat_all (ε / 2) (half_pos hε).ne').2.1 ?_, ?_⟩
      · change ⟪y + (ε / 2) • e1, e1⟫ = ε / 2
        rw [inner_e1_eq]; change y 0 + (ε / 2) * 1 = ε / 2; rw [hy0, zero_add, mul_one]
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε),
          e1_norm_eq_one, mul_one]; exact half_lt_self hε
    · exact (hflat_all (y 0) hy0).2.1 (by change ⟪y, e1⟫ = y 0; rw [inner_e1_eq])
  exact ⟨hS_eq, hL_univ⟩

end TwoAxisHelicoid.Paper
