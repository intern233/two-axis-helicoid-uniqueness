import TwoAxisHelicoid.TwoAxisSingularSmoothLeaf
import TwoAxisHelicoid.UniformMinimalTangentGraph
import TwoAxisHelicoid.SheetGraphOverPlane
import TwoAxisHelicoid.SheetDichotomy
import TwoAxisHelicoid.RegularChartNormalStability
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity

/-!
# Track A2-3d (Part 1): Double Normal Sheets Propagate Across Every Singular Blowdown Leaf

This module builds directly on `TwoAxisHelicoid.TwoAxisSingularSmoothLeaf` (zero `TraceData`)
and establishes that for every nonzero singular point `x₀ ∈ S \ {0}` of a `PaperSurface`
blowdown `(a, l, S, L, A)`:

1. **Normal convergence along regular sequences** (`regular_seq_unit_normal_tendsto`):
   for any continuous unit normal field `N : s.carrier → E3` and any sequence `p : ℕ → s.carrier`
   with `a n • X (p n) → x ∈ L \ S` along `l`, `N (p n)` converges along `l` to `±n_x` where
   `n_x` is the unit normal of `A.patches x`.
2. **Sheet-disjointness & normal-section transfer** (`double_normal_sheets_transfer_within_ball`):
   using `UniformMinimalTangentGraph.minimal_curvature_ball_uniform_tangent_graph`,
   `SheetDichotomy.normal_hit_not_on_sheet`, `SheetDichotomy.uniformTangentGraph_same_sheet_or_disjoint`,
   and `SheetGraphOverPlane.uniformTangentGraph_section_over_plane`, if `x₁` has two distinct
   normal-aligned approximating sheets converging to `x₁` inside a uniform curvature-bounded
   ball `ball y R`, then every point on the same local regular patch near `y` also has two
   distinct normal-aligned approximating sheets.
3. **Global propagation to the entire singular blowdown leaf**
   (`paper_singular_blowdown_leaf_has_double_normal_sheets`):
   starting from the two strictly ordered sheets `(Φ₁, Φ₂)` of
   `paper_singular_blowdown_smooth_extended_leaf` at `y₀ ∈ Γ_punct(x₀)`, double normal sheets
   propagate clopenly along every `A.directStep`, hence by `Relation.EqvGen` induction to
   **EVERY** point `y ∈ A.leaf y₀`!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Normal Convergence Along Regular Blowdown Sequences -/

/-- A regular blowdown point `x ∈ L \ S` admits double normal-aligned approximating sheets
if there are sequences `p₁, p₂ : ℕ → s.carrier` and `t : ℕ → ℝ` with `a n • X (p₁ n) → x`,
`t n → 0`, `t n ≠ 0`, and `a n • X (p₂ n) = a n • X (p₁ n) + t n • N (p₁ n)` eventually in `l`. -/
def HasDoubleNormalSheets (s : PaperSurface) (N : s.carrier → E3) (a : ℕ → ℝ) (l : Ultrafilter ℕ)
    (S L : Set E3) (x : E3) : Prop :=
  x ∈ L \ S ∧
  ∃ (p₁ p₂ : ℕ → s.carrier) (t : ℕ → ℝ),
    Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₁ n))) (l : Filter ℕ) (𝓝 x) ∧
    Tendsto t (l : Filter ℕ) (𝓝 0) ∧
    ∀ᶠ n in (l : Filter ℕ),
      t n ≠ 0 ∧
      a n • coordinateToEuclidean (s.position (p₂ n)) =
        a n • coordinateToEuclidean (s.position (p₁ n)) + t n • N (p₁ n)

/-- Any differentiable map `ψ : ℂ → s.carrier` scaled by `a₀ ≠ 0` has spatial derivative at `0`
orthogonal to any unit normal `N (ψ 0)`. -/
private lemma scaled_param_fderiv_orth_normal (s : PaperSurface)
    {N : s.carrier → E3}
    (hperp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {ψ : ℂ → s.carrier} {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun z => a₀ • s.position (ψ z)) 0) (v : ℂ) :
    ⟪coordinateToEuclidean (fderiv ℝ (fun z => a₀ • s.position (ψ z)) 0 v), N (ψ 0)⟫ = 0 := by
  have hpos_diff : DifferentiableAt ℝ (s.position ∘ ψ) 0 := by
    have h1 := hdiff.const_smul a₀⁻¹
    have heq : (a₀⁻¹ • fun z => a₀ • s.position (ψ z)) = s.position ∘ ψ := by
      ext z j
      change a₀⁻¹ * (a₀ * s.position (ψ z) j) = s.position (ψ z) j
      rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
    rwa [heq] at h1
  have hcont : ContinuousAt ψ 0 :=
    (s.closedEmbedding.isEmbedding.continuousAt_iff (f := ψ) (x := 0)).mpr hpos_diff.continuousAt
  let q := ψ 0
  let e := chartAt ℂ q
  have hq : q ∈ e.source := mem_chart_source ℂ q
  have hqt : e q ∈ e.target := e.map_source hq
  obtain ⟨hsmooth, hinj⟩ := s.regular_charts q (e q) hqt
  obtain ⟨σ, hminor, _⟩ := common_coordinate_minor_of_tangent_eq _ _ hinj hinj rfl
  let π : (Fin 3 → ℝ) →L[ℝ] ℂ := spatialGraphProjection (σ 0) (σ 1)
  let F : ℂ → ℂ := π ∘ (s.position ∘ e.symm)
  let Dlin : ℂ →L[ℝ] ℂ := π.comp (fderiv ℝ (s.position ∘ e.symm) (e q))
  have hDinj : Injective Dlin := spatialGraphProjection_injective _ _ _ hminor
  let Deq : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective Dlin.toLinearMap ⟨hDinj, LinearMap.injective_iff_surjective.mp hDinj⟩).toContinuousLinearEquiv
  have hsF : ContDiffAt ℝ 2 F (e q) := π.contDiff.contDiffAt.comp (e q) (hsmooth.of_le (by simp))
  have hdF : HasFDerivAt F (Deq : ℂ →L[ℝ] ℂ) (e q) :=
    π.hasFDerivAt.comp (e q) (hsmooth.differentiableAt (by simp)).hasFDerivAt
  let d := hsF.toOpenPartialHomeomorph F hdF two_ne_zero
  have hd_mem : e q ∈ d.source := hsF.mem_toOpenPartialHomeomorph_source hdF two_ne_zero
  have hd_inv_diff : DifferentiableAt ℝ d.symm (F (e q)) :=
    (hsF.to_localInverse hdF two_ne_zero).differentiableAt two_ne_zero
  have hgerm : (e ∘ ψ) =ᶠ[𝓝 (0 : ℂ)] (d.symm ∘ π ∘ (s.position ∘ ψ)) := by
    have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∈ e.source ∧ e (ψ z) ∈ d.source :=
      inter_mem (hcont.preimage_mem_nhds (e.open_source.mem_nhds hq))
        (((e.continuousAt hq).comp hcont).preimage_mem_nhds (d.open_source.mem_nhds hd_mem))
    filter_upwards [hnear] with z ⟨hz_src, hz_d⟩
    have h1 : d (e (ψ z)) = π (s.position (ψ z)) := by
      change π (s.position (e.symm (e (ψ z)))) = π (s.position (ψ z))
      rw [e.left_inv hz_src]
    change e (ψ z) = d.symm (π (s.position (ψ z)))
    rw [← h1, d.left_inv hz_d]
  have heψ_diff : DifferentiableAt ℝ (e ∘ ψ) 0 := by
    have hval : π ((s.position ∘ ψ) 0) = F (e q) := by
      change π (s.position q) = π (s.position (e.symm (e q)))
      rw [e.left_inv hq]
    have h2 : DifferentiableAt ℝ (π ∘ (s.position ∘ ψ)) 0 :=
      π.differentiableAt.comp 0 hpos_diff
    exact ((hval ▸ hd_inv_diff).comp 0 h2).congr_of_eventuallyEq hgerm
  have hpos_germ : (s.position ∘ ψ) =ᶠ[𝓝 (0 : ℂ)] (s.position ∘ e.symm) ∘ (e ∘ ψ) := by
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hq)] with z hz
    change s.position (ψ z) = s.position (e.symm (e (ψ z)))
    rw [e.left_inv hz]
  have hchain : HasFDerivAt ((s.position ∘ e.symm) ∘ (e ∘ ψ))
      ((fderiv ℝ (s.position ∘ e.symm) (e q)).comp (fderiv ℝ (e ∘ ψ) 0)) 0 :=
    (hsmooth.differentiableAt (by simp)).hasFDerivAt.comp 0 heψ_diff.hasFDerivAt
  have hfd_pos : fderiv ℝ (s.position ∘ ψ) 0 =
      (fderiv ℝ (s.position ∘ e.symm) (e q)).comp (fderiv ℝ (e ∘ ψ) 0) :=
    (hchain.congr_of_eventuallyEq hpos_germ).fderiv
  have hfd_sc : fderiv ℝ (fun z => a₀ • s.position (ψ z)) 0 = a₀ • fderiv ℝ (s.position ∘ ψ) 0 :=
    (hpos_diff.hasFDerivAt.const_smul a₀).fderiv
  rw [hfd_sc, smul_apply, hfd_pos, ContinuousLinearMap.comp_apply, map_smul,
    real_inner_smul_left, hperp q _, mul_zero]

/-- Along any sequence `p : ℕ → s.carrier` converging to a regular blowdown point `x ∈ L \ S`
along the ultrafilter `l`, the unit normal `N (p n)` converges to `σ • n_x` (`σ = ±1`),
where `n_x := euclideanUnitChartNormal (A.patches x hx).position 0`. -/
theorem regular_seq_unit_normal_tendsto
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_unit : ∀ q, ‖N q‖ = 1)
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
    {x : E3} (hx : x ∈ L \ S) {p : ℕ → s.carrier}
    (hp_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 x)) :
    let n_x := euclideanUnitChartNormal (A.patches x hx).position 0
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (σ • n_x)) := by
  intro n_x
  obtain ⟨V, hV, B, hB⟩ := regular x hx.2
  obtain ⟨Q, hQ0, _⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive p
    hp_lim hV B hB (hits x hx.1) outside
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  let D_lim : ℂ →L[ℝ] E3 := coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Q.position 0)
  have hD_inj : Injective D_lim := surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 h0)
  have hnx_unit : ‖n_x‖ = 1 := euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 h0)
  have hnx_perp : ∀ v : ℂ, ⟪D_lim v, n_x⟫ = 0 := by
    intro v
    have hmem : fderiv ℝ Q.position 0 v ∈ A.tangentPlane x := by
      rw [← A.tangentPlane_eq_of_patch hx Q h0 Q.center]; exact ⟨v, rfl⟩
    have hproj := (A.mem_tangentPlane_iff_normalProjection_zero hx _).mp hmem
    unfold BlowdownRegularAtlas.normalProjection at hproj
    simp only [hx, ↓reduceDIte, unorientedNormalProj_apply] at hproj
    have hnx_ne : n_x ≠ 0 := by intro h; rw [h, norm_zero] at hnx_unit; norm_num at hnx_unit
    have h0' := (smul_eq_zero.mp hproj).resolve_right hnx_ne
    rw [real_inner_comm]; exact h0'
  have hD_lim : Tendsto (fun n => coordinateToEuclidean.toContinuousLinearMap.comp
      (fderiv ℝ (fun z => a n • s.position (Q.parameter n z)) 0)) (l : Filter ℕ) (𝓝 D_lim) := by
    let postComp : (ℂ →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] (ℂ →L[ℝ] E3) :=
      ContinuousLinearMap.compL ℝ ℂ (Fin 3 → ℝ) E3 coordinateToEuclidean.toContinuousLinearMap
    exact postComp.continuous.continuousAt.tendsto.comp (Q.derivatives.tendsto_at h0)
  have hcore_zero : Tendsto (fun n => coreNormalDistance (N (p n)) n_x) (l : Filter ℕ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnear := hD_lim.eventually (nearby_regular_chart_normals hD_inj hnx_unit hnx_perp hε)
    filter_upwards [hnear, hQ0] with n hAn hQ0n
    have hnn : 0 ≤ coreNormalDistance (N (p n)) n_x :=
      le_min (norm_nonneg _) (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    apply hAn (N (p n)) (hN_unit (p n))
    intro v
    rw [← hQ0n]
    exact scaled_param_fderiv_orth_normal s hN_perp (A.positive n).ne' (Q.differentiable n 0 h0) v
  -- Ultrafilter picks sign `σ = 1` or `σ = -1`!
  rcases l.eventually_or.mp (Filter.Eventually.of_forall fun n =>
      le_total ‖N (p n) - n_x‖ ‖N (p n) + n_x‖) with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_smul, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hcore_zero ε hε, hpos] with n hcn hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ coreNormalDistance (N (p n)) n_x from
      le_min (norm_nonneg _) (norm_nonneg _))] at hcn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simp [coreNormalDistance, min_eq_left hle]) hcn
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [neg_one_smul, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hcore_zero ε hε, hneg] with n hcn hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ coreNormalDistance (N (p n)) n_x from
      le_min (norm_nonneg _) (norm_nonneg _))] at hcn
    rw [dist_eq_norm, sub_neg_eq_add]
    exact lt_of_le_of_lt (by simp [coreNormalDistance, min_eq_right hle]) hcn

/-! ### Part 2: Quantitative Slope-Height Bound on a `UniformTangentGraph` -/

/-- On a `UniformTangentGraph` whose normal stays within `1/4` of `σ • V` (`‖V‖ = 1`),
the spatial distance between any two points of the graph is at most twice their projected
distance onto `V⊥`. -/
private lemma uniformTangentGraph_dist_le_two_proj {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B r : ℝ}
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
  -- Bound `|⟪X₁ - X₂, V⟫| ≤ (1/2) * ‖z₁ - z₂‖` via MVT along the segment `[z₂, z₁]`!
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
  -- Next bound `‖z₁ - z₂‖ ≤ ‖X₁ - X₂‖` via `G.projection`!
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
  -- Orthogonal decomposition `X₁ - X₂ = P_V(X₁ - X₂) + ⟪X₁ - X₂, V⟫ • V`!
  have hdecomp : X₁ - X₂ = ((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) +
      ⟪X₁ - X₂, V⟫ • V := by
    rw [normalReferencePlane_projection hV]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm]
    abel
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

/-! ### Part 3: Extracting `HasDoubleNormalSheets` from `TwoAxisSingularSmoothLeaf` -/

private theorem smooth_rotated_graph_isOpen_aux {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, T (Y (Φ w)) = ![w.re, w.im, g w]) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let e := chartAt ℂ (Φ w₀)
  have hp_src : Φ w₀ ∈ e.source := mem_chart_source ℂ (Φ w₀)
  set z₀ : ℂ := e (Φ w₀)
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hf_sm0, hf_inj0⟩ := regular (Φ w₀) z₀ hz₀_tgt
  let f : ℂ → Fin 3 → ℝ := (T ∘ Y) ∘ e.symm
  have hf_sm : ContDiffAt ℝ ∞ f z₀ := T.contDiff.contDiffAt.comp z₀ hf_sm0
  have hf_inj : Injective (fderiv ℝ f z₀) := by
    have hfd : fderiv ℝ f z₀ = T.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z₀) :=
      (T.hasFDerivAt.comp z₀ (hf_sm0.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]; exact T.injective.comp hf_inj0
  let ψ : ℂ → ℂ := e ∘ Φ
  have hΦ_cont : ContinuousAt Φ w₀ := hcont.continuousAt (hU.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΦ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] euclideanGraph g := by
    filter_upwards [hU.mem_nhds hw₀, hΦ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hwU hwsrc
    change T (Y (e.symm (e (Φ w)))) = euclideanGraph g w
    rw [e.left_inv hwsrc, hgraph w hwU]; rfl
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (euclideanGraph_contDiffAt (hsm w₀ hw₀)).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ :=
    contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  let F : ℂ → ℂ := spatialGraphProjection 0 1 ∘ f
  have hF_sm : ContDiffAt ℝ ∞ F z₀ := (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ hf_sm
  have hFψ_eq : F ∘ ψ =ᶠ[𝓝 w₀] id := by
    filter_upwards [hfψ_eq] with w hw
    change spatialGraphProjection 0 1 ((f ∘ ψ) w) = w
    rw [hw]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
  have hcomp_deriv : (fderiv ℝ F z₀).comp (fderiv ℝ ψ w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hF_sm.differentiableAt (by simp)).hasFDerivAt.comp w₀
      (hψ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hFψ_eq.symm
    exact h1.unique (hasFDerivAt_id w₀)
  have hψ_inj : Injective (fderiv ℝ ψ w₀) := fun u v huv => by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp_deriv
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, huv]
  have hψ_bij : Bijective (fderiv ℝ ψ w₀) :=
    ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w₀).toLinearMap) hψ_inj⟩
  let eL : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ w₀).toLinearMap hψ_bij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap w₀ :=
    hψ_sm.hasStrictFDerivAt (by simp)
  have hopen_ψ := hStrict.map_nhds_eq_of_equiv
  have hU_nb : U ∩ Φ ⁻¹' e.source ∈ 𝓝 w₀ :=
    inter_mem (hU.mem_nhds hw₀) (hΦ_cont.eventually (e.open_source.mem_nhds hp_src))
  have himg_nb : ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 z₀ := by
    change ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 (ψ w₀)
    rw [← hopen_ψ]; exact Filter.image_mem_map hU_nb
  obtain ⟨W, hW_sub, hWo, hz₀W⟩ := _root_.mem_nhds_iff.mp himg_nb
  let O := e.source ∩ e ⁻¹' W
  refine ⟨O, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hWo, ⟨hp_src, hz₀W⟩⟩
  rintro q ⟨hq_src, hqW⟩
  obtain ⟨w, ⟨hwU, hw_src⟩, hψw⟩ := hW_sub hqW
  have heq : Φ w = q := e.injOn hw_src hq_src hψw
  exact ⟨w, hwU, heq⟩

/-- At a regular point `y ∈ L \ S` approached by two strictly separated local graph sheets
`(Φ₁, Φ₂, h₁, h₂)` over `T_n → T_lim` (as exported by `paper_singular_blowdown_smooth_extended_leaf`),
`HasDoubleNormalSheets` holds at `y`. -/
theorem hasDoubleNormalSheets_of_two_ordered_sheets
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
    {x₀ : E3} {T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {u_ext : ℂ → ℝ}
    {T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {p_n : ℕ → s.carrier}
    (hT_lim_orth : ∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v)
    (hT_orth_all : ∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v)
    (hT_norm_lim : Tendsto (fun n => (T_n n).toContinuousLinearMap) (l : Filter ℕ) (𝓝 T_lim.toContinuousLinearMap))
    (hp_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀))
    {z : ℂ} (hz_ne : z ≠ 0)
    (hy_reg : x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z]) ∈ L \ S)
    {Φ₁ Φ₂ : ℕ → ℂ → s.carrier} {h₁ h₂ : ℕ → ℂ → ℝ}
    (hsheets : ∀ᶠ n in atTop,
      ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
      ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
      ∀ w ∈ ball z (‖z‖ / 3),
        ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
        h₁ n w < h₂ n w ∧
        T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
        T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w])
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
      |h₁ n w - u_ext w| < δ ∧ |h₂ n w - u_ext w| < δ) :
    HasDoubleNormalSheets s N a l S L
      (x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])) := by
  classical
  let y : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  -- Step 1: Both `p₁ n := Φ₁ n z` and `q₂ n := Φ₂ n z` converge to `y` along `l`!
  let p₁ : ℕ → s.carrier := fun n => Φ₁ n z
  let q₂ : ℕ → s.carrier := fun n => Φ₂ n z
  have hT_sub_norm : Tendsto (fun n => ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖)
      (l : Filter ℕ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa [sub_self] using hT_norm_lim.sub (tendsto_const_nhds (x := T_lim.toContinuousLinearMap)))
  have hT_inv_op (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hB : ∀ u v, B u ⬝ᵥ B v = u ⬝ᵥ v) :
      ‖B.symm.toContinuousLinearMap‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    have hdot : B.symm v ⬝ᵥ B.symm v = v ⬝ᵥ v := by
      have := hB (B.symm v) (B.symm v); rw [B.apply_symm_apply] at this; exact this.symm
    have hv_sq : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three]
      have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
      nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
        pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
        pow_le_pow_left₀ (abs_nonneg _) h2 2]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi : (B.symm v i) ^ 2 ≤ B.symm v ⬝ᵥ B.symm v := by
      calc (B.symm v i) ^ 2 ≤ ∑ j : Fin 3, (B.symm v j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (B.symm v j)) (Finset.mem_univ i)
        _ = B.symm v ⬝ᵥ B.symm v := by simp [dotProduct, sq]
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (by positivity)
    change (B.symm v i) ^ 2 ≤ (3 * ‖v‖) ^ 2
    nlinarith [hi, hdot, hv_sq, sq_nonneg ‖v‖]
  have hT_inv_lim : Tendsto (fun n => ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖)
      (l : Filter ℕ) (𝓝 0) := by
    have hbd : ∀ n, ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖ ≤
        9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := fun n => by
      have hfac : (T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap =
          (T_n n).symm.toContinuousLinearMap.comp
            ((T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
              T_lim.symm.toContinuousLinearMap) := by ext v; simp
      rw [hfac]
      calc _ ≤ ‖(T_n n).symm.toContinuousLinearMap‖ *
                (‖T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap‖ * ‖T_lim.symm.toContinuousLinearMap‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 3 * (‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * 3) := by
              rw [norm_sub_rev]
              exact mul_le_mul (hT_inv_op (T_n n) (hT_orth_all n))
                (mul_le_mul_of_nonneg_left (hT_inv_op T_lim hT_lim_orth) (norm_nonneg _))
                (by positivity) (by norm_num)
        _ = 9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := by ring
    exact squeeze_zero (fun _ => norm_nonneg _) hbd (by simpa using hT_sub_norm.const_mul 9)
  have hpt_lim (Φ : ℕ → ℂ → s.carrier) (h : ℕ → ℂ → ℝ)
      (hgr : ∀ᶠ n in (l : Filter ℕ), T_n n (a n • s.position (Φ n z) - a n • s.position (p_n n)) = ![z.re, z.im, h n z])
      (hconv : Tendsto (fun n => h n z) (l : Filter ℕ) (𝓝 (u_ext z))) :
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (Φ n z))) (l : Filter ℕ) (𝓝 y) := by
    have hvec : Tendsto (fun n => ![z.re, z.im, h n z]) (l : Filter ℕ) (𝓝 ![z.re, z.im, u_ext z]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hconv
    have hTinv_v : Tendsto (fun n => (T_n n).symm ![z.re, z.im, h n z]) (l : Filter ℕ)
        (𝓝 (T_lim.symm ![z.re, z.im, u_ext z])) := by
      have h1 := T_lim.symm.continuous.continuousAt.tendsto.comp hvec
      have h2 : Tendsto (fun n => ((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap)
          ![z.re, z.im, h n z]) (l : Filter ℕ) (𝓝 0) := by
        have hbdd : ∀ᶠ n in (l : Filter ℕ), ‖(![z.re, z.im, h n z] : Fin 3 → ℝ)‖ ≤ ‖z‖ + |u_ext z| + 1 := by
          filter_upwards [Metric.tendsto_nhds.mp hconv 1 zero_lt_one] with n hn
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i; fin_cases i
          · change ‖z.re‖ ≤ ‖z‖ + |u_ext z| + 1
            rw [Real.norm_eq_abs]; linarith [Complex.abs_re_le_norm z, abs_nonneg (u_ext z)]
          · change ‖z.im‖ ≤ ‖z‖ + |u_ext z| + 1
            rw [Real.norm_eq_abs]; linarith [Complex.abs_im_le_norm z, abs_nonneg (u_ext z)]
          · change ‖h n z‖ ≤ ‖z‖ + |u_ext z| + 1
            rw [Real.norm_eq_abs]; rw [Real.dist_eq] at hn
            linarith [abs_sub_abs_le_abs_sub (h n z) (u_ext z), norm_nonneg z]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
            (by simpa using hT_inv_lim.mul_const (‖z‖ + |u_ext z| + 1)))
        filter_upwards [hbdd] with n hn
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hn (norm_nonneg ((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap)))
      simpa [sub_add_cancel] using h2.add h1
    refine (hp_lim.add (coordinateToEuclidean.continuous.continuousAt.tendsto.comp hTinv_v)).congr' ?_
    filter_upwards [hgr] with n hgn
    have hdiff : a n • s.position (Φ n z) - a n • s.position (p_n n) = (T_n n).symm ![z.re, z.im, h n z] := by
      have := congrArg (T_n n).symm hgn; simpa using this
    have heq := eq_add_of_sub_eq' hdiff
    change a n • coordinateToEuclidean (s.position (p_n n)) +
        coordinateToEuclidean ((T_n n).symm ![z.re, z.im, h n z]) =
        a n • coordinateToEuclidean (s.position (Φ n z))
    rw [← map_smul, ← map_add, ← heq, map_smul]
  have hh1_conv : Tendsto (fun n => h₁ n z) (l : Filter ℕ) (𝓝 (u_ext z)) := by
    rw [Metric.tendsto_nhds]; intro γ hγ
    filter_upwards [hunif γ hγ] with n hn
    rw [Real.dist_eq]; exact (hn z (mem_closedBall_self (by positivity))).1
  have hh2_conv : Tendsto (fun n => h₂ n z) (l : Filter ℕ) (𝓝 (u_ext z)) := by
    rw [Metric.tendsto_nhds]; intro γ hγ
    filter_upwards [hunif γ hγ] with n hn
    rw [Real.dist_eq]; exact (hn z (mem_closedBall_self (by positivity))).2
  have hsh_l : ∀ᶠ n in (l : Filter ℕ),
      ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
      ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
      ∀ w ∈ ball z (‖z‖ / 3),
        ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
        h₁ n w < h₂ n w ∧
        T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
        T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w] :=
    hfiner hsheets
  have hp₁_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₁ n))) (l : Filter ℕ) (𝓝 y) :=
    hpt_lim Φ₁ h₁ (hsh_l.mono fun n hn => (hn.2.2 z (mem_ball_self (by positivity))).2.2.2.1) hh1_conv
  have hq₂_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (q₂ n))) (l : Filter ℕ) (𝓝 y) :=
    hpt_lim Φ₂ h₂ (hsh_l.mono fun n hn => (hn.2.2 z (mem_ball_self (by positivity))).2.2.2.2) hh2_conv
  -- Step 2: Uniform curvature bound on `ball y R` and normal convergence of `N (p₁ n)`, `N (q₂ n)`!
  obtain ⟨V, hV_nhds, B₀, hB₀⟩ := regular y hy_reg.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let r_u : ℝ := min (R / 16) (min (1 / (32 * B)) (‖z‖ / 24))
  have hr_u_pos : 0 < r_u := by dsimp [r_u]; positivity
  have hr_u_R : 4 * r_u ≤ R / 2 := by
    have : r_u ≤ R / 16 := min_le_left _ _; linarith
  have hr_u_B : 4 * B * r_u ≤ 1 / 8 := by
    have h1 : r_u ≤ 1 / (32 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * B)
    have h3 : 4 * B * (1 / (32 * B)) = 1 / 8 := by field_simp; ring
    linarith
  have hr_u_z : 4 * r_u ≤ ‖z‖ / 6 := by
    have : r_u ≤ ‖z‖ / 24 := (min_le_right _ _).trans (min_le_right _ _); linarith
  obtain ⟨σ₁, hσ₁, hN₁_lim⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hy_reg hp₁_lim
  obtain ⟨σ₂, hσ₂, hN₂_lim⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hy_reg hq₂_lim
  let σ : ℝ := σ₁ * σ₂
  have hσ : σ = 1 ∨ σ = -1 := by rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> norm_num [σ]
  have hN_diff_zero : Tendsto (fun n => ‖N (p₁ n) - σ • N (q₂ n)‖) (l : Filter ℕ) (𝓝 0) := by
    have hlim := hN₁_lim.sub (hN₂_lim.const_smul σ)
    have hval : σ₁ • euclideanUnitChartNormal (A.patches y hy_reg).position 0 -
        σ • (σ₂ • euclideanUnitChartNormal (A.patches y hy_reg).position 0) = 0 := by
      rw [smul_smul]; rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp [σ]
    rw [hval] at hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mp hlim
  -- Step 3: For `∀ᶠ n in l`, build `G₂ n` at `q₂ n` and intersect it with the normal line at `p₁ n`!
  have hdist_pq : Tendsto (fun n => ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
      a n • coordinateToEuclidean (s.position (q₂ n))‖) (l : Filter ℕ) (𝓝 0) := by
    have h := hp₁_lim.sub hq₂_lim; rw [sub_self] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mp h
  have hgood_ev : ∀ᶠ n in (l : Filter ℕ),
      ∃ p₂ : s.carrier, ∃ t : ℝ,
        t ≠ 0 ∧ |t| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ ∧
        a n • coordinateToEuclidean (s.position p₂) =
          a n • coordinateToEuclidean (s.position (p₁ n)) + t • N (p₁ n) := by
    filter_upwards [hfiner hB₀, hfiner hsheets,
      Metric.tendsto_nhds.mp hp₁_lim (R / 4) (by positivity),
      Metric.tendsto_nhds.mp hq₂_lim (R / 4) (by positivity),
      Metric.tendsto_nhds.mp hN_diff_zero (1 / 8) (by norm_num),
      Metric.tendsto_nhds.mp hdist_pq (r_u / 8) (by positivity)] with
      n hBn hshn hp₁n hq₂n hNn hdpq
    let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
    have hmin_n : ∀ q, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal q)
    have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0 := by
      intro q v
      have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
        (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
          (by simp)).hasFDerivAt.const_smul (a n)).fderiv
      rw [hfd, smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
    have hcurv_q₂ : ∀ q, dist (coordinateToEuclidean (Y_n q)) (coordinateToEuclidean (Y_n (q₂ n))) ≤ R / 2 →
        surfaceCurvatureScale Y_n q ≤ B := by
      intro q hq
      have hqV : a n • coordinateToEuclidean (s.position q) ∈ V := by
        apply hR_sub
        have htri := dist_triangle (a n • coordinateToEuclidean (s.position q))
          (a n • coordinateToEuclidean (s.position (q₂ n))) y
        have hq' : dist (a n • coordinateToEuclidean (s.position q))
            (a n • coordinateToEuclidean (s.position (q₂ n))) ≤ R / 2 := by
          simpa only [Y_n, map_smul] using hq
        exact mem_ball.mpr (by linarith)
      exact (hBn q hqV).trans (le_max_left B₀ 1)
    obtain ⟨G₂⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n (q₂ n) hB_pos.le hr_u_pos hr_u_R (by linarith [hr_u_B]) hcurv_q₂
    have hNn' : ‖N (p₁ n) - σ • N (q₂ n)‖ ≤ 1 / 8 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNn; linarith
    have hdpq' : ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
        a n • coordinateToEuclidean (s.position (q₂ n))‖ < r_u / 8 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdpq; exact hdpq
    -- Apply `uniformTangentGraph_section_over_plane` to `G₂` over `normalReferencePlane (N (p₁ n))`!
    obtain ⟨sec, _, hsec⟩ := uniformTangentGraph_section_over_plane G₂ (hN_unit (q₂ n))
      hemb_n.isEmbedding hreg_n hperp_n hB_pos.le (hN_unit (p₁ n)) hσ (by linarith) (by linarith)
      (r' := r_u / 6) (by positivity) (by linarith)
    let u_proj : normalReferencePlane (N (p₁ n)) :=
      (normalReferencePlane (N (p₁ n))).orthogonalProjectionOnto
        (a n • coordinateToEuclidean (s.position (p₁ n)) - a n • coordinateToEuclidean (s.position (q₂ n)))
    have hu_in : u_proj ∈ ball (0 : normalReferencePlane (N (p₁ n))) (r_u / 6) := by
      rw [mem_ball_zero_iff]
      exact ((normalReferencePlane (N (p₁ n))).norm_orthogonalProjectionOnto_apply_le _).trans_lt (by linarith)
    obtain ⟨hsec_ball, hsec_proj, _, _, _⟩ := hsec u_proj hu_in
    let z_hit : ℂ := sec u_proj
    let p₂ : s.carrier := G₂.complexParameter (hN_unit (q₂ n)) z_hit
    -- Check `X_n p₂ - X_n (p₁ n) = t • N (p₁ n)`!
    have hX_p₂ : coordinateToEuclidean (Y_n p₂) = G₂.complexPosition (hN_unit (q₂ n)) z_hit := rfl
    have hX_q₂ : coordinateToEuclidean (Y_n (q₂ n)) = G₂.complexPosition (hN_unit (q₂ n)) 0 :=
      (G₂.complexPosition_zero (hN_unit (q₂ n))).symm
    have hproj_zero : ((normalReferencePlane (N (p₁ n))).orthogonalProjectionOnto
        (a n • coordinateToEuclidean (s.position p₂) - a n • coordinateToEuclidean (s.position (p₁ n))) : E3) = 0 := by
      have heq : a n • coordinateToEuclidean (s.position p₂) - a n • coordinateToEuclidean (s.position (p₁ n)) =
          (G₂.complexPosition (hN_unit (q₂ n)) z_hit - G₂.complexPosition (hN_unit (q₂ n)) 0) -
          (a n • coordinateToEuclidean (s.position (p₁ n)) - a n • coordinateToEuclidean (s.position (q₂ n))) := by
        rw [← hX_p₂, ← hX_q₂]; simp only [Y_n, map_smul]; abel
      rw [heq, map_sub, hsec_proj, sub_self]; rfl
    let t : ℝ := ⟪a n • coordinateToEuclidean (s.position p₂) - a n • coordinateToEuclidean (s.position (p₁ n)),
      N (p₁ n)⟫
    have hhit : a n • coordinateToEuclidean (s.position p₂) =
        a n • coordinateToEuclidean (s.position (p₁ n)) + t • N (p₁ n) := by
      have hpr := normalReferencePlane_projection (hN_unit (p₁ n))
        (a n • coordinateToEuclidean (s.position p₂) - a n • coordinateToEuclidean (s.position (p₁ n)))
      rw [hproj_zero] at hpr
      simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply] at hpr
      have hsub_eq : a n • coordinateToEuclidean (s.position p₂) - a n • coordinateToEuclidean (s.position (p₁ n)) =
          t • N (p₁ n) := by
        have := sub_eq_zero.mp hpr.symm
        simpa only [t, real_inner_comm] using this
      exact eq_add_of_sub_eq' hsub_eq
    -- Bound `|t| ≤ 3 * ‖X_n (p₁ n) - X_n (q₂ n)‖` via `uniformTangentGraph_dist_le_two_proj`!
    have ht_bd : |t| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
        a n • coordinateToEuclidean (s.position (q₂ n))‖ := by
      have hdist_hit := uniformTangentGraph_dist_le_two_proj G₂ (hN_unit (q₂ n))
        hemb_n.isEmbedding hreg_n hperp_n hB_pos.le (hN_unit (p₁ n)) hσ (by linarith)
        (ball_subset_ball (by linarith) hsec_ball) (mem_ball_self hr_u_pos)
      dsimp only at hdist_hit
      rw [← hX_p₂, ← hX_q₂] at hdist_hit
      have hproj_eq : ((normalReferencePlane (N (p₁ n))).orthogonalProjectionOnto
          (coordinateToEuclidean (Y_n p₂) - coordinateToEuclidean (Y_n (q₂ n))) : E3) = (u_proj : E3) := by
        rw [hX_p₂, hX_q₂, hsec_proj]
      rw [hproj_eq] at hdist_hit
      have hu_le : ‖(u_proj : E3)‖ ≤ ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
          a n • coordinateToEuclidean (s.position (q₂ n))‖ :=
        (normalReferencePlane (N (p₁ n))).norm_orthogonalProjectionOnto_apply_le _
      have ht_norm : |t| = ‖a n • coordinateToEuclidean (s.position p₂) -
          a n • coordinateToEuclidean (s.position (p₁ n))‖ := by
        rw [hhit, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hN_unit (p₁ n), mul_one]
      have htri := norm_sub_le_norm_sub_add_norm_sub (a n • coordinateToEuclidean (s.position p₂))
        (a n • coordinateToEuclidean (s.position (q₂ n))) (a n • coordinateToEuclidean (s.position (p₁ n)))
      rw [norm_sub_rev (a n • coordinateToEuclidean (s.position (q₂ n)))] at htri
      have hdist_hit' : ‖a n • coordinateToEuclidean (s.position p₂) -
          a n • coordinateToEuclidean (s.position (q₂ n))‖ ≤ 2 * ‖(u_proj : E3)‖ := by
        simpa only [Y_n, map_smul] using hdist_hit
      linarith
    -- Prove `t ≠ 0` (i.e., `p₂ ≠ p₁ n`) because `G₂ '' ball 0 (r_u / 2)` is disjoint from `Φ₁ n '' ball z (‖z‖ / 3)`!
    have ht_ne : t ≠ 0 := by
      intro ht0
      have hp₂_eq : p₂ = p₁ n := by
        rw [ht0, zero_smul, add_zero] at hhit
        have hY : Y_n p₂ = Y_n (p₁ n) := by
          have := congrArg surfaceCartesianEquiv hhit
          simpa only [Y_n, map_smul, surfaceCartesian_toEuclidean] using this
        exact hemb_n.injective hY
      -- Clopen matching: `G₂ '' ball 0 (r_u / 2) ⊆ Φ₂ n '' ball z (‖z‖ / 3)` (via `q₂ n = Φ₂ n z`),
      -- contradicting `h₁ n z < h₂ n z` at `p₁ n = p₂`!
      let e₂ := normalReferencePlaneCoordinates (hN_unit (q₂ n))
      let w_of (b : ℂ) : ℂ := spatialGraphProjection 0 1
        (T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) - a n • s.position (p_n n)))
      have hw_in : ∀ b ∈ ball (0 : ℂ) (r_u / 2), w_of b ∈ ball z (‖z‖ / 4) := by
        intro b hb
        have htr := G₂.travel (e₂ b) ((normalReferencePlaneCoordinates_ball (hN_unit (q₂ n))).mpr
          (ball_subset_ball (by linarith) hb))
        have hbn : ‖b‖ < r_u / 2 := mem_ball_zero_iff.mp hb
        have htr' : ‖a n • coordinateToEuclidean (s.position (G₂.complexParameter (hN_unit (q₂ n)) b)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ < 2 * r_u := by
          change dist _ _ ≤ 4 * ‖e₂ b‖ at htr
          rw [dist_eq_norm, e₂.norm_map] at htr
          have h4 : 4 * ‖b‖ < 2 * r_u := by linarith
          change ‖a n • coordinateToEuclidean (s.position (G₂.parameter (e₂ b))) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ < 2 * r_u
          simpa only [Y_n, map_smul] using htr.trans_lt h4
        have hT_dist : ‖T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) -
            a n • s.position (q₂ n))‖ ≤ 2 * r_u := by
          have hsq : ‖coordinateToEuclidean (T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) -
              a n • s.position (q₂ n)))‖ =
              ‖a n • coordinateToEuclidean (s.position (G₂.complexParameter (hN_unit (q₂ n)) b)) -
              a n • coordinateToEuclidean (s.position (q₂ n))‖ := by
            apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
              EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
            have h1 := hT_orth_all n
              (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) - a n • s.position (q₂ n))
              (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) - a n • s.position (q₂ n))
            change (T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) -
              a n • s.position (q₂ n))) ⬝ᵥ
              (T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) -
              a n • s.position (q₂ n))) =
              (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) - a n • s.position (q₂ n)) ⬝ᵥ
              (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) - a n • s.position (q₂ n))
            exact h1
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          have hle := PiLp.norm_apply_le (coordinateToEuclidean (T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) -
              a n • s.position (q₂ n)))) i
          exact hle.trans (hsq.le.trans htr'.le)
        have hq₂_gr := (hshn.2.2 z (mem_ball_self (by positivity))).2.2.2.2
        have hw_sub : w_of b - z = spatialGraphProjection 0 1
            (T_n n (a n • s.position (G₂.complexParameter (hN_unit (q₂ n)) b) - a n • s.position (q₂ n))) := by
          have hz_eq : z = spatialGraphProjection 0 1 (T_n n (a n • s.position (q₂ n) - a n • s.position (p_n n))) := by
            rw [hq₂_gr]; apply Complex.ext <;> simp [spatialGraphProjection]
          conv_lhs => rw [hz_eq]
          dsimp [w_of]
          rw [← map_sub, ← map_sub]
          congr 2; abel
        rw [mem_ball, dist_eq_norm, hw_sub]
        have hπ_norm (v : Fin 3 → ℝ) : ‖spatialGraphProjection 0 1 v‖ ≤ 2 * ‖v‖ := by
          have h1 : ‖spatialGraphProjection 0 1 v‖ ≤ |v 0| + |v 1| := by
            simpa [spatialGraphProjection] using Complex.norm_le_abs_re_add_abs_im (spatialGraphProjection 0 1 v)
          have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
          have h2 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
          linarith
        exact (hπ_norm _).trans_lt (by linarith [hT_dist, hr_u_z])
      -- Show `G₂.complexParameter _ b ∈ Φ₂ n '' ball z (‖z‖ / 4)` for all `b ∈ ball 0 (r_u / 2)` by connectedness!
      let O₂ : Set s.carrier := Φ₂ n '' ball z (‖z‖ / 4)
      let K₂ : Set s.carrier := Φ₂ n '' closedBall z (‖z‖ / 4)
      have hK₂_sub : closedBall z (‖z‖ / 4) ⊆ ball z (‖z‖ / 3) := closedBall_subset_ball (by linarith)
      have hO₂_open : IsOpen O₂ := by
        let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
        let Y_n' : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q - a n • s.position (p_n n)
        have hreg_n' : ∀ q, RegularImmersionChart Y_n' (chartAt ℂ q) := fun q => by
          have heq : Y_n' = fun w => a n • (s.position w - s.position (p_n n)) := by ext w i; simp [Y_n']; ring
          rw [heq]; exact regular_chart_positive_dilation (s.regular_charts q) (A.positive n) (s.position (p_n n))
        exact smooth_rotated_graph_isOpen_aux hreg_n' (T_n n) isOpen_ball
          (hshn.2.1.mono (ball_subset_closedBall.trans hK₂_sub))
          (fun w hw => (hshn.2.2 w (hK₂_sub (ball_subset_closedBall hw))).2.1)
          (fun w hw => (hshn.2.2 w (hK₂_sub (ball_subset_closedBall hw))).2.2.2.2)
      have hK₂_closed : IsClosed K₂ := by
        let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
        exact ((isCompact_closedBall z (‖z‖ / 4)).image_of_continuousOn (hshn.2.1.mono hK₂_sub)).isClosed
      have hG₂_c : ContinuousOn (G₂.complexParameter (hN_unit (q₂ n))) (ball (0 : ℂ) (r_u / 2)) :=
        G₂.continuous.comp e₂.continuous.continuousOn (fun b hb =>
          (normalReferencePlaneCoordinates_ball (hN_unit (q₂ n))).mpr (ball_subset_ball (by linarith) hb))
      let V₁ : Set ℂ := ball (0 : ℂ) (r_u / 2) ∩ G₂.complexParameter (hN_unit (q₂ n)) ⁻¹' O₂
      let V₂ : Set ℂ := ball (0 : ℂ) (r_u / 2) ∩ G₂.complexParameter (hN_unit (q₂ n)) ⁻¹' K₂ᶜ
      have hV₁_open : IsOpen V₁ := hG₂_c.isOpen_inter_preimage isOpen_ball hO₂_open
      have hV₂_open : IsOpen V₂ := hG₂_c.isOpen_inter_preimage isOpen_ball hK₂_closed.isOpen_compl
      have hcover : ball (0 : ℂ) (r_u / 2) ⊆ V₁ ∪ V₂ := by
        intro b hb
        by_cases hK : G₂.complexParameter (hN_unit (q₂ n)) b ∈ K₂
        · left
          obtain ⟨w, hwK, hw_eq⟩ := hK
          have hgr := (hshn.2.2 w (hK₂_sub hwK)).2.2.2.2
          have hw_id : w = w_of b := by
            dsimp [w_of]; rw [← hw_eq, hgr]; apply Complex.ext <;> simp [spatialGraphProjection]
          exact ⟨hb, w, hw_id ▸ hw_in b hb, hw_eq⟩
        · exact Or.inr ⟨hb, hK⟩
      have h0V₁ : (0 : ℂ) ∈ ball (0 : ℂ) (r_u / 2) ∩ V₁ :=
        ⟨mem_ball_self (by positivity), mem_ball_self (by positivity), z, mem_ball_self (by positivity),
          (G₂.complexParameter_zero (hN_unit (q₂ n))).symm⟩
      have hp₂_in_O₂ : p₂ ∈ O₂ := by
        by_contra hnot
        have hzV₂ : z_hit ∈ ball (0 : ℂ) (r_u / 2) ∩ V₂ := by
          rcases hcover hsec_ball with h1 | h2
          · exact absurd h1.2 hnot
          · exact ⟨hsec_ball, h2⟩
        obtain ⟨b', _, h1, h2⟩ := (convex_ball (0 : ℂ) (r_u / 2)).isPreconnected V₁ V₂ hV₁_open hV₂_open
          hcover ⟨0, h0V₁⟩ ⟨z_hit, hzV₂⟩
        exact h2.2 (Set.image_mono ball_subset_closedBall h1.2)
      obtain ⟨w₂, hw₂_ball, hw₂_eq⟩ := hp₂_in_O₂
      rw [hp₂_eq] at hw₂_eq
      have hgr1 := (hshn.2.2 z (mem_ball_self (by positivity))).2.2.2.1
      have hgr2 := (hshn.2.2 w₂ (hK₂_sub (ball_subset_closedBall hw₂_ball))).2.2.2.2
      rw [hw₂_eq] at hgr2
      have hsame_vec := hgr1.symm.trans hgr2
      have hw₂_eq_z : w₂ = z := by
        apply Complex.ext
        · exact (congrFun hsame_vec 0).symm
        · exact (congrFun hsame_vec 1).symm
      subst hw₂_eq_z
      have hh_eq : h₁ n w₂ = h₂ n w₂ := congrFun hsame_vec 2
      have hlt := (hshn.2.2 w₂ (mem_ball_self (by positivity))).2.2.1
      linarith
    exact ⟨p₂, t, ht_ne, ht_bd, hhit⟩
  -- Extract opaque sequences `p₂`, `t`!
  have hseq_ex : ∃ (p₂ : ℕ → s.carrier) (t : ℕ → ℝ),
      ∀ᶠ n in (l : Filter ℕ),
        t n ≠ 0 ∧
        |t n| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ ∧
        a n • coordinateToEuclidean (s.position (p₂ n)) =
          a n • coordinateToEuclidean (s.position (p₁ n)) + t n • N (p₁ n) := by
    let pick (n : ℕ) : s.carrier × ℝ :=
      if h : ∃ p₂ t, t ≠ 0 ∧ |t| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (p₁ n)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ ∧
          a n • coordinateToEuclidean (s.position p₂) =
            a n • coordinateToEuclidean (s.position (p₁ n)) + t • N (p₁ n)
      then (h.choose, h.choose_spec.choose)
      else (p₁ n, 0)
    refine ⟨fun n => (pick n).1, fun n => (pick n).2, ?_⟩
    filter_upwards [hgood_ev] with n hn
    have hspec := hn.choose_spec.choose_spec
    simpa only [pick, hn, ↓reduceDIte] using hspec
  obtain ⟨p₂, t, ht_ev⟩ := hseq_ex
  have ht_zero : Tendsto t (l : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hdist_pq.const_mul 3)
    filter_upwards [ht_ev] with n hn
    simpa only [Real.norm_eq_abs] using hn.2.1
  exact ⟨hy_reg, p₁, p₂, t, hp₁_lim, ht_zero, ht_ev.mono fun n hn => ⟨hn.1, hn.2.2⟩⟩

/-! ### Part 4: Clopen Propagation Along Every `A.directStep` and Entire Leaf `A.leaf y₀` -/

set_option maxHeartbeats 800000 in
/-- Core uniform-ball transfer lemma: inside a uniform curvature-bounded ball `ball y R` (`y ∈ L \ S`),
let `P : ActualRegularLimitPatch s a l L y` be centered at `y`. For `r_s` small enough that
`P.position '' ball 0 r_s` stays in `ball y (r_u / 32) ∩ (L \ S)`, `HasDoubleNormalSheets` is
BOTH open and closed on `ball 0 r_s`, hence constant across all of `ball 0 r_s`! -/
private theorem double_normal_sheets_const_on_small_patch_ball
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
    {y : E3} (hy : y ∈ L \ S) (P : ActualRegularLimitPatch s a l L y) :
    ∃ r_s : ℝ, 0 < r_s ∧ r_s ≤ 1 / 4096 ∧
      (∀ z ∈ ball (0 : ℂ) r_s, coordinateToEuclidean (P.position z) ∈ L \ S) ∧
      ∀ z₁ ∈ ball (0 : ℂ) r_s, ∀ z₂ ∈ ball (0 : ℂ) r_s,
        HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z₁)) →
        HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z₂)) := by
  classical
  obtain ⟨V, hV_nhds, B₀, hB₀⟩ := regular y hy.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let r_u : ℝ := min (R / 16) (1 / (64 * B))
  have hr_u_pos : 0 < r_u := by dsimp [r_u]; positivity
  have hr_u_R : 4 * r_u ≤ R / 4 := by
    have : r_u ≤ R / 16 := min_le_left _ _; linarith
  have hr_u_B : 4 * B * r_u ≤ 1 / 16 := by
    have h1 : r_u ≤ 1 / (64 * B) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * B)
    have h3 : 4 * B * (1 / (64 * B)) = 1 / 16 := by field_simp; ring
    linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hP_cont0 : ContinuousAt (fun z => coordinateToEuclidean (P.position z)) 0 :=
    coordinateToEuclidean.continuous.continuousAt.comp (P.analytic 0 h0).continuousAt
  have hN_P_cont0 : ContinuousAt (euclideanUnitChartNormal P.position) 0 :=
    (euclideanUnitChartNormal_contDiffAt (P.analytic 0 h0).contDiffAt (P.regular 0 h0)).continuousAt
  have hnotS : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (P.position z) ∉ S :=
    hP_cont0.preimage_mem_nhds (A.closedS.isOpen_compl.mem_nhds (by rw [P.center]; exact hy.2))
  have hnear_y : ∀ᶠ z in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (P.position z)) y < r_u / 64 :=
    hP_cont0.eventually (show ∀ᶠ w in 𝓝 (coordinateToEuclidean (P.position 0)), dist w y < r_u / 64 by
      rw [P.center]; exact Metric.ball_mem_nhds y (by positivity))
  have hnear_N : ∀ᶠ z in 𝓝 (0 : ℂ),
      dist (euclideanUnitChartNormal P.position z) (euclideanUnitChartNormal P.position 0) < 1 / 32 :=
    hN_P_cont0.preimage_mem_nhds (ball_mem_nhds _ (by norm_num))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (isOpen_ball.mem_nhds h0) hnotS) (inter_mem hnear_y hnear_N))
  let r_s : ℝ := min r₁ (1 / 4096)
  have hr_s_pos : 0 < r_s := lt_min hr₁_pos (by norm_num)
  have hr_s_le : r_s ≤ 1 / 4096 := min_le_right _ _
  have hr_s_sub : ball (0 : ℂ) r_s ⊆ ball (0 : ℂ) r₁ := ball_subset_ball (min_le_left _ _)
  have hreg_rs : ∀ z ∈ ball (0 : ℂ) r_s, coordinateToEuclidean (P.position z) ∈ L \ S := fun z hz =>
    ⟨P.in_limit z (hr₁_sub (hr_s_sub hz)).1.1, (hr₁_sub (hr_s_sub hz)).1.2⟩
  refine ⟨r_s, hr_s_pos, hr_s_le, hreg_rs, ?_⟩
  -- Given ANY `z₁ ∈ ball 0 r_s` with `HasDoubleNormalSheets`, show `HasDoubleNormalSheets` holds for ALL `z₂ ∈ ball 0 r_s`!
  intro z₁ hz₁ z₂ hz₂ hdouble₁
  let x₁ : E3 := coordinateToEuclidean (P.position z₁)
  obtain ⟨hx₁_reg, p₁, p₂, t, hp₁_lim, ht_zero, ht_ev⟩ := hdouble₁
  have hp₂_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₂ n))) (l : Filter ℕ) (𝓝 x₁) := by
    have h1 : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₁ n)) + t n • N (p₁ n))
        (l : Filter ℕ) (𝓝 (x₁ + 0)) := by
      refine hp₁_lim.add ?_
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by rw [norm_smul, Real.norm_eq_abs, hN_unit (p₁ n), mul_one]) ?_)
      simpa using ht_zero.abs
    rw [add_zero] at h1
    exact h1.congr' (ht_ev.mono fun n hn => hn.2.symm)
  -- Build uniform tangent graphs `G₁ n` at `p₁ n` and `G₂ n` at `p₂ n` of radius `r_u`!
  obtain ⟨σ₁, hσ₁, hN₁_lim⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hx₁_reg hp₁_lim
  obtain ⟨σ₂, hσ₂, hN₂_lim⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hx₁_reg hp₂_lim
  have hG_ev : ∀ᶠ n in (l : Filter ℕ),
      ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
        (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
        ∀ a₁ ∈ ball (0 : normalReferencePlane (N (p₁ n))) r_u,
          ∀ a₂ ∈ ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8),
            G₁.parameter a₁ ≠ G₂.parameter a₂ := by
    filter_upwards [hfiner hB₀, ht_ev,
      Metric.tendsto_nhds.mp hp₁_lim (r_u / 64) (by positivity),
      Metric.tendsto_nhds.mp hp₂_lim (r_u / 64) (by positivity),
      Metric.tendsto_nhds.mp ht_zero (r_u / 8) (by positivity)] with n hBn htn hp₁n hp₂n ht_sm
    let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
    have hmin_n : ∀ q, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal q)
    have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0 := by
      intro q v
      have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
        (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
          (by simp)).hasFDerivAt.const_smul (a n)).fderiv
      rw [hfd, smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
    have hx₁_y : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
    have hcurv_ball (p₀ : s.carrier) (hp₀ : dist (a n • coordinateToEuclidean (s.position p₀)) x₁ < r_u / 64) :
        ∀ q, dist (coordinateToEuclidean (Y_n q)) (coordinateToEuclidean (Y_n p₀)) ≤ R / 4 →
          surfaceCurvatureScale Y_n q ≤ B := by
      intro q hq
      have hqV : a n • coordinateToEuclidean (s.position q) ∈ V := by
        apply hR_sub
        have ht1 := dist_triangle (a n • coordinateToEuclidean (s.position q))
          (a n • coordinateToEuclidean (s.position p₀)) y
        have ht2 := dist_triangle (a n • coordinateToEuclidean (s.position p₀)) x₁ y
        have hq' : dist (a n • coordinateToEuclidean (s.position q))
            (a n • coordinateToEuclidean (s.position p₀)) ≤ R / 4 := by simpa only [Y_n, map_smul] using hq
        exact mem_ball.mpr (by linarith [hr_u_R])
      exact (hBn q hqV).trans (le_max_left B₀ 1)
    obtain ⟨G₁⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n (p₁ n) hB_pos.le hr_u_pos hr_u_R (by linarith [hr_u_B]) (hcurv_ball (p₁ n) hp₁n)
    obtain ⟨G₂⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n (p₂ n) hB_pos.le hr_u_pos hr_u_R (by linarith [hr_u_B]) (hcurv_ball (p₂ n) hp₂n)
    have hnot_on : p₂ n ∉ G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) r_u :=
      normal_hit_not_on_sheet G₁ (hN_unit (p₁ n)) htn.1 (by simpa only [Y_n, map_smul] using htn.2)
    have hclose : ‖coordinateToEuclidean (Y_n (p₂ n)) - coordinateToEuclidean (Y_n (p₁ n))‖ ≤ r_u / 8 := by
      have h1 : coordinateToEuclidean (Y_n (p₂ n)) - coordinateToEuclidean (Y_n (p₁ n)) = t n • N (p₁ n) := by
        simpa only [Y_n, map_smul, add_sub_cancel_left] using congrArg (fun v => v - a n • coordinateToEuclidean (s.position (p₁ n))) htn.2
      rw [h1, norm_smul, Real.norm_eq_abs, hN_unit (p₁ n), mul_one]
      rw [Real.dist_eq, sub_zero] at ht_sm; linarith
    have hdisj := (uniformTangentGraph_same_sheet_or_disjoint G₁ (G₂.restrict (r' := r_u / 8) (by linarith))
      hemb_n.isEmbedding hreg_n (hN_unit (p₁ n)) (by positivity : 0 < r_u / 8) hclose (by linarith)).resolve_right hnot_on
    exact ⟨G₁, G₂, hdisj⟩
  -- Extract opaque sequences `G₁_n`, `G₂_n` via `Exists.choose` inside a single `have`!
  have hG_ex : ∃ (S₁ S₂ : ℕ → Set s.carrier),
      ∀ᶠ n in (l : Filter ℕ),
        ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
          (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
          S₁ n = G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) (r_u / 16) ∧
          S₂ n = G₂.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 16) ∧
          Disjoint (G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) r_u)
            (G₂.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8)) := by
    let S₁ : ℕ → Set s.carrier := fun n =>
      if h : ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
        (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
        ∀ a₁ ∈ ball (0 : normalReferencePlane (N (p₁ n))) r_u,
          ∀ a₂ ∈ ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8),
            G₁.parameter a₁ ≠ G₂.parameter a₂
      then h.choose.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) (r_u / 16) else ∅
    let S₂ : ℕ → Set s.carrier := fun n =>
      if h : ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
        (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
        ∀ a₁ ∈ ball (0 : normalReferencePlane (N (p₁ n))) r_u,
          ∀ a₂ ∈ ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8),
            G₁.parameter a₁ ≠ G₂.parameter a₂
      then h.choose_spec.choose.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 16) else ∅
    refine ⟨S₁, S₂, ?_⟩
    filter_upwards [hG_ev] with n hn
    refine ⟨hn.choose, hn.choose_spec.choose, by simp only [S₁, hn, ↓reduceDIte], by simp only [S₂, hn, ↓reduceDIte], ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hEq⟩
    exact hn.choose_spec.choose_spec a₁ ha₁ a₂ ha₂ hEq.symm
  obtain ⟨S₁, S₂, hS_ev⟩ := hG_ex
  -- Define `W := {z ∈ ball 0 r_s | ∃ q₁ q₂, (∀ᶠ n in l, q₁ n ∈ S₁ n ∧ q₂ n ∈ S₂ n) ∧ X_n (q₁ n) → P z ∧ X_n (q₂ n) → P z}`!
  -- Show `W` is nonempty (`z₁ ∈ W`), open, and closed in `ball 0 r_s`!
  let W : Set ℂ := {z ∈ ball (0 : ℂ) r_s |
    ∃ q₁ q₂ : ℕ → s.carrier,
      (∀ᶠ n in (l : Filter ℕ), q₁ n ∈ S₁ n ∧ q₂ n ∈ S₂ n) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (q₁ n))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P.position z))) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (q₂ n))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P.position z)))}
  have hz₁_W : z₁ ∈ W := by
    refine ⟨hz₁, p₁, p₂, ?_, hp₁_lim, hp₂_lim⟩
    filter_upwards [hS_ev] with n ⟨G₁, G₂, hS₁, hS₂, _⟩
    exact ⟨by rw [hS₁]; exact ⟨0, mem_ball_self (by positivity), G₁.center⟩,
           by rw [hS₂]; exact ⟨0, mem_ball_self (by positivity), G₂.center⟩⟩
  -- Helper: any `q : ℕ → s.carrier` with `q n ∈ G.parameter '' ball 0 (r_u / 16)` and `X_n (q n) → P z`
  -- propagates along `P` to a neighborhood of `z` staying inside `G.parameter '' ball 0 (r_u / 16)`!
  have hsheet_open (S_k : ℕ → Set s.carrier) (p_k : ℕ → s.carrier)
      (hp_k_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_k n))) (l : Filter ℕ) (𝓝 x₁))
      (hSk_ev : ∀ᶠ n in (l : Filter ℕ),
        ∃ G : UniformTangentGraph (fun q => a n • s.position q) N (p_k n) B r_u,
          S_k n = G.parameter '' ball (0 : normalReferencePlane (N (p_k n))) (r_u / 16))
      {z : ℂ} (hz : z ∈ ball (0 : ℂ) r_s) (q : ℕ → s.carrier)
      (hq_in : ∀ᶠ n in (l : Filter ℕ), q n ∈ S_k n)
      (hq_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (q n))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P.position z)))) :
      ∃ δ > 0, ∀ w ∈ ball z δ ∩ ball (0 : ℂ) r_s,
        ∃ q' : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), q' n ∈ S_k n) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (q' n))) (l : Filter ℕ)
            (𝓝 (coordinateToEuclidean (P.position w))) := by
    let x_z : E3 := coordinateToEuclidean (P.position z)
    have hxz_reg : x_z ∈ L \ S := hreg_rs z hz
    obtain ⟨Vz, hVz, Bz, hBz⟩ := regular x_z hxz_reg.2
    obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive q
      hq_lim hVz Bz hBz (hits x_z hxz_reg.1) outside
    have hsame : Q.position 0 = P.position z := surfaceCartesianEquiv.symm.injective Q.center
    obtain ⟨U_Q, U_P, hUQ_open, hUP_open, h0UQ, hzUP, hUQ_sub, hUP_sub, _, _, hEqImg⟩ :=
      Q.compatible A.positive P h0 (ball_subset_ball hr_s_le hz) hsame
        (isOpen_ball.mem_nhds h0) (isOpen_ball.mem_nhds hz)
    -- Choose `ρ_Q > 0` so `Q.position '' closedBall 0 ρ_Q ⊆ ball x₁ (r_u / 24)`!
    have hxz_x₁ : dist x_z x₁ < r_u / 32 := by
      have h1 : dist x_z y < r_u / 64 := (hr₁_sub (hr_s_sub hz)).2.1
      have h2 : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
      have htri := dist_triangle x_z y x₁; rw [dist_comm y x₁] at htri; linarith
    have hQ_near : ∀ᶠ ζ in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (Q.position ζ)) x₁ < r_u / 24 :=
      (coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0).continuousAt).eventually
        (isOpen_ball.mem_nhds (by change dist (coordinateToEuclidean (Q.position 0)) x₁ < r_u / 24; rw [Q.center]; linarith))
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (inter_mem (isOpen_ball.mem_nhds h0) (hUQ_open.mem_nhds h0UQ)) hQ_near)
    let ρ_Q : ℝ := ρ₁ / 2
    have hρQ_pos : 0 < ρ_Q := half_pos hρ₁_pos
    have hρQ_ball : closedBall (0 : ℂ) ρ_Q ⊆ ball (0 : ℂ) (1 / 4096) :=
      fun ζ hζ => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ_Q]; linarith) hζ)).1.1
    -- For `∀ᶠ n in l` and ALL `ζ ∈ ball 0 ρ_Q`, `Q.parameter n ζ ∈ S_k n` by clopen connectedness!
    have hQ_in_Sk : ∀ᶠ n in (l : Filter ℕ), ∀ ζ ∈ ball (0 : ℂ) ρ_Q, Q.parameter n ζ ∈ S_k n := by
      have hQ_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
        (closedBall (0 : ℂ) ρ_Q) hρQ_ball (isCompact_closedBall (0 : ℂ) ρ_Q)
      rw [Metric.tendstoUniformlyOn_iff] at hQ_unif
      filter_upwards [hSk_ev, hq_in, hQ0, hQ_unif (r_u / 256) (by positivity),
        Metric.tendsto_nhds.mp hp_k_lim (r_u / 128) (by positivity)] with n ⟨G, hSG⟩ hqn hQ0n hQn hpk
      let K_n := normalReferencePlane (N (p_k n))
      let O_sheet : Set s.carrier := G.parameter '' ball (0 : K_n) (r_u / 16)
      let C_sheet : Set s.carrier := G.parameter '' closedBall (0 : K_n) (r_u / 16)
      have hemb_n : IsEmbedding (fun w => a n • s.position w) :=
        (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
      have hreg_n : ∀ w, RegularImmersionChart (fun v => a n • s.position v) (chartAt ℂ w) := fun w => by
        simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
      have hO_open : IsOpen O_sheet :=
        (G.restrict (r' := r_u / 16) (by linarith)).parameter_image_isOpen hemb_n hreg_n (hN_unit (p_k n))
      have hC_closed : IsClosed C_sheet := by
        let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
        exact ((isCompact_closedBall (0 : K_n) (r_u / 16)).image_of_continuousOn
          (G.continuous.mono (closedBall_subset_ball (by linarith)))).isClosed
      have hQ_c : ContinuousOn (Q.parameter n) (ball (0 : ℂ) ρ_Q) :=
        (hQcont n).mono (ball_subset_closedBall.trans hρQ_ball)
      let A₁ : Set ℂ := ball (0 : ℂ) ρ_Q ∩ Q.parameter n ⁻¹' O_sheet
      let A₂ : Set ℂ := ball (0 : ℂ) ρ_Q ∩ Q.parameter n ⁻¹' C_sheetᶜ
      have hA₁_open : IsOpen A₁ := hQ_c.isOpen_inter_preimage isOpen_ball hO_open
      have hA₂_open : IsOpen A₂ := hQ_c.isOpen_inter_preimage isOpen_ball hC_closed.isOpen_compl
      have hcov : ball (0 : ℂ) ρ_Q ⊆ A₁ ∪ A₂ := by
        intro ζ hζ
        by_cases hC : Q.parameter n ζ ∈ C_sheet
        · left
          obtain ⟨u, huC, hu_eq⟩ := hC
          have hproj_u := G.projection u (closedBall_subset_ball (by linarith) huC)
          rw [hu_eq] at hproj_u
          have hu_norm : ‖u‖ < r_u / 16 := by
            rw [← hproj_u]
            have h1 := K_n.norm_orthogonalProjectionOnto_apply_le
              (coordinateToEuclidean (a n • s.position (Q.parameter n ζ)) -
                coordinateToEuclidean (a n • s.position (p_k n)))
            have h2 : dist (a n • coordinateToEuclidean (s.position (Q.parameter n ζ)))
                (coordinateToEuclidean (Q.position ζ)) < r_u / 128 := by
              have hd := hQn ζ (ball_subset_closedBall hζ)
              rw [dist_eq_norm] at hd ⊢
              have hsq : ‖coordinateToEuclidean (Q.position ζ - a n • s.position (Q.parameter n ζ))‖ ≤
                  2 * ‖Q.position ζ - a n • s.position (Q.parameter n ζ)‖ := by
                have h3 : ‖coordinateToEuclidean (Q.position ζ - a n • s.position (Q.parameter n ζ))‖ ^ 2 ≤
                    3 * ‖Q.position ζ - a n • s.position (Q.parameter n ζ)‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
                  simp only [coordinateToEuclidean, star_trivial, dotProduct, Fin.sum_univ_three]
                  set v := Q.position ζ - a n • s.position (Q.parameter n ζ)
                  have c0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
                  have c1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
                  have c2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
                  have hsq0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by
                    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c0 2
                  have hsq1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by
                    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
                  have hsq2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by
                    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
                  change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 3 * ‖v‖ ^ 2
                  linarith
                apply le_of_sq_le_sq _ (by positivity)
                nlinarith [sq_nonneg ‖Q.position ζ - a n • s.position (Q.parameter n ζ)‖]
              rw [map_sub, map_smul, norm_sub_rev] at hsq
              linarith
            have h3 : dist (coordinateToEuclidean (Q.position ζ)) x₁ < r_u / 24 :=
              (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hζ)).2
            have ht1 := dist_triangle (a n • coordinateToEuclidean (s.position (Q.parameter n ζ)))
              (coordinateToEuclidean (Q.position ζ)) (a n • coordinateToEuclidean (s.position (p_k n)))
            have ht2 := dist_triangle (coordinateToEuclidean (Q.position ζ)) x₁
              (a n • coordinateToEuclidean (s.position (p_k n)))
            rw [dist_comm x₁] at ht2
            have hd_eq : ‖coordinateToEuclidean (a n • s.position (Q.parameter n ζ)) -
                coordinateToEuclidean (a n • s.position (p_k n))‖ =
                dist (a n • coordinateToEuclidean (s.position (Q.parameter n ζ)))
                  (a n • coordinateToEuclidean (s.position (p_k n))) := by
              rw [map_smul, map_smul, dist_eq_norm]
            rw [hd_eq] at h1
            linarith
          exact ⟨hζ, u, mem_ball_zero_iff.mpr hu_norm, hu_eq⟩
        · exact Or.inr ⟨hζ, hC⟩
      have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) ρ_Q ∩ A₁ := by
        refine ⟨mem_ball_self hρQ_pos, mem_ball_self hρQ_pos, ?_⟩
        change Q.parameter n 0 ∈ O_sheet
        rw [hQ0n]
        dsimp only [O_sheet]
        rw [← hSG]; exact hqn
      intro ζ hζ
      rw [hSG]
      by_contra hnot
      have hζA₂ : ζ ∈ ball (0 : ℂ) ρ_Q ∩ A₂ := by
        rcases hcov hζ with h1 | h2
        · exact absurd h1.2 hnot
        · exact ⟨hζ, h2⟩
      obtain ⟨ζ', _, h1, h2⟩ := (convex_ball (0 : ℂ) ρ_Q).isPreconnected A₁ A₂ hA₁_open hA₂_open
        hcov ⟨0, h0_in⟩ ⟨ζ, hζA₂⟩
      exact h2.2 (Set.image_mono ball_subset_closedBall h1.2)
    -- Now transfer to an open ball `ball z δ` in `P`'s domain using `Q.compatible P`!
    have hP_pre : ∀ᶠ w in 𝓝 z, w ∈ U_P ∧
        ∃ ζ ∈ ball (0 : ℂ) ρ_Q, Q.position ζ = P.position w := by
      -- Since `P.position` is continuous and `Q.position '' ball 0 ρ_Q` is an open subset of `Q.position '' U_Q = P.position '' U_P`:
      obtain ⟨U_Q', U_P', hUQ'_o, hUP'_o, h0UQ', hzUP', hUQ'_sub, hUP'_sub, _, _, hEqImg'⟩ :=
        Q.compatible A.positive P h0 (ball_subset_ball hr_s_le hz) hsame
          (Metric.ball_mem_nhds (0 : ℂ) hρQ_pos) (hUP_open.mem_nhds hzUP)
      filter_upwards [hUP'_o.mem_nhds hzUP'] with w hw
      have hw_mem : P.position w ∈ Q.position '' U_Q' := hEqImg'.symm ▸ ⟨w, hw, rfl⟩
      obtain ⟨ζ, hζ, hζeq⟩ := hw_mem
      exact ⟨hUP'_sub hw, ζ, hUQ'_sub hζ, hζeq⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP_pre
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    obtain ⟨_, ζ, hζ_ball, hζ_eq⟩ := hδ_sub hw.1
    refine ⟨fun n => Q.parameter n ζ, hQ_in_Sk.mono fun n hn => hn ζ hζ_ball, ?_⟩
    have hcv := (coordinateToEuclidean.continuous.continuousAt.tendsto).comp
      (Q.values.tendsto_at (hρQ_ball (ball_subset_closedBall hζ_ball)))
    rw [hζ_eq] at hcv
    exact hcv.congr (fun n => (map_smul coordinateToEuclidean (a n) (s.position (Q.parameter n ζ))).symm)
  -- Show `W` is OPEN in `ball 0 r_s`!
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_rs, q₁, q₂, hq_in, hq₁_lim, hq₂_lim⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hsheet_open S₁ p₁ hp₁_lim
      (hS_ev.mono fun n ⟨G₁, _, hS₁, _, _⟩ => ⟨G₁, hS₁⟩) hz_rs q₁ (hq_in.mono fun n hn => hn.1) hq₁_lim
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hsheet_open S₂ p₂ hp₂_lim
      (hS_ev.mono fun n ⟨_, G₂, _, hS₂, _⟩ => ⟨G₂, hS₂⟩) hz_rs q₂ (hq_in.mono fun n hn => hn.2) hq₂_lim
    refine Filter.mem_of_superset (inter_mem (ball_mem_nhds z (lt_min hδ₁_pos hδ₂_pos))
      (isOpen_ball.mem_nhds hz_rs)) (fun w ⟨hw_d, hw_rs⟩ => ?_)
    obtain ⟨q₁', hq₁'_in, hq₁'_lim⟩ := hδ₁ w ⟨ball_subset_ball (min_le_left _ _) hw_d, hw_rs⟩
    obtain ⟨q₂', hq₂'_in, hq₂'_lim⟩ := hδ₂ w ⟨ball_subset_ball (min_le_right _ _) hw_d, hw_rs⟩
    exact ⟨hw_rs, q₁', q₂', hq₁'_in.and hq₂'_in, hq₁'_lim, hq₂'_lim⟩
  -- Show `W` is CLOSED in `ball 0 r_s` (`closure W ∩ ball 0 r_s ⊆ W`)!
  have hW_closed : closure W ∩ ball (0 : ℂ) r_s ⊆ W := by
    intro z₀ ⟨hz₀_cl, hz₀_rs⟩
    let x₀ : E3 := coordinateToEuclidean (P.position z₀)
    have hx₀_x₁ : dist x₀ x₁ < r_u / 32 := by
      have h1 : dist x₀ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₀_rs)).2.1
      have h2 : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
      have htri := dist_triangle x₀ y x₁; rw [dist_comm y x₁] at htri; linarith
    -- Helper: pick `q_k n ∈ S_k n` projecting onto `P_{N(p_k n)}(x₀ - X_n(p_k n))`!
    have hpick_sheet (S_k : ℕ → Set s.carrier) (p_k : ℕ → s.carrier)
        (hp_k_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_k n))) (l : Filter ℕ) (𝓝 x₁))
        (hSk_ev : ∀ᶠ n in (l : Filter ℕ),
          ∃ G : UniformTangentGraph (fun q => a n • s.position q) N (p_k n) B r_u,
            S_k n = G.parameter '' ball (0 : normalReferencePlane (N (p_k n))) (r_u / 16))
        (hW_side : ∀ w ∈ W, ∃ r : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), r n ∈ S_k n) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (r n))) (l : Filter ℕ)
            (𝓝 (coordinateToEuclidean (P.position w)))) :
        ∃ q : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), q n ∈ S_k n) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (q n))) (l : Filter ℕ) (𝓝 x₀) := by
      have hproj_ex : ∀ᶠ n in (l : Filter ℕ),
          ∃ q ∈ S_k n, ∀ r ∈ S_k n,
            ‖a n • coordinateToEuclidean (s.position q) - a n • coordinateToEuclidean (s.position r)‖ ≤
              2 * ‖x₀ - a n • coordinateToEuclidean (s.position r)‖ := by
        filter_upwards [hSk_ev, Metric.tendsto_nhds.mp hp_k_lim (r_u / 64) (by positivity)] with n ⟨G, hSG⟩ hpk
        let K_n := normalReferencePlane (N (p_k n))
        let u₀ : K_n := K_n.orthogonalProjectionOnto
          (x₀ - a n • coordinateToEuclidean (s.position (p_k n)))
        have hu₀_in : u₀ ∈ ball (0 : K_n) (r_u / 16) := by
          rw [mem_ball_zero_iff]
          have h1 := K_n.norm_orthogonalProjectionOnto_apply_le (x₀ - a n • coordinateToEuclidean (s.position (p_k n)))
          have htri := dist_triangle x₀ x₁ (a n • coordinateToEuclidean (s.position (p_k n)))
          rw [dist_comm x₁] at htri
          rw [← dist_eq_norm] at h1
          linarith
        refine ⟨G.parameter u₀, by rw [hSG]; exact ⟨u₀, hu₀_in, rfl⟩, fun r hr => ?_⟩
        rw [hSG] at hr
        obtain ⟨u_r, hu_r, rfl⟩ := hr
        let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
        have hemb_n : IsEmbedding Y_n :=
          (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
        have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
          simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
        have hperp_n : ∀ w v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v), N w⟫ = 0 := by
          intro w v
          have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) =
              a n • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) :=
            (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt
              (by simp)).hasFDerivAt.const_smul (a n)).fderiv
          rw [hfd, smul_apply, map_smul, real_inner_smul_left, hN_perp w v, mul_zero]
        let e_n := normalReferencePlaneCoordinates (hN_unit (p_k n))
        have htilt : ‖N (p_k n) - (1 : ℝ) • N (p_k n)‖ + 4 * B * r_u ≤ 1 / 4 := by
          rw [one_smul, sub_self, norm_zero, zero_add]; linarith [hr_u_B]
        have hz₀_in : e_n.symm u₀ ∈ ball (0 : ℂ) r_u := by
          rw [mem_ball_zero_iff, e_n.symm.norm_map]; exact (mem_ball_zero_iff.mp hu₀_in).trans (by linarith)
        have hzr_in : e_n.symm u_r ∈ ball (0 : ℂ) r_u := by
          rw [mem_ball_zero_iff, e_n.symm.norm_map]; exact (mem_ball_zero_iff.mp hu_r).trans (by linarith)
        have hdist := uniformTangentGraph_dist_le_two_proj G (hN_unit (p_k n))
          hemb_n hreg_n hperp_n hB_pos.le (hN_unit (p_k n)) (Or.inl rfl) htilt hz₀_in hzr_in
        have hc1 : G.complexPosition (hN_unit (p_k n)) (e_n.symm u₀) =
            a n • coordinateToEuclidean (s.position (G.parameter u₀)) := by
          change coordinateToEuclidean (a n • s.position (G.parameter (e_n (e_n.symm u₀)))) = _
          rw [e_n.apply_symm_apply, map_smul]
        have hc2 : G.complexPosition (hN_unit (p_k n)) (e_n.symm u_r) =
            a n • coordinateToEuclidean (s.position (G.parameter u_r)) := by
          change coordinateToEuclidean (a n • s.position (G.parameter (e_n (e_n.symm u_r)))) = _
          rw [e_n.apply_symm_apply, map_smul]
        dsimp only at hdist
        rw [hc1, hc2] at hdist
        have hpr_eq : K_n.orthogonalProjectionOnto
            (a n • coordinateToEuclidean (s.position (G.parameter u₀)) -
              a n • coordinateToEuclidean (s.position (G.parameter u_r))) =
            K_n.orthogonalProjectionOnto (x₀ - a n • coordinateToEuclidean (s.position (G.parameter u_r))) := by
          have hp0 := G.projection u₀ (ball_subset_ball (by linarith) hu₀_in)
          have hsplit1 : a n • coordinateToEuclidean (s.position (G.parameter u₀)) -
              a n • coordinateToEuclidean (s.position (G.parameter u_r)) =
              (coordinateToEuclidean (Y_n (G.parameter u₀)) - coordinateToEuclidean (Y_n (p_k n))) -
              (a n • coordinateToEuclidean (s.position (G.parameter u_r)) - a n • coordinateToEuclidean (s.position (p_k n))) := by
            simp only [Y_n, map_smul]; abel
          have hsplit2 : x₀ - a n • coordinateToEuclidean (s.position (G.parameter u_r)) =
              (x₀ - a n • coordinateToEuclidean (s.position (p_k n))) -
              (a n • coordinateToEuclidean (s.position (G.parameter u_r)) - a n • coordinateToEuclidean (s.position (p_k n))) := by
            abel
          conv_lhs => rw [hsplit1, map_sub, hp0]
          conv_rhs => rw [hsplit2, map_sub]
        have hproj_le : ‖(K_n.orthogonalProjectionOnto
            (a n • coordinateToEuclidean (s.position (G.parameter u₀)) -
              a n • coordinateToEuclidean (s.position (G.parameter u_r))) : E3)‖ ≤
            ‖x₀ - a n • coordinateToEuclidean (s.position (G.parameter u_r))‖ := by
          rw [hpr_eq]
          exact K_n.norm_orthogonalProjectionOnto_apply_le _
        exact hdist.trans (mul_le_mul_of_nonneg_left hproj_le (by norm_num))
      have hq_ex : ∃ q : ℕ → s.carrier, ∀ᶠ n in (l : Filter ℕ),
          q n ∈ S_k n ∧ ∀ r ∈ S_k n,
            ‖a n • coordinateToEuclidean (s.position (q n)) - a n • coordinateToEuclidean (s.position r)‖ ≤
              2 * ‖x₀ - a n • coordinateToEuclidean (s.position r)‖ := by
        let pick (n : ℕ) : s.carrier :=
          if h : ∃ q ∈ S_k n, ∀ r ∈ S_k n,
            ‖a n • coordinateToEuclidean (s.position q) - a n • coordinateToEuclidean (s.position r)‖ ≤
              2 * ‖x₀ - a n • coordinateToEuclidean (s.position r)‖
          then h.choose else p_k n
        refine ⟨pick, ?_⟩
        filter_upwards [hproj_ex] with n hn
        simpa only [pick, hn, ↓reduceDIte] using hn.choose_spec
      obtain ⟨q, hq_ev⟩ := hq_ex
      refine ⟨q, hq_ev.mono fun n hn => hn.1, ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hP_cont := coordinateToEuclidean.continuous.continuousAt.comp
        (P.analytic z₀ (ball_subset_ball hr_s_le hz₀_rs)).continuousAt
      have hnear_W := (Metric.mem_closure_iff.mp hz₀_cl)
      obtain ⟨δ, hδ_pos, hδ_P⟩ := Metric.mem_nhds_iff.mp
        (hP_cont.preimage_mem_nhds (ball_mem_nhds x₀ (by positivity : 0 < ε / 6)))
      obtain ⟨w, hw_W, hw_d⟩ := hnear_W δ hδ_pos
      have hPw_d : dist (coordinateToEuclidean (P.position w)) x₀ < ε / 6 :=
        mem_ball.mp (hδ_P (mem_ball.mpr (by rwa [dist_comm])))
      obtain ⟨r, hr_in, hr_lim⟩ := hW_side w hw_W
      filter_upwards [hq_ev, hr_in, Metric.tendsto_nhds.mp hr_lim (ε / 6) (by positivity)] with n hqn hrn hr_d
      have hrx₀ : ‖x₀ - a n • coordinateToEuclidean (s.position (r n))‖ < ε / 3 := by
        rw [← dist_eq_norm, dist_comm]
        have htri := dist_triangle (a n • coordinateToEuclidean (s.position (r n)))
          (coordinateToEuclidean (P.position w)) x₀
        linarith
      have hqr := hqn.2 (r n) hrn
      rw [dist_eq_norm]
      have htri := norm_sub_le_norm_sub_add_norm_sub (a n • coordinateToEuclidean (s.position (q n)))
        (a n • coordinateToEuclidean (s.position (r n))) x₀
      rw [norm_sub_rev (a n • coordinateToEuclidean (s.position (r n))) x₀] at htri
      linarith
    obtain ⟨q₁, hq₁_in, hq₁_lim⟩ := hpick_sheet S₁ p₁ hp₁_lim
      (hS_ev.mono fun n ⟨G₁, _, hS₁, _, _⟩ => ⟨G₁, hS₁⟩)
      (fun w ⟨_, r₁, _, hr, hr₁, _⟩ => ⟨r₁, hr.mono fun n hn => hn.1, hr₁⟩)
    obtain ⟨q₂, hq₂_in, hq₂_lim⟩ := hpick_sheet S₂ p₂ hp₂_lim
      (hS_ev.mono fun n ⟨_, G₂, _, hS₂, _⟩ => ⟨G₂, hS₂⟩)
      (fun w ⟨_, _, r₂, hr, _, hr₂⟩ => ⟨r₂, hr.mono fun n hn => hn.2, hr₂⟩)
    exact ⟨hz₀_rs, q₁, q₂, hq₁_in.and hq₂_in, hq₁_lim, hq₂_lim⟩
  -- Connectedness of `ball 0 r_s` forces `z₂ ∈ W`!
  have hz₂_W : z₂ ∈ W :=
    (convex_ball (0 : ℂ) r_s).isPreconnected.subset_of_closure_inter_subset hW_open ⟨z₁, hz₁, hz₁_W⟩ hW_closed hz₂
  -- Now shoot the normal ray from `q₁ n ∈ S₁ n` onto `G₂ n` to obtain `HasDoubleNormalSheets` at `P z₂`!
  obtain ⟨_, q₁, q₂, hq_in, hq₁_lim, hq₂_lim⟩ := hz₂_W
  let x₂ : E3 := coordinateToEuclidean (P.position z₂)
  have hx₂_reg : x₂ ∈ L \ S := hreg_rs z₂ hz₂
  obtain ⟨τ₁, hτ₁, hNq₁_lim⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hx₂_reg hq₁_lim
  let n_P0 := euclideanUnitChartNormal P.position 0
  have hnP_z1 : dist (euclideanUnitChartNormal P.position z₁) n_P0 < 1 / 32 := (hr₁_sub (hr_s_sub hz₁)).2.2
  have hnP_z2 : dist (euclideanUnitChartNormal P.position z₂) n_P0 < 1 / 32 := (hr₁_sub (hr_s_sub hz₂)).2.2
  -- Note `N (q₁ n) → τ₁ • n_{x₂}` and `N (p₂ n) → σ₂ • n_{x₁}`, while `n_{x₁} = ±n_P z₁` and `n_{x₂} = ±n_P z₂`!
  -- Hence there is a fixed sign `σ' ∈ {1, -1}` with `‖N (q₁ n) - σ' • N (p₂ n)‖ < 1/8` eventually!
  have hnorm_pair : ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
      ∀ᶠ n in (l : Filter ℕ), ‖N (q₁ n) - σ' • N (p₂ n)‖ ≤ 1 / 8 := by
    have hnx1_eq : euclideanUnitChartNormal (A.patches x₁ hx₁_reg).position 0 =
        euclideanUnitChartNormal P.position z₁ ∨
        euclideanUnitChartNormal (A.patches x₁ hx₁_reg).position 0 =
        -euclideanUnitChartNormal P.position z₁ := by
      have hproj := A.normalProjection_eq_of_patch hx₁_reg P (ball_subset_ball hr_s_le hz₁) rfl
      unfold BlowdownRegularAtlas.normalProjection at hproj
      simp only [hx₁_reg, ↓reduceDIte] at hproj
      set n1 := euclideanUnitChartNormal (A.patches x₁ hx₁_reg).position 0
      set m1 := euclideanUnitChartNormal P.position z₁
      have hn1u : ‖n1‖ = 1 := euclideanUnitChartNormal_unit ((A.patches x₁ hx₁_reg).regular 0 h0)
      have hm1u : ‖m1‖ = 1 := euclideanUnitChartNormal_unit (P.regular z₁ (ball_subset_ball hr_s_le hz₁))
      have happly := congrArg (fun L : E3 →L[ℝ] E3 => L m1) hproj
      simp only [unorientedNormalProj_apply, real_inner_self_eq_norm_sq, hm1u, one_pow, one_smul] at happly
      have hsq : ⟪n1, m1⟫ ^ 2 = 1 := by
        have hnorm := congrArg norm happly
        rw [norm_smul, Real.norm_eq_abs, hn1u, hm1u, mul_one] at hnorm
        rw [← sq_abs]; nlinarith [hnorm]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left
        have hd : ‖n1 - m1‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hn1u, hm1u, h1]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
      · right
        have hd : ‖n1 + m1‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hn1u, hm1u, hm1]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
    have hnx2_eq : euclideanUnitChartNormal (A.patches x₂ hx₂_reg).position 0 =
        euclideanUnitChartNormal P.position z₂ ∨
        euclideanUnitChartNormal (A.patches x₂ hx₂_reg).position 0 =
        -euclideanUnitChartNormal P.position z₂ := by
      have hproj := A.normalProjection_eq_of_patch hx₂_reg P (ball_subset_ball hr_s_le hz₂) rfl
      unfold BlowdownRegularAtlas.normalProjection at hproj
      simp only [hx₂_reg, ↓reduceDIte] at hproj
      set n2 := euclideanUnitChartNormal (A.patches x₂ hx₂_reg).position 0
      set m2 := euclideanUnitChartNormal P.position z₂
      have hn2u : ‖n2‖ = 1 := euclideanUnitChartNormal_unit ((A.patches x₂ hx₂_reg).regular 0 h0)
      have hm2u : ‖m2‖ = 1 := euclideanUnitChartNormal_unit (P.regular z₂ (ball_subset_ball hr_s_le hz₂))
      have happly := congrArg (fun L : E3 →L[ℝ] E3 => L m2) hproj
      simp only [unorientedNormalProj_apply, real_inner_self_eq_norm_sq, hm2u, one_pow, one_smul] at happly
      have hsq : ⟪n2, m2⟫ ^ 2 = 1 := by
        have hnorm := congrArg norm happly
        rw [norm_smul, Real.norm_eq_abs, hn2u, hm2u, mul_one] at hnorm
        rw [← sq_abs]; nlinarith [hnorm]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left
        have hd : ‖n2 - m2‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hn2u, hm2u, h1]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
      · right
        have hd : ‖n2 + m2‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hn2u, hm2u, hm1]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
    have hP12 : ‖euclideanUnitChartNormal P.position z₂ - euclideanUnitChartNormal P.position z₁‖ < 1 / 16 := by
      rw [← dist_eq_norm]
      have htri := dist_triangle (euclideanUnitChartNormal P.position z₂) n_P0
        (euclideanUnitChartNormal P.position z₁)
      rw [dist_comm n_P0] at htri; linarith
    have hP12_rev : ‖euclideanUnitChartNormal P.position z₁ - euclideanUnitChartNormal P.position z₂‖ < 1 / 16 := by
      rwa [norm_sub_rev]
    have hP12_neg1 : ‖-euclideanUnitChartNormal P.position z₂ + euclideanUnitChartNormal P.position z₁‖ < 1 / 16 := by
      simpa only [neg_add_eq_sub] using hP12_rev
    have hpick_sign : ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        ‖τ₁ • euclideanUnitChartNormal (A.patches x₂ hx₂_reg).position 0 -
          σ' • (σ₂ • euclideanUnitChartNormal (A.patches x₁ hx₁_reg).position 0)‖ < 1 / 16 := by
      rcases hnx1_eq with h1 | h1 <;> rcases hnx2_eq with h2 | h2 <;>
        rcases hτ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;>
        first
        | exact ⟨1, Or.inl rfl, by simpa only [h1, h2, one_smul, neg_one_smul, neg_neg, sub_neg_eq_add] using hP12⟩
        | exact ⟨-1, Or.inr rfl, by simpa only [h1, h2, one_smul, neg_one_smul, neg_neg, sub_neg_eq_add] using hP12⟩
        | exact ⟨1, Or.inl rfl, by simpa only [h1, h2, one_smul, neg_one_smul, neg_neg, sub_neg_eq_add] using hP12_neg1⟩
        | exact ⟨-1, Or.inr rfl, by simpa only [h1, h2, one_smul, neg_one_smul, neg_neg, sub_neg_eq_add] using hP12_neg1⟩
    obtain ⟨σ', hσ', hlt⟩ := hpick_sign
    refine ⟨σ', hσ', ?_⟩
    have hlim := (hNq₁_lim.sub (hN₂_lim.const_smul σ')).norm
    filter_upwards [(tendsto_order.mp hlim).2 (1 / 8) (by linarith)] with n hn
    exact hn.le
  obtain ⟨σ', hσ', hN_close⟩ := hnorm_pair
  have hdist_q12 : Tendsto (fun n => ‖a n • coordinateToEuclidean (s.position (q₁ n)) -
      a n • coordinateToEuclidean (s.position (q₂ n))‖) (l : Filter ℕ) (𝓝 0) := by
    have h := hq₁_lim.sub hq₂_lim; rw [sub_self] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mp h
  have hx₂_x₁ : dist x₂ x₁ < r_u / 32 := by
    have h1 : dist x₂ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₂)).2.1
    have h2 : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
    have htri := dist_triangle x₂ y x₁; rw [dist_comm y x₁] at htri; linarith
  have hhit_ev : ∀ᶠ n in (l : Filter ℕ),
      ∃ q₂' : s.carrier, ∃ t' : ℝ,
        t' ≠ 0 ∧ |t'| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (q₁ n)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ ∧
        a n • coordinateToEuclidean (s.position q₂') =
          a n • coordinateToEuclidean (s.position (q₁ n)) + t' • N (q₁ n) := by
    filter_upwards [hS_ev, hq_in, hN_close,
      Metric.tendsto_nhds.mp hq₁_lim (r_u / 128) (by positivity),
      Metric.tendsto_nhds.mp hp₂_lim (r_u / 128) (by positivity)] with
      n ⟨G₁, G₂, hS₁, hS₂, hdisj⟩ ⟨hq₁S, hq₂S⟩ hNn hq₁n hp₂n
    let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
    have hemb_n : IsEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
    have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
    have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0 := by
      intro q v
      have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
        (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
          (by simp)).hasFDerivAt.const_smul (a n)).fderiv
      rw [hfd, smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
    let G₂_sub := G₂.restrict (r' := r_u / 4) (by linarith)
    have h4B_sub : 4 * B * (r_u / 4) ≤ 1 / 16 := by
      have h4 : 4 * B * (r_u / 4) = (4 * B * r_u) / 4 := by ring
      linarith [hr_u_B, h4]
    obtain ⟨sec, _, hsec⟩ := uniformTangentGraph_section_over_plane G₂_sub (hN_unit (p₂ n))
      hemb_n hreg_n hperp_n hB_pos.le (hN_unit (q₁ n)) hσ' (by linarith)
      (by linarith [h4B_sub])
      (r' := r_u / 20) (by positivity) (by linarith)
    let u_proj : normalReferencePlane (N (q₁ n)) :=
      (normalReferencePlane (N (q₁ n))).orthogonalProjectionOnto
        (a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (p₂ n)))
    have hu_in : u_proj ∈ ball (0 : normalReferencePlane (N (q₁ n))) (r_u / 20) := by
      rw [mem_ball_zero_iff]
      have h1 := (normalReferencePlane (N (q₁ n))).norm_orthogonalProjectionOnto_apply_le
        (a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (p₂ n)))
      rw [← dist_eq_norm] at h1
      have ht1 := dist_triangle (a n • coordinateToEuclidean (s.position (q₁ n))) x₂
        (a n • coordinateToEuclidean (s.position (p₂ n)))
      have ht2 := dist_triangle x₂ x₁ (a n • coordinateToEuclidean (s.position (p₂ n)))
      rw [dist_comm x₁] at ht2
      linarith
    obtain ⟨hsec_ball, hsec_proj, _, _, _⟩ := hsec u_proj hu_in
    let z_hit : ℂ := sec u_proj
    let q₂' : s.carrier := G₂_sub.complexParameter (hN_unit (p₂ n)) z_hit
    have hX_q₂' : coordinateToEuclidean (Y_n q₂') = G₂_sub.complexPosition (hN_unit (p₂ n)) z_hit := rfl
    have hX_p₂ : coordinateToEuclidean (Y_n (p₂ n)) = G₂_sub.complexPosition (hN_unit (p₂ n)) 0 :=
      (G₂_sub.complexPosition_zero (hN_unit (p₂ n))).symm
    have hproj_zero : ((normalReferencePlane (N (q₁ n))).orthogonalProjectionOnto
        (a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₁ n))) : E3) = 0 := by
      have heq : a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₁ n)) =
          (G₂_sub.complexPosition (hN_unit (p₂ n)) z_hit - G₂_sub.complexPosition (hN_unit (p₂ n)) 0) -
          (a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (p₂ n))) := by
        rw [← hX_q₂', ← hX_p₂]; simp only [Y_n, map_smul]; abel
      rw [heq, map_sub, hsec_proj, sub_self]; rfl
    let t' : ℝ := ⟪a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₁ n)),
      N (q₁ n)⟫
    have hhit : a n • coordinateToEuclidean (s.position q₂') =
        a n • coordinateToEuclidean (s.position (q₁ n)) + t' • N (q₁ n) := by
      have hpr := normalReferencePlane_projection (hN_unit (q₁ n))
        (a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₁ n)))
      rw [hproj_zero] at hpr
      simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply] at hpr
      have hsub_eq : a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₁ n)) =
          t' • N (q₁ n) := by
        have := sub_eq_zero.mp hpr.symm
        simpa only [t', real_inner_comm] using this
      exact eq_add_of_sub_eq' hsub_eq
    have ht'_ne : t' ≠ 0 := by
      intro ht0
      have hq_eq : q₂' = q₁ n := by
        rw [ht0, zero_smul, add_zero] at hhit
        have hY : Y_n q₂' = Y_n (q₁ n) := by
          have := congrArg surfaceCartesianEquiv hhit
          simpa only [Y_n, map_smul, surfaceCartesian_toEuclidean] using this
        exact hemb_n.injective hY
      rw [hS₁] at hq₁S
      have h1 : q₁ n ∈ G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) r_u :=
        Set.image_mono (ball_subset_ball (by linarith)) hq₁S
      have h2 : q₂' ∈ G₂.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8) := by
        refine ⟨normalReferencePlaneCoordinates (hN_unit (p₂ n)) z_hit, ?_, rfl⟩
        rw [mem_ball_zero_iff, (normalReferencePlaneCoordinates (hN_unit (p₂ n))).norm_map]
        exact (mem_ball_zero_iff.mp hsec_ball).trans_le (by linarith)
      rw [hq_eq] at h2
      exact Set.disjoint_left.mp hdisj h1 h2
    -- Bound `|t'| ≤ 3 * ‖X_n (q₁ n) - X_n (q₂ n)‖`!
    have ht'_bd : |t'| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (q₁ n)) -
        a n • coordinateToEuclidean (s.position (q₂ n))‖ := by
      rw [hS₂] at hq₂S
      obtain ⟨a₂, ha₂, ha₂_eq⟩ := hq₂S
      let e₂ := normalReferencePlaneCoordinates (hN_unit (p₂ n))
      let z_near : ℂ := e₂.symm a₂
      have hz_near_ball : z_near ∈ ball (0 : ℂ) (r_u / 4) := by
        rw [mem_ball_zero_iff, e₂.symm.norm_map]; exact (mem_ball_zero_iff.mp ha₂).trans (by linarith)
      have hdist := uniformTangentGraph_dist_le_two_proj G₂_sub (hN_unit (p₂ n))
        hemb_n hreg_n hperp_n hB_pos.le (hN_unit (q₁ n)) hσ'
        (by linarith [hNn, h4B_sub])
        (ball_subset_ball (by linarith) hsec_ball) hz_near_ball
      have hc1 : G₂_sub.complexPosition (hN_unit (p₂ n)) z_hit =
          a n • coordinateToEuclidean (s.position q₂') := by simp only [← hX_q₂', Y_n, map_smul]
      have hc2 : G₂_sub.complexPosition (hN_unit (p₂ n)) z_near =
          a n • coordinateToEuclidean (s.position (q₂ n)) := by
        change coordinateToEuclidean (Y_n (G₂.parameter (e₂ (e₂.symm a₂)))) = _
        rw [e₂.apply_symm_apply, ha₂_eq]; simp only [Y_n, map_smul]
      dsimp only at hdist
      rw [hc1, hc2] at hdist
      have hpr_eq : ((normalReferencePlane (N (q₁ n))).orthogonalProjectionOnto
          (a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₂ n))) : E3) =
          ((normalReferencePlane (N (q₁ n))).orthogonalProjectionOnto
            (a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (q₂ n))) : E3) := by
        have hsplit : a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₂ n)) =
            (a n • coordinateToEuclidean (s.position q₂') - a n • coordinateToEuclidean (s.position (q₁ n))) +
            (a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (q₂ n))) := by abel
        rw [hsplit, map_add, Submodule.coe_add, hproj_zero, zero_add]
      rw [hpr_eq] at hdist
      have hproj_le : ‖((normalReferencePlane (N (q₁ n))).orthogonalProjectionOnto
          (a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (q₂ n))) : E3)‖ ≤
          ‖a n • coordinateToEuclidean (s.position (q₁ n)) - a n • coordinateToEuclidean (s.position (q₂ n))‖ :=
        (normalReferencePlane (N (q₁ n))).norm_orthogonalProjectionOnto_apply_le _
      have ht_norm : |t'| = ‖a n • coordinateToEuclidean (s.position q₂') -
          a n • coordinateToEuclidean (s.position (q₁ n))‖ := by
        rw [hhit, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hN_unit (q₁ n), mul_one]
      have htri := norm_sub_le_norm_sub_add_norm_sub (a n • coordinateToEuclidean (s.position q₂'))
        (a n • coordinateToEuclidean (s.position (q₂ n))) (a n • coordinateToEuclidean (s.position (q₁ n)))
      rw [norm_sub_rev (a n • coordinateToEuclidean (s.position (q₂ n)))] at htri
      linarith
    exact ⟨q₂', t', ht'_ne, ht'_bd, hhit⟩
  have hseq2_ex : ∃ (q₂' : ℕ → s.carrier) (t' : ℕ → ℝ),
      ∀ᶠ n in (l : Filter ℕ),
        t' n ≠ 0 ∧
        |t' n| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (q₁ n)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ ∧
        a n • coordinateToEuclidean (s.position (q₂' n)) =
          a n • coordinateToEuclidean (s.position (q₁ n)) + t' n • N (q₁ n) := by
    let pick (n : ℕ) : s.carrier × ℝ :=
      if h : ∃ q₂' t', t' ≠ 0 ∧ |t'| ≤ 3 * ‖a n • coordinateToEuclidean (s.position (q₁ n)) -
            a n • coordinateToEuclidean (s.position (q₂ n))‖ ∧
          a n • coordinateToEuclidean (s.position q₂') =
            a n • coordinateToEuclidean (s.position (q₁ n)) + t' • N (q₁ n)
      then (h.choose, h.choose_spec.choose) else (q₁ n, 0)
    refine ⟨fun n => (pick n).1, fun n => (pick n).2, ?_⟩
    filter_upwards [hhit_ev] with n hn
    simpa only [pick, hn, ↓reduceDIte] using hn.choose_spec.choose_spec
  obtain ⟨q₂', t', ht'_ev⟩ := hseq2_ex
  have ht'_zero : Tendsto t' (l : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hdist_q12.const_mul 3)
    filter_upwards [ht'_ev] with n hn
    simpa only [Real.norm_eq_abs] using hn.2.1
  exact ⟨hx₂_reg, q₁, q₂', t', hq₁_lim, ht'_zero, ht'_ev.mono fun n hn => ⟨hn.1, hn.2.2⟩⟩

/-- `HasDoubleNormalSheets` is preserved in both directions across any `A.directStep u v`. -/
theorem double_normal_sheets_iff_of_directStep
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
    {u v : E3} (hstep : A.directStep u v) :
    HasDoubleNormalSheets s N a l S L u ↔ HasDoubleNormalSheets s N a l S L v := by
  obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, z_v, hz_v, hPv⟩ := hstep
  let P := A.patches u hu_reg
  let U₁ : Set ℂ := {z ∈ ball (0 : ℂ) r | HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z))}
  let U₂ : Set ℂ := {z ∈ ball (0 : ℂ) r | ¬ HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z))}
  have hlocal_const : ∀ z ∈ ball (0 : ℂ) r, ∃ δ > 0, ball z δ ⊆ ball (0 : ℂ) r ∧
      ∀ w ∈ ball z δ,
        HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position w)) ↔
        HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z)) := by
    intro z hz
    have hz_reg : coordinateToEuclidean (P.position z) ∈ L \ S := hreg_ball z hz
    let Pz := A.patches (coordinateToEuclidean (P.position z)) hz_reg
    obtain ⟨r_s, hr_s_pos, _, _, hconst_z⟩ :=
      double_normal_sheets_const_on_small_patch_ball hN_cont hN_unit hN_perp A hfiner
        regular hits outside hz_reg Pz
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hsame : P.position z = Pz.position 0 := surfaceCartesianEquiv.symm.injective Pz.center.symm
    obtain ⟨A_P, B_Pz, hAP_open, _, hzAP, _, hAP_sub, hBPz_sub, _, _, hEqImg⟩ :=
      P.compatible A.positive Pz (ball_subset_ball hr_le hz) h0 hsame
        (isOpen_ball.mem_nhds hz) (Metric.ball_mem_nhds (0 : ℂ) hr_s_pos)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hAP_open.mem_nhds hzAP)
    refine ⟨δ, hδ_pos, fun w hw => hAP_sub (hδ_sub hw), fun w hw => ?_⟩
    have hw_mem : P.position w ∈ Pz.position '' B_Pz := hEqImg ▸ ⟨w, hδ_sub hw, rfl⟩
    obtain ⟨ζ, hζB, hζeq⟩ := hw_mem
    have hζ_rs : ζ ∈ ball (0 : ℂ) r_s := hBPz_sub hζB
    have h0_rs : (0 : ℂ) ∈ ball (0 : ℂ) r_s := mem_ball_self hr_s_pos
    have hPw_eq : coordinateToEuclidean (P.position w) = coordinateToEuclidean (Pz.position ζ) :=
      congrArg coordinateToEuclidean hζeq.symm
    have hPz_eq : coordinateToEuclidean (P.position z) = coordinateToEuclidean (Pz.position 0) :=
      Pz.center.symm
    rw [hPw_eq]
    conv_rhs => rw [hPz_eq]
    exact ⟨hconst_z ζ hζ_rs 0 h0_rs, hconst_z 0 h0_rs ζ hζ_rs⟩
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz, hdz⟩
    obtain ⟨δ, hδ_pos, hδ_sub, hiff⟩ := hlocal_const z hz
    exact Filter.mem_of_superset (ball_mem_nhds z hδ_pos) fun w hw => ⟨hδ_sub hw, (hiff w hw).mpr hdz⟩
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz, hndz⟩
    obtain ⟨δ, hδ_pos, hδ_sub, hiff⟩ := hlocal_const z hz
    exact Filter.mem_of_superset (ball_mem_nhds z hδ_pos) fun w hw => ⟨hδ_sub hw, mt (hiff w hw).mp hndz⟩
  have hcov : ball (0 : ℂ) r ⊆ U₁ ∪ U₂ := fun z hz => by
    by_cases h : HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z))
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hP0 : coordinateToEuclidean (P.position 0) = u := P.center
  constructor
  · intro hu
    by_contra hnv
    obtain ⟨z, _, h1, h2⟩ := (convex_ball (0 : ℂ) r).isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
      ⟨0, mem_ball_self hr_pos, mem_ball_self hr_pos, hP0.symm ▸ hu⟩
      ⟨z_v, hz_v, hz_v, hPv.symm ▸ hnv⟩
    exact h2.2 h1.2
  · intro hv
    by_contra hnu
    obtain ⟨z, _, h1, h2⟩ := (convex_ball (0 : ℂ) r).isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
      ⟨z_v, hz_v, hz_v, hPv.symm ▸ hv⟩
      ⟨0, mem_ball_self hr_pos, mem_ball_self hr_pos, hP0.symm ▸ hnu⟩
    exact h2.2 h1.2

/-- **Track A2-3d (Part 1) Main Theorem**: at EVERY nonzero singular point `x₀ ∈ S \ {0}` of a
blowdown regular atlas `(S, L, l, A)` of a `PaperSurface` `s` (equipped with its global continuous
unit normal `N`), the smooth extended minimal leaf `A.leaf y₀` from
`paper_singular_blowdown_smooth_extended_leaf` has `HasDoubleNormalSheets` at **EVERY** point
`y ∈ A.leaf y₀`! -/
theorem paper_singular_blowdown_leaf_has_double_normal_sheets
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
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
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ ∧ ‖fderiv ℝ u_ext w‖ ≤ 1 / 100) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y) := by
  obtain ⟨r₀, T_lim, u_ext, y₀, T_n, p_n, hr₀_pos, hr₀_x₀, hT_lim_orth, hT_orth_all,
      hT_norm_lim, hp_lim, hu0, hu_sm_min, hu_bdd, hy₀_reg, hall_leaf, hsheets_all⟩ :=
    paper_singular_blowdown_smooth_extended_leaf cm s a shrinks hfiner A
      blowup regular hits outside hx₀_S hx₀_ne
  -- Establish `HasDoubleNormalSheets` at `y₁ := x₀ + T_lim.symm ![w₀.re, w₀.im, u_ext w₀] ∈ A.leaf y₀`!
  let w₀ : ℂ := ((r₀ / 2 : ℝ) : ℂ)
  have hw₀_ne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hw₀_in : w₀ ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} := by
    refine ⟨?_, hw₀_ne⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  let y₁ : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![w₀.re, w₀.im, u_ext w₀])
  have hy₁_leaf : y₁ ∈ A.leaf y₀ := hall_leaf w₀ hw₀_in
  have hy₁_reg : y₁ ∈ L \ S := A.leaf_subset_regular hy₀_reg hy₁_leaf
  obtain ⟨Φ₁, Φ₂, h₁, h₂, hsh, hunif⟩ := hsheets_all w₀ hw₀_in
  have hdouble₁ : HasDoubleNormalSheets s N a l S L y₁ :=
    hasDoubleNormalSheets_of_two_ordered_sheets hN_cont hN_unit hN_perp A hfiner
      regular hits outside hT_lim_orth hT_orth_all hT_norm_lim hp_lim hw₀_ne hy₁_reg hsh hunif
  -- Propagate along `A.leafRel` by `Relation.EqvGen` induction!
  have hrel_iff : ∀ u v, A.leafRel u v →
      (HasDoubleNormalSheets s N a l S L u ↔ HasDoubleNormalSheets s N a l S L v) := by
    intro u v huv
    induction huv with
    | rel u v hst =>
        exact double_normal_sheets_iff_of_directStep hN_cont hN_unit hN_perp
          A hfiner regular hits outside hst
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hdouble₀ : HasDoubleNormalSheets s N a l S L y₀ := (hrel_iff y₀ y₁ hy₁_leaf).mpr hdouble₁
  exact ⟨r₀, T_lim, u_ext, y₀, hr₀_pos, hr₀_x₀, hT_lim_orth, hu0, hu_sm_min, hu_bdd,
    hy₀_reg, hall_leaf, fun y hy => (hrel_iff y₀ y hy).mp hdouble₀⟩

end TwoAxisHelicoid.Paper
