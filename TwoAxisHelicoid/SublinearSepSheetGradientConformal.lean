import TwoAxisHelicoid.SublinearSepSheetGradientAlgebra

/-!
# The separation of two minimal graphs in the conformal chart of one of them

Let `X = euclideanGraph v₁ ∘ φ` be the conformal harmonic parametrization of
the minimal graph of `v₁` built by `minimal_graph_actual_conformal_disk`
(derivative `nullRealDerivative (finiteGaussTriple G 1)`, Gauss function
`‖G‖ ≤ 6`). For a second smooth minimal graph `v₂` with slope at most `1/2`
the height difference `f = v₁ ∘ φ - v₂ ∘ φ` satisfies, in the conformal
parameter,

`|Δf| ≤ 96 (37/2)³ H |∇f|`  (`sublinear_sep_sheet_grad_pointwise`),

where `H` bounds the second derivatives `∂₁₁ v₂, ∂₁ᵢ v₂, ∂ᵢᵢ v₂` at the
point. The reason: `v₁ ∘ φ` and `φ` are harmonic, so
`Δf = -(D²v₂(φ₁, φ₁) + D²v₂(φ₂, φ₂))`; the conformality of `X` and the
minimal graph equation of `v₂` turn this trace into a first-order expression
in `∇f` whose coefficients are cubic in the frame and linear in `D²v₂`
(the repository identity `conformal_graph_hessian_trace`). Only the `C²`
regularity of `v₂` is used (the analytic version is
`harmonic_graph_difference_equation`).

`sublinear_sep_sheet_grad_null_lower` is the companion lower bound
`‖k‖² ≤ 5 ‖Dφ k‖²` for the horizontal part of the chart (it uses the slope
bound `|∇v₁| ≤ 1/2`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped ContDiff Topology

/-! ## The conformal chart -/

/-- The components of the null derivative through the graph map. -/
theorem sublinear_sep_sheet_grad_null_components {v₁ : ℂ → ℝ} {φ : ℂ → ℂ} {p : Fin 3 → ℂ}
    {ζ : ℂ} (hderiv : HasFDerivAt (euclideanGraph v₁ ∘ φ) (nullRealDerivative p) ζ)
    (hφ : DifferentiableAt ℝ φ ζ) (s₁ : ContDiffAt ℝ 2 v₁ (φ ζ)) (k : ℂ) :
    (fderiv ℝ φ ζ k).re = (k * p 0).re ∧ (fderiv ℝ φ ζ k).im = (k * p 1).re ∧
      fderiv ℝ v₁ (φ ζ) (fderiv ℝ φ ζ k) = (k * p 2).re := by
  have hgr : HasFDerivAt (euclideanGraph v₁) (fderiv ℝ (euclideanGraph v₁) (φ ζ)) (φ ζ) :=
    ((euclideanGraph_contDiffAt s₁).differentiableAt two_ne_zero).hasFDerivAt
  have heq : nullRealDerivative p = (fderiv ℝ (euclideanGraph v₁) (φ ζ)).comp (fderiv ℝ φ ζ) :=
    hderiv.unique (hgr.comp ζ hφ.hasFDerivAt)
  have hk := congrArg (fun F : ℂ →L[ℝ] (Fin 3 → ℝ) => F k) heq
  simp only [ContinuousLinearMap.comp_apply] at hk
  rw [euclideanGraph_fderiv (s₁.differentiableAt two_ne_zero)] at hk
  refine ⟨?_, ?_, ?_⟩
  · simpa using (congrFun hk 0).symm
  · simpa using (congrFun hk 1).symm
  · simpa using (congrFun hk 2).symm

theorem sublinear_sep_sheet_grad_triple_ne_zero (g : ℂ) : finiteGaussTriple g 1 ≠ 0 := by
  intro zero
  have horizontal := finiteGaussTriple_horizontal g 1
  rw [zero] at horizontal
  norm_num [nullHorizontalMinus] at horizontal

/-- The conformal factor of the chart and the frame bounds. -/
theorem sublinear_sep_sheet_grad_frame {v₁ : ℂ → ℝ} {φ : ℂ → ℂ} {g ζ : ℂ}
    (hderiv : HasFDerivAt (euclideanGraph v₁ ∘ φ) (nullRealDerivative (finiteGaussTriple g 1)) ζ)
    (hφ : DifferentiableAt ℝ φ ζ) (s₁ : ContDiffAt ℝ 2 v₁ (φ ζ)) :
    let A0 := (fderiv ℝ φ ζ 1).re
    let A1 := (fderiv ℝ φ ζ 1).im
    let A2 := fderiv ℝ v₁ (φ ζ) (fderiv ℝ φ ζ 1)
    let B0 := (fderiv ℝ φ ζ I).re
    let B1 := (fderiv ℝ φ ζ I).im
    let B2 := fderiv ℝ v₁ (φ ζ) (fderiv ℝ φ ζ I)
    A0 ^ 2 + A1 ^ 2 + A2 ^ 2 = (1 + normSq g) ^ 2 / 4 ∧
      B0 ^ 2 + B1 ^ 2 + B2 ^ 2 = (1 + normSq g) ^ 2 / 4 ∧
      A0 * B0 + A1 * B1 + A2 * B2 = 0 := by
  intro A0 A1 A2 B0 B1 B2
  obtain ⟨-, aa, bb, ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null g 1)
    (sublinear_sep_sheet_grad_triple_ne_zero g)
  have metric := finiteGaussTriple_metric g 1
  rw [Complex.normSq_one, one_mul] at metric
  obtain ⟨c0, c1, c2⟩ := sublinear_sep_sheet_grad_null_components hderiv hφ s₁ 1
  obtain ⟨d0, d1, d2⟩ := sublinear_sep_sheet_grad_null_components hderiv hφ s₁ I
  simp only [Fin.sum_univ_three, nullRealDerivative_apply] at aa bb ab
  rw [← c0, ← c1, ← c2, metric] at aa
  rw [← d0, ← d1, ← d2, metric] at bb
  rw [← c0, ← c1, ← c2, ← d0, ← d1, ← d2] at ab
  exact ⟨aa, bb, ab⟩

/-- **Lower bound for the horizontal part of the chart.** If the graph of
`v₁` has slope at most `1/2` at `φ ζ`, then `‖k‖² ≤ 5 ‖Dφ(ζ) k‖²`. -/
theorem sublinear_sep_sheet_grad_null_lower {v₁ : ℂ → ℝ} {φ : ℂ → ℂ} {g ζ : ℂ}
    (hderiv : HasFDerivAt (euclideanGraph v₁ ∘ φ) (nullRealDerivative (finiteGaussTriple g 1)) ζ)
    (hφ : DifferentiableAt ℝ φ ζ) (s₁ : ContDiffAt ℝ 2 v₁ (φ ζ))
    (slope₁ : fderiv ℝ v₁ (φ ζ) 1 ^ 2 + fderiv ℝ v₁ (φ ζ) I ^ 2 ≤ 1 / 4) (k : ℂ) :
    ‖k‖ ^ 2 ≤ 5 * ‖fderiv ℝ φ ζ k‖ ^ 2 := by
  obtain ⟨-, aa, bb, ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null g 1)
    (sublinear_sep_sheet_grad_triple_ne_zero g)
  have metric := finiteGaussTriple_metric g 1
  rw [Complex.normSq_one, one_mul] at metric
  simp only [Fin.sum_univ_three, nullRealDerivative_apply] at aa bb ab
  obtain ⟨c0, c1, c2⟩ := sublinear_sep_sheet_grad_null_components hderiv hφ s₁ k
  have expand (j : Fin 3) : (k * finiteGaussTriple g 1 j).re =
      k.re * (1 * finiteGaussTriple g 1 j).re + k.im * (I * finiteGaussTriple g 1 j).re := by
    simp [Complex.mul_re]
    ring
  have total : (k * finiteGaussTriple g 1 0).re ^ 2 + (k * finiteGaussTriple g 1 1).re ^ 2 +
      (k * finiteGaussTriple g 1 2).re ^ 2 = (k.re ^ 2 + k.im ^ 2) * ((1 + normSq g) ^ 2 / 4) := by
    rw [expand 0, expand 1, expand 2, ← metric]
    linear_combination k.re ^ 2 * aa + k.im ^ 2 * bb + 2 * k.re * k.im * ab
  rw [← c0, ← c1, ← c2] at total
  set e := fderiv ℝ φ ζ k with he
  have hnormk : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hnorme : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hslope : fderiv ℝ v₁ (φ ζ) e ^ 2 ≤ (e.re ^ 2 + e.im ^ 2) / 4 := by
    rw [real_linear_complex_expansion (fderiv ℝ v₁ (φ ζ)) e, smul_eq_mul, smul_eq_mul]
    nlinarith [sq_nonneg (e.re * fderiv ℝ v₁ (φ ζ) I - e.im * fderiv ℝ v₁ (φ ζ) 1),
      sq_nonneg e.re, sq_nonneg e.im]
  have hfac : 1 / 4 ≤ (1 + normSq g) ^ 2 / 4 := by
    have := Complex.normSq_nonneg g
    nlinarith
  have hk0 : 0 ≤ k.re ^ 2 + k.im ^ 2 := by positivity
  have h1 : (k.re ^ 2 + k.im ^ 2) * (1 / 4) ≤ (k.re ^ 2 + k.im ^ 2) * ((1 + normSq g) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hfac hk0
  rw [hnormk, hnorme]
  nlinarith

/-- **The separation in the conformal chart of one sheet.** With
`X = euclideanGraph v₁ ∘ φ` harmonic and conformal at `ζ` with Gauss value
`‖g‖ ≤ 6`, and `v₂` a `C²` minimal graph with slope at most `1/2` and Hessian
entries at most `H` at `φ ζ`, the function `f = v₁ ∘ φ - v₂ ∘ φ` satisfies
`|Δf(ζ)| ≤ 96 (37/2)³ H |∇f(ζ)|`. -/
theorem sublinear_sep_sheet_grad_pointwise {v₁ v₂ : ℂ → ℝ} {φ : ℂ → ℂ} {g ζ : ℂ} {H : ℝ}
    (hX : HarmonicAt (euclideanGraph v₁ ∘ φ) ζ)
    (hderiv : HasFDerivAt (euclideanGraph v₁ ∘ φ) (nullRealDerivative (finiteGaussTriple g 1)) ζ)
    (hg : ‖g‖ ≤ 6)
    (s₁ : ContDiffAt ℝ 2 v₁ (φ ζ)) (s₂ : ContDiffAt ℝ 2 v₂ (φ ζ))
    (m₂ : MinimalGraphEquation v₂ (φ ζ))
    (slope₂ : fderiv ℝ v₂ (φ ζ) 1 ^ 2 + fderiv ℝ v₂ (φ ζ) I ^ 2 ≤ 1 / 4)
    (h11 : |fderiv ℝ (fderiv ℝ v₂) (φ ζ) 1 1| ≤ H)
    (h1I : |fderiv ℝ (fderiv ℝ v₂) (φ ζ) 1 I| ≤ H)
    (hII : |fderiv ℝ (fderiv ℝ v₂) (φ ζ) I I| ≤ H) :
    |Laplacian.laplacian (fun w => v₁ (φ w) - v₂ (φ w)) ζ| ≤
      96 * (37 / 2) ^ 3 * H * ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ‖ := by
  -- harmonicity of `φ` and of `v₁ ∘ φ`
  have hφeq : φ = spatialGraphProjection 0 1 ∘ (euclideanGraph v₁ ∘ φ) := by
    funext w
    rfl
  have hφH : HarmonicAt φ ζ := by
    have h := hX.comp_CLM (spatialGraphProjection 0 1)
    rwa [← hφeq] at h
  have h₁eq : (fun w => v₁ (φ w)) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ∘
        (euclideanGraph v₁ ∘ φ) := by
    funext w
    rfl
  have h₁H : HarmonicAt (fun w => v₁ (φ w)) ζ := by
    rw [h₁eq]
    exact hX.comp_CLM _
  have hφ2 : ContDiffAt ℝ 2 φ ζ := hφH.1
  have lapφ : Laplacian.laplacian φ ζ = 0 := hφH.2.self_of_nhds
  have lap₁ : Laplacian.laplacian (fun w => v₁ (φ w)) ζ = 0 := h₁H.2.self_of_nhds
  have c₁ : ContDiffAt ℝ 2 (fun w => v₁ (φ w)) ζ := s₁.comp ζ hφ2
  have c₂ : ContDiffAt ℝ 2 (fun w => v₂ (φ w)) ζ := s₂.comp ζ hφ2
  -- the Laplacian of the difference
  have lapf : Laplacian.laplacian (fun w => v₁ (φ w) - v₂ (φ w)) ζ =
      -(fderiv ℝ (fderiv ℝ v₂) (φ ζ) (fderiv ℝ φ ζ 1) (fderiv ℝ φ ζ 1) +
        fderiv ℝ (fderiv ℝ v₂) (φ ζ) (fderiv ℝ φ ζ I) (fderiv ℝ φ ζ I)) := by
    have e := c₁.laplacian_sub c₂
    have e' : ((fun w => v₁ (φ w)) - (fun w => v₂ (φ w))) = (fun w => v₁ (φ w) - v₂ (φ w)) :=
      rfl
    rw [e'] at e
    rw [e, lap₁]
    have lc := sublinear_sep_sheet_grad_laplacian_comp hφ2 s₂
    have e2 : (fun w => v₂ (φ w)) = v₂ ∘ φ := rfl
    rw [e2, lc, lapφ, map_zero]
    ring
  have trace := sublinear_sep_sheet_grad_hessian_trace s₂ (fderiv ℝ φ ζ 1) (fderiv ℝ φ ζ I)
  -- the frame
  have hφd : DifferentiableAt ℝ φ ζ := hφ2.differentiableAt two_ne_zero
  have frame := sublinear_sep_sheet_grad_frame hderiv hφd s₁
  dsimp only at frame
  obtain ⟨fA, fB, orth⟩ := frame
  have hng : normSq g ≤ 36 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg g]
  -- the gradient of the difference
  have hd₁ : HasFDerivAt (fun w => v₁ (φ w)) ((fderiv ℝ v₁ (φ ζ)).comp (fderiv ℝ φ ζ)) ζ :=
    (s₁.differentiableAt two_ne_zero).hasFDerivAt.comp ζ hφd.hasFDerivAt
  have hd₂ : HasFDerivAt (fun w => v₂ (φ w)) ((fderiv ℝ v₂ (φ ζ)).comp (fderiv ℝ φ ζ)) ζ :=
    (s₂.differentiableAt two_ne_zero).hasFDerivAt.comp ζ hφd.hasFDerivAt
  have hdf := (hd₁.fun_sub hd₂).fderiv
  have grad (k : ℂ) : fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ k =
      fderiv ℝ v₁ (φ ζ) (fderiv ℝ φ ζ k) -
        fderiv ℝ v₂ (φ ζ) 1 * (fderiv ℝ φ ζ k).re -
        fderiv ℝ v₂ (φ ζ) I * (fderiv ℝ φ ζ k).im := by
    rw [hdf]
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply]
    rw [real_linear_complex_expansion (fderiv ℝ v₂ (φ ζ)) (fderiv ℝ φ ζ k), smul_eq_mul,
      smul_eq_mul]
    ring
  have n1 : |fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ 1| ≤
      ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ‖ := by
    have h := (fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ).le_opNorm 1
    rwa [norm_one, mul_one, Real.norm_eq_abs] at h
  have nI : |fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ I| ≤
      ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ‖ := by
    have h := (fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ).le_opNorm I
    rwa [Complex.norm_I, mul_one, Real.norm_eq_abs] at h
  exact sublinear_sep_sheet_grad_pointwise_algebra fA fB orth (Complex.normSq_nonneg g) hng
    slope₂ ((minimalGraphEquation_iff_cartesianOperator s₂).mp m₂) h11 h1I hII
    (by rw [lapf, trace]) (grad 1) (grad I) n1 nI

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_null_components
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_triple_ne_zero
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_frame
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_null_lower
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_pointwise
