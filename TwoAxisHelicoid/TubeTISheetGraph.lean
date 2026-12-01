import TwoAxisHelicoid.TubeTILeadingExpansion
import TwoAxisHelicoid.AmbientHarmonicImmersion
import TwoAxisHelicoid.CoordinateMeanCurvature
import TwoAxisHelicoid.GraphMeanCurvature
import TwoAxisHelicoid.MinimalSurfaceReparametrization
import TwoAxisHelicoid.MinimalGraphClosedForm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The sheets of a branch point are minimal graphs over the tangent plane

Branch-point-study §3, Lemma 3.3, step 1. Let `p = a + i b` be the null tangent vector, with
`s = |a|² = |b|²`. The rows `a`, `−b` and `(a × b)/√s` are pairwise orthogonal, each of length `√s`.
So `O x = (x·a, −x·b, x·ν/√s)` is a similarity, and `Y = O ∘ (X − X(z₀))` is again conformal and
harmonic, hence minimal.

In the root coordinate, `Y ∘ ψ = (Re W, Im W, H/√s)` with `W(λ) = s λ^{m+1}/(m+1)`. Near
`τ₀ = W(λ₀)`, `λ₀ ≠ 0`, the local inverse is `V(τ) = λ₀ (τ/τ₀)^{1/(m+1)}`, and the two sheets
`u₁ = H ∘ V/√s` and `u₂ = H ∘ (ω·) ∘ V/√s` are minimal graphs over the tangent plane: both satisfy
`MinimalGraphEquation` at `τ₀`.

**Clash-free copy (2026-11-29, batch 15).** This module is a verbatim copy of
TwoAxisHelicoid/TubeBranchSheetGraph.lean in the namespace `TwoAxisHelicoid.TI`. The original chain declares
`TwoAxisHelicoid.radialPartial`, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of
TwoAxisHelicoid/TubeStableDisk.lean and TwoAxisHelicoid/ConformalDomainRegularLocus.lean. So the original chain
cannot be imported together with the F6 Morrey-disk API. Use this `TwoAxisHelicoid.TI` chain instead.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology InnerProductSpace Matrix
open scoped Topology NNReal

/-- `s(p) = |Re p|²`. -/
def nullFrameScale (p : Fin 3 → ℂ) : ℝ := ∑ j, (p j).re ^ 2

/-- The similarity adapted to a null vector: rows `Re p`, `−Im p`, `(Re p × Im p)/√s`. -/
def nullFrameSimilarity (p : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![fun j => (p j).re, fun j => -(p j).im,
    fun j => nullFrameNormal p j / Real.sqrt (nullFrameScale p)]

theorem nullFrameSimilarity_dot {p : Fin 3 → ℂ} (hp : ComplexNull p) (hne : p ≠ 0)
    (x y : Fin 3 → ℝ) :
    (nullFrameSimilarity p *ᵥ x) ⬝ᵥ (nullFrameSimilarity p *ᵥ y) =
      nullFrameScale p * (x ⬝ᵥ y) := by
  obtain ⟨orth, eq⟩ := complexNull_real_imag hp
  have spos : 0 < nullFrameScale p := complexNull_real_pos hp hne
  set σ := Real.sqrt (nullFrameScale p) with hσdef
  have hσ : σ ^ 2 = nullFrameScale p := Real.sq_sqrt spos.le
  have σ0 : σ ≠ 0 := (Real.sqrt_pos.mpr spos).ne'
  have c0 : ∀ v : Fin 3 → ℝ, (nullFrameSimilarity p *ᵥ v) 0 = ∑ k, (p k).re * v k := fun v => rfl
  have c1 : ∀ v : Fin 3 → ℝ, (nullFrameSimilarity p *ᵥ v) 1 = ∑ k, -(p k).im * v k := fun v => rfl
  have c2 : ∀ v : Fin 3 → ℝ, (nullFrameSimilarity p *ᵥ v) 2 =
      (∑ k, nullFrameNormal p k * v k) / σ := fun v => by
    rw [Finset.sum_div]
    change ∑ k, nullFrameNormal p k / σ * v k = ∑ k, nullFrameNormal p k * v k / σ
    exact Finset.sum_congr rfl fun k _ => by ring
  have expand : (nullFrameSimilarity p *ᵥ x) ⬝ᵥ (nullFrameSimilarity p *ᵥ y) =
      (∑ k, (p k).re * x k) * (∑ k, (p k).re * y k) +
        (∑ k, -(p k).im * x k) * (∑ k, -(p k).im * y k) +
        (∑ k, nullFrameNormal p k * x k) * (∑ k, nullFrameNormal p k * y k) / nullFrameScale p := by
    rw [dotProduct, Fin.sum_univ_three, c0, c0, c1, c1, c2, c2, ← hσ, div_mul_div_comm, ← sq]
  rw [expand]
  have s0 : nullFrameScale p ≠ 0 := spos.ne'
  rw [add_div' _ _ _ s0, div_eq_iff s0]
  have sdef : nullFrameScale p = (p 0).re ^ 2 + (p 1).re ^ 2 + (p 2).re ^ 2 := by
    simp [nullFrameScale, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three] at orth eq
  simp only [Fin.sum_univ_three, dotProduct, nullFrameNormal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [sdef]
  linear_combination
    (((p 0).re * x 0 + (p 1).re * x 1 + (p 2).re * x 2) * ((p 0).re * y 0 + (p 1).re * y 1 +
      (p 2).re * y 2) - ((p 0).re ^ 2 + (p 1).re ^ 2 + (p 2).re ^ 2) * (x 0 * y 0 + x 1 * y 1 +
      x 2 * y 2)) * eq +
    (((p 0).re * x 0 + (p 1).re * x 1 + (p 2).re * x 2) * ((p 0).im * y 0 + (p 1).im * y 1 +
      (p 2).im * y 2) + ((p 0).im * x 0 + (p 1).im * x 1 + (p 2).im * x 2) * ((p 0).re * y 0 +
      (p 1).re * y 1 + (p 2).re * y 2) - ((p 0).re * (p 0).im + (p 1).re * (p 1).im +
      (p 2).re * (p 2).im) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) * orth

/-- **The rotated surface is minimal.** -/
theorem nullFrame_surface_minimal {X : ℂ → Fin 3 → ℝ} {p : Fin 3 → ℂ} {c : Fin 3 → ℝ} {z : ℂ}
    (hp : ComplexNull p) (hne : p ≠ 0) (harmonic : ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ConformalCoordinateDerivatives X z) :
    coordinateMeanCurvature (fun w => nullFrameSimilarity p *ᵥ (X w - c)) z = 0 := by
  set E := nullFrameSimilarity p with hE
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin E).toContinuousLinearMap
  have hX : HarmonicAt X z := spatial_harmonic_of_coordinates harmonic
  have hXc : HarmonicAt (fun w => X w - c) z := hX.sub (harmonicAt_const c)
  have hY : HarmonicAt (fun w => E *ᵥ (X w - c)) z := hXc.comp_CLM L
  have dX : DifferentiableAt ℝ X z := hX.1.differentiableAt two_ne_zero
  have dY : ∀ v, fderiv ℝ (fun w => E *ᵥ (X w - c)) z v = E *ᵥ (fderiv ℝ X z v) := by
    intro v
    have h : HasFDerivAt (fun w => E *ᵥ (X w - c)) (L.comp (fderiv ℝ X z)) z :=
      L.hasFDerivAt.comp z (dX.hasFDerivAt.sub_const c)
    rw [h.fderiv]
    rfl
  have component : ∀ v (j : Fin 3), fderiv ℝ (fun w => X w j) z v = fderiv ℝ X z v j := by
    intro v j
    let πj : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have h : HasFDerivAt (fun w => X w j) (πj.comp (fderiv ℝ X z)) z :=
      πj.hasFDerivAt.comp z dX.hasFDerivAt
    rw [h.fderiv]
    rfl
  obtain ⟨c1, c2⟩ := conformal
  have dot11 : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z 1 = fderiv ℝ X z I ⬝ᵥ fderiv ℝ X z I := by
    simp only [dotProduct, ← component]
    simpa [sq] using c1
  have dot1I : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z I = 0 := by
    simp only [dotProduct, ← component]
    exact c2
  apply conformal_harmonic_coordinate_mean_curvature_zero
    (g := nullFrameScale p * (fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z 1)) hY
  · rw [dY, nullFrameSimilarity_dot hp hne]
  · rw [dY, nullFrameSimilarity_dot hp hne, dot11]
  · rw [dY, dY, nullFrameSimilarity_dot hp hne, dot1I, mul_zero]

/-- **The rotated surface in the root coordinate is a graph over `W(λ) = s λ^{m+1}/(m+1)`.** -/
theorem nullFrame_root_graph {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ}
    (hp : ComplexNull (Ψ z₀)) (hne : Ψ z₀ ≠ 0) {ψ : ℂ → ℂ} {l : ℂ}
    (projection : ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) :
    nullFrameSimilarity (Ψ z₀) *ᵥ (X (ψ l) - X z₀) =
      ![(((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * l ^ (m+1)).re,
        (((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * l ^ (m+1)).im,
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ l) / Real.sqrt (nullFrameScale (Ψ z₀))] := by
  set p := Ψ z₀ with hp'
  set Δ := X (ψ l) - X z₀ with hΔ
  have spos : 0 < nullFrameScale p := complexNull_real_pos hp hne
  have mC : ((m:ℝ)+1) ≠ 0 := by positivity
  set S : ℝ := nullFrameScale p with hS
  have S0 : (S : ℂ) ≠ 0 := by exact_mod_cast spos.ne'
  have scale : ((S / ((m:ℝ)+1) : ℝ) : ℂ) * (((m:ℝ)+1 : ℝ) : ℂ) = (S : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ mC]
  have key : (((S / ((m:ℝ)+1) : ℝ) : ℂ) * l ^ (m+1)) =
      ((∑ j, Δ j * (p j).re : ℝ) : ℂ) - I * ((∑ j, Δ j * (p j).im : ℝ) : ℂ) := by
    calc (((S / ((m:ℝ)+1) : ℝ) : ℂ) * l ^ (m+1))
        = ((S / ((m:ℝ)+1) : ℝ) : ℂ) * ((((m:ℝ)+1 : ℝ) : ℂ) * nullFrameProjection p Δ) := by
          rw [← projection, Complex.real_smul]
      _ = (S : ℂ) * nullFrameProjection p Δ := by rw [← mul_assoc, scale]
      _ = _ := by
          rw [nullFrameProjection_apply]
          change (S : ℂ) * ((((∑ j, Δ j * (p j).re : ℝ) : ℂ) - I * ((∑ j, Δ j * (p j).im : ℝ) : ℂ)) /
            (S : ℂ)) = _
          rw [mul_div_cancel₀ _ S0]
  have v0 : (nullFrameSimilarity p *ᵥ Δ) 0 = ∑ j, Δ j * (p j).re := by
    change ∑ j, (p j).re * Δ j = _
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have v1 : (nullFrameSimilarity p *ᵥ Δ) 1 = -∑ j, Δ j * (p j).im := by
    change ∑ j, -(p j).im * Δ j = _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have v2 : (nullFrameSimilarity p *ᵥ Δ) 2 =
      (∑ j, nullFrameNormal p j * Δ j) / Real.sqrt (nullFrameScale p) := by
    change ∑ j, nullFrameNormal p j / Real.sqrt (nullFrameScale p) * Δ j = _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have re0 : (((S / ((m:ℝ)+1) : ℝ) : ℂ) * l ^ (m+1)).re = ∑ j, Δ j * (p j).re := by
    rw [key]
    simp
  have im0 : (((S / ((m:ℝ)+1) : ℝ) : ℂ) * l ^ (m+1)).im = -∑ j, Δ j * (p j).im := by
    rw [key]
    simp
  have h2 : branchHeight X z₀ (nullFrameNormal p) (ψ l) = ∑ j, nullFrameNormal p j * Δ j := rfl
  ext i
  fin_cases i
  · exact v0.trans re0.symm
  · exact v1.trans im0.symm
  · exact v2.trans (by rw [h2]; rfl)

/-! ### The local inverse of `τ = c λ^{m+1}` -/

/-- `V(τ) = λ₀ (τ/τ₀)^{1/(m+1)}`. -/
def rootLocalInverse (m : ℕ) (l₀ τ₀ : ℂ) (τ : ℂ) : ℂ := l₀ * (τ / τ₀) ^ (((m:ℂ) + 1)⁻¹)

theorem rootLocalInverse_center {m : ℕ} {l₀ τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) :
    rootLocalInverse m l₀ τ₀ τ₀ = l₀ := by
  simp [rootLocalInverse, div_self hτ₀]

theorem rootLocalInverse_power {m : ℕ} {c l₀ : ℂ} (τ : ℂ) (hτ₀ : c * l₀ ^ (m+1) ≠ 0) :
    c * rootLocalInverse m l₀ (c * l₀ ^ (m+1)) τ ^ (m+1) = τ := by
  unfold rootLocalInverse
  rw [mul_pow, ← cpow_nat_mul]
  have one : ((m + 1 : ℕ) : ℂ) * ((m:ℂ) + 1)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m)
  rw [one, cpow_one, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ τ hτ₀]

theorem rootLocalInverse_hasDerivAt {m : ℕ} {l₀ τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) :
    HasDerivAt (rootLocalInverse m l₀ τ₀) (l₀ * (((m:ℂ) + 1)⁻¹ / τ₀)) τ₀ := by
  have inner : HasDerivAt (fun τ : ℂ => τ / τ₀) (1 / τ₀) τ₀ := (hasDerivAt_id τ₀).div_const τ₀
  have slit : τ₀ / τ₀ ∈ slitPlane := by rw [div_self hτ₀]; exact one_mem_slitPlane
  have h := (inner.cpow_const (c := ((m:ℂ) + 1)⁻¹) slit).const_mul l₀
  refine h.congr_deriv ?_
  rw [div_self hτ₀, one_cpow]
  ring

theorem rootLocalInverse_deriv_eventually {m : ℕ} {l₀ τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) :
    ∀ᶠ τ in 𝓝 τ₀, HasDerivAt (rootLocalInverse m l₀ τ₀)
      (l₀ * (((m:ℂ) + 1)⁻¹ * (τ / τ₀) ^ (((m:ℂ) + 1)⁻¹ - 1) * (1 / τ₀))) τ := by
  have open_slit : IsOpen ((fun τ : ℂ => τ / τ₀) ⁻¹' slitPlane) :=
    isOpen_slitPlane.preimage (continuous_id.div_const τ₀)
  have mem : τ₀ ∈ (fun τ : ℂ => τ / τ₀) ⁻¹' slitPlane := by
    change τ₀ / τ₀ ∈ slitPlane
    rw [div_self hτ₀]
    exact one_mem_slitPlane
  filter_upwards [open_slit.mem_nhds mem] with τ hτ
  exact (((hasDerivAt_id τ).div_const τ₀).cpow_const (c := ((m:ℂ) + 1)⁻¹) hτ).const_mul l₀

theorem rootLocalInverse_second {m : ℕ} {l₀ τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) :
    deriv (deriv (rootLocalInverse m l₀ τ₀)) τ₀ =
      l₀ * (((m:ℂ) + 1)⁻¹ * (((m:ℂ) + 1)⁻¹ - 1)) / τ₀ ^ 2 := by
  have near := rootLocalInverse_deriv_eventually (m := m) (l₀ := l₀) hτ₀
  have eq : deriv (rootLocalInverse m l₀ τ₀) =ᶠ[𝓝 τ₀]
      fun τ => l₀ * (((m:ℂ) + 1)⁻¹ * (τ / τ₀) ^ (((m:ℂ) + 1)⁻¹ - 1) * (1 / τ₀)) := by
    filter_upwards [near] with τ hτ
    exact hτ.deriv
  rw [eq.deriv_eq]
  have slit : τ₀ / τ₀ ∈ slitPlane := by rw [div_self hτ₀]; exact one_mem_slitPlane
  have base : HasDerivAt (fun τ : ℂ => τ / τ₀) (1 / τ₀) τ₀ := (hasDerivAt_id τ₀).div_const τ₀
  have inner := base.cpow_const (c := ((m:ℂ) + 1)⁻¹ - 1) slit
  have h := ((inner.const_mul ((m:ℂ) + 1)⁻¹).mul_const (1 / τ₀)).const_mul l₀
  rw [h.deriv, div_self hτ₀, one_cpow]
  field_simp

theorem rootLocalInverse_analyticAt {m : ℕ} {l₀ τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) :
    AnalyticAt ℂ (rootLocalInverse m l₀ τ₀) τ₀ := by
  have slit : τ₀ / τ₀ ∈ slitPlane := by rw [div_self hτ₀]; exact one_mem_slitPlane
  exact analyticAt_const.mul ((analyticAt_id.div_const).cpow analyticAt_const slit)

/-- The real second derivative of a holomorphic function. -/
theorem holomorphic_second_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ f) z v w = deriv (deriv f) z * v * w := by
  have near : fderiv ℝ f =ᶠ[𝓝 z] fun y => (ContinuousLinearMap.mul ℝ ℂ) (deriv f y) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    ext u
    rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
    simp [mul_comm]
  rw [near.fderiv_eq]
  have hd : HasFDerivAt (deriv f) ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv (deriv f) z)).restrictScalars ℝ) z :=
    (hf.deriv.differentiableAt.hasDerivAt).hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y => (ContinuousLinearMap.mul ℝ ℂ) (deriv f y))
      ((ContinuousLinearMap.mul ℝ ℂ).comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv (deriv f) z)).restrictScalars ℝ)) z :=
    (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z hd
  rw [hcomp.fderiv]
  simp [mul_comm]

/-- The real first derivative of a holomorphic function. -/
theorem holomorphic_fderiv {f : ℂ → ℂ} {z f' : ℂ} (hf : HasDerivAt f f' z) (v : ℂ) :
    fderiv ℝ f z v = f' * v := by
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

theorem sheet_meanCurvature_congr {X Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (he : X =ᶠ[𝓝 z] Y) : coordinateMeanCurvature X z = coordinateMeanCurvature Y z := by
  unfold coordinateMeanCurvature
  rw [he.fderiv_eq, (he.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds]

/-- **Both sheets are minimal graphs over the tangent plane.** -/
theorem sheets_minimal_graph {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ}
    (hp : ComplexNull (Ψ z₀)) (hne : Ψ z₀ ≠ 0) {ψ : ℂ → ℂ} {r : ℝ}
    (projection : ∀ l ∈ closedBall (0:ℂ) r,
      ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1))
    (ψan : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ ψ l)
    (harmonicψ : ∀ l ∈ closedBall (0:ℂ) r, ∀ j, HarmonicAt (fun w => X w j) (ψ l))
    {ω l₀ : ℂ} (ωpow : ω ^ (m + 1) = 1) (ωnorm : ‖ω‖ = 1) (hl₀ : l₀ ∈ ball (0:ℂ) r)
    (hl₀0 : l₀ ≠ 0) (conformal₁ : ConformalCoordinateDerivatives X (ψ l₀))
    (conformal₂ : ConformalCoordinateDerivatives X (ψ (ω * l₀))) :
    MinimalGraphEquation (fun τ => branchHeight X z₀ (nullFrameNormal (Ψ z₀))
        (ψ (rootLocalInverse m l₀ (((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * l₀ ^ (m+1)) τ)) /
          Real.sqrt (nullFrameScale (Ψ z₀)))
        (((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * l₀ ^ (m+1)) ∧
      MinimalGraphEquation (fun τ => branchHeight X z₀ (nullFrameNormal (Ψ z₀))
        (ψ (ω * rootLocalInverse m l₀ (((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * l₀ ^ (m+1))
          τ)) / Real.sqrt (nullFrameScale (Ψ z₀)))
        (((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * l₀ ^ (m+1)) := by
  set p := Ψ z₀ with hp'
  set c : ℂ := ((nullFrameScale p / ((m:ℝ)+1) : ℝ) : ℂ) with hc
  set τ₀ := c * l₀ ^ (m+1) with hτ₀
  set V := rootLocalInverse m l₀ τ₀ with hV
  set E := nullFrameSimilarity p with hE
  set Y : ℂ → Fin 3 → ℝ := fun w => E *ᵥ (X w - X z₀) with hY
  have spos : 0 < nullFrameScale p := complexNull_real_pos hp hne
  have c0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (by positivity : (0:ℝ) < nullFrameScale p / ((m:ℝ)+1)).ne'
  have τ₀ne : τ₀ ≠ 0 := mul_ne_zero c0 (pow_ne_zero _ hl₀0)
  have Vτ₀ : V τ₀ = l₀ := rootLocalInverse_center τ₀ne
  have anV : AnalyticAt ℂ V τ₀ := rootLocalInverse_analyticAt τ₀ne
  have contV : ContinuousAt V τ₀ := anV.continuousAt
  -- `V τ` stays in the root disk and `c (V τ)^{m+1} = τ`
  have nearBall : ∀ᶠ τ in 𝓝 τ₀, V τ ∈ ball (0:ℂ) r := by
    have := contV.eventually (isOpen_ball.mem_nhds (show V τ₀ ∈ ball (0:ℂ) r by rw [Vτ₀]; exact hl₀))
    exact this
  have power : ∀ τ, c * V τ ^ (m+1) = τ := fun τ => rootLocalInverse_power τ τ₀ne
  have ωball : ∀ l ∈ ball (0:ℂ) r, ω * l ∈ ball (0:ℂ) r := by
    intro l hl
    rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul]
    rw [mem_ball, dist_zero_right] at hl
    exact hl
  have ωl₀ne : ω * l₀ ≠ 0 := by
    have ω0 : ω ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ωnorm
      exact zero_ne_one ωnorm
    exact mul_ne_zero ω0 hl₀0
  -- smoothness
  have smoothX : ∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ 2 X (ψ l) := fun l hl =>
    contDiffAt_pi.mpr fun j => (harmonicψ l hl j).1
  have smoothY : ∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ 2 Y (ψ l) := by
    intro l hl
    let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin E).toContinuousLinearMap
    exact L.contDiff.contDiffAt.comp (ψ l) ((smoothX l hl).sub contDiffAt_const)
  have minimalY : ∀ l ∈ closedBall (0:ℂ) r, ConformalCoordinateDerivatives X (ψ l) →
      coordinateMeanCurvature Y (ψ l) = 0 := fun l hl hc' =>
    nullFrame_surface_minimal hp hne (harmonicψ l hl) hc'
  have anH : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 →
      AnalyticAt ℝ (fun l => branchHeight X z₀ (nullFrameNormal p) (ψ l)) l := by
    intro l hl hl0
    have hh : AnalyticAt ℝ (branchHeight X z₀ (nullFrameNormal p)) (ψ l) := by
      have form : branchHeight X z₀ (nullFrameNormal p) =
          fun w => ∑ j, nullFrameNormal p j * (X w j - X z₀ j) := rfl
      rw [form]
      exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
        ((_root_.HarmonicAt.analyticAt (harmonicψ l (ball_subset_closedBall hl) j)).sub
          analyticAt_const)
    exact hh.comp_of_eq (ψan l hl hl0) rfl
  -- a general sheet: `g = ψ ∘ (κ·) ∘ V` with `κ^{m+1} = 1`
  have sheet : ∀ κ : ℂ, κ ^ (m + 1) = 1 → ‖κ‖ = 1 → κ * l₀ ≠ 0 →
      ConformalCoordinateDerivatives X (ψ (κ * l₀)) →
      MinimalGraphEquation (fun τ => branchHeight X z₀ (nullFrameNormal p) (ψ (κ * V τ)) /
        Real.sqrt (nullFrameScale p)) τ₀ := by
    intro κ κpow κnorm κl₀ne conf
    have κball : κ * l₀ ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right, norm_mul, κnorm, one_mul]
      rw [mem_ball, dist_zero_right] at hl₀
      exact hl₀
    set f : ℂ → ℂ := fun τ => ψ (κ * V τ) with hf
    have fτ₀ : f τ₀ = ψ (κ * l₀) := by rw [hf]; simp only [Vτ₀]
    have smoothf : ContDiffAt ℝ 2 f τ₀ := by
      have hψ : ContDiffAt ℝ 2 ψ (κ * V τ₀) := by
        rw [Vτ₀]
        exact (ψan _ κball κl₀ne).contDiffAt
      have hκV : ContDiffAt ℝ 2 (fun τ => κ * V τ) τ₀ :=
        contDiffAt_const.mul (anV.restrictScalars (𝕜 := ℝ)).contDiffAt
      exact ContDiffAt.comp (g := ψ) (f := fun τ => κ * V τ) τ₀ hψ hκV
    have hYf : ContDiffAt ℝ 2 Y (f τ₀) := by
      rw [fτ₀]
      exact smoothY _ (ball_subset_closedBall κball)
    have hm : coordinateMeanCurvature Y (f τ₀) = 0 := by
      rw [fτ₀]
      exact minimalY _ (ball_subset_closedBall κball) conf
    have reparam := minimal_surface_reparametrization hYf smoothf hm
    set u : ℂ → ℝ := fun τ => branchHeight X z₀ (nullFrameNormal p) (ψ (κ * V τ)) /
      Real.sqrt (nullFrameScale p) with hu
    have graph : (Y ∘ f) =ᶠ[𝓝 τ₀] euclideanGraph u := by
      filter_upwards [nearBall] with τ hτ
      have hκτ : κ * V τ ∈ closedBall (0:ℂ) r := by
        apply ball_subset_closedBall
        rw [mem_ball, dist_zero_right, norm_mul, κnorm, one_mul]
        rw [mem_ball, dist_zero_right] at hτ
        exact hτ
      have value := nullFrame_root_graph (m := m) hp hne (ψ := ψ) (l := κ * V τ)
        (projection _ hκτ)
      have pw : ((nullFrameScale (Ψ z₀) / ((m:ℝ)+1) : ℝ) : ℂ) * (κ * V τ) ^ (m+1) = τ := by
        rw [mul_pow, κpow, one_mul]
        exact power τ
      change E *ᵥ (X (ψ (κ * V τ)) - X z₀) = ![τ.re, τ.im, u τ]
      rw [value, pw]
    have zero : coordinateMeanCurvature (euclideanGraph u) τ₀ = 0 := by
      rw [← sheet_meanCurvature_congr graph]
      exact reparam
    have smoothu : ContDiffAt ℝ 2 u τ₀ := by
      have hH : ContDiffAt ℝ 2 (fun l => branchHeight X z₀ (nullFrameNormal p) (ψ l)) (κ * V τ₀) := by
        rw [Vτ₀]
        exact (anH _ κball κl₀ne).contDiffAt
      have hκV : ContDiffAt ℝ 2 (fun τ => κ * V τ) τ₀ :=
        contDiffAt_const.mul (anV.restrictScalars (𝕜 := ℝ)).contDiffAt
      exact (ContDiffAt.comp (g := fun l => branchHeight X z₀ (nullFrameNormal p) (ψ l))
        (f := fun τ => κ * V τ) τ₀ hH hκV).div_const _
    exact (euclideanGraph_zero_mean_curvature_iff smoothu).mp zero
  refine ⟨?_, sheet ω ωpow ωnorm ωl₀ne conformal₂⟩
  have := sheet 1 (one_pow _) norm_one (by rw [one_mul]; exact hl₀0) (by rw [one_mul]; exact conformal₁)
  simpa only [one_mul] using this

end TwoAxisHelicoid.TI

#print axioms TwoAxisHelicoid.TI.nullFrameSimilarity_dot
#print axioms TwoAxisHelicoid.TI.nullFrame_surface_minimal
#print axioms TwoAxisHelicoid.TI.nullFrame_root_graph
#print axioms TwoAxisHelicoid.TI.rootLocalInverse_second
#print axioms TwoAxisHelicoid.TI.holomorphic_second_fderiv
#print axioms TwoAxisHelicoid.TI.sheets_minimal_graph
