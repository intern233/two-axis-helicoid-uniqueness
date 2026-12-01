import TwoAxisHelicoid.ThinSlabUTSWindow
import TwoAxisHelicoid.ActualMinimalGraphCurvature
import TwoAxisHelicoid.LogarithmicGraphCurvature
import TwoAxisHelicoid.UTSMinimalGraphGauss
import TwoAxisHelicoid.PStarSurfacePolarWedge

/-!
# Surface Bridge Module 3B-1a: UTS Curvature & Separation Decay on Middle Turns

* `pstar_surface_orth_affine_curvature_scale`: exact invariance of `surfaceCurvatureScale` under
  arbitrary orthogonal affine maps `q ↦ b + T (Y q)` via `minimal_nonpos_curv_scale_sq`.
* `pstar_multigraph_constant_sep_sign`: constant strict sign of `sublinearSepSeparation u` on any
  injective `AlmostFlatMultigraph` on an embedded surface.
* `pstar_surface_uts_curvature_and_sep`: combines `almostFlatMultigraph_uts_window`,
  `uts_mg_oscillation_curvature`, `logarithmic_graph_branch_curvature`, and
  `embedded_actual_graph_curvature_scale` to obtain sharp UTS curvature decay on `|Im ζ - θ_mid| ≤ 2π`
  and sharp separation decay at `Im ζ = θ_mid - π`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceUTS

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Interval

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-! ## 1. Orthogonal Affine Invariance of `surfaceCurvatureScale` -/

theorem pstar_orth_inner_eq (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean (T a), coordinateToEuclidean (T b)⟫ =
      ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ := by
  have hinner : ∀ x y : Fin 3 → ℝ,
      ⟪coordinateToEuclidean x, coordinateToEuclidean y⟫ = x ⬝ᵥ y := fun x y => by
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct_comm]
  rw [hinner, hinner, horth]

theorem pstar_orth_norm_eq (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
  have hsq : ‖coordinateToEuclidean (T v)‖ ^ 2 = ‖coordinateToEuclidean v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, pstar_orth_inner_eq T horth]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `surfaceCurvatureScale` is strictly invariant under arbitrary (possibly orientation-reversing)
orthogonal affine maps `q ↦ b + T (Y q)` on an isometrically immersed minimal surface `(M, g, Y)`. -/
theorem pstar_surface_orth_affine_curvature_scale [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    (b : Fin 3 → ℝ) (q : M) :
    surfaceCurvatureScale (fun x => b + T (Y x)) q = surfaceCurvatureScale Y q := by
  let W : M → Fin 3 → ℝ := fun x => b + T (Y x)
  have smoothW : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ W :=
    contMDiff_const.add (T.contDiff.contMDiff.comp smoothY)
  have hderivW : ∀ (p : M) (v : TangentSpace 𝓘(ℝ,ℂ) p),
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p v =
        coordinateToEuclidean (T (surfaceCartesianEquiv
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v))) := by
    intro p v
    let A : SurfaceEuclideanSpace →L[ℝ] SurfaceEuclideanSpace :=
      (coordinateToEuclidean.toContinuousLinearMap.comp T.toContinuousLinearMap).comp
        surfaceCartesianEquiv.toContinuousLinearMap
    have hfun : (coordinateToEuclidean ∘ W) =
        fun x => coordinateToEuclidean b + A ((coordinateToEuclidean ∘ Y) x) := by
      funext x
      simp only [Function.comp_apply, W, A, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, map_add, surfaceCartesian_toEuclidean]
      rfl
    rw [hfun]
    have hmdY : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p :=
      (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).mdifferentiable (by simp) p
    let gAff : SurfaceEuclideanSpace → SurfaceEuclideanSpace := fun y => coordinateToEuclidean b + A y
    have hAff_fd : HasFDerivAt gAff A ((coordinateToEuclidean ∘ Y) p) :=
      A.hasFDerivAt.const_add (coordinateToEuclidean b)
    have hAff_mf : HasMFDerivAt 𝓘(ℝ,SurfaceEuclideanSpace) 𝓘(ℝ,SurfaceEuclideanSpace)
        gAff ((coordinateToEuclidean ∘ Y) p) A := hAff_fd.hasMFDerivAt
    have hcomp := mfderiv_comp p hAff_mf.mdifferentiableAt hmdY
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ,SurfaceEuclideanSpace) (gAff ((coordinateToEuclidean ∘ Y) p)) => L v) hcomp
    change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (gAff ∘ (coordinateToEuclidean ∘ Y)) p v :
        SurfaceEuclideanSpace) = _
    refine h1.trans ?_
    change (mfderiv 𝓘(ℝ,SurfaceEuclideanSpace) 𝓘(ℝ,SurfaceEuclideanSpace) gAff
      ((coordinateToEuclidean ∘ Y) p)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v) :
        SurfaceEuclideanSpace) = _
    rw [hAff_mf.mfderiv]; rfl
  have isometricW : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p w⟫ =
        g.inner p v w := by
    intro p v w
    let u₁ : SurfaceEuclideanSpace :=
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v
    let u₂ : SurfaceEuclideanSpace :=
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w
    rw [hderivW p v, hderivW p w]
    change ⟪coordinateToEuclidean (T (surfaceCartesianEquiv u₁)),
      coordinateToEuclidean (T (surfaceCartesianEquiv u₂))⟫ = g.inner p v w
    rw [pstar_orth_inner_eq T horth, surfaceEuclidean_toCartesian, surfaceEuclidean_toCartesian]
    exact isometric p v w
  have regularW : ∀ p, RegularImmersionChart W (chartAt ℂ p) := by
    intro p z hz
    obtain ⟨hsm, hinj⟩ := regular p z hz
    refine ⟨contDiffAt_const.add (T.contDiff.contDiffAt.comp z hsm), ?_⟩
    intro x y hxy
    have hd : ∀ u : ℂ, fderiv ℝ (W ∘ (chartAt ℂ p).symm) z u =
        T (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z u) := fun u => by
      change fderiv ℝ (fun t => b + (T ∘ (Y ∘ (chartAt ℂ p).symm)) t) z u = _
      rw [fderiv_const_add, T.comp_fderiv]; rfl
    rw [hd x, hd y] at hxy
    exact hinj (T.injective hxy)
  have minimalW : ∀ p, coordinateMeanCurvature (W ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0 :=
    fun p => coordinate_minimal_orthogonal_affine T horth b (minimal p)
  have hsqY := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
  have hsqW := minimal_nonpos_curv_scale_sq g smoothW isometricW regularW minimalW q
  have hsq : surfaceCurvatureScale W q ^ 2 = surfaceCurvatureScale Y q ^ 2 := by
    linarith only [hsqY, hsqW]
  exact (sq_eq_sq₀ (surfaceCurvatureScale_nonnegative W q)
    (surfaceCurvatureScale_nonnegative Y q)).mp hsq

/-! ## 2. UTS Curvature Decay and Separation Decay on Middle Turns -/

/-- Explicit universal UTS curvature decay constant `4096 * utsPairFactor`. -/
def pstarUTSConst : ℝ := 4096 * utsPairFactor

theorem pstarUTSConst_pos : 0 < pstarUTSConst := by
  unfold pstarUTSConst; have := utsPairFactor_pos; positivity

/-- Middle turn index `ℓ_mid = ⌊(α + π N) / (2π)⌋ - 1` (so `θ_mid = 2π ℓ_mid + 2π ∈ (α + π N - 2π, α + π N]`). -/
def pstarMidTurnIndex (α : ℝ) (N : ℕ) : ℤ :=
  Int.floor ((α + Real.pi * (N : ℝ)) / (2 * Real.pi)) - 1

/-- Middle reference angle `θ_mid = 2π ℓ_mid + 2π` inside `(α, α + 2π N)`. -/
def pstarMidAngle (α : ℝ) (N : ℕ) : ℝ :=
  2 * Real.pi * (pstarMidTurnIndex α N : ℝ) + 2 * Real.pi

theorem pstar_midAngle_margins {α : ℝ} {N : ℕ} (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) :
    α + Real.pi * (N : ℝ) - 2 * Real.pi < pstarMidAngle α N ∧
    pstarMidAngle α N ≤ α + Real.pi * (N : ℝ) ∧
    α + Real.pi * utsGrowthSheets + 8 * Real.pi ≤ pstarMidAngle α N ∧
    pstarMidAngle α N + Real.pi * utsGrowthSheets + 8 * Real.pi ≤ α + 2 * Real.pi * (N : ℝ) := by
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  set m : ℤ := Int.floor ((α + Real.pi * (N : ℝ)) / (2 * Real.pi))
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ α + Real.pi * (N : ℝ) :=
    (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hm_gt : α + Real.pi * (N : ℝ) < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have heq : pstarMidAngle α N = (m : ℝ) * (2 * Real.pi) := by
    unfold pstarMidAngle pstarMidTurnIndex
    push_cast; ring
  rw [heq]
  refine ⟨by linarith only [hm_gt], hm_le, ?_, ?_⟩
  · nlinarith only [hm_gt, hN, hpi]
  · nlinarith only [hm_le, hN, hpi]

/-- Elementary complex log bound: `‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖` for `‖w‖ ≤ 1 / 2`. -/
theorem pstar_norm_log_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  let f : ℝ → ℂ := fun t => Complex.log (1 + (t : ℂ) * w)
  have hre_pos : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (1 + (t : ℂ) * w).re := by
    intro t ht
    have hnorm : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith only [ht.2, hw, norm_nonneg w]
    have hre_le : |((t : ℂ) * w).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hnorm
    have h1 := (abs_le.mp hre_le).1
    simp only [Complex.add_re, Complex.one_re]; linarith only [h1]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (w / (1 + (t : ℂ) * w)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * w) w t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const w).const_add (1 : ℂ)
    have hmem : (1 : ℂ) + (t : ℂ) * w ∈ Complex.slitPlane :=
      Or.inl (by linarith only [hre_pos t ht])
    have hcomp := (Complex.hasDerivAt_log hmem).comp t hlin
    exact hcomp.congr_deriv (by rw [div_eq_inv_mul])
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f t‖ ≤ 2 * ‖w‖ := by
    intro t ht
    rw [(hd t ht).deriv, norm_div]
    have hden : 1 / 2 ≤ ‖(1 : ℂ) + (t : ℂ) * w‖ :=
      (hre_pos t ht).trans (Complex.re_le_norm _)
    rw [div_le_iff₀ (by linarith only [hden])]
    nlinarith only [hden, norm_nonneg w]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [f] using hmvt

/-- On a smooth `AlmostFlatMultigraph` with injective `X` and `InjOn Ψ`, `sublinearSepSeparation u`
has constant strict sign on `almostFlatLogRegion ρ₁ ρ₂ α (N - 1)`. -/
theorem pstar_multigraph_constant_sep_sign {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hXinj : Injective X) (hinj : InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N)) (hN : 2 ≤ N) :
    (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        0 < sublinearSepSeparation u w) ∨
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        sublinearSepSeparation u w < 0) := by
  let R₁ : Set ℂ := almostFlatLogRegion ρ₁ ρ₂ α (N - 1)
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    have h1 : 1 ≤ N := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hmem_iff : ∀ w : ℂ, w ∈ R₁ ↔
      w ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w
    have hstep_re : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have hstep_im : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by
      simp [logarithmicGraphStep]
    simp only [R₁, almostFlatLogRegion, Set.mem_ofPred_eq, hstep_re, hstep_im, hN1]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3, by nlinarith only [h4, Real.pi_pos]⟩,
        ⟨h1, h2, by nlinarith only [h3, Real.pi_pos], by nlinarith only [h4]⟩⟩
    · rintro ⟨⟨h1, h2, h3, _⟩, ⟨_, _, _, h4⟩⟩
      exact ⟨h1, h2, h3, by nlinarith only [h4]⟩
  have hne0 : ∀ w ∈ R₁, sublinearSepSeparation u w ≠ 0 := by
    intro w hw h0
    obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hw
    have hu_eq : u (w + logarithmicGraphStep) = u w := sub_eq_zero.mp h0
    have hexp_eq : Complex.exp (w + logarithmicGraphStep) = Complex.exp w := by
      rw [Complex.exp_add, logarithmicGraphStep, Complex.exp_two_pi_mul_I, mul_one]
    have hlog_eq : logarithmicGraph u (w + logarithmicGraphStep) = logarithmicGraph u w := by
      ext j; fin_cases j <;> simp [logarithmicGraph, hexp_eq, hu_eq]
    have hTX : T (X (Ψ (w + logarithmicGraphStep))) = T (X (Ψ w)) := by
      rw [mg.graph _ hw2, mg.graph _ hw1, hlog_eq]
    have hΨ_eq : Ψ (w + logarithmicGraphStep) = Ψ w := hXinj (T.injective hTX)
    have hw_eq : w + logarithmicGraphStep = w := hinj hw2 hw1 hΨ_eq
    have him := congrArg Complex.im hw_eq
    simp [logarithmicGraphStep] at him
  have hconv : Convex ℝ R₁ := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [R₁, almostFlatLogRegion, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hlt_comb : ∀ {x y c : ℝ}, c < x → c < y → c < a * x + b * y := fun {x y c} hx hy => by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith only [hab]
        rw [hb1]; linarith only [hy]
      · have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : (a + b) * c = c := by rw [hab, one_mul]
        linarith only [h1, h2, h3]
    have hgt_comb : ∀ {x y c : ℝ}, x < c → y < c → a * x + b * y < c := fun {x y c} hx hy => by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith only [hab]
        rw [hb1]; linarith only [hy]
      · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : (a + b) * c = c := by rw [hab, one_mul]
        linarith only [h1, h2, h3]
    exact ⟨hlt_comb hz₁.1 hz₂.1, hgt_comb hz₁.2.1 hz₂.2.1,
      hlt_comb hz₁.2.2.1 hz₂.2.2.1, hgt_comb hz₁.2.2.2 hz₂.2.2.2⟩
  have hcont : ContinuousOn (sublinearSepSeparation u) R₁ := fun w hw => by
    obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hw
    have hc1 : ContinuousAt (fun z : ℂ => u (z + logarithmicGraphStep)) w :=
      ContinuousAt.comp (g := u) (f := fun z : ℂ => z + logarithmicGraphStep)
        (mg.smooth _ hw2).continuousAt (continuousAt_id.add continuousAt_const)
    exact (hc1.sub (mg.smooth _ hw1).continuousAt).continuousWithinAt
  by_cases hne : R₁.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    rcases lt_or_gt_of_ne (hne0 w₀ hw₀) with hneg0 | hpos0
    · right
      intro w hw1 hw2
      have hw : w ∈ R₁ := (hmem_iff w).mpr ⟨hw1, hw2⟩
      by_contra hnot; push Not at hnot
      have hpos : 0 < sublinearSepSeparation u w := lt_of_le_of_ne hnot (hne0 w hw).symm
      have h0mem : (0 : ℝ) ∈ Icc (sublinearSepSeparation u w₀) (sublinearSepSeparation u w) :=
        ⟨hneg0.le, hpos.le⟩
      have himg := hconv.isPreconnected.image (sublinearSepSeparation u) hcont
      obtain ⟨z, hzR, hz0⟩ := himg.Icc_subset ⟨w₀, hw₀, rfl⟩ ⟨w, hw, rfl⟩ h0mem
      exact hne0 z hzR hz0
    · left
      intro w hw1 hw2
      have hw : w ∈ R₁ := (hmem_iff w).mpr ⟨hw1, hw2⟩
      by_contra hnot; push Not at hnot
      have hneg : sublinearSepSeparation u w < 0 := lt_of_le_of_ne hnot (hne0 w hw)
      have h0mem : (0 : ℝ) ∈ Icc (sublinearSepSeparation u w) (sublinearSepSeparation u w₀) :=
        ⟨hneg.le, hpos0.le⟩
      have himg := hconv.isPreconnected.image (sublinearSepSeparation u) hcont
      obtain ⟨z, hzR, hz0⟩ := himg.Icc_subset ⟨w, hw, rfl⟩ ⟨w₀, hw₀, rfl⟩ h0mem
      exact hne0 z hzR hz0
  · left; intro w hw1 hw2; exact absurd ⟨w, (hmem_iff w).mpr ⟨hw1, hw2⟩⟩ hne

/-- **UTS Curvature Decay and Separation Decay on Middle Turns (`pstar_surface_uts_curvature_and_sep`)**:
For any `AlmostFlatMultigraph` on an embedded minimal surface `(M, g, Y)` with
`2 * utsGrowthSheets + 24 ≤ N`, `0 < ε ≤ 1 / 3`, `ε² * utsMgTinyConstant ≤ 1 / 2`, and radial window
`[R₀, R₂]` (`R₂ = 2^{k+1} R₀`) with `utsGrowthSheets + 1` radial margins inside `(ρ₁, ρ₂)`:
1. On `log R₀ + 2 ≤ Re ζ ≤ log R₂ - 2`, `|Im ζ - θ_mid| ≤ 2π`:
   `surfaceCurvatureScale Y (Ψ ζ) ≤ pstarUTSConst * ε * (√(e^{Re ζ} / R₂) + √(R₀ / e^{Re ζ})) / e^{Re ζ}`.
2. On `log R₀ + 1 ≤ Re ζ ≤ log R₂ - 1`, `Im ζ = θ_mid - π`:
   `|sublinearSepSeparation u ζ| ≤ 2π * utsPairFactor * ε * (√(e^{Re ζ} / R₂) + √(R₀ / e^{Re ζ})) * e^{Re ζ}`. -/
theorem pstar_surface_uts_curvature_and_sep [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α ε R₀ : ℝ} {N k : ℕ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y₀) (surfaceCurvatureScale Y) T Ψ u ρ₁ ρ₂ α N ε)
    (hinj : InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N))
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hρ₁ : 0 < ρ₁) (hR₀ : 0 < R₀)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hlong : Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀))
    (hlow : ρ₁ ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ ρ₂) :
    let θ_mid := pstarMidAngle α N
    let R₂ := 2 ^ (k + 1) * R₀
    (∀ ζ : ℂ, Real.log R₀ + 2 ≤ ζ.re → ζ.re ≤ Real.log R₂ - 2 → |ζ.im - θ_mid| ≤ 2 * Real.pi →
      surfaceCurvatureScale Y (Ψ ζ) ≤ pstarUTSConst * ε *
        (Real.sqrt (Real.exp ζ.re / R₂) + Real.sqrt (R₀ / Real.exp ζ.re)) / Real.exp ζ.re) ∧
    (∀ ζ : ℂ, Real.log R₀ + 1 ≤ ζ.re → ζ.re ≤ Real.log R₂ - 1 → ζ.im = θ_mid - Real.pi →
      |sublinearSepSeparation u ζ| ≤ 2 * Real.pi * utsPairFactor * ε *
        (Real.sqrt (Real.exp ζ.re / R₂) + Real.sqrt (R₀ / Real.exp ζ.re)) * Real.exp ζ.re) := by
  intro θ_mid R₂
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have hN2 : 2 ≤ N := by
    have hgt := utsGrowthSheets_gt_ten
    have h1 : (2 : ℝ) ≤ (N : ℝ) := by linarith only [hN, hgt]
    exact_mod_cast h1
  have hXinj : Injective (fun q : M => Y q - Y y₀) := fun a b hab =>
    embedded.injective (sub_left_inj.mp hab)
  have hsign := pstar_multigraph_constant_sep_sign mg hXinj hinj hN2
  obtain ⟨_, _, hm_lo, hm_hi⟩ := pstar_midAngle_margins (α := α) (N := N) hN
  set ℓ : ℤ := pstarMidTurnIndex α N
  have hθ_eq : θ_mid = 2 * Real.pi * (ℓ : ℝ) + 2 * Real.pi := rfl
  -- Invoke `almostFlatMultigraph_uts_window` on the three adjacent windows `ℓ - 1`, `ℓ`, `ℓ + 1`.
  have hwin_m1 := almostFlatMultigraph_uts_window (ℓ := ℓ - 1) mg hρ₁ hR₀ hε0 hε3 htiny hlong
    hlow hhigh (by push_cast; linarith only [hm_lo, hθ_eq, hpi3])
    (by push_cast; linarith only [hm_hi, hθ_eq, hpi3]) hsign
  have hwin_0 := almostFlatMultigraph_uts_window (ℓ := ℓ) mg hρ₁ hR₀ hε0 hε3 htiny hlong
    hlow hhigh (by linarith only [hm_lo, hθ_eq, hpi3])
    (by linarith only [hm_hi, hθ_eq, hpi3]) hsign
  have hwin_p1 := almostFlatMultigraph_uts_window (ℓ := ℓ + 1) mg hρ₁ hR₀ hε0 hε3 htiny hlong
    hlow hhigh (by push_cast; linarith only [hm_lo, hθ_eq, hpi3])
    (by push_cast; linarith only [hm_hi, hθ_eq, hpi3]) hsign
  obtain ⟨_, _, hH_m1, _⟩ := hwin_m1
  obtain ⟨V₀, _, hH_0, hS_0⟩ := hwin_0
  obtain ⟨_, _, hH_p1, _⟩ := hwin_p1
  have hH_all : ∀ z : ℂ, Real.log R₀ ≤ z.re → z.re ≤ Real.log R₂ → |z.im - θ_mid| ≤ 3 * Real.pi →
      utsMgHess u z ≤ utsPairFactor * ε *
        (Real.sqrt (Real.exp z.re / R₂) + Real.sqrt (R₀ / Real.exp z.re)) := by
    intro z hz1 hz2 hz3
    rw [abs_le] at hz3
    by_cases h1 : z.im ≤ θ_mid - Real.pi
    · apply hH_m1 z hz1 hz2
      rw [abs_le]; push_cast
      constructor <;> linarith only [hz3.1, h1, hθ_eq]
    · by_cases h2 : z.im ≤ θ_mid + Real.pi
      · apply hH_0 z hz1 hz2
        rw [abs_le]
        constructor <;> linarith only [h1, h2, hθ_eq]
      · apply hH_p1 z hz1 hz2
        rw [abs_le]; push_cast
        constructor <;> linarith only [h2, hz3.2, hθ_eq]
  have hR_sub : ∀ z : ℂ, Real.log R₀ ≤ z.re → z.re ≤ Real.log R₂ → |z.im - θ_mid| ≤ 3 * Real.pi →
      z ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro z hz1 hz2 hz3
    have hlog_lo : Real.log ρ₁ < Real.log R₀ := by
      have h1 := Real.log_le_log hρ₁ hlow
      rw [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp] at h1
      linarith only [h1, utsGrowthSheets_pos]
    have hlog_hi : Real.log R₂ < Real.log ρ₂ := by
      have h1 := Real.log_le_log (by positivity) hhigh
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
      have h2k : Real.log R₂ = Real.log 2 + Real.log (2 ^ k * R₀) := by
        dsimp [R₂]
        rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc,
          Real.log_mul (by norm_num) (by positivity)]
      linarith only [h1, h2k, Real.log_two_lt_d9, utsGrowthSheets_gt_ten]
    rw [abs_le] at hz3
    exact ⟨lt_of_lt_of_le hlog_lo hz1, lt_of_le_of_lt hz2 hlog_hi,
      by nlinarith only [hz3.1, hm_lo, utsGrowthSheets_pos, hpi],
      by nlinarith only [hz3.2, hm_hi, utsGrowthSheets_pos, hpi]⟩
  constructor
  · -- Part 1: UTS curvature decay via MVT on `utsMgHess` + `uts_mg_oscillation_curvature`.
    intro ζ hζ1 hζ2 hζ3
    have hball1_in : ∀ z ∈ ball ζ 1, z ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      intro z hz
      have hdist : ‖z - ζ‖ < 1 := mem_ball_iff_norm.mp hz
      have hre : |z.re - ζ.re| < 1 := (Complex.abs_re_le_norm (z - ζ)).trans_lt hdist
      have him : |z.im - ζ.im| < 1 := (Complex.abs_im_le_norm (z - ζ)).trans_lt hdist
      rw [abs_lt] at hre him
      rw [abs_le] at hζ3
      exact hR_sub z (by linarith only [hζ1, hre.1]) (by linarith only [hζ2, hre.2])
        (abs_le.mpr ⟨by linarith only [hζ3.1, him.1, hpi3], by linarith only [hζ3.2, him.2, hpi3]⟩)
    let v : ℂ → ℝ := u ∘ logarithmicGraphBranch ζ
    let R : ℝ := ‖Complex.exp ζ‖ / 2
    have hR_eq : R = Real.exp ζ.re / 2 := by dsimp [R]; rw [Complex.norm_exp]
    have hR_pos : 0 < R := by rw [hR_eq]; positivity
    have hbr_data := logarithmic_minimal_graph_cartesian_branch (u := u) (a := ζ)
      (fun z hz => mg.smooth z (hball1_in z hz))
      (fun z hz => mg.minimal z (hball1_in z hz))
    have hbr_slope : ∀ x ∈ ball (0 : ℂ) R, ‖utsMgGrad v x‖ ≤ 1 / 3 := by
      intro x hx
      have hzx : logarithmicGraphBranch ζ x ∈ ball ζ 1 := (logarithmicGraphBranch_control hx).1
      rw [uts_mg_branch_slope hx ((mg.smooth _ (hball1_in _ hzx)).differentiableAt (by simp))]
      have hg := mg.gradient _ (hball1_in _ hzx)
      have hsn := uts_mg_slope_norm u (logarithmicGraphBranch ζ x)
      have hgn : ‖utsMgGrad u (logarithmicGraphBranch ζ x)‖ ≤ ε * Real.exp (logarithmicGraphBranch ζ x).re := by
        have hsq : ‖utsMgGrad u (logarithmicGraphBranch ζ x)‖ ^ 2 ≤
            (ε * Real.exp (logarithmicGraphBranch ζ x).re) ^ 2 := by
          rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
          simpa [show (2 : ℕ) * (logarithmicGraphBranch ζ x).re = 2 * (logarithmicGraphBranch ζ x).re by ring] using hg
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hle : ‖utsMgSlope u (logarithmicGraphBranch ζ x)‖ ≤ ε := by
        rw [hsn]
        calc Real.exp (-(logarithmicGraphBranch ζ x).re) * ‖utsMgGrad u (logarithmicGraphBranch ζ x)‖
            ≤ Real.exp (-(logarithmicGraphBranch ζ x).re) * (ε * Real.exp (logarithmicGraphBranch ζ x).re) :=
              mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
          _ = ε * (Real.exp (-(logarithmicGraphBranch ζ x).re) * Real.exp (logarithmicGraphBranch ζ x).re) := by ring
          _ = ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      exact hle.trans hε3
    set W_wt : ℝ := Real.sqrt (Real.exp ζ.re / R₂) + Real.sqrt (R₀ / Real.exp ζ.re)
    have hW_nn : 0 ≤ W_wt := by positivity
    have hosc : ∀ x ∈ ball (0 : ℂ) (R / 2),
        ‖utsMgGrad v x - utsMgGrad v 0‖ ≤ 2 * utsPairFactor * ε * W_wt := by
      intro x hx
      have hxR : x ∈ ball (0 : ℂ) R := ball_subset_ball (by linarith only [hR_pos]) hx
      have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR_pos
      have hzx1 : logarithmicGraphBranch ζ x ∈ ball ζ 1 := (logarithmicGraphBranch_control hxR).1
      rw [uts_mg_branch_slope hxR ((mg.smooth _ (hball1_in _ hzx1)).differentiableAt (by simp)),
        uts_mg_branch_slope h0R ((mg.smooth _ (hball1_in _ (by rw [logarithmicGraphBranch_center]; exact mem_ball_self one_pos))).differentiableAt (by simp)),
        logarithmicGraphBranch_center]
      have hdiv_le : ‖x / Complex.exp ζ‖ ≤ 1 / 4 := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero ζ))]
        have hx' : ‖x‖ < ‖Complex.exp ζ‖ / 4 := by
          have := mem_ball_zero_iff.mp hx; dsimp [R] at this; linarith only [this]
        linarith only [hx']
      have hdist_half : ‖logarithmicGraphBranch ζ x - ζ‖ ≤ 1 / 2 := by
        unfold logarithmicGraphBranch
        rw [add_sub_cancel_left]
        exact (pstar_norm_log_one_add_le (by linarith only [hdiv_le])).trans (by linarith only [hdiv_le])
      have hH_on : ∀ z ∈ closedBall ζ (1 / 2 : ℝ),
          DifferentiableAt ℝ (utsMgSlope u) z ∧
          ‖fderiv ℝ (utsMgSlope u) z‖ ≤ 2 * utsPairFactor * ε * W_wt := by
        intro z hz
        have hdz : ‖z - ζ‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hz
        have hz1 : z ∈ ball ζ 1 := mem_ball_iff_norm.mpr (lt_of_le_of_lt hdz (by norm_num))
        have hsm_z : ContDiffAt ℝ ∞ u z := mg.smooth z (hball1_in z hz1)
        refine ⟨(uts_mg_slope_contDiffAt (hsm_z.of_le (by norm_num))).differentiableAt one_ne_zero, ?_⟩
        have hre : |z.re - ζ.re| ≤ 1 / 2 := (Complex.abs_re_le_norm (z - ζ)).trans hdz
        have him : |z.im - ζ.im| ≤ 1 / 2 := (Complex.abs_im_le_norm (z - ζ)).trans hdz
        rw [abs_le] at hre him hζ3
        have hHz := hH_all z (by linarith only [hζ1, hre.1]) (by linarith only [hζ2, hre.2])
          (abs_le.mpr ⟨by linarith only [hζ3.1, him.1, hpi3], by linarith only [hζ3.2, him.2, hpi3]⟩)
        change utsMgHess u z ≤ 2 * utsPairFactor * ε * W_wt
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 4 := by
          have h1 : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          linarith only [h1, Real.exp_one_lt_d9]
        have hs1 : Real.sqrt (Real.exp z.re / R₂) ≤ 2 * Real.sqrt (Real.exp ζ.re / R₂) := by
          have hle : Real.exp z.re / R₂ ≤ 4 * (Real.exp ζ.re / R₂) := by
            have he : Real.exp z.re = Real.exp (z.re - ζ.re) * Real.exp ζ.re := by
              rw [← Real.exp_add]; congr 1; ring
            rw [he]
            have h1 : Real.exp (z.re - ζ.re) ≤ 4 := (Real.exp_le_exp.mpr hre.2).trans hexp_half
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ζ.re).le
            exact (div_le_div_iff_of_pos_right hR₂_pos).mpr h2 |>.trans_eq (by ring)
          calc Real.sqrt (Real.exp z.re / R₂) ≤ Real.sqrt (4 * (Real.exp ζ.re / R₂)) := Real.sqrt_le_sqrt hle
            _ = 2 * Real.sqrt (Real.exp ζ.re / R₂) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        have hs2 : Real.sqrt (R₀ / Real.exp z.re) ≤ 2 * Real.sqrt (R₀ / Real.exp ζ.re) := by
          have hle : R₀ / Real.exp z.re ≤ 4 * (R₀ / Real.exp ζ.re) := by
            have he : Real.exp ζ.re = Real.exp (ζ.re - z.re) * Real.exp z.re := by
              rw [← Real.exp_add]; congr 1; ring
            have h1 : Real.exp (ζ.re - z.re) ≤ 4 := (Real.exp_le_exp.mpr (by linarith only [hre.1])).trans hexp_half
            rw [div_le_iff₀ (Real.exp_pos z.re)]
            calc R₀ = 4 * (R₀ / Real.exp ζ.re) * (Real.exp ζ.re / 4) := by field_simp [(Real.exp_pos ζ.re).ne']
              _ ≤ 4 * (R₀ / Real.exp ζ.re) * Real.exp z.re := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [he, div_le_iff₀ (by norm_num)]
                  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos z.re).le).trans_eq (mul_comm _ _)
          calc Real.sqrt (R₀ / Real.exp z.re) ≤ Real.sqrt (4 * (R₀ / Real.exp ζ.re)) := Real.sqrt_le_sqrt hle
            _ = 2 * Real.sqrt (R₀ / Real.exp ζ.re) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        have hpf := utsPairFactor_pos
        calc utsMgHess u z ≤ utsPairFactor * ε * (Real.sqrt (Real.exp z.re / R₂) + Real.sqrt (R₀ / Real.exp z.re)) := hHz
          _ ≤ utsPairFactor * ε * (2 * Real.sqrt (Real.exp ζ.re / R₂) + 2 * Real.sqrt (R₀ / Real.exp ζ.re)) :=
              mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
          _ = 2 * utsPairFactor * ε * W_wt := by dsimp [W_wt]; ring
      have hmvt := (convex_closedBall ζ (1 / 2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hH_on z hz).1) (fun z hz => (hH_on z hz).2)
        (mem_closedBall_self (by norm_num)) (mem_closedBall_iff_norm.mpr hdist_half)
      have hpf := utsPairFactor_pos
      have hterm_nn : 0 ≤ 2 * utsPairFactor * ε * W_wt := by positivity
      calc ‖utsMgSlope u (logarithmicGraphBranch ζ x) - utsMgSlope u ζ‖
          ≤ (2 * utsPairFactor * ε * W_wt) * ‖logarithmicGraphBranch ζ x - ζ‖ := hmvt
        _ ≤ (2 * utsPairFactor * ε * W_wt) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hdist_half hterm_nn
        _ ≤ 2 * utsPairFactor * ε * W_wt := by linarith only [hterm_nn]
    have hcurv_v := uts_mg_oscillation_curvature hR_pos (fun x hx => (hbr_data x hx).1)
      (fun x hx => (hbr_data x hx).2.1) hbr_slope hosc
    -- Identify `chartCurvatureScale (euclideanGraph v) 0 = surfaceCurvatureScale Y (Ψ ζ)`.
    let c₀ : Fin 3 → ℝ := ![(Complex.exp ζ).re, (Complex.exp ζ).im, 0]
    let b₀ : Fin 3 → ℝ := -c₀ - T (Y y₀)
    let W_map : M → Fin 3 → ℝ := fun q => b₀ + T (Y q)
    have hW_eq : ∀ x ∈ ball (0 : ℂ) R, W_map (Ψ (logarithmicGraphBranch ζ x)) = euclideanGraph v x := by
      intro x hx
      have hzx : logarithmicGraphBranch ζ x ∈ ball ζ 1 := (logarithmicGraphBranch_control hx).1
      have hgr := mg.graph _ (hball1_in _ hzx)
      have hbr_eq := (hbr_data x hx).2.2
      change W_map (Ψ (logarithmicGraphBranch ζ x)) = euclideanGraph v x
      have h1 : W_map (Ψ (logarithmicGraphBranch ζ x)) =
          T (Y (Ψ (logarithmicGraphBranch ζ x)) - Y y₀) - c₀ := by
        dsimp [W_map, b₀]; rw [map_sub]; abel
      rw [h1, hgr]; change logarithmicGraph u (logarithmicGraphBranch ζ x) - c₀ = euclideanGraph v x
      change logarithmicGraph u (logarithmicGraphBranch ζ x) = c₀ + euclideanGraph v x at hbr_eq
      rw [hbr_eq]; abel
    have hW_emb : IsEmbedding W_map :=
      (Homeomorph.addLeft b₀).isEmbedding.comp (T.toHomeomorph.isEmbedding.comp embedded)
    have hW_reg : ∀ p, RegularImmersionChart W_map (chartAt ℂ p) := by
      intro p z hz
      obtain ⟨hsm, hinj'⟩ := regular p z hz
      refine ⟨contDiffAt_const.add (T.contDiff.contDiffAt.comp z hsm), ?_⟩
      intro x y hxy
      have hd : ∀ u' : ℂ, fderiv ℝ (W_map ∘ (chartAt ℂ p).symm) z u' =
          T (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z u') := fun u' => by
        change fderiv ℝ (fun t => b₀ + (T ∘ (Y ∘ (chartAt ℂ p).symm)) t) z u' = _
        rw [fderiv_const_add, T.comp_fderiv]; rfl
      rw [hd x, hd y] at hxy; exact hinj' (T.injective hxy)
    have hW_min : ∀ p, coordinateMeanCurvature (W_map ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0 :=
      fun p => coordinate_minimal_orthogonal_affine T mg.orthogonal b₀ (minimal p)
    have hscale_eq : chartCurvatureScale (euclideanGraph v) 0 = surfaceCurvatureScale Y (Ψ ζ) := by
      have h1 := embedded_actual_graph_curvature_scale hW_emb hW_reg hW_min isOpen_ball
        (fun x hx => (hbr_data x hx).1) hW_eq (mem_ball_self hR_pos)
      rw [logarithmicGraphBranch_center] at h1
      exact h1.trans (pstar_surface_orth_affine_curvature_scale g smoothY isometric regular minimal
        T mg.orthogonal b₀ (Ψ ζ))
    rw [hscale_eq, hR_eq] at hcurv_v
    refine hcurv_v.trans ?_
    unfold pstarUTSConst
    have hpf := utsPairFactor_pos
    have hexp := Real.exp_pos ζ.re
    have hprod_nn : 0 ≤ utsPairFactor * ε * W_wt * Real.exp ζ.re := by positivity
    rw [div_le_div_iff₀ (by positivity) hexp]
    have h1 : 256 * (2 * utsPairFactor * ε * W_wt) * Real.exp ζ.re =
        512 * (utsPairFactor * ε * W_wt * Real.exp ζ.re) := by ring
    have h2 : 4096 * utsPairFactor * ε * W_wt * (Real.exp ζ.re / 2) =
        2048 * (utsPairFactor * ε * W_wt * Real.exp ζ.re) := by ring
    dsimp [W_wt] at h1 h2 hprod_nn ⊢
    linarith only [h1, h2, hprod_nn]
  · -- Part 2: UTS separation decay at `ζ.im = θ_mid - π` by MVT on `u(ζ + s I) - ⟪V₀, exp(ζ + s I)⟫`.
    intro ζ hζ1 hζ2 hζim
    let φ : ℝ → ℝ := fun s => u (ζ + (s : ℂ) * I) - ⟪V₀, Complex.exp (ζ + (s : ℂ) * I)⟫
    have hmem_seg : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        (ζ + (s : ℂ) * I).re = ζ.re ∧
        |(ζ + (s : ℂ) * I).im - θ_mid| ≤ Real.pi ∧
        ζ + (s : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      intro s hs
      have hre : (ζ + (s : ℂ) * I).re = ζ.re := by simp
      have him : (ζ + (s : ℂ) * I).im = θ_mid - Real.pi + s := by simp [hζim]
      have habs : |(ζ + (s : ℂ) * I).im - θ_mid| ≤ Real.pi := by
        rw [him, abs_le]; constructor <;> linarith only [hs.1, hs.2]
      refine ⟨hre, habs, hR_sub _ (by linarith only [hre, hζ1]) (by linarith only [hre, hζ2])
        (habs.trans (by linarith only [hpi]))⟩
    have hdφ : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        HasDerivAt φ ⟪utsMgSlope u (ζ + (s : ℂ) * I) - V₀, I * Complex.exp (ζ + (s : ℂ) * I)⟫ s := by
      intro s hs
      set w : ℂ := ζ + (s : ℂ) * I
      have hw_deriv : HasDerivAt (fun t : ℝ => ζ + (t : ℂ) * I) I s := by
        simpa using (((hasDerivAt_id s).ofReal_comp).mul_const I).const_add ζ
      have hu_d : HasDerivAt (fun t : ℝ => u (ζ + (t : ℂ) * I)) (fderiv ℝ u w I) s :=
        ((mg.smooth w (hmem_seg s hs).2.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hw_deriv
      have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (ζ + (t : ℂ) * I)) (I * Complex.exp w) s :=
        ((Complex.hasDerivAt_exp w).comp s hw_deriv).congr_deriv (mul_comm _ _)
      have hinn_d : HasDerivAt (fun t : ℝ => ⟪V₀, Complex.exp (ζ + (t : ℂ) * I)⟫)
          ⟪V₀, I * Complex.exp w⟫ s := by
        have h := (hasDerivAt_const s V₀).inner (𝕜 := ℝ) hexp_d
        rwa [inner_zero_left, add_zero] at h
      have hgrad_id : fderiv ℝ u w I = ⟪utsMgSlope u w, I * Complex.exp w⟫ := by
        have hre_inner : ∀ a b : ℂ, ⟪a, b⟫ = (a * starRingEnd ℂ b).re := fun a b => by
          simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        rw [hre_inner, map_mul, Complex.conj_I, utsMgSlope]
        have hcancel : starRingEnd ℂ (Complex.exp (-w)) * starRingEnd ℂ (Complex.exp w) = 1 := by
          rw [← map_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, map_one]
        have heq : starRingEnd ℂ (Complex.exp (-w)) * utsMgGrad u w * (-I * starRingEnd ℂ (Complex.exp w)) =
            -I * utsMgGrad u w := by
          calc starRingEnd ℂ (Complex.exp (-w)) * utsMgGrad u w * (-I * starRingEnd ℂ (Complex.exp w))
              = -I * (starRingEnd ℂ (Complex.exp (-w)) * starRingEnd ℂ (Complex.exp w)) * utsMgGrad u w := by ring
            _ = -I * utsMgGrad u w := by rw [hcancel, mul_one]
        rw [heq]; simp [utsMgGrad]
      exact (hu_d.sub hinn_d).congr_deriv (by rw [hgrad_id, inner_sub_left])
    set B : ℝ := utsPairFactor * ε *
      (Real.sqrt (Real.exp ζ.re / R₂) + Real.sqrt (R₀ / Real.exp ζ.re)) * Real.exp ζ.re
    have hbd : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ‖deriv φ s‖ ≤ B := by
      intro s hs
      rw [(hdφ s hs).deriv, Real.norm_eq_abs]
      have hm := hmem_seg s hs
      have hS := hS_0 (ζ + (s : ℂ) * I) (by rw [hm.1]; exact hζ1) (by rw [hm.1]; exact hζ2) hm.2.1
      have hnnH : 0 ≤ utsMgHess u (ζ + (s : ℂ) * I) := norm_nonneg _
      have hdiff_le : ‖utsMgSlope u (ζ + (s : ℂ) * I) - V₀‖ ≤
          utsPairFactor * ε * (Real.sqrt (Real.exp ζ.re / R₂) + Real.sqrt (R₀ / Real.exp ζ.re)) := by
        rw [hm.1] at hS; linarith only [hS, hnnH]
      have hnorm_e : ‖I * Complex.exp (ζ + (s : ℂ) * I)‖ = Real.exp ζ.re := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, hm.1]
      calc |⟪utsMgSlope u (ζ + (s : ℂ) * I) - V₀, I * Complex.exp (ζ + (s : ℂ) * I)⟫|
          ≤ ‖utsMgSlope u (ζ + (s : ℂ) * I) - V₀‖ * ‖I * Complex.exp (ζ + (s : ℂ) * I)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ B := by rw [hnorm_e]; exact mul_le_mul_of_nonneg_right hdiff_le (Real.exp_pos _).le
    have hmvt := (convex_Icc (0 : ℝ) (2 * Real.pi)).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hdφ s hs).differentiableAt) hbd
      (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity))
    have hper : φ (2 * Real.pi) - φ 0 = sublinearSepSeparation u ζ := by
      dsimp [φ, sublinearSepSeparation]
      have hstep : ζ + ((2 * Real.pi : ℝ) : ℂ) * I = ζ + logarithmicGraphStep := by
        simp [logarithmicGraphStep]
      have hexp_per : Complex.exp (ζ + logarithmicGraphStep) = Complex.exp ζ := by
        rw [Complex.exp_add, logarithmicGraphStep, Complex.exp_two_pi_mul_I, mul_one]
      rw [hstep, hexp_per]; simp
    rw [hper, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg (by positivity)] at hmvt
    exact hmvt.trans_eq (by dsimp [B]; ring)

end PStarSurfaceUTS
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_orth_affine_curvature_scale
#print axioms TwoAxisHelicoid.pstar_multigraph_constant_sep_sign
#print axioms TwoAxisHelicoid.pstar_surface_uts_curvature_and_sep
