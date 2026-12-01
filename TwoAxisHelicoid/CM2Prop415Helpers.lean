import TwoAxisHelicoid.CM2Cor213SheetUniq
import TwoAxisHelicoid.CM2Cor213IntrinsicSheet
import TwoAxisHelicoid.CM2Cor213LocalSheets
import TwoAxisHelicoid.CM2Cor213SheetPropagation
import TwoAxisHelicoid.CM2Cor213RadialLift
import TwoAxisHelicoid.AlmostFlatSubsectorStrip

/-!
# CM II Proposition 4.15 helpers: multigraph distance, consecutive-sheet non-intersection, and `½`-stability

Provides the four modular building blocks for `CM2Prop415Main`:
* `cm2_multigraph_intrinsic_dist_le`: intrinsic distance bound inside `almostFlatLogRegion`.
* `cm2_multigraph_consecutive_sheets_not_on`: consecutive sheets `Ψ w`, `Ψ (w + 2πi)` of an
  injective `AlmostFlatMultigraph` (`ε = 1/10`) cannot lie on the same curvature-scale sheet.
* `cm2_same_surface_disj_of_not_on`: clopen sheet-inclusion discharge of `hdisjOfNotOn` on a
  single embedded surface `M₁ = M₂ = M`.
* `cm2_prop415_half_stable_ball`: radial Harnack lift + conformal disk normal-graph `½`-stability
  on `B_{R_stab}(p)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Prop415Helpers

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Helper 1: Calculus of `logarithmicGraph` and intrinsic distance in `almostFlatLogRegion` -/

private theorem cm2_isOpen_almostFlatLogRegion (ρ₁ ρ₂ α : ℝ) (N : ℕ) :
    IsOpen (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  unfold almostFlatLogRegion
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private theorem cm2_fderiv_logarithmicGraph {u : ℂ → ℝ} {w : ℂ}
    (hsm : ContDiffAt ℝ ∞ u w) (v : ℂ) :
    fderiv ℝ (logarithmicGraph u) w v =
      ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v] := by
  have hdu : HasFDerivAt u (fderiv ℝ u w) w := (hsm.differentiableAt (by simp)).hasFDerivAt
  have hdexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ) w :=
    (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
  have hdre : HasFDerivAt (fun z => (Complex.exp z).re)
      (Complex.reCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ)) w :=
    Complex.reCLM.hasFDerivAt.comp w hdexp
  have hdim : HasFDerivAt (fun z => (Complex.exp z).im)
      (Complex.imCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ)) w :=
    Complex.imCLM.hasFDerivAt.comp w hdexp
  let L : Fin 3 → (ℂ →L[ℝ] ℝ) := fun j =>
    match j with
    | 0 => Complex.reCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ)
    | 1 => Complex.imCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ)
    | 2 => fderiv ℝ u w
  have hpi : HasFDerivAt (logarithmicGraph u) (ContinuousLinearMap.pi L) w := by
    rw [hasFDerivAt_pi]
    intro j
    fin_cases j
    · exact hdre
    · exact hdim
    · exact hdu
  rw [hpi.fderiv]
  ext j
  fin_cases j
  · simp [L, mul_comm]
  · simp [L, mul_comm]
  · simp [L]

private theorem cm2_contDiffAt_logarithmicGraph {u : ℂ → ℝ} {w : ℂ}
    (hsm : ContDiffAt ℝ ∞ u w) :
    ContDiffAt ℝ ∞ (logarithmicGraph u) w := by
  have hexpR : ContDiff ℝ ∞ Complex.exp := (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  rw [contDiffAt_pi]
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.contDiffAt.comp w hexpR.contDiffAt
  · exact Complex.imCLM.contDiff.contDiffAt.comp w hexpR.contDiffAt
  · exact hsm

private theorem cm2_toEuclidean_cartesian (x : SurfaceEuclideanSpace) :
    coordinateToEuclidean (surfaceCartesianEquiv x) = x :=
  surfaceCartesianEquiv.symm_apply_apply x

private theorem cm2_convex_lt_left {a x y t : ℝ} (hx : a < x) (hy : a < y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : a < (1 - t) * x + t * y := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · linarith only [hx]
  · nlinarith only [hx, hy, hpos, ht1]

private theorem cm2_convex_lt_right {b x y t : ℝ} (hx : x < b) (hy : y < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) * x + t * y < b := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · linarith only [hx]
  · nlinarith only [hx, hy, hpos, ht1]

private theorem cm2_orth_norm_symm (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T.symm v)‖ = ‖coordinateToEuclidean v‖ := by
  have hsq : ‖coordinateToEuclidean (T.symm v)‖ ^ 2 = ‖coordinateToEuclidean v‖ ^ 2 := by
    have h1 : ⟪coordinateToEuclidean (T.symm v), coordinateToEuclidean (T.symm v)⟫ =
        ‖coordinateToEuclidean (T.symm v)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h2 : ⟪coordinateToEuclidean v, coordinateToEuclidean v⟫ =
        ‖coordinateToEuclidean v‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [← h1, ← h2, coordinateToEuclidean_apply, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, star_trivial]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (horth (T.symm v) (T.symm v)).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Intrinsic distance between any two points of an `AlmostFlatMultigraph` (`ε = 1/10`) over
`D_{ω₁ Rbar} \ D_{Rbar}`. -/
theorem cm2_multigraph_intrinsic_dist_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {Rbar ω₁ α : ℝ} {N : ℕ} (hRbar : 0 < Rbar) (hω₁ : 1 < ω₁)
    (graph : AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N (1 / 10))
    {w₀ w₁ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N)
    (hw₁ : w₁ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N) :
    riemannianEDistOf g (Ψ w₀) (Ψ w₁) ≤
      ENNReal.ofReal (2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * (ω₁ * Rbar)) := by
  let R := almostFlatLogRegion Rbar (ω₁ * Rbar) α N
  have hRopen : IsOpen R := cm2_isOpen_almostFlatLogRegion Rbar (ω₁ * Rbar) α N
  let seg : ℝ → ℂ := fun t => w₀ + t • (w₁ - w₀)
  let γ : ℝ → M := fun t => Ψ (seg t)
  have hsegIn : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ R := fun t ht => by
    have hre : (seg t).re = (1 - t) * w₀.re + t * w₁.re := by simp [seg, Complex.real_smul]; ring
    have him : (seg t).im = (1 - t) * w₀.im + t * w₁.im := by simp [seg, Complex.real_smul]; ring
    exact ⟨by rw [hre]; exact cm2_convex_lt_left hw₀.1 hw₁.1 ht.1 ht.2,
      by rw [hre]; exact cm2_convex_lt_right hw₀.2.1 hw₁.2.1 ht.1 ht.2,
      by rw [him]; exact cm2_convex_lt_left hw₀.2.2.1 hw₁.2.2.1 ht.1 ht.2,
      by rw [him]; exact cm2_convex_lt_right hw₀.2.2.2 hw₁.2.2.2 ht.1 ht.2⟩
  have hsegCont : Continuous seg :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsegFDeriv : ∀ t,
      HasFDerivAt seg ((ContinuousLinearMap.id ℝ ℝ).smulRight (w₁ - w₀)) t := fun t =>
    ((hasFDerivAt_id t).smul_const (w₁ - w₀)).const_add w₀
  have hsegSmooth : ContDiff ℝ ∞ seg :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hYsegEq : ∀ t ∈ Icc (0 : ℝ) 1,
      (Y ∘ γ) =ᶠ[𝓝 t] (fun s => T.symm (logarithmicGraph u (seg s))) := fun t ht => by
    filter_upwards [(hsegCont.continuousAt).eventually (hRopen.mem_nhds (hsegIn t ht))] with s hs
    change Y (Ψ (seg s)) = T.symm (logarithmicGraph u (seg s))
    rw [← graph.graph (seg s) hs, ContinuousLinearEquiv.symm_apply_apply]
  have hYsegSmooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Y ∘ γ) t := fun t ht =>
    (T.symm.contDiff.contDiffAt.comp _
      ((cm2_contDiffAt_logarithmicGraph (graph.smooth (seg t) (hsegIn t ht))).comp t
        hsegSmooth.contDiffAt)).congr_of_eventuallyEq (hYsegEq t ht)
  have hγSmoothAt : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t := fun t ht => by
    have hcont : ContinuousAt γ t :=
      embedded.isInducing.continuousAt_iff.mpr (hYsegSmooth t ht).continuousAt
    have hchart : ContDiffAt ℝ ∞ (chartAt ℂ (γ t) ∘ γ) t :=
      embedded_surface_parameter_chart_smooth embedded (regular (γ t))
        (mem_chart_source ℂ (γ t)) (hYsegSmooth t ht)
    rw [contMDiffAt_iff]
    exact ⟨hcont, by simpa only [mfld_simps] using hchart.contDiffWithinAt⟩
  have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := fun t ht =>
    ((hγSmoothAt t ht).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffWithinAt
  have hnormDiff : ‖w₁ - w₀‖ ≤ ω₁ + 2 * Real.pi * (N : ℝ) := by
    have hre_le : |(w₁ - w₀).re| ≤ ω₁ := by
      have hlog : Real.log (ω₁ * Rbar) - Real.log Rbar = Real.log ω₁ := by
        rw [Real.log_mul (by linarith) hRbar.ne']; ring
      have hlogLe : Real.log ω₁ ≤ ω₁ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      rw [abs_le]
      simp only [Complex.sub_re]
      constructor <;> linarith only [hw₀.1, hw₀.2.1, hw₁.1, hw₁.2.1, hlog, hlogLe]
    have him_le : |(w₁ - w₀).im| ≤ 2 * Real.pi * (N : ℝ) := by
      rw [abs_le]
      simp only [Complex.sub_im]
      constructor <;> linarith only [hw₀.2.2.1, hw₀.2.2.2, hw₁.2.2.1, hw₁.2.2.2]
    have h1 := Complex.norm_le_abs_re_add_abs_im (w₁ - w₀)
    linarith only [h1, hre_le, him_le]
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianCurveSpeed g γ t ≤ 2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * (ω₁ * Rbar) := by
    intro t ht
    have physical : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
      coordinateToEuclidean.contDiff.contMDiff.comp smoothY
    have hchain := mfderiv_comp t (physical.mdifferentiable (by simp) (γ t))
      ((hγSmoothAt t ht).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    have hval : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)) :=
      congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
    unfold riemannianCurveSpeed
    rw [← isometric (γ t)]
    have hinner :
        @inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t))) =
          ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1‖ ^ 2 := by
      rw [← hval, real_inner_self_eq_norm_sq]
    change Real.sqrt
      (@inner ℝ SurfaceEuclideanSpace _
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))) ≤ _
    rw [hinner, Real.sqrt_sq (norm_nonneg _)]
    have hdY : fderiv ℝ (Y ∘ γ) t 1 = T.symm (fderiv ℝ (logarithmicGraph u) (seg t) (w₁ - w₀)) := by
      have hlogDiff : DifferentiableAt ℝ (logarithmicGraph u) (seg t) :=
        (cm2_contDiffAt_logarithmicGraph (graph.smooth (seg t) (hsegIn t ht))).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun s => T.symm (logarithmicGraph u (seg s)))
          ((T.symm.toContinuousLinearMap.comp (fderiv ℝ (logarithmicGraph u) (seg t))).comp
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (w₁ - w₀))) t :=
        (T.symm.hasFDerivAt.comp (seg t) hlogDiff.hasFDerivAt).comp t (hsegFDeriv t)
      have heq : fderiv ℝ (Y ∘ γ) t = fderiv ℝ (fun s => T.symm (logarithmicGraph u (seg s))) t :=
        (hYsegEq t ht).fderiv_eq
      rw [heq, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul, ContinuousLinearEquiv.coe_coe]
    have hfdX : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 =
        coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (seg t) (w₁ - w₀))) := by
      have hc := coordinateToEuclidean.hasFDerivAt.comp t
        ((hYsegSmooth t ht).differentiableAt (by simp)).hasFDerivAt
      rw [show (coordinateToEuclidean ∘ Y) ∘ γ = coordinateToEuclidean ∘ (Y ∘ γ) from rfl,
        hc.fderiv, ContinuousLinearMap.comp_apply, hdY]
    rw [hfdX, cm2_orth_norm_symm T graph.orthogonal,
      cm2_fderiv_logarithmicGraph (graph.smooth (seg t) (hsegIn t ht)) (w₁ - w₀)]
    set w := seg t
    set v := w₁ - w₀
    have hsq : ‖coordinateToEuclidean ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v]‖ ^ 2 ≤
        (2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * (ω₁ * Rbar)) ^ 2 := by
      have h1 : ⟪coordinateToEuclidean ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v],
          coordinateToEuclidean ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v]⟫ =
          ‖coordinateToEuclidean ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v]‖ ^ 2 :=
        real_inner_self_eq_norm_sq _
      rw [← h1, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcomplexSq : (Complex.exp w * v).re * (Complex.exp w * v).re +
          (Complex.exp w * v).im * (Complex.exp w * v).im = Real.exp (2 * w.re) * ‖v‖ ^ 2 := by
        have hns := Complex.normSq_apply (Complex.exp w * v)
        have hnm : Complex.normSq (Complex.exp w * v) = ‖Complex.exp w * v‖ ^ 2 := Complex.normSq_eq_norm_sq _
        rw [norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul] at hnm
        push_cast at hnm
        linarith only [hns, hnm]
      have hlinV : fderiv ℝ u w v = v.re * fderiv ℝ u w 1 + v.im * fderiv ℝ u w I := by
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hcsU : (fderiv ℝ u w v) ^ 2 ≤
          ‖v‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
        have hvn : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hlinV, hvn]
        nlinarith only [sq_nonneg (v.re * fderiv ℝ u w I - v.im * fderiv ℝ u w 1)]
      have hgrad := graph.gradient w (hsegIn t ht)
      have hexpLe : Real.exp w.re ≤ ω₁ * Rbar := by
        have := (Real.exp_lt_exp.mpr (hsegIn t ht).2.1).le
        rwa [Real.exp_log (by positivity)] at this
      have hexp2Le : Real.exp (2 * w.re) ≤ (ω₁ * Rbar) ^ 2 := by
        rw [show 2 * w.re = (2 : ℕ) * w.re by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexpLe 2
      have hsum : Real.exp (2 * w.re) * ‖v‖ ^ 2 + fderiv ℝ u w v * fderiv ℝ u w v ≤
          2 * (ω₁ * Rbar) ^ 2 * ‖v‖ ^ 2 := by
        have h2 : fderiv ℝ u w v ^ 2 ≤ ‖v‖ ^ 2 * ((1 / 10 : ℝ) ^ 2 * Real.exp (2 * w.re)) :=
          hcsU.trans (mul_le_mul_of_nonneg_left hgrad (sq_nonneg _))
        have h3 := mul_le_mul_of_nonneg_right hexp2Le (sq_nonneg ‖v‖)
        nlinarith only [h2, h3, Real.exp_pos (2 * w.re), sq_nonneg ‖v‖]
      have hvsq : ‖v‖ ^ 2 ≤ (ω₁ + 2 * Real.pi * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnormDiff 2
      have h4 := mul_le_mul_of_nonneg_left hvsq (sq_nonneg (ω₁ * Rbar))
      nlinarith only [hcomplexSq, hsum, h4, sq_nonneg (ω₁ * Rbar), sq_nonneg (ω₁ + 2 * Real.pi * (N : ℝ))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let Cnn : ℝ≥0 := ⟨2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * (ω₁ * Rbar), by positivity⟩
  have hlen := riemannianCurveELength_le g (C := Cnn) (γ := γ) (a := 0) (b := 1) hspeed
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at hlen
  let cm2Prop415Riem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hstart : γ 0 = Ψ w₀ := by simp [γ, seg]
  have hfinish : γ 1 = Ψ w₁ := by simp [γ, seg]
  have hdist := riemannianEDist_le_pathELength hγC1 hstart hfinish zero_le_one
  rw [← riemannianCurveELength_eq_pathELength] at hdist
  refine hdist.trans (hlen.trans ?_)
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
  exact le_rfl

/-! ### Helper 2: Consecutive sheets cannot lie on the same curvature-scale sheet -/

theorem cm2_multigraph_consecutive_sheets_not_on
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {N_vec : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ∀ q, ‖N_vec q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N_vec q⟫ = 0)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {Rbar ω₁ α : ℝ} {N : ℕ}
    (graph : AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N (1 / 10))
    (hinj : InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N)
    (hw' : w + 2 * Real.pi * I ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * r ≤ 1)
    (G : UniformTangentGraph Y N_vec (Ψ w) B r) :
    ∀ a ∈ ball (0 : normalReferencePlane (N_vec (Ψ w))) r,
      Y (G.parameter a) ≠ Y (Ψ (w + 2 * Real.pi * I)) := by
  let R := almostFlatLogRegion Rbar (ω₁ * Rbar) α N
  have hRopen : IsOpen R := cm2_isOpen_almostFlatLogRegion Rbar (ω₁ * Rbar) α N
  let q := Ψ w
  let q' := Ψ (w + 2 * Real.pi * I)
  have hYΨeq : (Y ∘ Ψ) =ᶠ[𝓝 w] (T.symm ∘ logarithmicGraph u) := by
    filter_upwards [hRopen.mem_nhds hw] with z hz
    change Y (Ψ z) = T.symm (logarithmicGraph u z)
    rw [← graph.graph z hz, ContinuousLinearEquiv.symm_apply_apply]
  have hYΨsm : ContDiffAt ℝ ∞ (Y ∘ Ψ) w :=
    (T.symm.contDiff.contDiffAt.comp _ (cm2_contDiffAt_logarithmicGraph (graph.smooth w hw))).congr_of_eventuallyEq hYΨeq
  let e := chartAt ℂ q
  have hsrc : q ∈ e.source := mem_chart_source ℂ q
  have hψsm : ContDiffAt ℝ ∞ (e ∘ Ψ) w :=
    embedded_surface_parameter_chart_smooth embedded (regular q) hsrc hYΨsm
  have hΨcont : ContinuousAt Ψ w := embedded.isInducing.continuousAt_iff.mpr hYΨsm.continuousAt
  have hfac : (Y ∘ Ψ) =ᶠ[𝓝 w] (Y ∘ e.symm) ∘ (e ∘ Ψ) := by
    filter_upwards [hΨcont.eventually (e.open_source.mem_nhds hsrc)] with z hz
    change Y (Ψ z) = Y (e.symm (e (Ψ z)))
    rw [e.left_inv hz]
  let nT : Fin 3 → ℝ := T (surfaceCartesianEquiv (N_vec q))
  have hnT_unit : nT ⬝ᵥ nT = 1 := by
    dsimp only [nT]
    rw [graph.orthogonal]
    have h1 : ⟪coordinateToEuclidean (surfaceCartesianEquiv (N_vec q)),
        coordinateToEuclidean (surfaceCartesianEquiv (N_vec q))⟫ =
        ‖coordinateToEuclidean (surfaceCartesianEquiv (N_vec q))‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [cm2_toEuclidean_cartesian, unit q, one_pow] at h1
    have h2 : ⟪coordinateToEuclidean (surfaceCartesianEquiv (N_vec q)),
        coordinateToEuclidean (surfaceCartesianEquiv (N_vec q))⟫ =
        surfaceCartesianEquiv (N_vec q) ⬝ᵥ surfaceCartesianEquiv (N_vec q) := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    rw [cm2_toEuclidean_cartesian] at h2
    linarith only [h1, h2]
  have horthLog : ∀ v : ℂ, fderiv ℝ (logarithmicGraph u) w v ⬝ᵥ nT = 0 := fun v => by
    have hdZ := ((regular q (e q) (e.map_source hsrc)).1.differentiableAt (by simp)).hasFDerivAt
    have hdψ := (hψsm.differentiableAt (by simp)).hasFDerivAt
    have hd1 := (hdZ.comp w hdψ).congr_of_eventuallyEq hfac
    have hperpV : ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ Ψ) w v), N_vec q⟫ = 0 := by
      rw [hd1.fderiv, ContinuousLinearMap.comp_apply]
      exact perpendicular q (fderiv ℝ (e ∘ Ψ) w v)
    have hdot0 : fderiv ℝ (Y ∘ Ψ) w v ⬝ᵥ surfaceCartesianEquiv (N_vec q) = 0 := by
      have h1 : ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ Ψ) w v), N_vec q⟫ =
          fderiv ℝ (Y ∘ Ψ) w v ⬝ᵥ surfaceCartesianEquiv (N_vec q) := by
        conv_lhs => rw [← cm2_toEuclidean_cartesian (N_vec q)]
        rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      linarith only [hperpV, h1]
    have hTfd : T (fderiv ℝ (Y ∘ Ψ) w v) = fderiv ℝ (logarithmicGraph u) w v := by
      have hlogDiff : DifferentiableAt ℝ (logarithmicGraph u) w :=
        (cm2_contDiffAt_logarithmicGraph (graph.smooth w hw)).differentiableAt (by simp)
      have h2 := (T.symm.hasFDerivAt.comp w hlogDiff.hasFDerivAt).congr_of_eventuallyEq hYΨeq
      rw [h2.fderiv, ContinuousLinearMap.comp_apply]
      exact T.apply_symm_apply _
    rw [← hTfd]
    dsimp only [nT]
    rw [graph.orthogonal]
    exact hdot0
  have horth1 := horthLog 1
  have horthI := horthLog I
  rw [cm2_fderiv_logarithmicGraph (graph.smooth w hw) 1, mul_one] at horth1
  rw [cm2_fderiv_logarithmicGraph (graph.smooth w hw) I] at horthI
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, add_zero] at horth1 horthI
  have hexpSq : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp (2 * w.re) := by
    have hns := Complex.normSq_apply (Complex.exp w)
    have hnm : Complex.normSq (Complex.exp w) = ‖Complex.exp w‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [Complex.norm_exp, ← Real.exp_nat_mul] at hnm
    push_cast at hnm
    linarith only [hns, hnm]
  have hgrad := graph.gradient w hw
  have hrot : Real.exp (2 * w.re) * (nT 0 ^ 2 + nT 1 ^ 2) =
      nT 2 ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
    have h1 : (Complex.exp w).re * nT 0 + (Complex.exp w).im * nT 1 = -(fderiv ℝ u w 1 * nT 2) := by
      linarith only [horth1]
    have h2 : (-(Complex.exp w).im) * nT 0 + (Complex.exp w).re * nT 1 = -(fderiv ℝ u w I * nT 2) := by
      linarith only [horthI]
    have hsq := congrArg₂ (· + ·) (congrArg (· ^ 2) h1) (congrArg (· ^ 2) h2)
    have hL : ((Complex.exp w).re * nT 0 + (Complex.exp w).im * nT 1) ^ 2 +
        ((-(Complex.exp w).im) * nT 0 + (Complex.exp w).re * nT 1) ^ 2 =
        ((Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2) * (nT 0 ^ 2 + nT 1 ^ 2) := by ring
    have hR : (-(fderiv ℝ u w 1 * nT 2)) ^ 2 + (-(fderiv ℝ u w I * nT 2)) ^ 2 =
        nT 2 ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by ring
    rw [hL, hexpSq, hR] at hsq
    exact hsq
  have hnT01 : nT 0 ^ 2 + nT 1 ^ 2 ≤ (1 / 100) * nT 2 ^ 2 := by
    have hmul : Real.exp (2 * w.re) * (nT 0 ^ 2 + nT 1 ^ 2) ≤
        Real.exp (2 * w.re) * ((1 / 100) * nT 2 ^ 2) := by
      rw [hrot]
      have := mul_le_mul_of_nonneg_left hgrad (sq_nonneg (nT 2))
      nlinarith only [this]
    exact le_of_mul_le_mul_left hmul (Real.exp_pos (2 * w.re))
  have hnT_sum : nT 0 ^ 2 + nT 1 ^ 2 + nT 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hnT_unit
    nlinarith only [hnT_unit]
  have hnT2_sq : 9 / 10 ≤ nT 2 ^ 2 := by linarith only [hnT01, hnT_sum]
  have hnT2_abs : 9 / 10 ≤ |nT 2| := by
    have h1 : (9 / 10 : ℝ) ^ 2 ≤ |nT 2| ^ 2 := by rw [sq_abs]; linarith only [hnT2_sq]
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp h1
  let e3 : Fin 3 → ℝ := ![0, 0, 1]
  let n_vert : SurfaceEuclideanSpace := coordinateToEuclidean (T.symm e3)
  have hunitN : ‖n_vert‖ = 1 := by
    dsimp only [n_vert]
    rw [cm2_orth_norm_symm T graph.orthogonal]
    have h1 : ⟪coordinateToEuclidean e3, coordinateToEuclidean e3⟫ = ‖coordinateToEuclidean e3‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    have h2 : ⟪coordinateToEuclidean e3, coordinateToEuclidean e3⟫ = 1 := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp [dotProduct, Fin.sum_univ_three, e3]
    have hsq : ‖coordinateToEuclidean e3‖ ^ 2 = 1 ^ 2 := by linarith only [h1, h2]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hinnerN : ⟪n_vert, N_vec q⟫ = nT 2 := by
    dsimp only [n_vert, nT]
    conv_lhs => rw [← cm2_toEuclidean_cartesian (N_vec q)]
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rw [← graph.orthogonal (T.symm e3) (surfaceCartesianEquiv (N_vec q)),
      ContinuousLinearEquiv.apply_symm_apply]
    simp [dotProduct, Fin.sum_univ_three, e3]
  let σ : ℝ := if 0 ≤ nT 2 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσinner : σ * nT 2 = |nT 2| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hnear : ‖n_vert - σ • N_vec q‖ ≤ 1 / 2 := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hsq : ‖n_vert - σ • N_vec q‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hunitN, unit q, Real.norm_eq_abs,
        mul_one, sq_abs, hσ2, hinnerN, hσinner]
      linarith only [hnT2_abs]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  intro a ha heqY
  have hdiffY : coordinateToEuclidean (Y q') =
      coordinateToEuclidean (Y q) + (u (w + 2 * Real.pi * I) - u w) • n_vert := by
    have hTdiff : T (Y q' - Y q) = (u (w + 2 * Real.pi * I) - u w) • e3 := by
      rw [map_sub, graph.graph _ hw', graph.graph _ hw]
      have hexpPer : Complex.exp (w + 2 * Real.pi * I) = Complex.exp w :=
        logarithmicGraph_horizontal_period w
      ext j
      fin_cases j <;> simp [logarithmicGraph, e3, hexpPer]
    have hYsub : Y q' - Y q = (u (w + 2 * Real.pi * I) - u w) • T.symm e3 := by
      have := congrArg T.symm hTdiff
      simpa only [ContinuousLinearEquiv.symm_apply_apply, map_smul] using this
    have hXsub : coordinateToEuclidean (Y q') - coordinateToEuclidean (Y q) =
        (u (w + 2 * Real.pi * I) - u w) • n_vert := by
      rw [← map_sub, hYsub, map_smul]
    exact eq_add_of_sub_eq' hXsub
  have h0ball : (0 : normalReferencePlane (N_vec q)) ∈ ball 0 r := by
    rw [mem_ball_zero_iff, norm_zero]; exact hr
  have h1 : coordinateToEuclidean (Y (G.parameter 0)) =
      coordinateToEuclidean (Y q) + (0 : ℝ) • n_vert := by
    rw [G.center, zero_smul, add_zero]
  have h2 : coordinateToEuclidean (Y (G.parameter a)) =
      coordinateToEuclidean (Y q) + (u (w + 2 * Real.pi * I) - u w) • n_vert := by
    rw [heqY, hdiffY]
  have htEq := (cm2_uniformTangentGraph_normal_line_unique G embedded regular perpendicular
    (unit q) hB hsmall hunitN hσ hnear h0ball ha h1 h2).1
  have huEq : u (w + 2 * Real.pi * I) = u w := by linarith only [htEq]
  have hYqEq : Y q' = Y q := by
    have hX := hdiffY
    rw [huEq, sub_self, zero_smul, add_zero] at hX
    have := congrArg surfaceCartesianEquiv hX
    rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this
  have hΨeq : q' = q := embedded.injective hYqEq
  have hwEq : w + 2 * Real.pi * I = w := hinj hw' hw hΨeq
  have hpi0 : (2 * Real.pi : ℂ) * I = 0 := by
    have := sub_eq_zero.mpr hwEq
    simpa only [add_sub_cancel_left] using this
  have him := congrArg Complex.im hpi0
  simp at him

/-! ### Helper 3: Same-surface `hdisjOfNotOn` and `½`-stability on `B_{R_stab}(p)` -/

theorem cm2_same_surface_disj_of_not_on
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N_vec : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ∀ q, ‖N_vec q‖ = 1)
    {B r : ℝ} (hr : 0 < r)
    {q₁ q₂ : M} (G₁ : UniformTangentGraph Y N_vec q₁ B (5 * r))
    (G₂ : UniformTangentGraph Y N_vec q₂ B (5 * r))
    (hclose : ‖coordinateToEuclidean (Y q₂) - coordinateToEuclidean (Y q₁)‖ ≤ r / 2)
    (hnotOn : ∀ a ∈ ball (0 : normalReferencePlane (N_vec q₁)) (5 * r),
      Y (G₁.parameter a) ≠ Y q₂) :
    ∀ a ∈ ball (0 : normalReferencePlane (N_vec q₁)) (5 * r),
    ∀ b ∈ ball (0 : normalReferencePlane (N_vec q₂)) r,
      Y (G₁.parameter a) ≠ Y (G₂.parameter b) := by
  intro a ha b hb heq
  have hmeet : G₁.parameter a = (G₂.restrict (show r ≤ 5 * r by linarith)).parameter b :=
    embedded.injective heq
  have hsub := cm2_uniformTangentGraph_sheet_subset G₁ (G₂.restrict (show r ≤ 5 * r by linarith))
    embedded regular (unit q₁) hclose (by linarith) ⟨a, ha, b, hb, hmeet⟩
  have h0in : (0 : normalReferencePlane (N_vec q₂)) ∈ ball 0 r := by
    rw [mem_ball_zero_iff, norm_zero]; exact hr
  obtain ⟨a₀, ha₀, ha₀Eq⟩ := hsub 0 h0in
  have hq₂Eq : (G₂.restrict (show r ≤ 5 * r by linarith)).parameter 0 = q₂ := G₂.center
  rw [hq₂Eq] at ha₀Eq
  exact hnotOn a₀ ha₀ (congrArg Y ha₀Eq)

/-- Given `p, q₂ ∈ S` with close disjoint `(5 * r, r)`-sheets and radial Harnack lift over
`B_{R_stab}(p)`, proves `B_{R_stab}(p)` is `½`-stable. -/
theorem cm2_prop415_half_stable_ball
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N_vec : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ q : M, ∀ y ∈ (chartAt ℂ q).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ q).symm) y)
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N_vec) (unit : ∀ q, ‖N_vec q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N_vec q⟫ = 0)
    (p q₂ : M) {R_stab B r ρ₂ : ℝ} (hR : 0 < R_stab) (hB : 0 ≤ B) (hr : 0 < r)
    (hsmall : 200 * B * (5 * r) ≤ 1) (hρ₂ : 0 ≤ ρ₂)
    (compact : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (2 * R_stab)})
    (normal : IsNormalIntrinsicBall g p (2 * R_stab))
    (K : ℕ) (hKpos : 0 < K) (hstepK : R_stab / (K : ℝ) < r / 80)
    (hρMax : 120 * (cm2HarnackStepFactor ^ K * ρ₂) ≤ r)
    (hρTravel : (11 / 10) * (2 * (K : ℝ) * (cm2HarnackStepFactor ^ K * ρ₂)) ≤ r / 2)
    (hρMatched : cm2HarnackStepFactor ^ K * ρ₂ ≤ cm2MatchedSheetRho r (1 / 2))
    (S : Set M)
    (hS₁ : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R_stab → q ∈ S)
    (hS₂ : ∀ q, riemannianEDistOf g q₂ q < ENNReal.ofReal ((11 / 10) * R_stab + 2 * r) → q ∈ S)
    (hκS : ∀ q ∈ S, surfaceCurvatureScale Y q ≤ B)
    (G : ∀ q ∈ S, UniformTangentGraph Y N_vec q B (5 * r))
    (hpIn : p ∈ S) (hq₂In : q₂ ∈ S)
    (hclose : ‖coordinateToEuclidean (Y q₂) - coordinateToEuclidean (Y p)‖ ≤ ρ₂)
    (hdisj0 : ∀ a ∈ ball (0 : normalReferencePlane (N_vec p)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N_vec q₂)) r,
        Y ((G p hpIn).parameter a) ≠ Y ((G q₂ hq₂In).parameter b))
    {f : M → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compactf : HasCompactSupport f)
    (supportf : tsupport f ⊆ {q | riemannianEDistOf g p q < ENNReal.ofReal R_stab}) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f := by
  classical
  have : Nonempty M := ⟨p⟩
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain2 : ∀ z ∈ ball (0 : ℂ) (2 * R_stab), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  obtain ⟨L, hLCont, hLIn, _, hLClose, hLDisj⟩ :=
    cm2_radial_sheet_lift g g embedded embedded smoothY smoothY isometric isometric
      regular regular minimal minimal continuousN unit unit perpendicular perpendicular
      p q₂ hR hB hr hsmall hρ₂ domain2 K hKpos hstepK hρMax hρTravel S S hS₁ hS₂ G G
      (fun q₁' hq₁' q₂' hq₂' hcl hnot =>
        cm2_same_surface_disj_of_not_on embedded regular unit hr (G q₁' hq₁') (G q₂' hq₂') hcl hnot)
      hpIn hq₂In hclose hdisj0
  have hcompR : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal R_stab} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p hR.le)
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨X, hXdata, hinjX, honY, hcoverK⟩ := minimal_surface_conformal_disk_cover embedded regular
    minimal conformalAtlas hM hcompR
  have hXan : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X z := fun z hz =>
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hXdata z hz).1 j)
  let D : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  obtain ⟨Φ, hΦsrc, hYΦ, hisoΦ⟩ := cm2_conformal_disk_partialDiffeomorph g embedded smoothY
    isometric regular D honY (fun z hz => (hXan z hz).contDiffAt)
    (fun z hz => (hXdata z hz).2.2) hinjX
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (2 * R_stab), isOpen_ball⟩
  have hlocExp : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) Uexp :=
    (finite_exponential_metric_data g p isOpen_ball domain2 nonpos).2.2.2.2
  let Echart := injectiveLocalPartialChart Uexp hlocExp normal.injective
  let B_open : Set M := {q | riemannianEDistOf g p q < ENNReal.ofReal R_stab}
  have hBopenEq : B_open = framedExpMap g p '' ball (0 : ℂ) R_stab := by
    ext q; constructor
    · intro hq
      have hq2 : riemannianEDistOf g p q < ENNReal.ofReal (2 * R_stab) :=
        lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨z, hz2, rfl⟩ := normal.surjective q hq2
      refine ⟨z, mem_ball_zero_iff.mpr ?_, rfl⟩
      have hd : riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal R_stab := hq
      rw [normal.distance z hz2] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hd
    · rintro ⟨z, hz, rfl⟩
      have hz2 : z ∈ ball (0 : ℂ) (2 * R_stab) := ball_subset_ball (by linarith) hz
      show riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal R_stab
      rw [normal.distance z hz2]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (mem_ball_zero_iff.mp hz)
  have hBopen_isOpen : IsOpen B_open := by
    rw [hBopenEq, ← injectiveLocalPartialChart_coe Uexp hlocExp normal.injective]
    have hsub : ball (0 : ℂ) R_stab ⊆ Echart.source := by
      rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith)
    exact (Echart.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hsub).mpr isOpen_ball
  have hBopen_sub_tgt : B_open ⊆ Φ.target := by
    intro q hq
    obtain ⟨w, hw, hwY⟩ := hcoverK q (le_of_lt (show riemannianEDistOf g p q < ENNReal.ofReal R_stab from hq))
    have hΦw : Φ w = q := embedded.injective ((hYΦ w hw).trans hwY)
    rw [← hΦw]
    exact Φ.map_source (by rw [hΦsrc]; exact hw)
  have hBopen_conn : IsPreconnected B_open := by
    rw [hBopenEq]
    have hcont : ContinuousOn (framedExpMap g p) (ball (0 : ℂ) R_stab) := fun z hz =>
      (contMDiffAt_framedExpMap g p (domain2 z (ball_subset_ball (by linarith) hz))).continuousAt.continuousWithinAt
    exact (convex_ball (0 : ℂ) R_stab).isPreconnected.image _ hcont
  let Ωset : Set ℂ := Φ.source ∩ Φ ⁻¹' B_open
  have hΩopen : IsOpen Ωset :=
    Φ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Φ.open_source hBopen_isOpen
  let Ω : TopologicalSpace.Opens ℂ := ⟨Ωset, hΩopen⟩
  have hΩsubD : (Ω : Set ℂ) ⊆ D := by rw [← hΦsrc]; exact inter_subset_left
  have hΩeqImg : Ωset = Φ.symm '' B_open := by
    ext z; constructor
    · rintro ⟨hzs, hzB⟩; exact ⟨Φ z, hzB, Φ.left_inv hzs⟩
    · rintro ⟨q, hqB, rfl⟩
      have hqt := hBopen_sub_tgt hqB
      have hri : Φ (Φ.symm q) = q := Φ.right_inv hqt
      refine ⟨Φ.map_target hqt, ?_⟩
      change Φ (Φ.symm q) ∈ B_open
      rw [hri]; exact hqB
  have hΩconn : IsPreconnected (Ω : Set ℂ) := by
    change IsPreconnected Ωset
    rw [hΩeqImg]
    exact hBopen_conn.image _ (Φ.toOpenPartialHomeomorph.continuousOn_symm.mono hBopen_sub_tgt)
  have hΦimgΩ : Φ '' (Ω : Set ℂ) = B_open := by
    ext q; constructor
    · rintro ⟨z, ⟨_, hzB⟩, rfl⟩; exact hzB
    · intro hqB
      have hqt := hBopen_sub_tgt hqB
      have hri : Φ (Φ.symm q) = q := Φ.right_inv hqt
      refine ⟨Φ.symm q, ⟨Φ.map_target hqt, ?_⟩, hri⟩
      change Φ (Φ.symm q) ∈ B_open
      rw [hri]; exact hqB
  let matchMap : ℂ → M := fun z => L (Echart.symm (Φ z))
  have hEinvMem : ∀ z ∈ Ω, Echart.symm (Φ z) ∈ ball (0 : ℂ) R_stab ∧
      framedExpMap g p (Echart.symm (Φ z)) = Φ z := fun z hz => by
    have hBmem : Φ z ∈ B_open := hz.2
    rw [hBopenEq] at hBmem
    obtain ⟨w, hwR, hwEq⟩ := hBmem
    have hwSrc : w ∈ Echart.source := by
      rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith) hwR
    have hsymm : Echart.symm (Φ z) = w := by rw [← hwEq]; exact Echart.left_inv hwSrc
    rw [hsymm]
    exact ⟨hwR, hwEq⟩
  have hmatchCont : ContinuousOn matchMap Ω := by
    have hΦsubEtgt : Φ '' (Ω : Set ℂ) ⊆ Echart.target := by
      rw [hΦimgΩ, hBopenEq]
      rintro _ ⟨w, hwR, rfl⟩
      exact Echart.map_source (by rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith) hwR)
    have hEcomp : ContinuousOn (fun z => Echart.symm (Φ z)) Ω :=
      Echart.toOpenPartialHomeomorph.continuousOn_symm.comp
        (Φ.toOpenPartialHomeomorph.continuousOn.mono inter_subset_left) fun z hz =>
          hΦsubEtgt ⟨z, hz, rfl⟩
    exact hLCont.comp hEcomp fun z hz => (hEinvMem z hz).1
  have hΦinS : ∀ z ∈ Ω, Φ z ∈ S := fun z hz => hS₁ (Φ z) hz.2
  have hmatchInS : ∀ z ∈ Ω, matchMap z ∈ S := fun z hz => hLIn _ (hEinvMem z hz).1
  have hhalf := cm2_matched_sheet_normal_graph_delta_stable g embedded embedded smoothY isometric
    regular regular minimal minimal unit unit perpendicular perpendicular Ω hΩconn Φ
    inter_subset_left (fun z hz => hYΦ z (hΩsubD hz)) (fun z hz => hXan z (hΩsubD hz))
    (fun z hz => (hXdata z (hΩsubD hz)).2.1) (fun z hz => (hXdata z (hΩsubD hz)).2.2)
    (hinjX.mono hΩsubD) (fun z hz => hisoΦ z (hΩsubD hz)) hB hr (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith) (fun z hz => hκS (Φ z) (hΦinS z hz)) matchMap hmatchCont
    (fun z hz => (G (Φ z) (hΦinS z hz)).restrict (show r ≤ 5 * r by linarith))
    (fun z hz => (G (matchMap z) (hmatchInS z hz)).restrict (show r ≤ 5 * r by linarith))
    (fun z hz a ha b hb => by
      have hEm := hEinvMem z hz
      have hdj := hLDisj (Echart.symm (Φ z)) hEm.1 (by rw [hEm.2]; exact hΦinS z hz) (hmatchInS z hz)
      have htrans : ∀ (q : M) (hq : q ∈ S), framedExpMap g p (Echart.symm (Φ z)) = q →
          ∀ a' ∈ ball (0 : normalReferencePlane (N_vec q)) (5 * r),
            Y ((G q hq).parameter a') ≠ Y ((G (matchMap z) (hmatchInS z hz)).parameter b) := by
        rintro _ _ rfl; exact fun a' ha' => hdj a' ha' b hb
      exact htrans (Φ z) (hΦinS z hz) hEm.2 a (ball_subset_ball (by linarith) ha))
    (fun z hz => by
      have hcl := hLClose (Echart.symm (Φ z)) (hEinvMem z hz).1
      rw [(hEinvMem z hz).2] at hcl
      exact hcl.trans hρMatched)
    smoothf compactf (by rw [hΦimgΩ]; exact supportf)
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hhalf

end CM2Prop415Helpers
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_multigraph_intrinsic_dist_le
#print axioms TwoAxisHelicoid.cm2_multigraph_consecutive_sheets_not_on
#print axioms TwoAxisHelicoid.cm2_same_surface_disj_of_not_on
#print axioms TwoAxisHelicoid.cm2_prop415_half_stable_ball
