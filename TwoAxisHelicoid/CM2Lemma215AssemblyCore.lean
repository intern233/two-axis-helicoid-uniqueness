import TwoAxisHelicoid.CM2Lemma215Transfer
import TwoAxisHelicoid.HalfStableCutoffAssembly
import TwoAxisHelicoid.HalfStableAreaDoubling
import TwoAxisHelicoid.NormalIntrinsicBallInjective
import TwoAxisHelicoid.ConformalDiskCover
import TwoAxisHelicoid.EmbeddedMinimalParametrization

/-!
# CM II Lemma 2.15, Lemma 3.1, and Corollary 3.5: core assembly

This module combines the curvature-scale sheet constructor (`CM2Lemma215Sheets`) and the
conformal-disk to exponential-coordinate `½`-stability transfer (`CM2Lemma215Transfer`) with the
abstract small-bump interface `CM2SmallBumpFamilyExists` (discharged unconditionally by
`cm2_intrinsic_bump_family` in `CM2Lemma215Bumps`):

* `cm2_uniformTangentGraph_riemannianEDist_le`: points on a curvature-scale sheet at parameter `a`
  lie at intrinsic distance at most `2 ‖a‖`.
* `cm2_maximal_intrinsic_separated_free_family`: a maximal `2 * cm2BumpScale`-separated subset
  `F` of free points in `B_R(c)` satisfies `(F.card : ℝ) * η³ ≤ (R + h₀ + η)³`.
* `cm2_exponential_extrinsic_dist_le`: extrinsic distance along `framedExpMap g p` is at most `‖z‖`.
* `cm2_lemma_2_15_from_bump_family`, `cm2_lemma_2_15_of_disk_surface_from_bump_family`,
  `cm2_lemma_3_1_area_bound_from_bump_family`, and `cm2_corollary_3_5_doubling_from_bump_family`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215AssemblyCore

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open scoped Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Explicit universal constant `C₁` in CM II Lemma 2.15 (2.16)–(2.17). -/
def cm2UniversalDecompositionConst : ℝ := 220000 / cm2UpperBallRadius ^ 3

section WithManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Abstract small intrinsic bump family interface (CM II Lemma 2.15 (B)),
discharged unconditionally by `cm2_intrinsic_bump_family` (`CM2Lemma215Bumps`). -/
def CM2SmallBumpFamilyExists (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (r R_ext ρ' : ℝ) : Prop :=
  ∀ {U : Set ℂ} (F : Finset M),
    (∀ y ∈ F, riemannianEDistOf g p y < ENNReal.ofReal r) →
    (∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ →
      ENNReal.ofReal (2 * ρ') ≤ riemannianEDistOf g y₁ y₂) →
    (∀ z ∈ ball (0:ℂ) r, z ∉ U →
      ∃ y ∈ F, riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (2 * ρ')) →
    let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
    ∃ η : F → ℂ → ℝ,
      (∀ i, ContDiff ℝ 1 (η i)) ∧
      (∀ i z, 0 ≤ η i z ∧ η i z ≤ 1) ∧
      (∀ z ∈ ball (0:ℂ) r, z ∉ U → ∃ i, η i =ᶠ[𝓝 z] fun _ => 1) ∧
      (∀ z ∈ ball (0:ℂ) r, (Finset.univ.filter (fun i => z ∈ tsupport (η i))).card ≤ 22) ∧
      (∀ i, (∫ z in ball (0:ℂ) r ∩ Function.support (η i),
        metricCartesianAreaDensity b z) ≤ 12 * Real.pi * ρ' ^ 2) ∧
      (∀ i, (∫ z in ball (0:ℂ) r, planarCovectorEnergy b z (fderiv ℝ (η i) z)) ≤
        300 * Real.pi)

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- **Points on a curvature-scale sheet lie at intrinsic distance at most `2 ‖a‖`.** -/
theorem cm2_uniformTangentGraph_riemannianEDist_le
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
    (G : UniformTangentGraph Y N p B r)
    {a : normalReferencePlane (N p)} (ha : a ∈ ball 0 r) :
    riemannianEDistOf g p (G.parameter a) ≤ ENNReal.ofReal (2 * ‖a‖) := by
  let γ : ℝ → M := fun t => G.parameter (t • a)
  have hball : ∀ t ∈ Icc (0:ℝ) 1, t • a ∈ ball (0 : normalReferencePlane (N p)) r := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    have ha' : ‖a‖ < r := mem_ball_zero_iff.mp ha
    calc t * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)
      _ = ‖a‖ := one_mul _
      _ < r := ha'
  have hXγ : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ γ) t := by
    intro t ht
    change ContDiffAt ℝ ∞
      (((coordinateToEuclidean ∘ Y) ∘ G.parameter) ∘ ((ContinuousLinearMap.id ℝ ℝ).smulRight a)) t
    exact (G.smooth (t • a) (hball t ht)).comp t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight a).contDiff.contDiffAt
  have hYγ : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (Y ∘ γ) t := by
    intro t ht
    have heq : Y ∘ γ = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ γ) := by
      funext s
      exact (surfaceCartesian_toEuclidean (Y (γ s))).symm
    rw [heq]
    exact surfaceCartesianEquiv.contDiff.contDiffAt.comp t (hXγ t ht)
  have hγSmoothAt : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t := by
    intro t ht
    have hcont : ContinuousAt γ t :=
      embedded.isInducing.continuousAt_iff.mpr (hYγ t ht).continuousAt
    have hchart : ContDiffAt ℝ ∞ (chartAt ℂ (γ t) ∘ γ) t :=
      embedded_surface_parameter_chart_smooth embedded (regular (γ t))
        (mem_chart_source ℂ (γ t)) (hYγ t ht)
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    simpa only [mfld_simps] using hchart.contDiffWithinAt
  have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := fun t ht =>
    ((hγSmoothAt t ht).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffWithinAt
  have hspeed : ∀ t ∈ Icc (0:ℝ) 1, riemannianCurveSpeed g γ t ≤ 2 * ‖a‖ := by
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
    have hline : HasFDerivAt (fun s : ℝ => s • a)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight a) t :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight a).hasFDerivAt
    have hcomp := ((G.smooth (t • a) (hball t ht)).differentiableAt (by simp)).hasFDerivAt.comp
      t hline
    have hfd : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 =
        fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (t • a) a := by
      change fderiv ℝ (((coordinateToEuclidean ∘ Y) ∘ G.parameter) ∘ (fun s : ℝ => s • a)) t 1 = _
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul]
    unfold riemannianCurveSpeed
    rw [← isometric (γ t)]
    have hinner :
        @inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t))) =
        ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (t • a) a‖ ^ 2 := by
      rw [← hval, hfd, real_inner_self_eq_norm_sq]
    change Real.sqrt
        (@inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))) ≤
      2 * ‖a‖
    rw [hinner, Real.sqrt_sq (norm_nonneg _)]
    exact G.speed (t • a) (hball t ht) a
  have hlen := riemannianCurveELength_le g (C := ⟨2 * ‖a‖, by positivity⟩) hspeed
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at hlen
  let cm2SheetDistRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) p (G.parameter a) ≤ _
  have hstart : γ 0 = p := by simp only [γ, zero_smul, G.center]
  have hfinish : γ 1 = G.parameter a := by simp only [γ, one_smul]
  have hdist := riemannianEDist_le_pathELength hγC1 hstart hfinish zero_le_one
  rw [← riemannianCurveELength_eq_pathELength] at hdist
  refine hdist.trans ?_
  convert hlen using 1
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨2 * ‖a‖, by positivity⟩))

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- **Maximal `2 * cm2BumpScale`-separated family of free points in a proper ambient ball.** -/
theorem cm2_maximal_intrinsic_separated_free_family
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ R : ℝ} (hR : 0 < R) (hRR₀ : R + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {S : Set M} {ν : M → SurfaceEuclideanSpace}
    (orient : ∀ p ∈ S, ν p = N p ∨ ν p = -N p)
    (free : ∀ p ∈ S, ∀ t ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + t • ν p)
    (inside : ∀ p ∈ S, dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean c) < R) :
    ∃ F : Finset M, (F : Set M) ⊆ S ∧
      (F.card : ℝ) * cm2UpperBallRadius ^ 3 ≤
        (R + cm2UpperBallHeight + cm2UpperBallRadius) ^ 3 ∧
      (∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ →
        ENNReal.ofReal (2 * cm2BumpScale) ≤ riemannianEDistOf g y₁ y₂) ∧
      ∀ x ∈ S, ∃ y ∈ F, riemannianEDistOf g y x < ENNReal.ofReal (2 * cm2BumpScale) := by
  let close : M → M → Prop := fun x y =>
    riemannianEDistOf g x y < ENNReal.ofReal (2 * cm2BumpScale)
  have packing : ∀ F : Finset M, (F : Set M) ⊆ S →
      (F : Set M).Pairwise (fun x y => ¬ close x y) →
      (F.card : ℝ) * cm2UpperBallRadius ^ 3 ≤
        (R + cm2UpperBallHeight + cm2UpperBallRadius) ^ 3 := by
    intro F hFS hsep
    refine cm2_upper_ball_packing_of_proper_ball embedded regular minimal continuousN unit
      perpendicular hR hRR₀ proper curvatureY (fun p hp => orient p (hFS hp))
      (fun p hp => free p (hFS hp)) (fun p hp => inside p (hFS hp)) ?_
    intro p hp p' hp' hne a ha hap
    have hge : ENNReal.ofReal (2 * cm2BumpScale) ≤ riemannianEDistOf g p p' :=
      not_lt.mp (hsep hp hp' hne)
    have hle : riemannianEDistOf g p p' ≤ ENNReal.ofReal (2 * ‖a‖) := by
      rw [← hap]
      exact cm2_uniformTangentGraph_riemannianEDist_le g embedded smoothY isometric regular _ ha
    have hreal : 2 * cm2BumpScale ≤ 2 * ‖a‖ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hge.trans hle)
    linarith
  have hη : 0 < cm2UpperBallRadius := by norm_num [cm2UpperBallRadius]
  have hη3 : 0 < cm2UpperBallRadius ^ 3 := pow_pos hη 3
  obtain ⟨F, hFS, hsep, hmax⟩ := exists_maximal_separated_finset S close
    (K := ⌊(R + cm2UpperBallHeight + cm2UpperBallRadius) ^ 3 / cm2UpperBallRadius ^ 3⌋₊)
    (fun F hFS hsep => by
      apply Nat.le_floor
      rw [le_div_iff₀ hη3]
      exact packing F hFS hsep)
  refine ⟨F, hFS, packing F hFS hsep, fun y₁ hy₁ y₂ hy₂ hne => not_lt.mp (hsep hy₁ hy₂ hne), ?_⟩
  intro x hx
  rcases hmax x hx with hxF | ⟨y, hyF, hxy | hyx⟩
  · refine ⟨x, hxF, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num [cm2BumpScale])
  · refine ⟨y, hyF, ?_⟩
    rw [riemannianEDistOf_comm]
    exact hxy
  · exact ⟨y, hyF, hyx⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- Extrinsic distance from `Y p` along the finite exponential map is bounded by the parameter
radius `‖z‖`. -/
theorem cm2_exponential_extrinsic_dist_le
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (p : M) {R : ℝ}
    (domain : ∀ w ∈ ball (0:ℂ) R, normalFrame g p w ∈ expDomain g p)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    dist (coordinateToEuclidean (Y (framedExpMap g p z))) (coordinateToEuclidean (Y p)) ≤ ‖z‖ := by
  let f : ℝ → SurfaceEuclideanSpace := fun t =>
    coordinateToEuclidean (Y (framedExpMap g p (t • z)))
  have hdom : ∀ t ∈ Icc (0:ℝ) 1, normalFrame g p (t • z) ∈ expDomain g p :=
    fun t ht => domain _ (smul_mem_centered_ball_of_mem_unit_interval hz ht)
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt f (coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) (t • z) z))
        (Icc 0 1) t := by
    intro t ht
    have hsm : ContDiffAt ℝ ∞ (Y ∘ framedExpMap g p) (t • z) :=
      (smoothY.contMDiffAt.comp (t • z) (contMDiffAt_framedExpMap g p (hdom t ht))).contDiffAt
    have hline : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z
    exact ((coordinateToEuclidean.hasFDerivAt.comp (t • z)
      (hsm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t hline).hasDerivWithinAt
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (C := ‖z‖) hderiv
    (fun t ht => (finite_exponential_immersion_radial_speed g smoothY isometric p
      (hdom t (Ico_subset_Icc_self ht))).le)
    1 (right_mem_Icc.mpr zero_le_one)
  have hf0 : f 0 = coordinateToEuclidean (Y p) := by
    simp only [f, zero_smul, framedExpMap_apply, map_zero, expMap_zero]
  have hf1 : f 1 = coordinateToEuclidean (Y (framedExpMap g p z)) := by
    simp only [f, one_smul]
  rw [hf0, hf1, sub_zero, mul_one, ← dist_eq_norm] at hbound
  exact hbound

/-- **CM II Lemma 2.15** (from a conformal disk covering `exp_p(D_r)` and `CM2SmallBumpFamilyExists`). -/
theorem cm2_lemma_2_15_from_bump_family [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext) (hRextR₀ : R_ext + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (hBumps : CM2SmallBumpFamilyExists g p r R_ext cm2BumpScale)
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (onY : ∀ w ∈ D, X w ∈ range Y)
    (analytic : ∀ w ∈ D, AnalyticAt ℝ X w)
    (conformal : ∀ w ∈ D, ConformalCoordinateDerivatives X w)
    (immersed : ∀ w ∈ D, Injective (fderiv ℝ X w))
    (injX : InjOn X D)
    (coverDisk : ∀ q ∈ framedExpMap g p '' ball (0:ℂ) r, ∃ w ∈ D, X w = Y q) :
    ∃ (U : Set ℂ) (χ : ℂ → ℝ),
      HalfStableDecomposition (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        r cm2UniversalDecompositionConst U χ := by
  have hrPos : 0 < r := by linarith
  have hRextPos : 0 < R_ext := lt_of_lt_of_le hrPos hrExt
  have nonpositive := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  have normalP : IsNormalIntrinsicBall g p (3 * R_ext) :=
    normal_intrinsic_ball_of_injOn g p compactP nonpositive le_rfl injectiveP
  have contX : ContinuousOn (fun w => dist (coordinateToEuclidean (X w))
      (coordinateToEuclidean (Y p))) D := fun w hw =>
    ((continuous_id.dist continuous_const).continuousAt.comp
      (coordinateToEuclidean.continuous.continuousAt.comp
        (analytic w hw).continuousAt)).continuousWithinAt
  have openD' : IsOpen ((D : Set ℂ) ∩
      {w | dist (coordinateToEuclidean (X w)) (coordinateToEuclidean (Y p)) < R_ext}) :=
    contX.isOpen_inter_preimage D.isOpen isOpen_Iio
  let D' : TopologicalSpace.Opens ℂ :=
    ⟨(D : Set ℂ) ∩
      {w | dist (coordinateToEuclidean (X w)) (coordinateToEuclidean (Y p)) < R_ext}, openD'⟩
  have hD'sub : (D' : Set ℂ) ⊆ D := inter_subset_left
  have cm2AssemblyNonemptyM : Nonempty M := ⟨p⟩
  obtain ⟨Φ, hΦsrc, hΦY, hisomΦ⟩ := cm2_conformal_disk_partialDiffeomorph g embedded smoothY
    isometric regular D' (fun w hw => onY w (hD'sub hw))
    (fun w hw => (analytic w (hD'sub hw)).contDiffAt)
    (fun w hw => immersed w (hD'sub hw)) (injX.mono hD'sub)
  have hInsideD' : ∀ w ∈ D',
      dist (coordinateToEuclidean (X w)) (coordinateToEuclidean (Y p)) + 1 / 2 ≤ R₀ := by
    intro w hw
    have hlt : dist (coordinateToEuclidean (X w)) (coordinateToEuclidean (Y p)) < R_ext := hw.2
    linarith
  let Ω' : Set ℂ := {w | w ∈ (D' : Set ℂ) ∧ ∃ t ∈ Ioo 0 cm2FirstHitRadius,
    X w + t • harmonicChartNormal X w ∈ range Y}
  let U : Set ℂ := ball (0:ℂ) r ∩ framedExpMap g p ⁻¹' (Φ '' Ω')
  obtain ⟨openU, stableU⟩ := cm2_first_hit_exponential_half_stable g embedded smoothY isometric
    regular minimal continuousN unit perpendicular proper curvatureG p hrPos hrExt domainP
    injectiveP D' Φ hΦsrc hΦY hisomΦ (fun w hw => analytic w (hD'sub hw))
    (fun w hw => conformal w (hD'sub hw)) (fun w hw => immersed w (hD'sub hw)) hInsideD'
  have hextrinsic : ∀ z ∈ ball (0:ℂ) r,
      dist (coordinateToEuclidean (Y (framedExpMap g p z))) (coordinateToEuclidean (Y p)) < r := by
    intro z hz
    have hle := cm2_exponential_extrinsic_dist_le g smoothY isometric p domainP
      (ball_subset_ball (by linarith) hz)
    exact lt_of_le_of_lt hle (mem_ball_zero_iff.mp hz)
  have hExpInΦ : ∀ z ∈ ball (0:ℂ) r, framedExpMap g p z ∈ Φ '' (D' : Set ℂ) := by
    intro z hz
    obtain ⟨w, hwD, hXw⟩ := coverDisk (framedExpMap g p z) ⟨z, hz, rfl⟩
    have hwD' : w ∈ D' := by
      refine ⟨hwD, ?_⟩
      change dist (coordinateToEuclidean (X w)) (coordinateToEuclidean (Y p)) < R_ext
      rw [hXw]
      exact (hextrinsic z hz).trans_le hrExt
    refine ⟨w, hwD', ?_⟩
    exact embedded.injective ((hΦY w hwD').trans hXw)
  let S : Set M := framedExpMap g p '' (ball (0:ℂ) r \ U)
  let ν : M → SurfaceEuclideanSpace := fun q =>
    coordinateToEuclidean (harmonicChartNormal X (Φ.symm q))
  have curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature := by
    intro q hq
    have hsq := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
    have hK := curvatureG q hq
    have hle : surfaceCurvatureScale Y q ^ 2 ≤ cm2SheetCurvature ^ 2 := by
      have : cm2SheetCurvature = 2 := rfl
      rw [this, hsq]; linarith
    exact (sq_le_sq₀ (surfaceCurvatureScale_nonnegative Y q)
      (by norm_num [cm2SheetCurvature])).mp hle
  have hSfree : ∀ q ∈ S, (ν q = N q ∨ ν q = -N q) ∧
      ∀ t ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
        coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y q) + t • ν q := by
    rintro q ⟨z, ⟨hzr, hzU⟩, rfl⟩
    have hnotHit : framedExpMap g p z ∉ Φ '' Ω' := fun h => hzU ⟨hzr, h⟩
    exact cm2_complement_free_normal embedded regular unit perpendicular D' Φ hΦsrc hΦY
      (fun w hw => analytic w (hD'sub hw)) (fun w hw => conformal w (hD'sub hw))
      (fun w hw => immersed w (hD'sub hw)) (hExpInΦ z hzr) hnotHit
  have hSinside : ∀ q ∈ S, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) < r := by
    rintro q ⟨z, ⟨hzr, _⟩, rfl⟩
    exact hextrinsic z hzr
  obtain ⟨F, hFS, hFcard, hFsep, hFmax⟩ := cm2_maximal_intrinsic_separated_free_family g embedded
    smoothY isometric regular minimal continuousN unit perpendicular hrPos (by linarith) proper
    curvatureY (fun q hq => (hSfree q hq).1) (fun q hq => (hSfree q hq).2) hSinside
  have hFin : ∀ y ∈ F, riemannianEDistOf g p y < ENNReal.ofReal r := by
    intro y hy
    obtain ⟨z, ⟨hzr, _⟩, rfl⟩ := hFS hy
    rw [normalP.distance z (ball_subset_ball (by linarith) hzr)]
    exact (ENNReal.ofReal_lt_ofReal_iff hrPos).mpr (mem_ball_zero_iff.mp hzr)
  have hFcov : ∀ z ∈ ball (0:ℂ) r, z ∉ U →
      ∃ y ∈ F, riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (2 * cm2BumpScale) :=
    fun z hzr hzU => hFmax (framedExpMap g p z) ⟨z, ⟨hzr, hzU⟩, rfl⟩
  obtain ⟨η, hηC1, hηBounds, hηCov, hηMult, hηArea, hηEnergy⟩ := hBumps F hFin hFsep hFcov
  obtain ⟨smoothB, symmB, posB, -, -⟩ :=
    exponential_radial_extension_data g p hRextPos domainP nonpositive
  have hηPos : 0 < cm2UpperBallRadius := by norm_num [cm2UpperBallRadius]
  have hη3Pos : 0 < cm2UpperBallRadius ^ 3 := pow_pos hηPos 3
  have hFcardBound : (F.card : ℝ) ≤ (8 / cm2UpperBallRadius ^ 3) * r ^ 3 := by
    have hsum : r + cm2UpperBallHeight + cm2UpperBallRadius ≤ 2 * r := by
      have hsmall : cm2UpperBallHeight + cm2UpperBallRadius ≤ 1 := by
        norm_num [cm2UpperBallHeight, cm2UpperBallRadius]
      linarith
    have hsumNN : 0 ≤ r + cm2UpperBallHeight + cm2UpperBallRadius := by
      have hh0 : 0 < cm2UpperBallHeight := by norm_num [cm2UpperBallHeight]
      linarith
    have hcube : (r + cm2UpperBallHeight + cm2UpperBallRadius) ^ 3 ≤ (2 * r) ^ 3 :=
      pow_le_pow_left₀ hsumNN hsum 3
    have h8 : (2 * r) ^ 3 = 8 * r ^ 3 := by ring
    have hle : (F.card : ℝ) * cm2UpperBallRadius ^ 3 ≤ 8 * r ^ 3 := by linarith
    rw [show (8 / cm2UpperBallRadius ^ 3) * r ^ 3 = (8 * r ^ 3) / cm2UpperBallRadius ^ 3 by ring,
      le_div_iff₀ hη3Pos]
    exact hle
  have hCardEq : (Fintype.card F : ℝ) = (F.card : ℝ) := by simp
  have hAreaConst : (Fintype.card F : ℝ) * (12 * Real.pi * cm2BumpScale ^ 2) ≤
      cm2UniversalDecompositionConst * r ^ 3 := by
    rw [hCardEq]
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hs2 : cm2BumpScale ^ 2 ≤ 1 := by norm_num [cm2BumpScale]
    have ha : 12 * Real.pi * cm2BumpScale ^ 2 ≤ 48 := by nlinarith [Real.pi_pos]
    have h1 := mul_le_mul hFcardBound ha (by positivity) (by positivity)
    have h2 : (8 / cm2UpperBallRadius ^ 3) * r ^ 3 * 48 ≤
        cm2UniversalDecompositionConst * r ^ 3 := by
      unfold cm2UniversalDecompositionConst
      have hr3 : 0 ≤ r ^ 3 := by positivity
      have hfrac : 8 / cm2UpperBallRadius ^ 3 * 48 ≤ 220000 / cm2UpperBallRadius ^ 3 := by
        rw [show 8 / cm2UpperBallRadius ^ 3 * 48 = 384 / cm2UpperBallRadius ^ 3 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hη3Pos.le
      nlinarith
    exact h1.trans h2
  have hEnergyConst : (22 : ℕ) * ((Fintype.card F : ℝ) * (300 * Real.pi)) ≤
      cm2UniversalDecompositionConst * r ^ 3 := by
    rw [hCardEq]
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have he : 300 * Real.pi ≤ 1200 := by linarith
    have h1 := mul_le_mul hFcardBound he (by positivity) (by positivity)
    have h2 : (22 : ℝ) * ((8 / cm2UpperBallRadius ^ 3) * r ^ 3 * 1200) ≤
        cm2UniversalDecompositionConst * r ^ 3 := by
      unfold cm2UniversalDecompositionConst
      have hr3 : 0 ≤ r ^ 3 := by positivity
      have hfrac : 22 * (8 / cm2UpperBallRadius ^ 3 * 1200) ≤
          220000 / cm2UpperBallRadius ^ 3 := by
        rw [show 22 * (8 / cm2UpperBallRadius ^ 3 * 1200) =
          211200 / cm2UpperBallRadius ^ 3 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hη3Pos.le
      nlinarith
    have hcast : ((22 : ℕ) : ℝ) = 22 := by norm_num
    rw [hcast]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
  refine ⟨U, halfStableProductCutoff η,
    half_stable_decomposition_of_bumps smoothB.continuous symmB posB openU stableU hηC1 hηBounds
      hηCov hηMult hηArea hηEnergy hAreaConst hEnergyConst⟩

/-- **CM II Lemma 2.15 for a conformal minimal disk surface `M ≃ₜ ℂ`** (from `CM2SmallBumpFamilyExists`). -/
theorem cm2_lemma_2_15_of_disk_surface_from_bump_family [PreconnectedSpace M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (T : M ≃ₜ ℂ)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext) (hRextR₀ : R_ext + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (hBumps : CM2SmallBumpFamilyExists g p r R_ext cm2BumpScale) :
    ∃ (U : Set ℂ) (χ : ℂ → ℝ),
      HalfStableDecomposition (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        r cm2UniversalDecompositionConst U χ := by
  have hrPos : 0 < r := by linarith
  have hRextPos : 0 < R_ext := lt_of_lt_of_le hrPos hrExt
  have hKcomp : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal R_ext} :=
    compactP.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p hRextPos.le)
      fun q hq => le_trans hq (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨X, hXdata, hXinj, hXonY, hXcov⟩ :=
    minimal_surface_conformal_disk_cover embedded regular minimal conformalAtlas T hKcomp
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  refine cm2_lemma_2_15_from_bump_family g embedded smoothY isometric regular minimal
    continuousN unit perpendicular p hr1 hrExt hRextR₀ proper curvatureG compactP injectiveP
    hBumps ⟨ball (0:ℂ) 1, isOpen_ball⟩ hXonY
    (fun w hw => analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hXdata w hw).1 j))
    (fun w hw => (hXdata w hw).2.1) (fun w hw => (hXdata w hw).2.2) hXinj ?_
  rintro q ⟨z, hzr, rfl⟩
  apply hXcov
  have hd := finite_exponential_distance_le_norm g p domainP (ball_subset_ball (by linarith) hzr)
  exact hd.trans (ENNReal.ofReal_le_ofReal ((mem_ball_zero_iff.mp hzr).le.trans hrExt))

/-- **CM II Lemma 3.1, (3.2)** (from `CM2SmallBumpFamilyExists`). -/
theorem cm2_lemma_3_1_area_bound_from_bump_family [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ R : ℝ} (hR1 : 1 ≤ R) (hRR₀ : R + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R)))
    (hBumps : CM2SmallBumpFamilyExists g p R R cm2BumpScale)
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (onY : ∀ w ∈ D, X w ∈ range Y)
    (analytic : ∀ w ∈ D, AnalyticAt ℝ X w)
    (conformal : ∀ w ∈ D, ConformalCoordinateDerivatives X w)
    (immersed : ∀ w ∈ D, Injective (fderiv ℝ X w))
    (injX : InjOn X D)
    (coverDisk : ∀ q ∈ framedExpMap g p '' ball (0:ℂ) R, ∃ w ∈ D, X w = Y q) :
    2 * ((∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) -
        Real.pi * R ^ 2) ≤
      6 * Real.pi * R ^ 2 + 20 * cm2UniversalDecompositionConst * R ^ 5 := by
  have hRpos : 0 < R := by linarith
  have nonpositive := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRpos domainP nonpositive
  obtain ⟨U, χ, decomp⟩ := cm2_lemma_2_15_from_bump_family g embedded smoothY isometric regular
    minimal continuousN unit perpendicular p hR1 le_rfl hRR₀ proper curvatureG compactP injectiveP
    hBumps D onY analytic conformal immersed injX coverDisk
  have hCurvB := exponential_radial_extension_curvature_bounds g p hRpos domainP nonpositive
    (κ := 4) (fun z hz => curvatureG _ (by
      have hex := cm2_exponential_extrinsic_dist_le g smoothY isometric p domainP
        (ball_subset_ball (by linarith) hz)
      have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
      linarith))
  have hArea := (half_stable_decomposition_area_bound smoothB symmB posB gaussB originB hRpos
    hCurvB decomp).2
  have hSame : (∫ z in ball (0:ℂ) R,
      metricCartesianAreaDensity (radialMetricExtension (hadamardMetricCoefficients g p) R) z) =
      ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp only [metricCartesianAreaDensity,
      radialMetricExtension_eq_on_inner _ hRpos (mem_ball_zero_iff.mp hz).le]
  rwa [hSame] at hArea

end WithManifold

/-- **CM II Corollary 3.5, (3.6)** (from `CM2SmallBumpFamilyExists`). -/
theorem cm2_corollary_3_5_doubling_from_bump_family {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (q : ℕ) :
    ∃ R₂ : ℝ, R₀ ≤ R₂ ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N : M → SurfaceEuclideanSpace) (p : M),
        IsEmbedding Y →
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w⟫ =
            g.inner x v w) →
        (∀ x, RegularImmersionChart Y (chartAt ℂ x)) →
        (∀ x, coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0) →
        Continuous N → (∀ x, ‖N x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N x⟫ = 0) →
        IsClosed (range Y ∩ closedBall (Y p) (R₂ + 1 / 2)) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ R₂ + 1 / 2 →
          -2 * surfaceGaussianCurvature g x ≤ 4) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * R₂)} →
        InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R₂)) →
        (∀ r ∈ Icc R₀ R₂, CM2SmallBumpFamilyExists g p r R₂ cm2BumpScale) →
        (∃ (X : ℂ → Fin 3 → ℝ) (D : TopologicalSpace.Opens ℂ),
          (∀ w ∈ D, X w ∈ range Y) ∧ (∀ w ∈ D, AnalyticAt ℝ X w) ∧
          (∀ w ∈ D, ConformalCoordinateDerivatives X w) ∧
          (∀ w ∈ D, Injective (fderiv ℝ X w)) ∧ InjOn X D ∧
          ∀ x ∈ framedExpMap g p '' ball (0:ℂ) R₂, ∃ w ∈ D, X w = Y x) →
        ∃ R ∈ Icc R₀ (R₂ / (2 * 4 ^ q)),
          exponentialDiskPotential g p (3 * R) +
            ((4 : ℝ) ^ q)⁻¹ ^ 10 * exponentialDiskPotential g p (2 * 4 ^ q * R) ≤
          20 * 4 ^ 10 / R ^ 2 *
            ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
  obtain ⟨R₁, hR₁, hdouble⟩ :=
    half_stable_decomposition_doubling (C₁ := cm2UniversalDecompositionConst) hR₀ q
  refine ⟨2 * R₁, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ g Y N p embedded smoothY isometric regular minimal continuousN unit
    perpendicular proper curvatureG compactP injectiveP hBumps hDisk
  obtain ⟨X, D, onY, analytic, conformal, immersed, injX, coverDisk⟩ := hDisk
  have hR₁pos : 0 < R₁ := by linarith
  have hR₂pos : 0 < 2 * R₁ := by linarith
  have nonpositive := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * (2 * R₁)), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hR₂pos domainP nonpositive
  have hCurvB2 := exponential_radial_extension_curvature_bounds g p hR₂pos domainP nonpositive
    (κ := 4) (fun z hz => curvatureG _ (by
      have hex := cm2_exponential_extrinsic_dist_le g smoothY isometric p domainP
        (ball_subset_ball (by linarith) hz)
      have hzR : ‖z‖ < 2 * R₁ := mem_ball_zero_iff.mp hz
      linarith))
  have hCurvB : ∀ z ∈ ball (0:ℂ) R₁,
      0 ≤ -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁)) z 1 I ∧
        -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁)) z 1 I ≤ 4 :=
    fun z hz => hCurvB2 z (ball_subset_ball (by linarith) hz)
  have hDecomp : ∀ r ∈ Icc R₀ R₁, ∃ (U : Set ℂ) (χ : ℂ → ℝ),
      HalfStableDecomposition (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁))
        r cm2UniversalDecompositionConst U χ := by
    intro r hr
    exact cm2_lemma_2_15_from_bump_family g embedded smoothY isometric regular minimal
      continuousN unit perpendicular p (hR₀.trans hr.1) (by linarith [hr.2]) le_rfl proper
      curvatureG compactP injectiveP
      (hBumps r ⟨hr.1, by linarith [hr.2]⟩)
      D onY analytic conformal immersed injX
      (fun x hx => coverDisk x (image_mono (ball_subset_ball (by linarith [hr.2])) hx))
  obtain ⟨R, hR, hIneq⟩ := hdouble
    (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁))
    smoothB symmB posB gaussB originB hCurvB hDecomp
  have hβ1 : (1 : ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
  have h2βR : 2 * 4 ^ q * R ≤ R₁ := by
    have hpos : (0 : ℝ) < 2 * 4 ^ q := by positivity
    exact (le_div_iff₀' hpos).mp hR.2
  have h2R : 2 * R ≤ R₁ := by nlinarith [hβ1, h2βR, hR.1]
  have hRle2 : R ≤ 2 * R₁ := by linarith
  have h3Rle2 : 3 * R ≤ 2 * R₁ := by linarith
  have h2βRle2 : 2 * 4 ^ q * R ≤ 2 * R₁ := by linarith
  refine ⟨R, ⟨hR.1, hR.2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩, ?_⟩
  have hPot3 : polarDiskPotential
      (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁))
      (fun w => -2 * coefficientSectional
        (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁)) w 1 I) (3 * R) =
      exponentialDiskPotential g p (3 * R) :=
    exponential_radial_extension_potential g p hR₂pos h3Rle2 (W := fun _ k => -2 * k)
  have hPot2β : polarDiskPotential
      (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁))
      (fun w => -2 * coefficientSectional
        (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁)) w 1 I)
      (2 * 4 ^ q * R) =
      exponentialDiskPotential g p (2 * 4 ^ q * R) :=
    exponential_radial_extension_potential g p hR₂pos h2βRle2 (W := fun _ k => -2 * k)
  have hAreaR : (∫ z in ball (0:ℂ) R,
      metricCartesianAreaDensity
        (radialMetricExtension (hadamardMetricCoefficients g p) (2 * R₁)) z) =
      ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp only [metricCartesianAreaDensity,
      radialMetricExtension_eq_on_inner _ hR₂pos ((mem_ball_zero_iff.mp hz).le.trans hRle2)]
  rw [hPot3, hPot2β, hAreaR] at hIneq
  exact hIneq

end CM2Lemma215AssemblyCore
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_uniformTangentGraph_riemannianEDist_le
#print axioms TwoAxisHelicoid.cm2_maximal_intrinsic_separated_free_family
#print axioms TwoAxisHelicoid.cm2_exponential_extrinsic_dist_le
#print axioms TwoAxisHelicoid.cm2_lemma_2_15_from_bump_family
#print axioms TwoAxisHelicoid.cm2_lemma_2_15_of_disk_surface_from_bump_family
#print axioms TwoAxisHelicoid.cm2_lemma_3_1_area_bound_from_bump_family
#print axioms TwoAxisHelicoid.cm2_corollary_3_5_doubling_from_bump_family
