import TwoAxisHelicoid.AlmostFlatSubsectorScalePolarChart

/-!
CM I §II.1, Package B (Corollary II.1.34): two metric facts about the
exponential polar coordinates about `y` used for the base curve and the
distance conclusion of the corollary.

* `almost_flat_scale_polar_radial_distance`: a radial segment of the polar
  coordinates of parameter length `t` has intrinsic length at most `t`.
* `almost_flat_scale_polar_extrinsic`: `|Y(exp_y(r e^{iθ})) - Y(y)| ≤ r`.

Neither uses injectivity of the exponential map or embeddedness. The Fermi
strip structure of the polar sector and the chart invariance of the curvature
scale come from Package A's `almost_flat_chart_fermi_surface`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] in
/-- A radial segment of the finite exponential polar coordinates of parameter
length `t` has intrinsic length at most `t`. -/
theorem almost_flat_scale_polar_radial_distance
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ : ℝ}
    (domain : ∀ z∈ball (0:ℂ) ρ,normalFrame g y z∈expDomain g y)
    {r t : ℝ} (nonnegativeR : 0≤r) (nonnegativeT : 0≤t) (small : r+t<ρ) (θ : ℝ) :
    riemannianEDistOf g (almostFlatScalePolarPoint g y r θ)
      (almostFlatScalePolarPoint g y (r+t) θ)≤ENNReal.ofReal t := by
  let e := polarUnitDirection θ
  let γ := fun σ : ℝ => framedExpMap g y (σ • e)
  have cart (σ : ℝ) : polarCartesian (polarParameterCLM (σ,θ))=σ • e := by
    simp [polarCartesian,polarParameterCLM_apply,e]
  have point (σ : ℝ) : almostFlatScalePolarPoint g y σ θ=γ σ := by
    simp only [almostFlatScalePolarPoint,γ,cart]
  have domainCurve (σ : ℝ) (hσ : σ∈Icc r (r+t)) : normalFrame g y (σ • e)∈expDomain g y := by
    apply domain
    rw [mem_ball_zero_iff,norm_smul,polarUnitDirection_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (nonnegativeR.trans hσ.1)]
    linarith [hσ.2]
  have smoothγ : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc r (r+t)) := by
    intro σ hσ
    have linear : ContDiffAt ℝ ∞ (fun s : ℝ => s • e) σ := contDiffAt_id.smul contDiffAt_const
    have smoothAt : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ σ :=
      (contMDiffAt_framedExpMap g y (domainCurve σ hσ)).comp
        (f := fun s : ℝ => s • e) σ linear.contMDiffAt
    exact (smoothAt.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contMDiffWithinAt
  have length := riemannianCurveELength_le g (C := 1) (γ := γ) (a := r) (b := r+t)
    (fun σ hσ => by
      rw [finite_exponential_radial_speed g y (domainCurve σ hσ)]
      simp [e])
  simp only [ENNReal.coe_one,one_mul,add_sub_cancel_left] at length
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) (almostFlatScalePolarPoint g y r θ)
    (almostFlatScalePolarPoint g y (r+t) θ)≤_
  have distance := riemannianEDist_le_pathELength smoothγ (point r).symm (point (r+t)).symm
    (by linarith : r≤r+t)
  rw [←riemannianCurveELength_eq_pathELength] at distance
  exact distance.trans length

omit [T2Space M] [SigmaCompactSpace M] in
/-- The Euclidean image of an exponential polar point of radius `r` lies
within distance `r` of the image of the center. -/
theorem almost_flat_scale_polar_extrinsic
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (y : M) {ρ : ℝ} (domain : ∀ z∈ball (0:ℂ) ρ,normalFrame g y z∈expDomain g y)
    {r : ℝ} (nonnegativeR : 0≤r) (small : r<ρ) (θ : ℝ) :
    ‖coordinateToEuclidean (Y (almostFlatScalePolarPoint g y r θ))-
      coordinateToEuclidean (Y y)‖≤r := by
  let e := polarUnitDirection θ
  let f : ℝ → SurfaceEuclideanSpace := fun σ => coordinateToEuclidean (Y (framedExpMap g y (σ • e)))
  have cart : polarCartesian (polarParameterCLM (r,θ))=r • e := by
    simp [polarCartesian,polarParameterCLM_apply,e]
  have domainCurve (σ : ℝ) (hσ : σ∈Icc 0 r) : normalFrame g y (σ • e)∈expDomain g y := by
    apply domain
    rw [mem_ball_zero_iff,norm_smul,polarUnitDirection_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonneg hσ.1]
    linarith [hσ.2]
  have derivative (σ : ℝ) (hσ : σ∈Icc 0 r) :
      HasDerivWithinAt f (coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g y) (σ • e) e))
        (Icc 0 r) σ := by
    have smoothX : ContDiffAt ℝ ∞ (Y ∘ framedExpMap g y) (σ • e) :=
      (smooth.contMDiffAt.comp (σ • e) (contMDiffAt_framedExpMap g y (domainCurve σ hσ))).contDiffAt
    have line : HasDerivAt (fun s : ℝ => s • e) e σ := by
      simpa using (hasDerivAt_id σ).smul_const e
    have composite := (coordinateToEuclidean.hasFDerivAt.comp (σ • e)
      (smoothX.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt σ line
    exact composite.hasDerivWithinAt
  have bound := norm_image_sub_le_of_norm_deriv_le_segment' (C := 1) derivative
    (fun σ hσ => by
      rw [finite_exponential_immersion_radial_speed g smooth isometric y
        (domainCurve σ (Ico_subset_Icc_self hσ))]
      simp [e]) r ⟨nonnegativeR,le_rfl⟩
  have start : f 0=coordinateToEuclidean (Y y) := by
    simp only [f,zero_smul,framedExpMap_apply,map_zero,expMap_zero]
  have finish : f r=coordinateToEuclidean (Y (almostFlatScalePolarPoint g y r θ)) := by
    simp only [f,almostFlatScalePolarPoint,cart]
  rw [start,finish,one_mul,sub_zero] at bound
  exact bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_scale_polar_radial_distance
#print axioms TwoAxisHelicoid.almost_flat_scale_polar_extrinsic
