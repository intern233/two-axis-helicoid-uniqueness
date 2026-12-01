import TwoAxisHelicoid.TubeImmersedTiltGraph
import TwoAxisHelicoid.StableThinSlabGraph

/-!
# A stable minimal immersion that is nearly flat at a point is a graph at the curvature scale (R1′ S1)

This is the stable, scale-invariant form of `finite_immersed_tilted_graph`, the
analogue of `stable_immersed_thin_slab_graph` with the slab hypothesis replaced by the
tilt at the centre. If `p` has a compact intrinsic ball of radius `2R`, Jacobi
stability gives curvature scale `≤ C/R` on the inner ball
(`stable_immersed_inner_ball_curvature`). If the tangent plane at `p` has tilt factor
`≤ κ` with `V⊥` (read in the manifold chart at `p`), then `p` is the centre of a
smooth section over the disk of radius `(R/C)·(ρ/16)` of the `V`-plane. The section has
speed `≤ 2` and graph slope `≤ 2K(κ, ρ)`.

`framed_exponential_chart_tilt` transports the intrinsic tilt to the framed exponential
chart of any metric. That is needed because the proof works in the rescaled metric
`a² g`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Chart
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The tilt of the tangent plane at `p`, read in the manifold chart at `p`, holds in the
framed exponential chart of any metric. -/
theorem framed_exponential_chart_tilt (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q)) (p : M)
    (domain : normalFrame h p 0 ∈ expDomain h p) {V : SurfaceEuclideanSpace} {κ : ℝ}
    (centerTilt : ∀ w : ℂ,
      |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w), V⟫| ≤
        κ * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w)‖)
    (w : ℂ) :
    |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap h p) 0 w), V⟫| ≤
      κ * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap h p) 0 w)‖ := by
  let e := chartAt ℂ p
  let s := framedExpMap h p
  have start : s 0 = p := by
    simp only [s, framedExpMap_apply, map_zero, expMap_zero]
  have smoothE : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ s 0 := contMDiffAt_framedExpMap h p domain
  have smoothComposite : ContDiffAt ℝ ∞ (Y ∘ s) 0 :=
    contMDiffAt_iff_contDiffAt.mp (smooth.contMDiffAt.comp 0 smoothE)
  have inside : s 0 ∈ e.source := by
    rw [start]
    exact mem_chart_source ℂ p
  have chartSmooth : ContDiffAt ℝ ∞ (e ∘ s) 0 :=
    continuous_surface_parameter_chart_smooth (regular p) inside smoothE.continuousAt
      smoothComposite
  have data := regular p (e (s 0)) (e.map_source inside)
  have equal : Y ∘ s =ᶠ[𝓝 0] (Y ∘ e.symm) ∘ (e ∘ s) := by
    filter_upwards [smoothE.continuousAt.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  have chain : fderiv ℝ (Y ∘ s) 0 =
      (fderiv ℝ (Y ∘ e.symm) (e (s 0))).comp (fderiv ℝ (e ∘ s) 0) := by
    rw [equal.fderiv_eq]
    exact fderiv_comp 0 (data.1.differentiableAt (by simp)) (chartSmooth.differentiableAt (by simp))
  have point : e (s 0) = e p := by rw [start]
  change |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ s) 0 w), V⟫| ≤
    κ * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ s) 0 w)‖
  rw [chain, ContinuousLinearMap.comp_apply, point]
  exact centerTilt _

end Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **Tilted graph in a stable minimal immersion at the curvature scale** (R1′, S1). -/
theorem stable_immersed_tilted_graph
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    (p : M) {R : ℝ} (positiveR : 0<R)
    (compact : IsCompact {x | riemannianEDistOf g p x≤ENNReal.ofReal (2*R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) {κ ρ : ℝ} (nonnegativeκ : 0 ≤ κ)
    (centerTilt : ∀ w : ℂ,
      |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w), V⟫| ≤
        κ * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w)‖)
    (positiveρ : 0 < ρ) (inside : ρ ≤ 1 / 4096)
    (tilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2) :
    ∃ f : normalReferencePlane V → M, f 0 = p ∧
      ∀ u ∈ ball (0 : normalReferencePlane V) (R / universalStableCurvatureConstant * (ρ / 16)),
        riemannianEDistOf g p (f u) ≤ ENNReal.ofReal R ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (f u) - Y p)) = u ∧
        ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u ∧
        ContDiffAt ℝ ∞ (fun w => coordinateToEuclidean (Y (f w))) u ∧
        (∀ v, ‖fderiv ℝ (fun w => coordinateToEuclidean (Y (f w))) u v‖ ≤ 2 * ‖v‖) ∧
        ∀ v, |⟪fderiv ℝ (fun w => coordinateToEuclidean (Y (f w))) u v, V⟫| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖v‖ := by
  let C := universalStableCurvatureConstant
  have largeC : 1≤C := universalStableCurvatureConstant_ge_one
  let a := C/R
  have positiveA : 0<a := div_pos (by linarith) positiveR
  have scaledRadius : a*R=C := div_mul_cancel₀ C positiveR.ne'
  let Z : M → Fin 3 → ℝ := fun x => a • (Y x-Y p)
  let g' := scaleMetric (a^2) (sq_pos_of_pos positiveA) g
  have compactScaled : IsCompact {x | riemannianEDistOf g' p x≤ENNReal.ofReal (3*(1/32))} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g' p (by norm_num))
      (scaled_intrinsic_surface_ball_subset g p positiveA (by nlinarith [scaledRadius]))
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) (3*(1/32))) :
      normalFrame g' p z∈expDomain g' p :=
    framed_exp_domain_of_compact_distance_ball g' p compactScaled hz
  have insideBall (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      riemannianEDistOf g p (framedExpMap g' p z)≤ENNReal.ofReal R := by
    have distance := finite_exponential_distance_le_norm g' p domain
      (ball_subset_ball (by norm_num : (1:ℝ)/32≤3*(1/32)) hz)
    have small := distance.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)
    exact scaled_intrinsic_surface_ball_subset g p positiveA
      (by linarith [scaledRadius] : (1:ℝ)/32≤a*R) small
  have smoothZ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Z := by
    have affine : ContDiff ℝ ∞ (fun w : Fin 3 → ℝ => a • (w-Y p)) :=
      (contDiff_id.sub contDiff_const).const_smul a
    exact affine.contMDiff.comp smooth
  have curvature (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :
      surfaceCurvatureScale Z (framedExpMap g' p z)≤2 := by
    rw [positive_surface_dilation_curvature regular minimal positiveA]
    apply (div_le_iff₀ positiveA).mpr
    have bound := stable_immersed_inner_ball_curvature g smooth isometric regular minimal
      nonpositive stable p positiveR compact (insideBall z hz)
    simpa only [a,C,mul_div_assoc] using bound
  have centerTiltZ : ∀ w : ℂ,
      |⟪coordinateToEuclidean (fderiv ℝ (Z ∘ framedExpMap g' p) 0 w), V⟫| ≤
        κ * ‖coordinateToEuclidean (fderiv ℝ (Z ∘ framedExpMap g' p) 0 w)‖ := by
    intro w
    have domainZero : normalFrame g' p 0 ∈ expDomain g' p :=
      domain 0 (mem_ball_self (by norm_num))
    have base := framed_exponential_chart_tilt g' smooth regular p domainZero centerTilt w
    have smoothComposite : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ framedExpMap g' p) 0 :=
      smooth.contMDiffAt.comp 0 (contMDiffAt_framedExpMap g' p domainZero)
    have differentiable : DifferentiableAt ℝ (Y ∘ framedExpMap g' p) 0 :=
      (contMDiffAt_iff_contDiffAt.mp smoothComposite).differentiableAt (by simp)
    have scaled : fderiv ℝ (Z ∘ framedExpMap g' p) 0 w = a • fderiv ℝ (Y ∘ framedExpMap g' p) 0 w := by
      have shape : Z ∘ framedExpMap g' p = fun z => a • ((Y ∘ framedExpMap g' p) z - Y p) := rfl
      have composite : HasFDerivAt (fun z => a • ((Y ∘ framedExpMap g' p) z - Y p))
          (a • fderiv ℝ (Y ∘ framedExpMap g' p) 0) 0 :=
        (differentiable.hasFDerivAt.sub_const (Y p)).const_smul a
      rw [shape, composite.fderiv]
      rfl
    rw [scaled, map_smul, real_inner_smul_left, abs_mul, abs_of_pos positiveA, norm_smul,
      Real.norm_eq_abs, abs_of_pos positiveA]
    have := mul_le_mul_of_nonneg_left base positiveA.le
    linarith
  obtain ⟨f,center,graph⟩ := finite_immersed_tilted_graph g' smoothZ
    (positive_surface_dilation_metric g smooth isometric positiveA (Y p))
    (fun q => regular_chart_positive_dilation (regular q) positiveA (Y p))
    (fun q => coordinate_minimal_dilation_translation positiveA.ne' (Y p) (minimal q))
    p domain (surface_nonpositive_curvature_scale g (sq_pos_of_pos positiveA) nonpositive)
    curvature unit nonnegativeκ centerTiltZ positiveρ inside tilt
  refine ⟨fun u => f (a • u),by simpa only [smul_zero] using center,?_⟩
  intro u hu
  have radius : a*(R/C*(ρ/16))=ρ/16 := by
    dsimp only [a]
    field_simp
  have target : a • u∈ball (0:normalReferencePlane V) (ρ/16) := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos positiveA]
    have small := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) positiveA
    rwa [radius] at small
  obtain ⟨distance,right,smoothSection,smoothGraph,bound,slope⟩ := graph _ target
  have distanceOriginal : riemannianEDistOf g p (f (a • u))≤ENNReal.ofReal R :=
    scaled_intrinsic_surface_ball_subset g p positiveA (by linarith [scaledRadius]) distance
  have actualRight : (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (a • (Y (f (a • u))-Y p)))=a • u := by
    simpa only [Z,sub_self,smul_zero,sub_zero] using right
  have actual := positive_dilation_plane_section_at p positiveA u actualRight
    smoothSection smoothGraph bound
  obtain ⟨projection, sectionSmooth, graphSmooth, speed⟩ := actual
  refine ⟨distanceOriginal, projection, sectionSmooth, graphSmooth, speed, ?_⟩
  intro v
  let A : normalReferencePlane V →L[ℝ] normalReferencePlane V := a • ContinuousLinearMap.id ℝ _
  let B : SurfaceEuclideanSpace →L[ℝ] SurfaceEuclideanSpace := a⁻¹ • ContinuousLinearMap.id ℝ _
  let W := fun w => coordinateToEuclidean (a • (Y (f w)-Y p))
  have reconstruct : (fun w => coordinateToEuclidean (Y (f (a • w))))=
      (fun w => B (W (A w))+coordinateToEuclidean (Y p)) := by
    funext w
    change coordinateToEuclidean (Y (f (a • w)))=
      a⁻¹ • coordinateToEuclidean (a • (Y (f (a • w))-Y p))+coordinateToEuclidean (Y p)
    rw [map_smul,smul_smul,inv_mul_cancel₀ positiveA.ne',one_smul,map_sub,sub_add_cancel]
  have derivative : HasFDerivAt (fun w => B (W (A w))+coordinateToEuclidean (Y p))
      (B.comp ((fderiv ℝ W (A u)).comp A)) u :=
    (B.hasFDerivAt.comp u (((smoothGraph.differentiableAt (by simp)).hasFDerivAt).comp u
      A.hasFDerivAt)).add_const _
  have value : fderiv ℝ (fun w => coordinateToEuclidean (Y (f (a • w)))) u v =
      fderiv ℝ W (a • u) v := by
    rw [reconstruct, derivative.fderiv]
    change a⁻¹ • ((fderiv ℝ W (a • u)) (a • v)) = fderiv ℝ W (a • u) v
    rw [map_smul,smul_smul,inv_mul_cancel₀ positiveA.ne',one_smul]
  rw [value]
  exact slope v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.framed_exponential_chart_tilt
#print axioms TwoAxisHelicoid.stable_immersed_tilted_graph
