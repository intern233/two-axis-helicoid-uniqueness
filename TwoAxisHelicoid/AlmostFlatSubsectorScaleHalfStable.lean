import TwoAxisHelicoid.AlmostFlatSubsectorScaleLocalStability
import TwoAxisHelicoid.WeightedStableCurvatureEstimate
import TwoAxisHelicoid.OpenSurfaceCoordinateAtlas
import TwoAxisHelicoid.FiniteImmersedGaussChart
import TwoAxisHelicoid.ImmersionLengthDistance
import TwoAxisHelicoid.FiniteExponentialMetricMass
import TwoAxisHelicoid.GaussianCurvatureNaturality

/-!
CM I §II.1, Package B2 (Remark II.1.32 / (II.1.33) / Cor II.1.34): the
interior curvature estimate [Sc] for a `c`-weighted-stable (`c ≥ 1/2`, in
particular `½`-stable) region of an immersed minimal surface.

Stability is assumed only for tests supported in an open set `U` of the
surface, and the surface need not be connected, complete or embedded. If
the closed intrinsic `ρ`-ball about `x` is compact and lies in `U`, then
`ρ |A|(x)/√2 ≤ 12 C`, with the universal constant `C` of
`weighted_stable_immersed_universal_curvature_estimate`.

Proof: the finite exponential disk of radius `ρ/3` about `x`, with the
pulled-back metric, is a connected smooth minimal immersed surface with
nonpositive curvature; weighted stability lifts to it through the
(non-injective) exponential map, and its intrinsic balls are compact by the
Euclidean comparison of the exponential metric. The global weighted estimate
then applies on the disk, and the curvature scale at the center is that of
`x`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance almostFlatScaleDiskLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance almostFlatScaleDiskSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- Gaussian curvature is unchanged by restricting a planar metric to an
open subset. -/
theorem almost_flat_scale_restrict_gaussian (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (N : TopologicalSpace.Opens ℂ) (q : N) :
    surfaceGaussianCurvature (h.restrictOpen N) q=surfaceGaussianCurvature h q := by
  let _ : IsManifold 𝓘(ℝ,ℂ) 1 N := IsManifold.of_le (n := ∞) (by decide)
  unfold surfaceGaussianCurvature
  rw [metricRm04StandardAt_restrictOpen h N q]
  simp only [mfderiv_subtype_val_apply]
  rfl

/-- Nonpositive Gaussian curvature gives the nonpositive sectional form of
the curvature hypothesis, in every pair of tangent vectors. -/
theorem almost_flat_scale_nonpositive_of_gaussian {P : Type*} [TopologicalSpace P]
    [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ,ℂ) ∞ P] [T2Space P]
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) P) (q : P)
    (sign : surfaceGaussianCurvature h q≤0) (v Z : TangentSpace 𝓘(ℝ,ℂ) q) :
    h.inner q (riemannOp (LeviCivita h) q v Z Z) v≤0 := by
  have rm : metricRm04StandardAt h q v Z Z v=h.inner q (riemannOp (LeviCivita h) q v Z Z) v := by
    rw [rm04_eq_inner_riem,h.symm]
  rw [←rm,surface_curvature_pair h q v Z]
  have gram : 0≤h.inner q v v*h.inner q Z Z-(h.inner q v Z)^2 := by
    let frame := normalFrame h q
    have pair (u w : TangentSpace 𝓘(ℝ,ℂ) q) :
        h.inner q u w=inner ℝ (frame.symm u) (frame.symm w) := by
      rw [←normalFrame_inner h q]
      simp only [frame,ContinuousLinearEquiv.apply_symm_apply]
    rw [pair,pair,pair,complex_inner_gram_determinant]
    positivity
  exact mul_nonpos_of_nonneg_of_nonpos gram sign

/-- The Euclidean unit normal of a chart depends only on the germ of the chart. -/
theorem almost_flat_scale_normal_germ {Y₁ Y₂ : ℂ → Fin 3 → ℝ} {z : ℂ} (same : Y₁=ᶠ[𝓝 z] Y₂) :
    euclideanUnitChartNormal Y₁=ᶠ[𝓝 z] euclideanUnitChartNormal Y₂ := by
  filter_upwards [same.eventuallyEq_nhds] with w hw
  simp only [euclideanUnitChartNormal,surfaceTangentCross,hw.fderiv_eq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **[Sc] for weighted-stable regions (Package B2).** Let `Y` be a smooth
isometric minimal immersion of a nonpositively curved surface, `c`-weighted
stable (`c ≥ 1/2`) for tests supported in an open set `U`. If the closed
intrinsic `ρ`-ball about `x` is compact and contained in `U`, then
`ρ |A|(x)/√2 ≤ 12 · universalWeightedStableCurvatureConstant`.
Neither connectedness, completeness nor embeddedness of the surface is used. -/
theorem almost_flat_scale_local_weighted_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {c : ℝ} (half : 1/2≤c) {U : Set M}
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f⊆U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    (x : M) {ρ : ℝ} (positiveρ : 0<ρ)
    (compact : IsCompact {q | riemannianEDistOf g x q≤ENNReal.ofReal ρ})
    (inside : {q | riemannianEDistOf g x q≤ENNReal.ofReal ρ}⊆U) :
    ρ*surfaceCurvatureScale Y x≤12*universalWeightedStableCurvatureConstant := by
  obtain ⟨R,hR⟩ : ∃ R : ℝ,R=ρ/3 := ⟨_,rfl⟩
  have positiveR : 0<R := by rw [hR]; positivity
  have three : 3*R=ρ := by rw [hR]; ring
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) (3*R)) : normalFrame g x z∈expDomain g x :=
    framed_exp_domain_of_compact_distance_ball g x compact (by rwa [three] at hz)
  have data := finite_exponential_metric_data g x isOpen_ball domain nonpositive
  let b := hadamardMetricCoefficients g x
  have intoU (z : ℂ) (hz : z∈ball (0:ℂ) R) : framedExpMap g x z∈U := by
    apply inside
    have hz3 : z∈ball (0:ℂ) (3*R) := ball_subset_ball (by linarith) hz
    show riemannianEDistOf g x (framedExpMap g x z)≤ENNReal.ofReal ρ
    refine (finite_exponential_distance_le_norm g x domain hz3).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mem_ball_zero_iff,three] at hz3
    exact hz3.le
  -- planar weighted stability of the exponential coefficients on the central disk
  have planar : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f⊆ball (0:ℂ) R →
      0≤planarMetricJacobiEnergy b (fun z => c*(-2*coefficientSectional b z 1 I)) f :=
    fun f smoothF compactF supportF => almost_flat_scale_local_weighted_stability g c stable
      positiveR data.2.2.2.2 intoU smoothF compactF supportF
  -- the disk surface
  let cext := radialMetricExtension b R
  obtain ⟨h',coefficients⟩ := exists_planar_metric_of_coefficients cext
    (radialMetricExtension_smooth positiveR data.1)
    (radialMetricExtension_symmetric positiveR data.2.1)
    (radialMetricExtension_positive positiveR data.2.2.1)
  let N : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R,isOpen_ball⟩
  have planarSame (z : ℂ) (hz : z∈ball (0:ℂ) R) : planarMetricCoefficients h' z=b z := by
    ext v w
    exact (coefficients z v w).trans (congrArg (fun A => A v w)
      (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp hz).le))
  have germB (z : ℂ) (hz : z∈ball (0:ℂ) R) : planarMetricCoefficients h'=ᶠ[𝓝 z] b := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact planarSame w hw
  have curvatureN (q : N) :
      surfaceGaussianCurvature (h'.restrictOpen N) q=coefficientSectional b q 1 I := by
    rw [almost_flat_scale_restrict_gaussian,←planar_gaussian_curvature_coefficients,
      coefficientSectional_germ (germB q q.property)]
  -- the immersion of the disk
  let X : ℂ → Fin 3 → ℝ := Y ∘ framedExpMap g x
  have coordinate (z : ℂ) (hz : z∈ball (0:ℂ) R) :=
    finite_exponential_immersed_coordinate_data g smooth isometric regular minimal x positiveR
      domain nonpositive hz
  let XN : N → Fin 3 → ℝ := fun q => X q
  have smoothXN : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ XN := by
    intro q
    have hX : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X q := (coordinate q q.property).1.contMDiffAt
    exact hX.comp q (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).contMDiffAt
  have isometricXN (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ XN) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ XN) q w)=
        (h'.restrictOpen N).inner q v w := by
    have smoothE : ContDiffAt ℝ ∞ (coordinateToEuclidean ∘ X) q :=
      coordinateToEuclidean.contDiff.contDiffAt.comp (q:ℂ) (coordinate q q.property).1
    have derivative : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ XN) q=
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ X) (q:ℂ) := by
      have chain := mfderiv_comp q (smoothE.contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
      rw [mfderiv_subtype_val] at chain
      exact chain.trans (by ext v; rfl)
    have flat : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ X) (q:ℂ) :
        ℂ →L[ℝ] SurfaceEuclideanSpace)=
        (coordinateToEuclidean : (Fin 3 → ℝ) →L[ℝ] SurfaceEuclideanSpace).comp
          (fderiv ℝ X (q:ℂ)) := by
      rw [mfderiv_eq_fderiv]
      exact (coordinateToEuclidean.hasFDerivAt.comp (q:ℂ)
        ((coordinate q q.property).1.differentiableAt (by simp)).hasFDerivAt).fderiv
    have key (u : TangentSpace 𝓘(ℝ,ℂ) q) :
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ XN) q u=
          coordinateToEuclidean (fderiv ℝ X q u) := by
      rw [derivative]
      exact congrArg (fun D : ℂ →L[ℝ] SurfaceEuclideanSpace => D u) flat
    rw [key v,key w,SmoothRiemannianMetric.restrictOpen_inner]
    have metric : inner ℝ (coordinateToEuclidean (fderiv ℝ X q v))
        (coordinateToEuclidean (fderiv ℝ X q w))=b q v w :=
      finite_exponential_immersion_metric g smooth isometric x
        (domain _ (ball_subset_ball (by linarith) q.property)) v w
    have hc := coefficients (q:ℂ) v w
    have he := congrArg (fun A => A v w)
      (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp q.property).le)
    exact metric.trans (hc.trans he).symm
  have regularXN : ∀ q,RegularImmersionChart XN (chartAt ℂ q) :=
    open_surface_regular_atlas N (fun z hz => (coordinate z hz).1) (fun z hz => (coordinate z hz).2.1)
  have minimalXN : ∀ q,coordinateMeanCurvature (XN ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 :=
    open_surface_minimal_atlas N (fun z hz => (coordinate z hz).2.2)
  have nonpositiveN (q : N) (v Z : TangentSpace 𝓘(ℝ,ℂ) q) :
      (h'.restrictOpen N).inner q (riemannOp (LeviCivita (h'.restrictOpen N)) q v Z Z) v≤0 := by
    apply almost_flat_scale_nonpositive_of_gaussian
    rw [curvatureN q]
    exact finite_exponential_gaussian_nonpositive g x isOpen_ball domain nonpositive
      (ball_subset_ball (by linarith) q.property)
  have stableN (φ : N → ℝ) (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
      0 ≤ intrinsicJacobiEnergy (h'.restrictOpen N)
        (fun q => -2*c*surfaceGaussianCurvature (h'.restrictOpen N) q) φ := by
    let f : ℂ → ℝ := (Subtype.val : N → ℂ).extend φ 0
    have smoothF : ContDiff ℝ ∞ f :=
      contMDiff_iff_contDiff.mp (ContMDiff.extend_zero compactφ smoothφ)
    have compactF : HasCompactSupport f := compactφ.extend_zero continuous_subtype_val
    have supportF : tsupport f⊆N :=
      (compactφ.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _)
    have restrictF : f ∘ Subtype.val=φ := Function.extend_comp Subtype.val_injective φ 0
    let V : ℂ → ℝ := fun z => -2*c*surfaceGaussianCurvature h' z
    have potential : (fun q : N => -2*c*surfaceGaussianCurvature (h'.restrictOpen N) q)=
        V ∘ Subtype.val := by
      funext q
      simp only [Function.comp_apply,V,almost_flat_scale_restrict_gaussian]
    rw [potential,←restrictF,intrinsicJacobiEnergy_restrictOpen h' N V smoothF.contMDiff supportF,
      ←planarMetricJacobiEnergy_eq_intrinsic]
    have equal : planarMetricJacobiEnergy (planarMetricCoefficients h') V f=
        planarMetricJacobiEnergy b (fun z => c*(-2*coefficientSectional b z 1 I)) f := by
      apply planarMetricJacobiEnergy_congr_on_support
      · intro z hz
        exact planarSame z (supportF hz)
      · intro z hz
        simp only [V]
        rw [←planar_gaussian_curvature_coefficients h' z,
          coefficientSectional_germ (germB z (supportF hz))]
        ring
    rw [equal]
    exact planar f smoothF compactF supportF
  -- compact intrinsic balls of the disk
  let center : N := ⟨0,mem_ball_self positiveR⟩
  have distanceLower (q : N) :
      ENNReal.ofReal ‖(q:ℂ)‖≤riemannianEDistOf (h'.restrictOpen N) center q := by
    let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : N → Type _) :=
      ⟨(h'.restrictOpen N).toRiemannianMetric⟩
    have bound := edist_le_riemannianEDist_of_differential_bound (I := 𝓘(ℝ,ℂ))
      (X := (Subtype.val : N → ℂ)) ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).of_le (by simp))
      (fun p v => by
        have value : mvfderiv 𝓘(ℝ,ℂ) (Subtype.val : N → ℂ) p v=(show ℂ from v) := by
          simp only [mvfderiv,ContinuousLinearMap.comp_apply,mfderiv_subtype_val_apply]
          rfl
        have lower := finite_exponential_metric_dominates_euclidean g x positiveR domain nonpositive
          p.property v
        have metricNorm : ‖v‖=Real.sqrt ((h'.restrictOpen N).inner p v v) := by
          rw [norm_eq_sqrt_real_inner]
          rfl
        have same : hadamardMetricCoefficients g x p v v=(h'.restrictOpen N).inner p v v := by
          rw [SmoothRiemannianMetric.restrictOpen_inner]
          have hc := coefficients (p:ℂ) v v
          have he := congrArg (fun A => A v v)
            (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp p.property).le)
          exact (hc.trans he).symm
        rw [value,metricNorm]
        calc ‖(show ℂ from v)‖=Real.sqrt (‖(show ℂ from v)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _≤Real.sqrt ((h'.restrictOpen N).inner p v v) := Real.sqrt_le_sqrt (same ▸ lower))
      center q
    change edist (center:ℂ) (q:ℂ)≤riemannianEDistOf (h'.restrictOpen N) center q at bound
    have zero : (center:ℂ)=0 := rfl
    rw [zero,edist_dist,dist_comm,dist_zero_right] at bound
    exact bound
  have preconnectedN : PreconnectedSpace N :=
    Subtype.preconnectedSpace (convex_ball (0:ℂ) R).isPreconnected
  have compactBall : IsCompact {q : N | riemannianEDistOf (h'.restrictOpen N) center q≤
      ENNReal.ofReal (2*(R/4))} := by
    have closed := intrinsic_surface_closed_ball_isClosed (h'.restrictOpen N) center
      (show (0:ℝ)≤2*(R/4) by positivity)
    have compactK : IsCompact {q : N | (q:ℂ)∈closedBall (0:ℂ) (R/2)} := by
      rw [Subtype.isCompact_iff]
      have image : (Subtype.val '' {q : N | (q:ℂ)∈closedBall (0:ℂ) (R/2)})=closedBall (0:ℂ) (R/2) := by
        ext z
        constructor
        · rintro ⟨q,hq,rfl⟩
          exact hq
        · intro hz
          exact ⟨⟨z,closedBall_subset_ball (by linarith) hz⟩,hz,rfl⟩
      rw [image]
      exact isCompact_closedBall _ _
    apply compactK.of_isClosed_subset closed
    intro q hq
    have bound := (distanceLower q).trans hq
    have normBound : ‖(q:ℂ)‖≤2*(R/4) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
    show (q:ℂ)∈closedBall (0:ℂ) (R/2)
    rw [mem_closedBall_zero_iff]
    linarith
  have estimate := weighted_stable_immersed_universal_curvature_estimate (h'.restrictOpen N)
    smoothXN isometricXN regularXN minimalXN nonpositiveN c half stableN center (R/4)
    (by positivity) compactBall
  -- the curvature scale at the center of the disk is that of `x`
  have onM := continuous_minimal_parameter_chart_curvature regular minimal
    (s := framedExpMap g x) (u := 0)
    (contMDiffAt_framedExpMap g x (domain 0 (mem_ball_self (by positivity)))).continuousAt
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self positiveR)] with w hw
      exact ⟨(coordinate w hw).1,(coordinate w hw).2.1⟩) 1
  have start : framedExpMap g x 0=x := by rw [framedExpMap_apply,map_zero,expMap_zero]
  rw [start] at onM
  have centerTarget : (chartAt ℂ center) center∈(chartAt ℂ center).target :=
    (chartAt ℂ center).map_source (mem_chart_source ℂ center)
  have centerValue : (chartAt ℂ center) center=0 := by
    have value := open_surface_chart_inverse_value N center centerTarget
    rw [(chartAt ℂ center).left_inv (mem_chart_source ℂ center)] at value
    exact value.symm
  have onN := regular_minimal_chart_normal_derivative_length (regularXN center) centerTarget
    (minimalXN center) 1
  have germ : XN ∘ (chartAt ℂ center).symm=ᶠ[𝓝 ((chartAt ℂ center) center)] X :=
    open_surface_chart_germ N center X centerTarget
  have scaleDef : surfaceCurvatureScale XN center=
      chartCurvatureScale (XN ∘ (chartAt ℂ center).symm) ((chartAt ℂ center) center) := rfl
  rw [centerValue] at germ onN scaleDef
  rw [(almost_flat_scale_normal_germ germ).fderiv_eq,germ.fderiv_eq] at onN
  have speed : 0<‖coordinateToEuclidean (fderiv ℝ X 0 1)‖ := by
    apply norm_pos_iff.mpr
    intro zero
    have injective := (coordinate 0 (mem_ball_self positiveR)).2.1
    have one : fderiv ℝ X 0 1=fderiv ℝ X 0 0 := by
      rw [map_zero]
      have h0 := congrArg surfaceCartesianEquiv zero
      rw [surfaceCartesian_toEuclidean,map_zero] at h0
      exact h0
    exact one_ne_zero (injective one)
  have transfer : surfaceCurvatureScale XN center=surfaceCurvatureScale Y x := by
    rw [scaleDef]
    have combined := onN.symm.trans onM
    exact mul_right_cancel₀ (ne_of_gt speed) combined
  rw [transfer] at estimate
  have bound : ρ*surfaceCurvatureScale Y x=12*((R/4)*surfaceCurvatureScale Y x) := by
    rw [←three]
    ring
  rw [bound]
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_scale_restrict_gaussian
#print axioms TwoAxisHelicoid.almost_flat_scale_nonpositive_of_gaussian
#print axioms TwoAxisHelicoid.almost_flat_scale_local_weighted_curvature
