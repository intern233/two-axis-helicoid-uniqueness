import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.EuclideanMorreyCurvatureEstimate
import TwoAxisHelicoid.StableThinSlabComponent

/-!
Intrinsic stable minimal surface structure on the regular part of an
actual Morrey disk of the complete conformal domain metric `δ⁻² g` on
`U = {δ > 0}` lying in the flat level `{δ = 1}`.

On every open regular part `N` of the disk, the induced Euclidean metric
has Gaussian potential `-2K` equal to the squared second fundamental
form, nonpositive curvature, and intrinsic Jacobi stability. Stability is
derived from the planar Euclidean stability of the disk
(`TwoAxisHelicoid.canonical_domain_morrey_regular_patch_stable`), not from a
Euclidean-only Morrey stability theorem. The universal intrinsic
curvature estimate and the thin-slab graph theorem then apply to compact
regular intrinsic balls of the disk.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

/-- The mean curvature of a harmonic, Euclidean conformal, regular chart
vanishes in the actual orthonormal frame of its induced metric. -/
theorem conformal_chart_zero_mean (N : TopologicalSpace.Opens ℂ)
    {u : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z)) (q : N) :
    secondFundamentalFormAmbientAt (euclideanChartMetric N u smooth regular) euclideanMetric
        (fun p : N => u p) q (normalFrame (euclideanChartMetric N u smooth regular) q 1)
        (normalFrame (euclideanChartMetric N u smooth regular) q 1)+
      secondFundamentalFormAmbientAt (euclideanChartMetric N u smooth regular) euclideanMetric
        (fun p : N => u p) q (normalFrame (euclideanChartMetric N u smooth regular) q I)
        (normalFrame (euclideanChartMetric N u smooth regular) q I)=0 := by
  set g := euclideanChartMetric N u smooth regular
  have metric (z : N) (v w : ℂ) :
      euclideanMetric.inner (u z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) u z v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) u z w)=g.inner z v w := by
    change _=euclideanMetric.inner (u z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => u p) z v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => u p) z w)
    rw [mfderiv_restrict_open]
    rfl
  obtain ⟨orth,equal⟩ := conformal q q.property
  have hconf : DiskMapConformalAt (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u q := by
    simp only [DiskMapConformalAt,diskMapPartial,mfderiv_eq_fderiv]
    exact ⟨orth,(by rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,equal] :
      ⟪fderiv ℝ u q 1,fderiv ℝ u q 1⟫=⟪fderiv ℝ u q I,fderiv ℝ u q I⟫)⟩
  have htension : diskMapTension (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u q=0 :=
    (euclidean_disk_tension_eq_laplacian (harmonic q q.property).1).trans
      (harmonic q q.property).2.self_of_nhds
  have sumZero := sum_secondFundamentalForm_orthonormal_eq_zero_WS N g euclideanMetric u
    (euclidean_chart_restriction_smooth N u smooth) metric q hconf htension
    (surfaceMetricOrthonormalBasis g q) (surfaceMetricOrthonormalBasis_inner g q)
  simpa only [Fin.sum_univ_two,surfaceMetricOrthonormalBasis_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using sumZero

/-- The induced metric of a harmonic, Euclidean conformal, regular chart
has nonpositive curvature. -/
theorem conformal_chart_nonpositive_curvature (N : TopologicalSpace.Opens ℂ)
    {u : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z))
    (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q) :
    (euclideanChartMetric N u smooth regular).inner q
      (riemannOp (LeviCivita (euclideanChartMetric N u smooth regular)) q v w w) v≤0 := by
  set g := euclideanChartMetric N u smooth regular
  rw [g.symm,←rm04_eq_inner_riem]
  exact euclidean_zero_mean_nonpositive_curvature g (euclidean_chart_restriction_smooth N u smooth)
    (fun _ _ _ => rfl) q (normalFrame g q)
    (conformal_chart_zero_mean N smooth harmonic conformal regular q) v w

/-- The coordinates of a smooth disk extension into an open subset are
smooth on every interior open set. -/
theorem canonical_domain_extension_smoothOn
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {q : C(closedDisk,U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) (N : TopologicalSpace.Opens ℂ)
    (inside : (N : Set ℂ)⊆ball (0:ℂ) 1) :
    ContDiffOn ℝ ∞ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) N := by
  obtain ⟨_,O,_,inO,smoothQ⟩ := hQ
  have smoothVal : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) O :=
    contMDiff_subtype_val.comp_contMDiffOn smoothQ
  exact (contMDiffOn_iff_contDiffOn.mp smoothVal).mono
    (fun z hz => inO (ball_subset_closedBall (inside hz)))

/-- Regularity of the Cartesian coordinates is regularity of the
Euclidean coordinates. -/
theorem canonical_domain_extension_regular
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {q : C(closedDisk,U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) {z : ℂ}
    (hz : z∈ball (0:ℂ) 1)
    (regular : Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)) :
    Function.Injective (fderiv ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z) := by
  obtain ⟨_,O,openO,inO,smoothQ⟩ := hQ
  have smoothVal : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) O :=
    contMDiff_subtype_val.comp_contMDiffOn smoothQ
  have differentiable : DifferentiableAt ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (((contMDiffOn_iff_contDiffOn.mp smoothVal) z (inO (ball_subset_closedBall hz))).contDiffAt
      (openO.mem_nhds (inO (ball_subset_closedBall hz)))).differentiableAt (by simp)
  have derivative : fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z=
      (surfaceCartesianEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)).comp
        (fderiv ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z) :=
    (surfaceCartesianEquiv.hasFDerivAt.comp z differentiable.hasFDerivAt).fderiv
  intro a b hab
  apply regular
  rw [derivative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hab]

/-- The actual induced Euclidean metric on an open regular part of a
smooth disk extension. -/
def canonicalDomainRegularMetric
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {q : C(closedDisk,U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) (N : TopologicalSpace.Opens ℂ)
    (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) N :=
  euclideanChartMetric N (fun w => (Q w : EuclideanSpace ℝ (Fin 3)))
    (canonical_domain_extension_smoothOn hQ N inside)
    (fun z hz => canonical_domain_extension_regular hQ (inside hz) (regular z hz))

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- On every open regular part of a Morrey disk of the conformal domain
metric lying in the flat level `{δ = 1}`, the induced metric has Gaussian
potential equal to the squared second fundamental form, nonpositive
curvature, and intrinsic Jacobi stability. Stability is derived from the
planar Euclidean stability of the disk. -/
theorem canonical_domain_regular_intrinsic_stability
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)) :
    let g := canonicalDomainRegularMetric hQ N inside regular
    (∀ p : N,euclideanSecondFormNormSq g (fun z : N => (Q z : EuclideanSpace ℝ (Fin 3))) p=
      -2*surfaceGaussianCurvature g p) ∧
    (∀ (p : N) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      g.inner p (riemannOp (LeviCivita g) p v w w) v≤0) ∧
    ∀ φ : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      0 ≤ intrinsicJacobiEnergy g (fun p => -2*surfaceGaussianCurvature g p) φ := by
  intro g
  have smoothOn := canonical_domain_extension_smoothOn hQ N inside
  have regularU (z : ℂ) (hz : z∈N) :=
    canonical_domain_extension_regular hQ (inside hz) (regular z hz)
  have harmonicN (z : ℂ) (hz : z∈N) := harmonic z (inside hz)
  have conformalN (z : ℂ) (hz : z∈N) :=
    (canonical_domain_morrey_bridge hδ U hU hq hQ (inside hz)).2.1
  have planar : ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport (scalarComplexLift v)⊆N →
      0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity
        (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) (planeComplex p)) v :=
    fun v smoothV compactV supportV => canonical_domain_morrey_regular_patch_stable hδ U hU flat
      hq hQ core harmonic N.isOpen inside regular smoothV compactV supportV
  refine ⟨fun p => (conformal_chart_gaussian_density N smoothOn harmonicN conformalN
      regularU p).1,
    fun p v w => conformal_chart_nonpositive_curvature N smoothOn harmonicN conformalN regularU p v w,
    fun φ smoothφ compactφ => conformal_chart_intrinsic_stability N smoothOn harmonicN conformalN
      regularU planar smoothφ compactφ⟩

/-- A universal intrinsic curvature estimate on every compact intrinsic
ball in a connected open regular part of a Morrey disk of the conformal
domain metric lying in `{δ = 1}`. The ball lies in the regular part, so
nothing is asserted across branch points or the boundary. -/
theorem canonical_domain_regular_intrinsic_curvature_estimate
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (N : TopologicalSpace.Opens ℂ) [PreconnectedSpace N] (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z))
    (p : N) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : N |
      riemannianEDistOf (canonicalDomainRegularMetric hQ N inside regular) p x≤
        ENNReal.ofReal (2*R)}) :
    R*surfaceCurvatureScale (fun x : N => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))) p≤
      universalStableCurvatureConstant := by
  let g := canonicalDomainRegularMetric hQ N inside regular
  let Y : N → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))
  have smoothU : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) :=
    euclidean_chart_restriction_smooth N _ (canonical_domain_extension_smoothOn hQ N inside)
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y :=
    surfaceCartesianEquiv.contDiff.contMDiff.comp smoothU
  have actual : coordinateToEuclidean ∘ Y=(fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have isometric (x : N) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w)=
        g.inner x v w := by
    rw [actual]
    rfl
  have harmonicX (z : ℂ) (hz : z∈N) :
      HarmonicAt (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (harmonic z (inside hz)).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have coordinate (z : ℂ) (hz : z∈N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z (inside hz))
      (canonical_domain_morrey_bridge hδ U hU hq hQ (inside hz)).2.1
  have smoothX (z : ℂ) (hz : z∈N) :
      ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt
      ((coordinate z hz).1 j))).contDiffAt
  have reg := open_surface_regular_atlas N smoothX regular
  have mean (z : ℂ) (hz : z∈N) :
      coordinateMeanCurvature (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z=
        0 := by
    have differentiable := (smoothX z hz).differentiableAt (by simp)
    obtain ⟨equal,orthogonal⟩ :=
      (conformalCoordinateDerivatives_iff_dot differentiable).mp (coordinate z hz).2
    exact conformal_harmonic_coordinate_mean_curvature_zero (harmonicX z hz) rfl equal.symm
      orthogonal
  have minimal := open_surface_minimal_atlas N mean
  have intrinsic := canonical_domain_regular_intrinsic_stability hδ U hU flat hq hQ core harmonic
    N inside regular
  exact stable_immersed_universal_curvature_estimate g smooth isometric reg minimal
    intrinsic.2.1 intrinsic.2.2 p R positive compact

/-- A thin slab component in a compact intrinsic ball of a connected open
regular part of the barrier disk is trapped in an embedded graph. -/
theorem canonical_domain_regular_thin_component_graph
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (N : TopologicalSpace.Opens ℂ) [PreconnectedSpace N] (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z))
    (p : N) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : N |
      riemannianEDistOf (canonicalDomainRegularMetric hQ N inside regular) p x≤
        ENNReal.ofReal (2*R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) {h : ℝ} (positiveH : 0<h)
    (slab : ∀ x : N,
      riemannianEDistOf (canonicalDomainRegularMetric hQ N inside regular) p x≤ENNReal.ofReal R →
      |inner ℝ V ((Q x : EuclideanSpace ℝ (Fin 3))-(Q p : EuclideanSpace ℝ (Fin 3)))|≤h)
    (thin : h≤R/(393216*universalStableCurvatureConstant)) :
    ∃ f : normalReferencePlane V → N,f 0=p ∧
      IsEmbedding (fun v : ball (0:normalReferencePlane V)
          (R/(131072*universalStableCurvatureConstant)) =>
        (Q (f v) : EuclideanSpace ℝ (Fin 3))) ∧
      connectedComponentIn {x : N | dist (Q x : EuclideanSpace ℝ (Fin 3))
          (Q p : EuclideanSpace ℝ (Fin 3))<R/(524288*universalStableCurvatureConstant)} p ⊆
        f '' ball (0:normalReferencePlane V) (R/(262144*universalStableCurvatureConstant)) := by
  let g := canonicalDomainRegularMetric hQ N inside regular
  let Y : N → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))
  have smoothU : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) :=
    euclidean_chart_restriction_smooth N _ (canonical_domain_extension_smoothOn hQ N inside)
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y :=
    surfaceCartesianEquiv.contDiff.contMDiff.comp smoothU
  have actual : coordinateToEuclidean ∘ Y=(fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have isometric (x : N) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w)=
        g.inner x v w := by
    rw [actual]
    rfl
  have harmonicX (z : ℂ) (hz : z∈N) :
      HarmonicAt (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (harmonic z (inside hz)).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have coordinate (z : ℂ) (hz : z∈N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z (inside hz))
      (canonical_domain_morrey_bridge hδ U hU hq hQ (inside hz)).2.1
  have smoothX (z : ℂ) (hz : z∈N) :
      ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt
      ((coordinate z hz).1 j))).contDiffAt
  have reg := open_surface_regular_atlas N smoothX regular
  have mean (z : ℂ) (hz : z∈N) :
      coordinateMeanCurvature (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z=
        0 := by
    have differentiable := (smoothX z hz).differentiableAt (by simp)
    obtain ⟨equal,orthogonal⟩ :=
      (conformalCoordinateDerivatives_iff_dot differentiable).mp (coordinate z hz).2
    exact conformal_harmonic_coordinate_mean_curvature_zero (harmonicX z hz) rfl equal.symm
      orthogonal
  have minimal := open_surface_minimal_atlas N mean
  have intrinsic := canonical_domain_regular_intrinsic_stability hδ U hU flat hq hQ core harmonic
    N inside regular
  have slabY : ∀ x : N,riemannianEDistOf g p x≤ENNReal.ofReal R →
      |inner ℝ V (coordinateToEuclidean (Y x-Y p))|≤h := by
    intro x hx
    have equality : coordinateToEuclidean (Y x-Y p)=
        (Q x : EuclideanSpace ℝ (Fin 3))-(Q p : EuclideanSpace ℝ (Fin 3)) := by
      change coordinateToEuclidean (surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))-
        surfaceCartesianEquiv (Q p : EuclideanSpace ℝ (Fin 3)))=_
      rw [map_sub,surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian]
    rw [equality]
    exact slab x hx
  obtain ⟨f,center,embedding,component⟩ := stable_thin_slab_component_graph g smooth isometric reg
    minimal intrinsic.2.1 intrinsic.2.2 p positive compact unit positiveH slabY thin
  refine ⟨f,center,?_,?_⟩
  · simpa only [Y,surfaceEuclidean_toCartesian] using embedding
  · simpa only [Y,surfaceEuclidean_toCartesian] using component

/-- Under the mean-convex collar hypotheses and fourth-order flatness of
`δ` at its maximum level, a Morrey disk of the conformal domain metric
spanning a smooth embedded loop in `{δ = 1}` exists and lies in `{δ = 1}`;
its regular locus is a nonempty open set carrying the actual induced
metric, Gaussian potential, nonpositive curvature and intrinsic Jacobi
stability; and every compact intrinsic ball of a connected open regular
part satisfies the universal curvature estimate. -/
theorem canonical_domain_barrier_intrinsic_stable_disk
    (compact : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin 3)))))
    (atMostOne : ∀ x,δ x≤1)
    (collar : ∀ x,0<δ x → δ x<1 → fderiv ℝ δ x≠0)
    (meanConvex : ∀ x,0<δ x → δ x<1 → ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),⟪w₁,w₂⟫=0 →
      ‖w₁‖=‖w₂‖ → fderiv ℝ δ x w₁=0 → fderiv ℝ δ x w₂=0 →
      fderiv ℝ (fderiv ℝ δ) x w₁ w₁+fderiv ℝ (fderiv ℝ δ) x w₂ w₂≤0)
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    (γU : freeLoop U) (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    (onCore : ∀ θ,δ (γU θ)=1)
    (finite : (spanningDiskCompetitors (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU).Nonempty) :
    ∃ (q : C(closedDisk,U)) (Q : ℂ → U)
      (_ : IsMorreyDisk (canonicalPositiveDomainMetric
        (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
      (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q),
      (∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1) ∧
      (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z) ∧
      (∃ (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
        (regular : ∀ z∈N,Function.Injective
          (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)),
        (N : Set ℂ)={z∈ball (0:ℂ) 1 | Function.Injective
          (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)} ∧
        Nonempty N ∧
        let g := canonicalDomainRegularMetric hQ N inside regular
        (∀ p : N,euclideanSecondFormNormSq g (fun z : N => (Q z : EuclideanSpace ℝ (Fin 3))) p=
          -2*surfaceGaussianCurvature g p) ∧
        (∀ (p : N) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
          g.inner p (riemannOp (LeviCivita g) p v w w) v≤0) ∧
        ∀ φ : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
          0 ≤ intrinsicJacobiEnergy g (fun p => -2*surfaceGaussianCurvature g p) φ) ∧
      ∀ (N : TopologicalSpace.Opens ℂ) [PreconnectedSpace N] (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
        (regular : ∀ z∈N,Function.Injective
          (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z))
        (p : N) (R : ℝ),0<R →
        IsCompact {x : N |
          riemannianEDistOf (canonicalDomainRegularMetric hQ N inside regular) p x≤
            ENNReal.ofReal (2*R)} →
        R*surfaceCurvatureScale
          (fun x : N => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))) p≤
          universalStableCurvatureConstant := by
  obtain ⟨q,Q,hq,hQ,core,data,_,rest⟩ := canonical_domain_barrier_morrey_stable hδ U hU compact
    atMostOne collar meanConvex flat γU hγ onCore finite
  have harmonic (z : ℂ) (hz : z∈ball (0:ℂ) 1) := (data z hz).1
  obtain ⟨openΩ,nonempty,_⟩ := rest
  refine ⟨q,Q,hq,hQ,core,harmonic,?_,?_⟩
  · let N : TopologicalSpace.Opens ℂ :=
      ⟨{z∈ball (0:ℂ) 1 | Function.Injective
        (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)},openΩ⟩
    have inside : (N : Set ℂ)⊆ball (0:ℂ) 1 := fun _ h => h.1
    have regular : ∀ z∈N,Function.Injective
        (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z) :=
      fun _ h => h.2
    refine ⟨N,inside,regular,rfl,?_,
      canonical_domain_regular_intrinsic_stability hδ U hU flat hq hQ core harmonic N inside regular⟩
    obtain ⟨z,hz⟩ := nonempty
    exact ⟨⟨z,hz⟩⟩
  · intro N _ inside regular p R positive compactBall
    exact canonical_domain_regular_intrinsic_curvature_estimate hδ U hU flat hq hQ core harmonic
      N inside regular p positive compactBall

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.conformal_chart_zero_mean
#print axioms TwoAxisHelicoid.conformal_chart_nonpositive_curvature
#print axioms TwoAxisHelicoid.canonical_domain_regular_intrinsic_stability
#print axioms TwoAxisHelicoid.canonical_domain_regular_intrinsic_curvature_estimate
#print axioms TwoAxisHelicoid.canonical_domain_regular_thin_component_graph
#print axioms TwoAxisHelicoid.canonical_domain_barrier_intrinsic_stable_disk
