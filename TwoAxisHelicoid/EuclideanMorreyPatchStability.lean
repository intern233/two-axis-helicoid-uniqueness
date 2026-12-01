import TwoAxisHelicoid.EuclideanMorreyCoordinateData
import TwoAxisHelicoid.EuclideanMorreyCompactVariation
import TwoAxisHelicoid.HarmonicCompactNormalVariation

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

/-- The actual ordinary Euclidean Morrey disk is Jacobi-stable on
each regular open patch. Boundary regularity, admissibility of the
normal deformation, and its area Hessian have all been supplied by
proofs. Regularity is required only where the chosen test is supported. -/
theorem euclidean_morrey_regular_patch_stable
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {Ω : Set ℂ} (openΩ : IsOpen Ω) (insideΩ : Ω⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈Ω, Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v)
    (support : tsupport (scalarComplexLift v)⊆Ω) :
    0≤planarQuadraticEnergy
      (fun p => jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) (planeComplex p)) v := by
  let X := surfaceCartesianEquiv ∘ U
  have harmonic (z : ℂ) (hz : z∈Ω) : ∀ j, HarmonicAt (fun w => X w j) z :=
    (euclidean_morrey_extension_coordinate_data hu extension (insideΩ hz)).1
  have conformal (z : ℂ) (hz : z∈Ω) : ConformalCoordinateDerivatives X z :=
    (euclidean_morrey_extension_coordinate_data hu extension (insideΩ hz)).2
  let N := fun z => scalarComplexLift v z • harmonicChartNormal X z
  have smoothN : ContDiff ℝ ∞ N :=
    harmonic_compact_normal_field_smooth harmonic conformal regular smooth support
  let D := coordinateToEuclidean ∘ N
  have smoothD : ContDiff ℝ ∞ D := coordinateToEuclidean.contDiff.comp smoothN
  have supportD : tsupport D⊆tsupport (scalarComplexLift v) := by
    apply closure_mono
    intro z hz
    change D z≠0 at hz
    change scalarComplexLift v z≠0
    intro zero
    apply hz
    simp only [D,N,Function.comp_apply,zero,zero_smul,map_zero]
  have compactK : IsCompact (tsupport (scalarComplexLift v)) :=
    (compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph).isCompact
  have insideK := support.trans insideΩ
  have back : coordinateToEuclidean ∘ X=U := by
    funext z
    exact surfaceEuclidean_toCartesian (U z)
  have coordinateVariation (s : ℝ) :
      (fun z => U z+s • D z)=coordinateToEuclidean ∘ (fun z => X z+s • N z) := by
    funext z
    simp only [Function.comp_apply,map_add,map_smul,D]
    change U z+s • coordinateToEuclidean (N z)=
      coordinateToEuclidean (surfaceCartesianEquiv (U z))+s • coordinateToEuclidean (N z)
    rw [surfaceEuclidean_toCartesian]
  have minimal (s : ℝ) :
      (∫ z in tsupport (scalarComplexLift v),coordinateAreaDensity X z)≤
        ∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v s z := by
    have physical := euclidean_morrey_compact_patch_minimal hu extension smoothD
      compactK insideK supportD s
    have baseArea : riemannianArea euclideanMetric U (tsupport (scalarComplexLift v))=
        ∫ z in tsupport (scalarComplexLift v),coordinateAreaDensity X z := by
      unfold riemannianArea
      apply setIntegral_congr_fun compactK.measurableSet
      intro z hz
      rw [←back]
      exact euclidean_coordinate_area_density
        ((analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt
          (harmonic z (support hz) j)).differentiableAt)
    have movedArea : riemannianArea euclideanMetric (fun z => U z+s • D z)
        (tsupport (scalarComplexLift v))=
        ∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v s z := by
      rw [coordinateVariation]
      unfold riemannianArea
      apply setIntegral_congr_fun compactK.measurableSet
      intro z hz
      have differentiableX : DifferentiableAt ℝ X z :=
        (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt
          (harmonic z (support hz) j)).differentiableAt
      exact euclidean_coordinate_area_density
        (differentiableX.add ((smoothN.differentiable (by simp) z).const_smul s))
    rwa [baseArea,movedArea] at physical
  apply locally_minimizing_patch_jacobi_energy_nonnegative openΩ harmonic conformal regular
    smooth compact support
  apply Filter.Eventually.of_forall
  intro s
  simpa only [harmonicPlaneVariationDensity,zero_smul,add_zero] using minimal s

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_regular_patch_stable
