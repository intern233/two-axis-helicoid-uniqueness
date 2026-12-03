import TwoAxisHelicoid.PaperFCSGroundStateEnergy
import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.LocalIsometryIntrinsicStability
import TwoAxisHelicoid.LocalIntrinsicStabilityChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Matrix Manifold Bundle InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace TwoAxisHelicoid.PlateauOperators

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

/-- Restriction of a plane test to the true surface parameter domain
preserves its original intrinsic Jacobi energy, with the actual
Euclidean conformal immersion's curvature density. -/
theorem weighted_intrinsic_disk_jacobi_energy (N : TopologicalSpace.Opens ℂ) (c:ℝ)
    {u : ℂ→EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z))
    {F : ℂ→ℝ} (supportF : tsupport F⊆N) :
    let g := euclideanChartMetric N u smooth regular
    intrinsicJacobiEnergy g (fun x => c*(-2*surfaceGaussianCurvature g x)) (fun p:N=>F p) =
      ∫ z, planeGradientSq F z-c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ u) z*(F z)^2 := by
  set g := euclideanChartMetric N u smooth regular
  let X := surfaceCartesianEquiv ∘ u
  let φ := fun p:N => F p
  have derivF (x : N) (v : ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) φ x v=fderiv ℝ F x v := by
    dsimp only [φ]
    rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
    rfl
  let E : ℂ→ℝ := fun z => planePartial 1 F z^2+planePartial I F z^2-c*jacobiPotentialDensity X z*F z^2
  have pointwise (x : N) : riemannianAreaDensity euclideanMetric u x*
      (normGradSqFun g φ x-c*(-2*surfaceGaussianCurvature g x)*φ x^2)=E x := by
    have hG (a b : ℂ) : g.inner x a b=‖fderiv ℝ u x 1‖^2*⟪a,b⟫ :=
      (euclideanChartMetric_inner N u smooth regular x a b).trans
        (conformal_linear_inner (fderiv ℝ u x) (conformal x x.property).1
          (conformal x x.property).2 a b)
    have grad := conformal_normGradSq g φ x hG (fderiv ℝ F x) (derivF x)
    have pot : (-2*surfaceGaussianCurvature g x)*‖fderiv ℝ u x 1‖^2=jacobiPotentialDensity X x :=
      (conformal_chart_gaussian_density N smooth harmonic conformal regular x).2
    rw [conformal_area_density (conformal x x.property)]
    change ‖fderiv ℝ u x 1‖^2*(normGradSqFun g φ x-c*(-2*surfaceGaussianCurvature g x)*φ x^2)=
      (fderiv ℝ F x 1)^2+(fderiv ℝ F x I)^2-c*jacobiPotentialDensity X x*F x^2
    dsimp only [φ]
    linear_combination grad-c*pot*φ x^2
  -- The canonical volume and the planar integral.
  have densityContinuous : Continuous (fun x : N =>
      riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u x) :=
    (continuousOn_riemannianAreaDensity _ N.isOpen
      (smooth.contMDiffOn.of_le (by simp))).comp_continuous continuous_subtype_val
      (fun x => x.property)
  have measurableDensity : Measurable (fun x : N => ENNReal.ofReal
      (riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u x)) :=
    ENNReal.measurable_ofReal.comp densityContinuous.measurable
  have volumeEq : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) g=
      (Measure.comap (Subtype.val : N → ℂ) (MeasureTheory.volume : Measure ℂ)).withDensity
        (fun z => ENNReal.ofReal
          (riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u z)) :=
    riemannianVolumeMeasure_induced_complex_open N euclideanMetric u
      (euclidean_chart_restriction_smooth N u smooth)
      (euclidean_chart_restriction_regular N u regular)
  have embedding : MeasurableEmbedding (Subtype.val : N → ℂ) :=
    N.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel N)
  have outside (z : ℂ) (hz : z∉tsupport F) : E z=0 := by
    have germ := notMem_tsupport_iff_eventuallyEq.mp hz
    have zeroValue : F z=0 := germ.self_of_nhds
    have zeroDerivative : fderiv ℝ F z=0 := by simpa using germ.fderiv_eq
    simp only [E,planePartial,zeroValue,zeroDerivative,_root_.zero_apply,
      zero_pow (by decide : 2≠0),zero_add,mul_zero,sub_zero]
  have energyEq : intrinsicJacobiEnergy g (fun x => c*(-2*surfaceGaussianCurvature g x)) φ=
      ∫ z,E z := by
    calc intrinsicJacobiEnergy g (fun x => c*(-2*surfaceGaussianCurvature g x)) φ
        =∫ x,normGradSqFun g φ x-c*(-2*surfaceGaussianCurvature g x)*φ x^2
          ∂((Measure.comap (Subtype.val : N → ℂ) (MeasureTheory.volume : Measure ℂ)).withDensity
            (fun z => ENNReal.ofReal
              (riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u z))) := by
          unfold intrinsicJacobiEnergy
          rw [volumeEq]
      _=∫ x : N,E x ∂(Measure.comap (Subtype.val : N → ℂ) (MeasureTheory.volume : Measure ℂ)) := by
          rw [integral_withDensity_eq_integral_toReal_smul measurableDensity
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          apply integral_congr_ae
          filter_upwards with x
          rw [ENNReal.toReal_ofReal (riemannianAreaDensity_nonneg _ _ _),smul_eq_mul]
          exact pointwise x
      _=∫ z,E z := by
          rw [← embedding.integral_map,embedding.map_comap]
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hz
          apply outside z
          intro member
          exact hz ⟨⟨z,supportF member⟩,rfl⟩
  exact energyEq

/-- Intrinsic stability of the original immersed patch yields the complete
planar test inequality, with no separation of sheets or sign assumption. -/
theorem weighted_intrinsic_stability_plane_test (N : TopologicalSpace.Opens ℂ) (c:ℝ)
    {u : ℂ→EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z))
    (stable : let g := euclideanChartMetric N u smooth regular
      ∀ f:N→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => c*(-2*surfaceGaussianCurvature g x)) f)
    {F : ℂ→ℝ} (sF : ContDiff ℝ ∞ F) (cF : HasCompactSupport F) (supportF : tsupport F⊆N) :
    0≤∫ z,planeGradientSq F z-c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ u) z*(F z)^2 := by
  rw [←weighted_intrinsic_disk_jacobi_energy N c smooth harmonic conformal regular supportF]
  exact stable _ (sF.contMDiff.comp (contMDiff_subtype_val (I:=𝓘(ℝ,ℂ)) (n:=∞)))
    (compactSupport_restrict_to_containing_open N cF supportF)

end TwoAxisHelicoid.Paper
