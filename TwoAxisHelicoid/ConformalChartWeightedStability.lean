import TwoAxisHelicoid.ConformalChartIntrinsicStability

/-!
The weighted conformal transfer of the Jacobi form.

`conformal_chart_weighted_intrinsic_stability` is a copy-with-modification
of `TwoAxisHelicoid.conformal_chart_intrinsic_stability`
(`TwoAxisHelicoid/ConformalChartIntrinsicStability.lean`): the same proof with the
potential multiplied by a real weight `c`. The original has no weighted
form and its potential identity is not exposed as a separate lemma, so the
proof is reproduced with `c` inserted (in the integrand `E`, the pointwise
identity, the energy identity and the Cartesian integrand).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold Bundle InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance weightedChartMeasurableSpace (N : TopologicalSpace.Opens ℂ) :
    MeasurableSpace N := borel N
private local instance weightedChartBorelSpace (N : TopologicalSpace.Opens ℂ) :
    BorelSpace N := ⟨rfl⟩
private local instance weightedChartLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance weightedChartSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- Intrinsic `c`-weighted Jacobi stability from the planar `c`-weighted
inequality, for a harmonic Euclidean-conformal regular chart (any real
weight `c`). Copy-with-modification of `conformal_chart_intrinsic_stability`. -/
theorem conformal_chart_weighted_intrinsic_stability (N : TopologicalSpace.Opens ℂ)
    {u : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z))
    (c : ℝ)
    (planar : ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport (scalarComplexLift v)⊆N →
      0≤ planarQuadraticEnergy
        (fun p => c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ u) (planeComplex p)) v)
    {φ : N → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric N u smooth regular)
      (fun x => -2*c*surfaceGaussianCurvature (euclideanChartMetric N u smooth regular) x) φ := by
  set g := euclideanChartMetric N u smooth regular
  let X := surfaceCartesianEquiv ∘ u
  -- The zero extension of the test.
  let F : ℂ → ℝ := (Subtype.val : N → ℂ).extend φ 0
  have smoothF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.mp (ContMDiff.extend_zero compactφ smoothφ)
  have compactF : HasCompactSupport F := compactφ.extend_zero continuous_subtype_val
  have supportF : tsupport F⊆N :=
    (compactφ.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have restrictF (x : N) : F x=φ x := Subtype.val_injective.extend_apply φ 0 x
  have derivF (x : N) (w : ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) φ x w=fderiv ℝ F x w := by
    have h : φ=fun p : N => F p := funext fun p => (restrictF p).symm
    rw [h,mfderiv_restrict_open,mfderiv_eq_fderiv]
    rfl
  -- The planar test.
  let v : ℝ × ℝ → ℝ := F ∘ Complex.equivRealProdCLM.symm
  have smoothV : ContDiff ℝ ∞ v := smoothF.comp Complex.equivRealProdCLM.symm.contDiff
  have compactV : HasCompactSupport v :=
    compactF.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have lift : scalarComplexLift v=F := by
    funext z
    change F (Complex.equivRealProdCLM.symm (z.re,z.im))=F z
    congr 1
  have stablePlanar := planar v smoothV compactV (by rw [lift]; exact supportF)
  -- Pointwise identification of the intrinsic integrand.
  let E : ℂ → ℝ := fun z => planePartial 1 F z^2+planePartial I F z^2-
    c*jacobiPotentialDensity X z*F z^2
  have pointwise (x : N) : riemannianAreaDensity euclideanMetric u x*
      (normGradSqFun g φ x-(-2*c*surfaceGaussianCurvature g x)*φ x^2)=E x := by
    have hG (a b : ℂ) : g.inner x a b=‖fderiv ℝ u x 1‖^2*⟪a,b⟫ :=
      (euclideanChartMetric_inner N u smooth regular x a b).trans
        (conformal_linear_inner (fderiv ℝ u x) (conformal x x.property).1
          (conformal x x.property).2 a b)
    have grad := conformal_normGradSq g φ x hG (fderiv ℝ F x) (derivF x)
    have pot : (-2*surfaceGaussianCurvature g x)*‖fderiv ℝ u x 1‖^2=jacobiPotentialDensity X x :=
      (conformal_chart_gaussian_density N smooth harmonic conformal regular x).2
    rw [conformal_area_density (conformal x x.property)]
    change ‖fderiv ℝ u x 1‖^2*(normGradSqFun g φ x-(-2*c*surfaceGaussianCurvature g x)*φ x^2)=
      (fderiv ℝ F x 1)^2+(fderiv ℝ F x I)^2-c*jacobiPotentialDensity X x*F x^2
    rw [restrictF x]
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
  have energyEq : intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) φ=
      ∫ z,E z := by
    calc intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) φ
        =∫ x,normGradSqFun g φ x-(-2*c*surfaceGaussianCurvature g x)*φ x^2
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
  have derivativeF (z : ℂ) : fderiv ℝ F z=
      (fderiv ℝ v (z.re,z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap := by
    rw [← lift]
    exact (((smoothV.differentiable (by simp)) (z.re,z.im)).hasFDerivAt.comp z
      Complex.equivRealProdCLM.hasFDerivAt).fderiv
  let P := fun p : ℝ × ℝ => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-
    c*jacobiPotentialDensity X (planeComplex p)*v p^2
  have energyPoint (z : ℂ) : E z=P (Complex.measurableEquivRealProd z) := by
    have first : planePartial 1 F z=fderiv ℝ v (z.re,z.im) (1,0) := by
      change fderiv ℝ F z 1=_
      rw [derivativeF,ContinuousLinearMap.comp_apply]
      rfl
    have second : planePartial I F z=fderiv ℝ v (z.re,z.im) (0,1) := by
      change fderiv ℝ F z I=_
      rw [derivativeF,ContinuousLinearMap.comp_apply]
      rfl
    have value : F z=v (z.re,z.im) := by
      rw [← lift]
      rfl
    have point : planeComplex (z.re,z.im)=z := by
      simp only [planeComplex,mul_comm I,Complex.re_add_im]
    simp only [E,P,first,second,value,point,Complex.measurableEquivRealProd_apply]
  have integralEnergy : (∫ z,E z)=planarQuadraticEnergy
      (fun p => c*jacobiPotentialDensity X (planeComplex p)) v := by
    simp_rw [energyPoint]
    exact Complex.volume_preserving_equiv_real_prod.integral_comp' P
  rw [energyEq,integralEnergy]
  exact stablePlanar

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.conformal_chart_weighted_intrinsic_stability
