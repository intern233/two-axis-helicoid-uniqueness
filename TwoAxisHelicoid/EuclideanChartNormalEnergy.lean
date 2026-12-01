import TwoAxisHelicoid.SurfaceMetricOrthonormalBasis
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Submanifold.NormalBundle.DiskWeingartenNorm
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.ChartBridge.Scalar.Gradient
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.LeviCivita.Christoffel.Euclidean

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Bundle Manifold InnerProductSpace
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem euclidean_chart_restriction_smooth
    (N : TopologicalSpace.Opens ℂ) (U : ℂ → EuclideanSpace ℝ (Fin 3))
    (smooth : ContDiffOn ℝ ∞ U N) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (fun q : N => U q) :=
  smooth.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun q => q.property)

theorem euclidean_chart_restriction_regular
    (N : TopologicalSpace.Opens ℂ) (U : ℂ → EuclideanSpace ℝ (Fin 3))
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z)) (q : N) :
    Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q) := by
  rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
  exact regular q q.property

/-- The induced metric of a smooth regular Euclidean coordinate map. -/
def euclideanChartMetric
    (N : TopologicalSpace.Opens ℂ) (U : ℂ → EuclideanSpace ℝ (Fin 3))
    (smooth : ContDiffOn ℝ ∞ U N)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z)) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) N :=
  euclideanMetric.pullback (fun q : N => U q)
    (euclidean_chart_restriction_smooth N U smooth)
    (euclidean_chart_restriction_regular N U regular)

theorem euclideanChartMetric_inner
    (N : TopologicalSpace.Opens ℂ) (U : ℂ → EuclideanSpace ℝ (Fin 3))
    (smooth : ContDiffOn ℝ ∞ U N)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z)) (q : N) (v w : ℂ) :
    (euclideanChartMetric N U smooth regular).inner q v w=
      inner ℝ (fderiv ℝ U q v) (fderiv ℝ U q w) := by
  change inner ℝ
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q v)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q w)=_
  rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
  rfl

/-- The ambient normal energy in an orthonormal induced frame is exactly
the squared second fundamental form. All covariant derivatives are
identified with actual Euclidean derivatives. -/
theorem euclidean_chart_normal_energy_secondForm
    (N : TopologicalSpace.Opens ℂ) (U ν : ℂ → EuclideanSpace ℝ (Fin 3))
    (smooth : ContDiffOn ℝ ∞ U N) (smoothNormal : ContDiffOn ℝ ∞ ν N)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z))
    (unit : ∀ z∈N,inner ℝ (ν z) (ν z)=1)
    (normal : ∀ z∈N,∀ v : ℂ,inner ℝ (ν z) (fderiv ℝ U z v)=0)
    (q : N) :
    let g := euclideanChartMetric N U smooth regular
    (∑ i : Fin 2,‖fderiv ℝ ν q (surfaceMetricOrthonormalBasis g q i)‖^2)=
      euclideanSecondFormNormSq g (fun p : N => U p) q := by
  intro g
  have smoothU := euclidean_chart_restriction_smooth N U smooth
  have injective := euclidean_chart_restriction_regular N U regular
  have sectionOn : ContMDiffOn 𝓘(ℝ,ℂ)
      (𝓘(ℝ,EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))) ∞
      (fun z : ℂ => (⟨U z,ν z⟩ : TangentBundle
        𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) N := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_totalSpace]
    refine ⟨((smooth z hz).contDiffAt (N.isOpen.mem_nhds hz)).contMDiffAt,?_⟩
    simpa only [trivializationAt_model_space_apply,Function.comp_def] using
      ((smoothNormal z hz).contDiffAt (N.isOpen.mem_nhds hz)).contMDiffAt
  have smoothSection : ContMDiff 𝓘(ℝ,ℂ)
      (𝓘(ℝ,EuclideanSpace ℝ (Fin 3)).tangent) ∞
      (fun z : N => (⟨U z,ν z⟩ : TangentBundle
        𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) :=
    sectionOn.comp_contMDiff contMDiff_subtype_val (fun z => z.property)
  have perp (z : N) (v : ℂ) : inner ℝ (ν z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) z v)=0 := by
    rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
    exact normal z z.property v
  have actual := normalVariation_covariantDerivative_norm_sq_complex
    N (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) (by simp) U smoothU injective
    (fun z => ν z) smoothSection (fun z => unit z z.property) perp
    (fun _ : N => (1:ℝ)) contMDiff_const (fun z => ν z) sectionOn
    (fun _ => (one_smul ℝ _).symm) q (surfaceMetricOrthonormalBasis g q)
    (surfaceMetricOrthonormalBasis_inner g q)
  have derivative (v : ℂ) : sourceSectionCovariantDerivative
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) U (fun z => ν z) q v=
      fderiv ℝ ν q v := by
    have identity := sourceSectionCovariantDerivative_chart euclideanMetric N.isOpen
      smooth.contMDiffOn sectionOn q.property v
    simp only [TangentBundle.continuousLinearMapAt_model_space,
      chartChristoffelContraction_euclideanMetric,add_zero] at identity
    change sourceSectionCovariantDerivative
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) U (fun z => ν z) q v=
      fderiv ℝ ν q v at identity
    exact identity
  dsimp only at actual
  let b : Fin 2 → ℂ := fun i => surfaceMetricOrthonormalBasis g q i
  change (∑ i : Fin 2,inner ℝ
    (sourceSectionCovariantDerivative euclideanMetric U (fun z => ν z) q (b i))
    (sourceSectionCovariantDerivative euclideanMetric U (fun z => ν z) q (b i)))=
    g.inner q (gradFun g (fun _ : N => (1:ℝ)) q) (gradFun g (fun _ : N => (1:ℝ)) q)+
      1^2*(∑ i : Fin 2,∑ j : Fin 2,inner ℝ
        (secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
          (surfaceMetricOrthonormalBasis g q i) (surfaceMetricOrthonormalBasis g q j))
        (secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
          (surfaceMetricOrthonormalBasis g q i) (surfaceMetricOrthonormalBasis g q j))) at actual
  change (∑ i : Fin 2,‖fderiv ℝ ν q (b i)‖^2)=_
  simp_rw [derivative] at actual
  simp only [real_inner_self_eq_norm_sq,Operator.gradFun_const,map_zero,
    one_pow,one_mul,zero_add,euclideanSecondFormNormSq,surfaceMetricOrthonormalBasis_apply] at actual ⊢
  refine Eq.trans ?_ actual
  apply Finset.sum_congr rfl
  intro i _
  exact (real_inner_self_eq_norm_sq (fderiv ℝ ν (q:ℂ) (b i))).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_chart_normal_energy_secondForm
