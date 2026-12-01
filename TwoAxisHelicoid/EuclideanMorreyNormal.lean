import TwoAxisHelicoid.EuclideanMorreyCoordinateData
import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.DirectionalSpinFrame
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenSubtype

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

variable {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
  {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
  {U : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The actual cross-product normal of the Euclidean Morrey extension. -/
def euclideanMorreyNormal (U : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  coordinateToEuclidean (harmonicChartNormal (surfaceCartesianEquiv ∘ U) z)

theorem euclidean_morrey_extension_derivative
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {z : ℂ} (inside : z∈Metric.ball (0:ℂ) 1) :
    fderiv ℝ U z=coordinateToEuclidean.comp (fderiv ℝ (surfaceCartesianEquiv ∘ U) z) := by
  have analytic : AnalyticAt ℝ (surfaceCartesianEquiv ∘ U) z :=
    analyticAt_pi_iff.mpr fun j =>
      _root_.HarmonicAt.analyticAt ((euclidean_morrey_extension_coordinate_data hu extension inside).1 j)
  have back : coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ U)=U := by
    funext w
    exact surfaceEuclidean_toCartesian (U w)
  rw [←back]
  exact (coordinateToEuclidean.hasFDerivAt.comp z analytic.differentiableAt.hasFDerivAt).fderiv

/-- At each regular point the computed normal is smooth, has unit length,
and annihilates every actual tangent derivative. -/
theorem euclidean_morrey_normal_data
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {z : ℂ} (inside : z∈Metric.ball (0:ℂ) 1)
    (regular : Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)) :
    ContDiffAt ℝ ∞ (euclideanMorreyNormal U) z ∧
      inner ℝ (euclideanMorreyNormal U z) (euclideanMorreyNormal U z)=1 ∧
      ∀ v : ℂ,inner ℝ (euclideanMorreyNormal U z) (fderiv ℝ U z v)=0 := by
  let X := surfaceCartesianEquiv ∘ U
  obtain ⟨harmonic,conformal⟩ := euclidean_morrey_extension_coordinate_data hu extension inside
  have analytic : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic j)
  obtain ⟨smoothN,_,_,_,_,unit,perp1,perpI⟩ := harmonicChartNormal_data analytic conformal regular
  refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z smoothN.contDiffAt,?_,?_⟩
  · exact (coordinate_euclidean_inner _ _).trans unit
  · intro v
    rw [euclidean_morrey_extension_derivative hu extension inside]
    change inner ℝ (coordinateToEuclidean (harmonicChartNormal X z))
      (coordinateToEuclidean (fderiv ℝ X z v))=0
    rw [coordinate_euclidean_inner,real_linear_complex_expansion (fderiv ℝ X z) v]
    change harmonicChartNormal X z ⬝ᵥ (fderiv ℝ X z) 1=0 at perp1
    change harmonicChartNormal X z ⬝ᵥ (fderiv ℝ X z) I=0 at perpI
    simp only [dotProduct_add,dotProduct_smul,perp1,perpI,smul_zero,add_zero]

/-- Smoothness and regularity of the actual map on any open regular part. -/
theorem euclidean_morrey_regular_restriction
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (fun q : N => U q) ∧
      ∀ q : N,Function.Injective
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q) := by
  obtain ⟨equal,O,openO,inO,smooth⟩ := extension
  refine ⟨smooth.comp_contMDiff contMDiff_subtype_val
    (fun q => inO (Metric.ball_subset_closedBall (inside q.property))),?_⟩
  intro q
  rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
  change Function.Injective (fderiv ℝ U (q:ℂ))
  rw [euclidean_morrey_extension_derivative hu ⟨equal,O,openO,inO,smooth⟩ (inside q.property)]
  intro a b hab
  apply regular q q.property
  exact congrArg surfaceCartesianEquiv hab

/-- A genuine smooth unit normal section, constructed from the disk rather
than assumed in the intrinsic second variation theorem. -/
theorem euclidean_morrey_normal_section
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)) :
    ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,EuclideanSpace ℝ (Fin 3)).tangent) ∞
      (fun q : N => (⟨U q,euclideanMorreyNormal U q⟩ :
        TangentBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ q : N,inner ℝ (euclideanMorreyNormal U q) (euclideanMorreyNormal U q)=1) ∧
      ∀ (q : N) (v : ℂ),inner ℝ (euclideanMorreyNormal U q)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q v)=0 := by
  have data (q : N) := euclidean_morrey_normal_data hu extension
    (inside q.property) (regular q q.property)
  refine ⟨?_,fun q => (data q).2.1,?_⟩
  · intro q
    rw [contMDiffAt_totalSpace]
    refine ⟨(euclidean_morrey_regular_restriction hu extension N inside regular).1 q,?_⟩
    simpa only [trivializationAt_model_space_apply,Function.comp_def] using
      (data q).1.contMDiffAt.comp q (contMDiff_subtype_val.contMDiffAt)
  · intro q v
    rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
    exact (data q).2.2 v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_normal_section
