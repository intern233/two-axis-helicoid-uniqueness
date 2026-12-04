import TwoAxisHelicoid.PaperJointConjugateOperator
import TwoAxisHelicoid.PaperHarmonicChartCrossAction
import TwoAxisHelicoid.RegularChartNormalStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Topology InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace

theorem harmonic_chart_physical_normal_choices {X : ℂ → RawSpatialCoordinates} {z : ℂ}
    (analytic : AnalyticAt ℝ X z) (conformal : ConformalCoordinateDerivatives X z)
    (rank : Injective (fderiv ℝ X z)) (n : E3) (unit : ‖n‖ = 1)
    (orth : ∀ v : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) n = 0) :
    let m := coordinateToEuclidean (harmonicChartNormal X z)
    n = m ∨ n = -m := by
  intro m
  obtain ⟨_,_,_,_,_,normM,nA,nB⟩ := harmonicChartNormal_data analytic conformal rank
  let D := fderiv ℝ X z
  let M := harmonicChartNormal X z
  have um : ‖m‖ = 1 := by
    have h := disk_cartesian_inner M M
    rw [real_inner_self_eq_norm_sq,normM] at h
    nlinarith only [h,norm_nonneg m]
  let T := coordinateToEuclidean.comp D
  have tr : Injective T := surfaceCartesianEquiv.symm.injective.comp rank
  apply regular_plane_unit_normal_choices tr um unit _ orth
  intro v
  change inner ℝ (coordinateToEuclidean (D v)) (coordinateToEuclidean M) = 0
  rw [disk_cartesian_inner,dotProduct_comm]
  rw [real_linear_complex_expansion D v,dotProduct_add,dotProduct_smul,dotProduct_smul]
  change M ⬝ᵥ D 1 = 0 at nA
  change M ⬝ᵥ D Complex.I = 0 at nB
  simp only [nA,nB,smul_zero,add_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_chart_physical_normal_choices

