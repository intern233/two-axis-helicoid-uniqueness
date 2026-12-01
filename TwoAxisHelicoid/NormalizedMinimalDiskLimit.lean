import TwoAxisHelicoid.CurvatureNormalizedGaussLimit
import TwoAxisHelicoid.ActualFiniteGaussCurvature
import TwoAxisHelicoid.FiniteGaussDifferentialConvergence
import TwoAxisHelicoid.NormalizedPrimitiveConvergence

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- Actual normalized minimal disks with uniformly bounded holomorphic
Gauss coordinates have a nonflat minimal disk limit. Positions and their
spatial differentials converge locally uniformly; the center normal
curvature remains exactly one. -/
theorem normalized_minimal_disk_limit {ι : Type*} (l : Ultrafilter ι)
    (F : ι → ℂ → Fin 3 → ℝ) (G : ι → ℂ → ℂ) {r B : ℝ} (rp : 0<r) (Bp : 0<B)
    (center : ∀ i, F i 0 = 0)
    (analytic : ∀ i, AnalyticOnNhd ℂ (G i) (ball 0 r))
    (bounded : ∀ i z, z∈ball 0 r → ‖G i z‖≤B)
    (derivative : ∀ i z, z∈ball 0 r →
      HasFDerivAt (F i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z)
    (normalization : ∀ i v, ‖fderiv ℝ (euclideanUnitChartNormal (F i)) 0 v‖ =
      ‖coordinateToEuclidean (fderiv ℝ (F i) 0 v)‖) :
    ∃ (g : ℂ → ℂ) (X : ℂ → Fin 3 → ℝ),
      AnalyticOnNhd ℂ g (ball 0 r) ∧ (∀ z∈ball 0 r, ‖g z‖≤B) ∧
      TendstoLocallyUniformlyOn G g (l : Filter ι) (ball 0 r) ∧
      TendstoLocallyUniformlyOn (fun i => deriv (G i)) (deriv g) (l : Filter ι) (ball 0 r) ∧
      4*‖deriv g 0‖=(1+normSq (g 0))^2 ∧ deriv g 0≠0 ∧ X 0=0 ∧
      AnalyticOnNhd ℝ X (ball 0 r) ∧ HarmonicOnNhd X (ball 0 r) ∧
      (∀ z∈ball 0 r, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z ∧
        Function.Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0) ∧
      TendstoLocallyUniformlyOn F X (l : Filter ι) (ball 0 r) ∧
      TendstoLocallyUniformlyOn
        (fun i z => nullRealDerivative (finiteGaussTriple (G i z) 1))
        (fun z => nullRealDerivative (finiteGaussTriple (g z) 1)) (l : Filter ι) (ball 0 r) ∧
      ∀ v : ℂ, ‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖ =
        ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖ := by
  have zero : (0 : ℂ)∈ball 0 r := mem_ball_self rp
  have jet (i : ι) : 4*‖deriv (G i) 0‖=(1+normSq (G i 0))^2 :=
    (actual_finite_gauss_curvature_one_iff isOpen_ball (analytic i) (derivative i) zero).mp
      (normalization i)
  obtain ⟨g, ag, bg, cg, cdg, equation, nonzero⟩ :=
    curvature_normalized_gauss_limit l G isOpen_ball Bp analytic bounded zero jet
  obtain ⟨X, xzero, ax, hx, data⟩ := finite_gauss_disk_primitive ag
  have dx (z : ℂ) (hz : z∈ball 0 r) := (data z hz).1
  have convD := finite_gauss_differential_locally_uniform_limit cg bounded bg
  have convX := normalized_primitive_locally_uniform_limit rp
    (fun i => (center i).trans xzero.symm) derivative dx convD
  exact ⟨g, X, ag, bg, cg, cdg, equation, nonzero, xzero, ax, hx, data, convX, convD,
    (actual_finite_gauss_curvature_one_iff isOpen_ball ag dx zero).mpr equation⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normalized_minimal_disk_limit
