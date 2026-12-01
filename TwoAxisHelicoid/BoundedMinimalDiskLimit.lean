import TwoAxisHelicoid.NormalizedMinimalDiskLimit

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- Actual centered conformal minimal disks with uniformly bounded
Gauss coordinates have an analytic immersed minimal limit. No lower
curvature bound or curvature normalization is required, so this also
applies to the regular part of a geometric blowdown. -/
theorem bounded_gauss_minimal_disk_limit {ι : Type*} (l : Ultrafilter ι)
    (F : ι → ℂ → Fin 3 → ℝ) (G : ι → ℂ → ℂ) {r B : ℝ} (rp : 0<r) (Bp : 0<B)
    (center : ∀ i, F i 0=0)
    (analytic : ∀ i, AnalyticOnNhd ℂ (G i) (ball 0 r))
    (bounded : ∀ i z, z∈ball 0 r → ‖G i z‖≤B)
    (derivative : ∀ i z, z∈ball 0 r →
      HasFDerivAt (F i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z) :
    ∃ (g : ℂ → ℂ) (X : ℂ → Fin 3 → ℝ),
      AnalyticOnNhd ℂ g (ball 0 r) ∧ (∀ z∈ball 0 r, ‖g z‖≤B) ∧
      TendstoLocallyUniformlyOn G g (l : Filter ι) (ball 0 r) ∧
      TendstoLocallyUniformlyOn (fun i => deriv (G i)) (deriv g) (l : Filter ι) (ball 0 r) ∧
      X 0=0 ∧ AnalyticOnNhd ℝ X (ball 0 r) ∧ HarmonicOnNhd X (ball 0 r) ∧
      (∀ z∈ball 0 r, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z ∧
        Function.Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0) ∧
      TendstoLocallyUniformlyOn F X (l : Filter ι) (ball 0 r) ∧
      TendstoLocallyUniformlyOn
        (fun i z => nullRealDerivative (finiteGaussTriple (G i z) 1))
        (fun z => nullRealDerivative (finiteGaussTriple (g z) 1)) (l : Filter ι) (ball 0 r) := by
  obtain ⟨g,ag,bg,cg,cdg⟩ := bounded_holomorphic_family_derivative_limit l G isOpen_ball Bp
    (fun i => (analytic i).differentiableOn) bounded
  obtain ⟨X,xzero,ax,hx,data⟩ := finite_gauss_disk_primitive ag
  have dx (z : ℂ) (hz : z∈ball 0 r) := (data z hz).1
  have convD := finite_gauss_differential_locally_uniform_limit cg bounded bg
  have convX := normalized_primitive_locally_uniform_limit rp
    (fun i => (center i).trans xzero.symm) derivative dx convD
  exact ⟨g,X,ag,bg,cg,cdg,xzero,ax,hx,data,convX,convD⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.bounded_gauss_minimal_disk_limit
