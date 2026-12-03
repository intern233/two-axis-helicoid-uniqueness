import TwoAxisHelicoid.PaperRadialCoordinatesDifferential
import TwoAxisHelicoid.ImmersionLengthDistance
import TwoAxisHelicoid.IntrinsicSurfaceMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A smooth spatial observable with derivative bounded by the reciprocal
radius is globally 1-Lipschitz for the physical radially rescaled metric.
The estimate is for the usual intrinsic distance, taking the infimum over
all smooth joining paths. -/
theorem observable_edist_le_radial_riemannian {M V:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt (g.inner q v v)=
      ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖)
    {G:E3→V} (sg:∀ z:E3,z≠0 → ContDiffAt ℝ 1 G z)
    (bound:∀ z:E3,z≠0 → ∀ w:E3,‖fderiv ℝ G z w‖≤‖w‖/‖z‖)
    (p q:M) : edist (G (X p)) (G (X q))≤riemannianEDistOf g p q := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) 1 (G ∘ X) :=
    fun m=>(sg _ (away m)).contMDiffAt.comp m (sx m)
  change edist ((G ∘ X) p) ((G ∘ X) q)≤Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q
  apply edist_le_riemannianEDist_of_differential_bound smooth _ p q
  intro m v
  have gm := (sg _ (away m)).contMDiffAt.mdifferentiableAt one_ne_zero
  rw [mvfderiv_comp_apply m gm (sx.mdifferentiable one_ne_zero m) v,mvfderiv_eq_fderiv]
  change ‖fderiv ℝ G (X m) (mvfderiv 𝓘(ℝ,ℂ) X m v)‖≤_
  have normv : ‖v‖=Real.sqrt (g.inner m v v) := norm_eq_sqrt_real_inner v
  rw [normv,speed]
  exact bound _ (away m) _

end TwoAxisHelicoid.Paper
