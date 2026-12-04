import TwoAxisHelicoid.PaperLiftedChartRadialDistance
import TwoAxisHelicoid.PaperIntrinsicDifferentialLipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Function Topology Metric Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold NNReal ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Upper bound for the intrinsic radial extent of an actual chart directly
from the Euclidean speed divided by radius, on any immersed surface. -/
theorem physical_radial_distance_on_parameter_disk
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (X:M→E3) (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (radial:∀ p v,k.inner p v v=(‖X p‖^2)⁻¹*‖mvfderiv 𝓘(ℝ,ℂ) X p v‖^2)
    {r C:ℝ} (rp:0<r) (cn:0≤C) (F:ℂ→M)
    (sf:∀ z∈ball (0:ℂ) r,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z)
    (away:∀ z∈ball (0:ℂ) r,X (F z)≠0)
    (speed:∀ z∈ball (0:ℂ) r,∀ v:ℂ,‖fderiv ℝ (X ∘ F) z v‖≤C*‖X (F z)‖*‖v‖) :
    ∀ z∈ball (0:ℂ) r,riemannianEDistOf k (F 0) (F z)≤ENNReal.ofReal (C*r) := by
  let B:ℝ≥0:=⟨C,cn⟩
  have lift:ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 F (ball (0:ℂ) r):=fun z hz=>((sf z hz).of_le (by simp)).contMDiffWithinAt
  have lim(z:ℂ)(hz:z∈ball (0:ℂ) r)(v:ℂ):
      Real.sqrt (k.inner (F z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v))≤(B:ℝ)*‖v‖:=by
    have eq:mvfderiv 𝓘(ℝ,ℂ) X (F z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v)=fderiv ℝ (X ∘ F) z v:=by
      have h:=mvfderiv_comp z ((sx _).mdifferentiableAt (by simp)) ((sf z hz).mdifferentiableAt (by simp))
      rw [mvfderiv_eq_fderiv] at h
      exact (DFunLike.congr_fun h v).symm
    rw [radial,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),eq, inv_mul_eq_div,div_le_iff₀ (norm_pos_iff.mpr (away z hz))]
    change _≤C*‖v‖*‖X (F z)‖
    rw [mul_right_comm]
    exact speed z hz v
  intro z hz
  have est:=riemannian_edist_le_on_convex_source k isOpen_ball lift (Subset.rfl:ball (0:ℂ) r⊆ball 0 r)
    (convex_ball _ _) (C:=B) lim (mem_ball_self rp) hz
  apply est.trans
  rw [edist_dist,dist_zero_left,← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal C*ENNReal.ofReal ‖z‖≤_
  rw [← ENNReal.ofReal_mul cn]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le cn)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_radial_distance_on_parameter_disk
