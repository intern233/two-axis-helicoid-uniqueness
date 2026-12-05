import TwoAxisHelicoid.PaperQuantitativeTransversePlaneProjection
import TwoAxisHelicoid.PaperPlaqueHorizontalInverseChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The projection of a smooth surface immersed into a fixed affine plane is a
local diffeomorphism. The uniform bound controls the ambient speed of every lift. -/
theorem immersed_affine_plane_projection_is_local_diffeomorphism
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (X : M → E3) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (imm : ∀ p, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p))
    {n : E3} (un : ‖n‖ = 1) (d : ℝ) (plane : ∀ p, inner ℝ n (X p) = d) :
    let F := concentrationPlaneProjection un ∘ X
    ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F p ∧
      ∀ v : TangentSpace 𝓘(ℝ,ℂ) p,
        ‖mvfderiv 𝓘(ℝ,ℂ) X p v‖ ≤ 2 * ‖mvfderiv 𝓘(ℝ,ℂ) F p v‖ := by
  dsimp only
  let proj := concentrationPlaneProjection un
  let F := proj ∘ X
  let T := innerSL ℝ n
  have eq : T ∘ X = fun _ => d := funext plane
  intro p
  have sx := (sm p).mdifferentiableAt (by simp)
  have height := mvfderiv_comp p (g:=T) (f:=X) ((show ContDiff ℝ ∞ T from T.contDiff).contMDiff.mdifferentiableAt (by simp)) sx
  rw [eq,mvfderiv_const,mvfderiv_eq_fderiv,T.fderiv] at height
  have mapped := mvfderiv_comp p (g:=proj) (f:=X) ((show ContDiff ℝ ∞ proj from proj.contDiff).contMDiff.mdifferentiableAt (by simp)) sx
  rw [mvfderiv_eq_fderiv,proj.fderiv] at mapped
  have bound (v : TangentSpace 𝓘(ℝ,ℂ) p) :
      ‖mvfderiv 𝓘(ℝ,ℂ) X p v‖ ≤ 2 * ‖mvfderiv 𝓘(ℝ,ℂ) F p v‖ := by
    have orth : inner ℝ (mvfderiv 𝓘(ℝ,ℂ) X p v) n = 0 := by
      rw [real_inner_comm]
      exact (DFunLike.congr_fun height v).symm
    have k := uniform_transverse_tangent_projection_bound un un (δ:=1) (by norm_num)
      (by rw [real_inner_self_eq_norm_sq,un]; norm_num) _ orth
    change ‖_‖ ≤ 2 * ‖mvfderiv 𝓘(ℝ,ℂ) (proj ∘ X) p v‖
    rw [mapped]
    norm_num at k
    exact k
  refine ⟨?_,bound⟩
  have one : Injective (mvfderiv 𝓘(ℝ,ℂ) F p) := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have h := bound v
    rw [hv,norm_zero,mul_zero,norm_le_zero_iff] at h
    exact imm p (h.trans (map_zero _).symm)
  let B : ℂ →L[ℝ] ℂ := mvfderiv 𝓘(ℝ,ℂ) F p
  let E : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective B.toLinearMap
    ⟨one,LinearMap.injective_iff_surjective.mp one⟩).toContinuousLinearEquiv
  have fs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F := proj.contDiff.contMDiff.comp sm
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
    F fs p E ((fs p).mdifferentiableAt (by simp)).hasMFDerivAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersed_affine_plane_projection_is_local_diffeomorphism
