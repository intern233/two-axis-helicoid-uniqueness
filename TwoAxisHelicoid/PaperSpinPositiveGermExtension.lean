import TwoAxisHelicoid.PaperSpinIdentityJetExtension
import TwoAxisHelicoid.PaperSpinLinearJetPathTransport
import TwoAxisHelicoid.PaperSpinPositivePlaneMatrixPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

/-- Realize an arbitrary positive smooth plane germ as a global diffeomorphism
with support in any prescribed disk. All higher derivatives of the original
germ are retained because the actual functions coincide on a neighborhood. -/
theorem spin_extend_positive_plane_germ {f:ℂ→ℂ} (center:f 0=0)
    (sm:∀ᶠ x in 𝓝 0,ContDiffAt ℝ ∞ f x) (positive:0<LinearMap.det (fderiv ℝ f 0).toLinearMap)
    {R:ℝ} (rp:0<R):∃ H:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ,(H:ℂ→ℂ)=ᶠ[𝓝 0] f ∧ ∀x,R≤‖x‖→H x=x := by
  let T:=fderiv ℝ f 0
  obtain ⟨P,cP,idP,endP⟩:=spin_positive_matrix_path T positive
  let L:=P 1
  have start:SpinRealizedLinearJet R (P 0).toContinuousLinearMap:=idP ▸ spin_identity_linear_jet R
  obtain ⟨H,lh,off⟩:=spin_linear_jet_path_transport rp P cP 0 start 1
  let g:=L.symm ∘ f
  have gc:g 0=0:=by dsimp [g];rw [center,map_zero]
  have gs:∀ᶠ z in 𝓝 (0:ℂ),ContDiffAt ℝ ∞ g z:=sm.mono (fun z h=>L.symm.contDiff.contDiffAt.comp z h)
  have dg:fderiv ℝ g 0=ContinuousLinearMap.id ℝ ℂ:=by
    have q:fderiv ℝ g 0=L.symm.toContinuousLinearMap.comp T:=
      (L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 ((sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [q,←endP]
    ext w
    exact L.symm_apply_apply w
  obtain ⟨K,k,ko⟩:=spin_extend_identity_jet gc gs dg rp
  refine ⟨K.trans H,?_,fun x hx=>(congrArg H (ko x hx)).trans (off x hx)⟩
  have ct:Tendsto g (𝓝 0) (𝓝 0):=by simpa only [gc] using gs.self_of_nhds.continuousAt.tendsto
  filter_upwards [k,ct lh] with x kx hx
  exact (congrArg H kx).trans (hx.trans (L.apply_symm_apply _))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_extend_positive_plane_germ
