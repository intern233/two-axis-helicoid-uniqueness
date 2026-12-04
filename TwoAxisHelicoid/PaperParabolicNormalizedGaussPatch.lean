import TwoAxisHelicoid.PaperQuadraticCenteredGaussDisks
import TwoAxisHelicoid.PaperActualPhysicalGaussPatchJets
import TwoAxisHelicoid.PaperUniformLocalInverseJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem parabolic_normalized_gauss_patch {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {L:Set E3} {y:E3}
    (yn:y≠0) (Q:ActualRegularLimitPatch s a l L y) (g:ℂ→ℂ) {k:ℝ}
    (ga:AnalyticOnNhd ℂ g (ball 0 (1/4096))) (gb:∀z∈ball 0 (1/4096),‖g z‖≤6)
    (der:∀z∈ball 0 (1/4096),HasFDerivAt Q.position ((k*‖y‖) • nullRealDerivative (finiteGaussTriple (g z) 1)) z):
    ∃B:PhysicalGaussPatch k⁻¹,B.W=(fun w=>‖y‖⁻¹ • coordinateToEuclidean (Q.position w)) ∧
      ContDiffAt ℝ ∞ B.W 0 ∧ B.W 0=‖y‖⁻¹ • y ∧
      ∀v:ℂ,fderiv ℝ B.W 0 v=‖y‖⁻¹ • coordinateToEuclidean (fderiv ℝ Q.position 0 v):=by
  let W (w:ℂ):E3:=‖y‖⁻¹ • coordinateToEuclidean (Q.position w)
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have dn:=norm_ne_zero_iff.mpr yn
  have derivatives (z:ℂ) (hz:z∈ball 0 (1/4096)):HasFDerivAt W (physicalNullCoefficient k⁻¹ (finiteGaussTriple (g z) 1)) z:=by
    have H:HasFDerivAt W (‖y‖⁻¹ • coordinateToEuclidean.comp ((k*‖y‖) • nullRealDerivative (finiteGaussTriple (g z) 1))) z:=
      (coordinateToEuclidean.hasFDerivAt.comp z (der z hz)).const_smul (‖y‖⁻¹)
    apply H.congr_fderiv
    ext v j
    change (‖y‖⁻¹ • coordinateToEuclidean ((k*‖y‖) • nullRealDerivative (finiteGaussTriple (g z) 1) v)) j=
      ((k⁻¹)⁻¹ • coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g z) 1) v)) j
    rw [map_smul,smul_smul,show ‖y‖⁻¹*(k*‖y‖)=k by field_simp,inv_inv]
  let B:PhysicalGaussPatch k⁻¹:=⟨W,g,ga,gb,derivatives⟩
  have smoothQ:ContDiffAt ℝ ∞ Q.position 0:=(Q.analytic 0 zero).contDiffAt
  refine ⟨B,rfl,(contDiffAt_const (c:=‖y‖⁻¹)).smul (coordinateToEuclidean.contDiff.contDiffAt.comp 0 smoothQ),?_,?_⟩
  · exact congrArg (‖y‖⁻¹ • ·) Q.center
  · intro v
    have vq:=smoothQ.differentiableAt (by simp)
    exact congrArg (fun T:ℂ→L[ℝ]E3=>T v) ((coordinateToEuclidean.hasFDerivAt.comp 0 vq.hasFDerivAt).const_smul ‖y‖⁻¹).fderiv

theorem parabolic_normalized_patch_uniform_jets {ι:Type*} {a:ℝ} (B:ι→PhysicalGaussPatch a)
    (smooth:∀i,ContDiffAt ℝ ∞ (B i).W 0) (bound:∀i,‖(B i).W 0‖≤1):
    UniformSmoothJetsAt (fun i=>(B i).W) (fun _=>(0:ℂ)):=by
  refine ⟨smooth,?_⟩
  intro n;cases n with
  | zero=>refine ⟨1,fun i=>?_⟩;simpa only [norm_iteratedFDeriv_zero] using bound i
  | succ n=>exact ⟨_,fun i=>(B i).actual_real_jets n (mem_closedBall_self (by norm_num))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_normalized_gauss_patch
#print axioms TwoAxisHelicoid.Paper.parabolic_normalized_patch_uniform_jets
