import TwoAxisHelicoid.PaperSpinMarkedBeltramiParts


noncomputable section
namespace TwoAxisHelicoid.Paper
open DifferentialGeometry.Analysis Set
open scoped ComplexConjugate

def spinScalarPlaneEquiv (D : ℂ) (hD : D≠0) : ℂ ≃L[ℝ] ℂ where
  toFun x := D*x
  invFun y := D⁻¹*y
  left_inv x := by simp [hD]
  right_inv x := by simp [hD]
  map_add' _ _ := mul_add _ _ _
  map_smul' r x := by change D*((r:ℂ)*x)=(r:ℂ)*(D*x); ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def spinBeltramiDerivativeEquiv {D m : ℂ} (hD : D≠0) (hm : ‖m‖<1) : ℂ ≃L[ℝ] ℂ :=
  (spinGaugePlane m hm).trans (spinScalarPlaneEquiv D hD)

theorem spinBeltramiDerivativeEquiv_linear {D m : ℂ} (hD : D≠0) (hm : ‖m‖<1) :
    (spinBeltramiDerivativeEquiv hD hm).toContinuousLinearMap = spinWirtingerLinear D (m*D) := by
  ext v
  change D*spinGaugePlane m hm v = _
  rw [spinGaugePlane_apply,spinWirtingerLinear_apply]
  ring

theorem spinBeltramiChart_transition {e f : ℂ ≃ₜ ℂ} {h : ℂ → ℂ} {z s D E m n : ℂ}
    (hD : D≠0) (hm : ‖m‖<1)
    (de : HasFDerivAt e (spinWirtingerLinear D (m*D)) z)
    (df : HasFDerivAt f (spinWirtingerLinear E (n*E)) (h z))
    (dh : HasDerivAt h s z) (cov : n*conj s = m*s) :
    DifferentiableAt ℂ (fun y => f (h (e.symm y))) (e z) := by
  let K := spinBeltramiDerivativeEquiv hD hm
  have eqK : K.toContinuousLinearMap = spinWirtingerLinear D (m*D) := spinBeltramiDerivativeEquiv_linear hD hm
  have eqA : (spinWirtingerLinear E (n*E)).comp (s • (1 : SpinPlaneEnd)) =
      spinWirtingerLinear (E*s) (m*(E*s)) := by
    ext v
    change E*(s*v)+(n*E)*conj (s*v) = (E*s)*v+(m*(E*s))*conj v
    rw [map_mul]
    linear_combination E*conj v*cov
  have hA := df.comp z dh.complexToReal_fderiv
  rw [eqA] at hA
  have heD : HasFDerivAt e.toOpenPartialHomeomorph K.toContinuousLinearMap (e.toOpenPartialHomeomorph.symm (e z)) := by
    change HasFDerivAt e _ (e.symm (e z))
    rwa [e.symm_apply_apply,eqK]
  apply differentiableAt_comp_symm_of_same_beltrami (f:=fun w=>f (h w)) e.toOpenPartialHomeomorph
    (show e z∈Set.univ from trivial) (K:=K) heD (μ:=m)
  · change DifferentiableAt ℝ (fun w=> f (h w)) (e.symm (e z))
    rw [e.symm_apply_apply]
    exact hA.differentiableAt
  · change complexAntilinearPart (fderiv ℝ (⇑f ∘ h) (e.symm (e z))) = m*complexLinearPart (fderiv ℝ (⇑f ∘ h) (e.symm (e z)))
    rw [e.symm_apply_apply,hA.fderiv]
    have hh := spinWirtingerLinear_parts (E*s) (m*(E*s))
    rw [hh.1,hh.2]
  · rw [eqK]
    have hh := spinWirtingerLinear_parts D (m*D)
    rw [hh.1,hh.2]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBeltramiChart_transition
