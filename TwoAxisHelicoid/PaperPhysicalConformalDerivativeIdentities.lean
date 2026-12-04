import TwoAxisHelicoid.PaperActualConformalDiskCurvatureGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

/-- Differentiating the true conformal metric gives the tangential
Cauchy--Riemann relations for its physical second jets. Harmonicity
gives the remaining diagonal second derivative. -/
theorem physical_harmonic_conformal_second_jet_identities {Z:ℂ→E3}{z:ℂ}
    (sm:ContDiffAt ℝ ∞ Z z)(har:HarmonicAt Z z)
    (iso:∀ᶠ u in 𝓝 z,inner ℝ (fderiv ℝ Z u 1) (fderiv ℝ Z u I)=0 ∧ ‖fderiv ℝ Z u 1‖=‖fderiv ℝ Z u I‖):
    let D:=fderiv ℝ Z z
    let Q:=fderiv ℝ (fderiv ℝ Z) z
    Q I 1=Q 1 I ∧ Q I I= -Q 1 1 ∧
      inner ℝ (Q 1 1) (D 1)=inner ℝ (Q 1 I) (D I) ∧ inner ℝ (Q 1 1) (D I)= -inner ℝ (Q 1 I) (D 1):=by
  intro D Q
  have dd:=(sm.fderiv_right (m:=1) (by simp)).differentiableAt (by norm_num)
  have jet(v:ℂ):HasFDerivAt (fun u=>fderiv ℝ Z u v) ((ContinuousLinearMap.apply ℝ E3 v).comp Q) z:=
    (ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp z dd.hasFDerivAt
  have eqA:(fun u=>inner ℝ (fderiv ℝ Z u 1) (fderiv ℝ Z u 1))=ᶠ[𝓝 z] fun u=>inner ℝ (fderiv ℝ Z u I) (fderiv ℝ Z u I):=by
    filter_upwards [iso] with u h
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.2]
  have eqB:(fun u=>inner ℝ (fderiv ℝ Z u 1) (fderiv ℝ Z u I))=ᶠ[𝓝 z] fun _=>0:=iso.mono fun _ h=>h.1
  have e₁:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L 1) (((jet 1).inner ℝ (jet 1)).unique (((jet I).inner ℝ (jet I)).congr_of_eventuallyEq eqA))
  have e₂:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L 1) (((jet 1).inner ℝ (jet I)).unique ((hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq eqB))
  change inner ℝ (D 1) (Q 1 1)+inner ℝ (Q 1 1) (D 1)=inner ℝ (D I) (Q 1 I)+inner ℝ (Q 1 I) (D I) at e₁
  change inner ℝ (D 1) (Q 1 I)+inner ℝ (Q 1 1) (D I)=0 at e₂
  rw [real_inner_comm (Q 1 1) (D 1),real_inner_comm (Q 1 I) (D I)] at e₁
  rw [real_inner_comm (Q 1 I) (D 1)] at e₂
  refine ⟨(sm.isSymmSndFDerivAt (by simp)).eq I 1,?_,by linarith,by linarith⟩
  have lap:=har.2.self_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.zero_apply] at lap
  change Q 1 1+Q I I=0 at lap
  exact eq_neg_of_add_eq_zero_right lap
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_harmonic_conformal_second_jet_identities
