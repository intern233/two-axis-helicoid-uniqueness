import TwoAxisHelicoid.ConformalGraphDifference
import TwoAxisHelicoid.GraphMeanCurvature

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

theorem minimalGraphEquation_iff_cartesianOperator {u : ℂ → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 u z) :
    MinimalGraphEquation u z ↔ cartesianMinimalGraphOperator u z=0 := by
  unfold MinimalGraphEquation cartesianMinimalGraphOperator
  simp only [graphSlope_fderiv smooth,graphSlope]

/-- The difference of two actual minimal graphs satisfies a homogeneous
linear elliptic equation. Its coefficients are explicit derivatives of
the two graphs; no zero-order term or separation equation is assumed. -/
theorem minimal_graph_separation_equation {u v : ℂ → ℝ} {z : ℂ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z)
    (mu : MinimalGraphEquation u z) (mv : MinimalGraphEquation v z) :
    let w := fun x => u x-v x
    let p := fderiv ℝ u z 1
    let q := fderiv ℝ u z I
    let r := fderiv ℝ v z 1
    let s := fderiv ℝ v z I
    let H := fderiv ℝ (fderiv ℝ v) z
    let D := fderiv ℝ (fderiv ℝ w) z
    (1+q^2)*D 1 1-2*p*q*D 1 I+(1+p^2)*D I I+
      ((p+r)*H I I-(q+s)*H 1 I)*fderiv ℝ w z 1+
      ((q+s)*H 1 1-(p+r)*H 1 I)*fderiv ℝ w z I=0 := by
  intro w p q r s H D
  have first : fderiv ℝ w z=fderiv ℝ u z-fderiv ℝ v z :=
    ((su.differentiableAt two_ne_zero).hasFDerivAt.sub
      (sv.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have germ : fderiv ℝ w=ᶠ[𝓝 z] (fun x => fderiv ℝ u x-fderiv ℝ v x) := by
    filter_upwards [su.eventually (by norm_num),sv.eventually (by norm_num)] with x hu hv
    exact ((hu.differentiableAt two_ne_zero).hasFDerivAt.sub
      (hv.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have second : D=fderiv ℝ (fderiv ℝ u) z-fderiv ℝ (fderiv ℝ v) z := by
    have du := (su.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
    have dv := (sv.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
    exact ((du.hasFDerivAt.sub dv.hasFDerivAt).congr_of_eventuallyEq germ).fderiv
  have um := (minimalGraphEquation_iff_cartesianOperator su).mp mu
  have vm := (minimalGraphEquation_iff_cartesianOperator sv).mp mv
  change (1+q^2)*fderiv ℝ (fderiv ℝ u) z 1 1-
    2*p*q*fderiv ℝ (fderiv ℝ u) z 1 I+(1+p^2)*fderiv ℝ (fderiv ℝ u) z I I=0 at um
  change (1+s^2)*H 1 1-2*r*s*H 1 I+(1+r^2)*H I I=0 at vm
  rw [second,first]
  simp only [_root_.sub_apply]
  change (1+q^2)*(_-H 1 1)-2*p*q*(_-H 1 I)+(1+p^2)*(_-H I I)+
    ((p+r)*H I I-(q+s)*H 1 I)*(p-r)+
    ((q+s)*H 1 1-(p+r)*H 1 I)*(q-s)=0
  linear_combination um-vm

/-- The principal form of the separation equation has an explicit
ellipticity bound. Small slope gives a quantitative bound without an
existential ellipticity hypothesis. -/
theorem minimal_graph_separation_principal_bounds (p q x y : ℝ) :
    x^2+y^2≤(1+q^2)*x^2-2*p*q*x*y+(1+p^2)*y^2 ∧
    (1+q^2)*x^2-2*p*q*x*y+(1+p^2)*y^2≤(1+p^2+q^2)*(x^2+y^2) := by
  constructor
  · nlinarith [sq_nonneg (q*x-p*y)]
  · nlinarith [sq_nonneg (p*x+q*y)]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_graph_separation_equation
#print axioms TwoAxisHelicoid.minimal_graph_separation_principal_bounds
