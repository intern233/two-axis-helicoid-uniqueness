import TwoAxisHelicoid.SublinearSeparationLogEquation
import TwoAxisHelicoid.PaperConormalLogEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem the_divergence_form_logarithmic_minimal_graph_equation_implies_the_exact_nondegenerate_polynomial_physical_height_equation {u:ℂ→ℝ}{z:ℂ}(su:ContDiffAt ℝ ∞ u z)(div:SublinearSepLogMinimal u z):physicalLogMinimalEquation u z:=by
  let p:=parabolicD 0 u
  let q:=parabolicD 1 u
  let W:=sublinearSepLogWeight u
  let E(w:ℂ):=Real.exp (-2*w.re)
  have dp:DifferentiableAt ℝ p z:=(parabolicD_smooth_infty su 0).differentiableAt (by simp)
  have dq:DifferentiableAt ℝ q z:=(parabolicD_smooth_infty su 1).differentiableAt (by simp)
  have he:ContDiffAt ℝ 1 (fun y:ℂ=>Real.exp (-y.re)) z:=(sublinear_sep_exp_neg_re_contDiff.of_le (by simp)).contDiffAt
  have sw':ContDiffAt ℝ 1 W z:=((contDiffAt_const.add ((he.mul (graphSlope_smooth (su.of_le (by simp)) 1)).pow 2)).add ((he.mul (graphSlope_smooth (su.of_le (by simp)) I)).pow 2)).sqrt (ne_of_gt (by positivity))
  have sw:=sw'.differentiableAt one_ne_zero
  have wp(y:ℂ):0<W y:=graphAreaWeight_pos _ _
  have sq:(fun w=>W w*W w)=ᶠ[𝓝 z] fun w=>1+E w*((p w)^2+(q w)^2):=by
    apply Eventually.of_forall
    intro w
    change sublinearSepLogWeight u w*sublinearSepLogWeight u w=_
    rw [←pow_two,sublinearSepLogWeight,graphAreaWeight_sq]
    have ex:Real.exp (-2*w.re)=Real.exp (-w.re)^2:=by rw [show -2*w.re= -w.re+(-w.re) by ring,Real.exp_add,pow_two]
    dsimp only [E,p,q,parabolicD]
    rw [ex]
    change 1+(Real.exp (-w.re)*fderiv ℝ u w 1)^2+(Real.exp (-w.re)*fderiv ℝ u w I)^2=1+Real.exp (-w.re)^2*((fderiv ℝ u w 1)^2+(fderiv ℝ u w I)^2)
    ring
  have dE:HasFDerivAt E (E z • ((-2:ℝ) • Complex.reCLM)) z:=((Complex.reCLM.hasFDerivAt.const_smul (-2:ℝ)).exp)
  have coef(i:Fin 2):parabolicD i E z=E z*(-2*(parabolicBasis i).re):=by
    rw [parabolicD,dE.fderiv];rfl
  let A(w:ℂ):=p w^2+q w^2
  have dA:DifferentiableAt ℝ A z:=(dp.pow 2).add (dq.pow 2)
  have hest(i:Fin 2):2*W z*parabolicD i W z=E z*(2*p z*parabolicD i p z+2*q z*parabolicD i q z)+A z*parabolicD i E z:=by
    have eq:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L (parabolicBasis i)) sq.fderiv_eq
    change parabolicD i (fun w=>W w*W w) z=parabolicD i (fun w=>1+E w*A w) z at eq
    rw [parabolicD_mul_jet sw sw] at eq
    have plus:parabolicD i (fun w=>1+E w*A w) z=parabolicD i (fun w=>E w*A w) z:=by
      simp only [parabolicD,fderiv_const_add]
    rw [plus,parabolicD_mul_jet dE.differentiableAt dA] at eq
    have sum:parabolicD i A z=2*p z*parabolicD i p z+2*q z*parabolicD i q z:=by
      have pp:HasFDerivAt A ((2*p z) • fderiv ℝ p z+(2*q z) • fderiv ℝ q z) z:=by
        simpa only [A,Pi.add_def,Nat.cast_ofNat,Nat.reduceSub,pow_one,nsmul_eq_mul] using (dp.hasFDerivAt.pow 2).add (dq.hasFDerivAt.pow 2)
      rw [parabolicD,pp.fderiv];rfl
    rw [sum] at eq
    linarith
  have ex:=hest 0
  have ey:=hest 1
  rw [coef] at ex ey
  have zero:(parabolicBasis 0).re=1:=rfl
  have one:(parabolicBasis 1).re=0:=rfl
  rw [zero,mul_one] at ex
  rw [one,mul_zero,mul_zero,mul_zero,add_zero] at ey
  let X:=sublinearSepLogFluxX u
  let Y:=sublinearSepLogFluxY u
  have xv(w:ℂ):X w*W w=p w:=div_mul_cancel₀ _ (wp w).ne'
  have yv(w:ℂ):Y w*W w=q w:=div_mul_cancel₀ _ (wp w).ne'
  have dx:DifferentiableAt ℝ X z:=(sublinear_sep_log_flux_contDiffAt (su.of_le (by simp))).1.differentiableAt one_ne_zero
  have dy:DifferentiableAt ℝ Y z:=(sublinear_sep_log_flux_contDiffAt (su.of_le (by simp))).2.differentiableAt one_ne_zero
  have mx:=parabolicD_mul_jet dx sw 0
  have my:=parabolicD_mul_jet dy sw 1
  rw [show (fun w=>X w*W w)=p from funext xv] at mx
  rw [show (fun w=>Y w*W w)=q from funext yv] at my
  change parabolicD 0 X z+parabolicD 1 Y z=0 at div
  have fl:W z*(parabolicD 0 p z+parabolicD 1 q z)=p z*parabolicD 0 W z+q z*parabolicD 1 W z:=by
    linear_combination W z*mx+W z*my+(W z)^2*div+parabolicD 0 W z*xv z+parabolicD 1 W z*yv z
  have ww:=sq.eq_of_nhds
  change (1+E z*q z^2)*parabolicD 0 p z-E z*p z*q z*parabolicD 0 q z-E z*p z*q z*parabolicD 1 p z+(1+E z*p z^2)*parabolicD 1 q z+E z*p z*(p z^2+q z^2)=0
  dsimp only [A] at ex ey
  linear_combination W z*fl+(p z/2)*ex+(q z/2)*ey-(parabolicD 0 p z+parabolicD 1 q z)*ww
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_divergence_form_logarithmic_minimal_graph_equation_implies_the_exact_nondegenerate_polynomial_physical_height_equation
