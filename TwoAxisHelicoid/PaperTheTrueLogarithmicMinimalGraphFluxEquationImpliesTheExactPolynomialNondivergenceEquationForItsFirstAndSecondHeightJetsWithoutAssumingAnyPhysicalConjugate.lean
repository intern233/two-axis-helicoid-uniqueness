import TwoAxisHelicoid.PaperEveryTrueAngularRotationAndVerticalTranslationOfOneShallowLogarithmicMinimalGraphPreservesItsPhysicalSlopeBoundAndExactNonlinearFluxEquation
import TwoAxisHelicoid.PaperLogDifferenceCoefficientAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem every_actual_smooth_logarithmic_minimal_graph_satisfies_its_full_polynomial_nonlinear_jet_equation_from_zero_physical_mean_curvature_alone
    (h:ℂ→ℝ)(z:ℂ)(sm:ContDiffAt ℝ ∞ h z)(curv:coordinateMeanCurvature (logarithmicGraph h) z=0):
    physicalLogMinimalEquation h z:=by
  let p:=parabolicD 0 h
  let q:=parabolicD 1 h
  let E(w:ℂ):=Real.exp (-2*w.re)
  let A(w:ℂ):=p w^2+q w^2
  let W(w:ℂ):=Real.sqrt (1+E w*A w)
  have dp:DifferentiableAt ℝ p z:=(parabolicD_smooth_infty sm 0).differentiableAt (by simp)
  have dq:DifferentiableAt ℝ q z:=(parabolicD_smooth_infty sm 1).differentiableAt (by simp)
  have dE:HasFDerivAt E (E z • ((-2:ℝ) • Complex.reCLM)) z:=((Complex.reCLM.hasFDerivAt.const_smul (-2:ℝ)).exp)
  have da: DifferentiableAt ℝ A z:=(dp.pow 2).add (dq.pow 2)
  have wa(w:ℂ):0<1+E w*A w:=by dsimp [E,A];positivity
  have wp(w:ℂ):0<W w:=Real.sqrt_pos.mpr (wa w)
  have dw:DifferentiableAt ℝ W z:=((differentiableAt_const (𝕜:=ℝ) (c:=1)).add (dE.differentiableAt.mul da)).sqrt (wa z).ne'
  have ww(w:ℂ):W w*W w=1+E w*A w:=by rw [←sq];exact Real.sq_sqrt (wa w).le
  have equalW(w:ℂ):sublinearSepLogWeight h w=W w:=by
    have el:Real.exp (-2*w.re)=Real.exp (-w.re)^2:=by rw [←Real.exp_nat_mul];congr 1;push_cast;ring
    change Real.sqrt (1+(Real.exp (-w.re)*p w)^2+(Real.exp (-w.re)*q w)^2)=Real.sqrt (1+Real.exp (-2*w.re)*(p w^2+q w^2))
    rw [el];congr 1;ring
  let U(w:ℂ):=p w/W w
  let V(w:ℂ):=q w/W w
  have iw:DifferentiableAt ℝ (fun w=> (W w)⁻¹) z:=(hasDerivAt_inv (wp z).ne').differentiableAt.comp z dw
  have dU:DifferentiableAt ℝ U z:=by simpa only [U,div_eq_mul_inv] using! dp.fun_mul iw
  have dV:DifferentiableAt ℝ V z:=by simpa only [V,div_eq_mul_inv] using! dq.fun_mul iw
  have up(w:ℂ):W w*U w=p w:=by dsimp only [U];field_simp [(wp w).ne']
  have vp(w:ℂ):W w*V w=q w:=by dsimp only [V];field_simp [(wp w).ne']
  have flux:=the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point (sm.of_le (by simp)) curv
  have eU:sublinearSepLogFluxX h=U:=by funext w;change p w/sublinearSepLogWeight h w=p w/W w;rw [equalW]
  have eV:sublinearSepLogFluxY h=V:=by funext w;change q w/sublinearSepLogWeight h w=q w/W w;rw [equalW]
  rw [SublinearSepLogMinimal,eU,eV] at flux
  change parabolicD 0 U z+parabolicD 1 V z=0 at flux
  have du:=parabolicD_mul_jet dw dU 0
  have dv:=parabolicD_mul_jet dw dV 1
  rw [show (fun w=>W w*U w)=p from funext up] at du
  rw [show (fun w=>W w*V w)=q from funext vp] at dv
  have bal:W z*(parabolicD 0 p z+parabolicD 1 q z)=p z*parabolicD 0 W z+q z*parabolicD 1 W z:=by
    linear_combination W z*du + W z*dv + (W z)^2*flux + parabolicD 0 W z*(up z) + parabolicD 1 W z*(vp z)
  have hest(i:Fin 2):2*W z*parabolicD i W z=E z*(2*p z*parabolicD i p z+2*q z*parabolicD i q z)+A z*(E z*(-2*(parabolicBasis i).re)):=by
    have eq:=congrArg (fun g:ℂ→ℝ=>parabolicD i g z) (funext ww)
    change parabolicD i (fun w=>W w*W w) z=parabolicD i (fun w=>1+E w*A w) z at eq
    rw [parabolicD_mul_jet dw dw] at eq
    have plus:parabolicD i (fun w=>1+E w*A w) z=parabolicD i (fun w=>E w*A w) z:=by simp only [parabolicD,fderiv_const_add]
    rw [plus,parabolicD_mul_jet dE.differentiableAt da] at eq
    have aa:HasFDerivAt A ((2*p z) • fderiv ℝ p z+(2*q z) • fderiv ℝ q z) z:=by
      simpa only [A,Pi.add_def,Nat.cast_ofNat,Nat.reduceSub,pow_one,nsmul_eq_mul] using (dp.hasFDerivAt.pow 2).add (dq.hasFDerivAt.pow 2)
    have aa':parabolicD i A z=2*p z*parabolicD i p z+2*q z*parabolicD i q z:=by rw [parabolicD,aa.fderiv];rfl
    have ee:parabolicD i E z=E z*(-2*(parabolicBasis i).re):=by rw [parabolicD,dE.fderiv];rfl
    rw [aa',ee] at eq
    linarith
  have ex:=hest 0
  have ey:=hest 1
  have W2:=ww z
  change (1+E z*q z^2)*parabolicD 0 p z-E z*p z*q z*parabolicD 0 q z-E z*p z*q z*parabolicD 1 p z+
    (1+E z*p z^2)*parabolicD 1 q z+E z*p z*(p z^2+q z^2)=0
  rw [show (parabolicBasis 0).re=1 from rfl] at ex
  rw [show (parabolicBasis 1).re=0 from rfl] at ey
  dsimp only [A] at ex ey W2
  linear_combination W z*bal -(parabolicD 0 p z+parabolicD 1 q z)*W2 + (p z/2)*ex + (q z/2)*ey
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_smooth_logarithmic_minimal_graph_satisfies_its_full_polynomial_nonlinear_jet_equation_from_zero_physical_mean_curvature_alone
