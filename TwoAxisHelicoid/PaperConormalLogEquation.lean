import TwoAxisHelicoid.PaperParabolicSeparationOperator
import TwoAxisHelicoid.MinimalGraphClosedForm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- The logarithmic coordinate equation for a height u on the
physical graph of exp(z) is polynomial in its first and second jets. -/
def physicalLogMinimalEquation (u:ℂ→ℝ)(z:ℂ):Prop:=
  let p:=parabolicD 0 u z
  let q:=parabolicD 1 u z
  let E:=Real.exp (-2*z.re)
  (1+E*q^2)*parabolicD 0 (parabolicD 0 u) z
    -E*p*q*parabolicD 0 (parabolicD 1 u) z-E*p*q*parabolicD 1 (parabolicD 0 u) z
    +(1+E*p^2)*parabolicD 1 (parabolicD 1 u) z+E*p*(p^2+q^2)=0

theorem parabolicD_smooth_infty {u:ℂ→ℝ}{z:ℂ}(hu:ContDiffAt ℝ ∞ u z)(i:Fin 2):
    ContDiffAt ℝ ∞ (parabolicD i u) z:=(hu.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem parabolicD_commute {u:ℂ→ℝ}{z:ℂ}(hu:ContDiffAt ℝ ∞ u z)(i j:Fin 2):
    parabolicD i (parabolicD j u) z=parabolicD j (parabolicD i u) z:=by
  have h2:=hu.of_le (by simp : (2:ℕ∞ω)≤∞)
  change fderiv ℝ (graphSlope u (parabolicBasis j)) z (parabolicBasis i)=
    fderiv ℝ (graphSlope u (parabolicBasis i)) z (parabolicBasis j)
  rw [graphSlope_fderiv h2,graphSlope_fderiv h2]
  exact (h2.isSymmSndFDerivAt (by simp)).eq _ _

theorem parabolicD_mul_jet {u v:ℂ→ℝ}{z:ℂ}(hu:DifferentiableAt ℝ u z)(hv:DifferentiableAt ℝ v z)(i:Fin 2):
    parabolicD i (fun w=>u w*v w) z=u z*parabolicD i v z+v z*parabolicD i u z:=by
  change fderiv ℝ (u*v) z (parabolicBasis i)=_
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  rfl

/-- Mixed derivative symmetry for the genuine height conjugate
turns the oriented conormal identities into the second-order minimal
graph equation, with no global graph or orientation assumptions. -/
theorem physical_log_equation_of_conormal_germs {u v W:ℂ→ℝ}{z:ℂ}{σ:ℝ}
    (su:ContDiffAt ℝ ∞ u z)(sv:ContDiffAt ℝ ∞ v z)(sw:DifferentiableAt ℝ W z)
    (sn:σ≠0)
    (sq:(fun w=>W w*W w)=ᶠ[𝓝 z] fun w=>1+Real.exp (-2*w.re)*((parabolicD 0 u w)^2+(parabolicD 1 u w)^2))
    (first:(fun w=>W w*parabolicD 0 v w)=ᶠ[𝓝 z] fun w=> -σ*parabolicD 1 u w)
    (second:(fun w=>W w*parabolicD 1 v w)=ᶠ[𝓝 z] fun w=>σ*parabolicD 0 u w):physicalLogMinimalEquation u z:=by
  let p:=parabolicD 0 u
  let q:=parabolicD 1 u
  let U:=parabolicD 0 v
  let V:=parabolicD 1 v
  let E(w:ℂ):=Real.exp (-2*w.re)
  have dp:DifferentiableAt ℝ p z:=(parabolicD_smooth_infty su 0).differentiableAt (by simp)
  have dq:DifferentiableAt ℝ q z:=(parabolicD_smooth_infty su 1).differentiableAt (by simp)
  have dU:DifferentiableAt ℝ U z:=(parabolicD_smooth_infty sv 0).differentiableAt (by simp)
  have dV:DifferentiableAt ℝ V z:=(parabolicD_smooth_infty sv 1).differentiableAt (by simp)
  have dE:HasFDerivAt E (E z • ((-2:ℝ) • Complex.reCLM)) z:=((Complex.reCLM.hasFDerivAt.const_smul (-2:ℝ)).exp)
  have coef(i:Fin 2):parabolicD i E z=E z*(-2*(parabolicBasis i).re):=by
    rw [parabolicD,dE.fderiv];rfl
  have prod(i:Fin 2){f g f' g':ℂ→ℝ}(df:DifferentiableAt ℝ f z)(dg:DifferentiableAt ℝ g z)
      (df':DifferentiableAt ℝ f' z)(dg':DifferentiableAt ℝ g' z)(eq:(fun w=>f w*g w)=ᶠ[𝓝 z] fun w=>f' w*g' w):
      f z*parabolicD i g z+g z*parabolicD i f z=f' z*parabolicD i g' z+g' z*parabolicD i f' z:=by
    rw [←parabolicD_mul_jet df dg,←parabolicD_mul_jet df' dg']
    exact congrArg (fun L:ℂ→L[ℝ]ℝ=>L (parabolicBasis i)) eq.fderiv_eq
  have cder(i:Fin 2)(c:ℝ):parabolicD i (fun _:ℂ=>c) z=0:=by simp [parabolicD]
  have dx:=prod 0 sw dV (differentiableAt_const σ) dp second
  have dy:=prod 1 sw dU (differentiableAt_const (-σ)) dq first
  rw [cder,mul_zero,add_zero] at dx dy
  have mixed:parabolicD 0 V z=parabolicD 1 U z:=parabolicD_commute sv 0 1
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
  have wx:W z*U z= -σ*q z:=first.eq_of_nhds
  have wy:W z*V z=σ*p z:=second.eq_of_nhds
  have ww:W z*W z=1+E z*(p z^2+q z^2):=sq.eq_of_nhds
  change (1+E z*q z^2)*parabolicD 0 p z-E z*p z*q z*parabolicD 0 q z-E z*p z*q z*parabolicD 1 p z+
    (1+E z*p z^2)*parabolicD 1 q z+E z*p z*(p z^2+q z^2)=0
  apply (mul_eq_zero.mp (show (σ*2)*((1+E z*q z^2)*parabolicD 0 p z-E z*p z*q z*parabolicD 0 q z-
    E z*p z*q z*parabolicD 1 p z+(1+E z*p z^2)*parabolicD 1 q z+E z*p z*(p z^2+q z^2))=0 from ?_)).resolve_left (mul_ne_zero sn (by norm_num))
  dsimp only [A] at ex ey
  linear_combination
    -2*(W z)^2*dx + 2*(W z)^2*dy + 2*(W z)^3*mixed
    -2*σ*(parabolicD 0 p z+parabolicD 1 q z)*ww
    +2*W z*(parabolicD 0 W z)*wy -2*W z*(parabolicD 1 W z)*wx +σ*p z*ex+σ*q z*ey
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_log_equation_of_conormal_germs
