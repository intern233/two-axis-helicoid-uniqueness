import TwoAxisHelicoid.WeierstrassLogGauss
import TwoAxisHelicoid.PaperTheActualPrescribedChartNullVectorControlsEveryHolomorphicAssociateOfTheOriginalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

def exponentialGaussAssociatePrimitive (c b w:ℂ):Fin 3→ℂ:=
  ![-cosh (w+c)*b,I*sinh (w+c)*b,w*b]

theorem exponential_gauss_associate_complex_derivative (c b w:ℂ):
    HasDerivAt (exponentialGaussAssociatePrimitive c b) (weierstrassTriple (exp (w+c)) b) w:=by
  have add:HasDerivAt (fun z:ℂ=>z+c) 1 w:=(hasDerivAt_id w).add_const c
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have h:=(((Complex.hasDerivAt_cosh (w+c)).comp w add).neg).mul_const b
    convert h using 1
    · rfl
    change ((exp (w+c))⁻¹-exp (w+c))/2*b= -(sinh (w+c)*1)*b
    rw [sinh,exp_neg];ring
  · have h:=(((Complex.hasDerivAt_sinh (w+c)).comp w add).const_mul I).mul_const b
    convert h using 1
    · rfl
    change I*((exp (w+c))⁻¹+exp (w+c))/2*b=I*(cosh (w+c)*1)*b
    rw [cosh,exp_neg];ring
  · exact (hasDerivAt_id w).mul_const b |>.congr_deriv (one_mul b)

theorem the_real_primitive_of_the_complete_exponential_gauss_associate_is_an_entire_harmonic_immersion_with_no_constant_nonzero_linear_height
    (c:ℂ){b:ℂ}(bn:b≠0):
    let H:=exponentialGaussAssociatePrimitive c b
    let Z:=fun z=>coordinateToEuclidean (coordinateRealPart (H z))
    (∀w,HarmonicAt Z w) ∧ (∀w,Injective (fderiv ℝ Z w)) ∧
    (∀w,fderiv ℝ Z w=coordinateToEuclidean.comp (nullRealDerivative (weierstrassTriple (exp (w+c)) b))) ∧
    ∀m:E3,(∀w,inner ℝ m (Z w)=inner ℝ m (Z 0))→m=0:=by
  intro H Z
  have der(w):=exponential_gauss_associate_complex_derivative c b w
  have diff:Differentiable ℂ H:=fun w=>(der w).differentiableAt
  have eq(w):fderiv ℝ Z w=coordinateToEuclidean.comp (nullRealDerivative (weierstrassTriple (exp (w+c)) b)):=
    (coordinateToEuclidean.hasFDerivAt.comp w (realPart_primitive_hasFDerivAt (der w))).fderiv
  refine ⟨fun w=>((diff.analyticAt w).harmonicAt.comp_CLM coordinateRealPart).comp_CLM coordinateToEuclidean,?_,eq,?_⟩
  · intro w
    have nz:weierstrassTriple (exp (w+c)) b≠0:=fun h=>bn (congrFun h 2)
    have nu:ComplexNull (weierstrassTriple (exp (w+c)) b):=by
      let g:=exp (w+c);have gn:g≠0:=exp_ne_zero _
      change ((g⁻¹-g)/2*b)^2+(I*(g⁻¹+g)/2*b)^2+b^2=0
      field_simp
      linear_combination (g^2+1)^2*b^2*Complex.I_sq
    rw [eq]
    exact surfaceCartesianEquiv.symm.injective.comp (nullRealDerivative_injective nu nz)
  intro m bounded
  have orth(w v:ℂ):inner ℝ m (coordinateToEuclidean (nullRealDerivative (weierstrassTriple (exp (w+c)) b) v))=0:=by
    let T:=innerSL ℝ m
    have dx:=T.hasFDerivAt.comp w (coordinateToEuclidean.hasFDerivAt.comp w (realPart_primitive_hasFDerivAt (der w)))
    have dd:HasFDerivAt (𝕜:=ℝ) (T ∘ Z) 0 w:=(hasFDerivAt_const (𝕜:=ℝ) (T (Z 0)) w).congr_of_eventuallyEq (.of_forall bounded)
    exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) (dx.unique dd)
  have all(g:ℂ)(gn:g≠0)(v:ℂ):inner ℝ m (coordinateToEuclidean (nullRealDerivative (weierstrassTriple g b) v))=0:=by
    simpa only [sub_add_cancel,exp_log gn] using orth (log g-c) v
  have west:=all 1 one_ne_zero (I/b)
  have north:=all 1 one_ne_zero b⁻¹
  have east:=all I I_ne_zero (I/b)
  have zz(v:ℂ)(j:Fin 3):nullRealDerivative (weierstrassTriple (1:ℂ) b) v j=(v*(![0,I*b,b]:Fin 3→ℂ) j).re:=by
    fin_cases j <;> simp [weierstrassTriple,nullRealDerivative_apply]
  have xx(v:ℂ)(j:Fin 3):nullRealDerivative (weierstrassTriple I b) v j=(v*(![-I*b,0,b]:Fin 3→ℂ) j).re:=by
    fin_cases j <;> simp [weierstrassTriple,nullRealDerivative_apply,Complex.inv_I]
    ring_nf
  rw [inner_eq_dot] at west north east
  change WithLp.ofLp m ⬝ᵥ (nullRealDerivative (weierstrassTriple (1:ℂ) b) (I/b))=0 at west
  change WithLp.ofLp m ⬝ᵥ (nullRealDerivative (weierstrassTriple (1:ℂ) b) b⁻¹)=0 at north
  change WithLp.ofLp m ⬝ᵥ (nullRealDerivative (weierstrassTriple I b) (I/b))=0 at east
  simp only [dotProduct,Fin.sum_univ_three,zz] at west north
  simp only [dotProduct,Fin.sum_univ_three,xx] at east
  change m 0*(I/b*0).re+m 1*(I/b*(I*b)).re+m 2*(I/b*b).re=0 at west
  change m 0*(b⁻¹*0).re+m 1*(b⁻¹*(I*b)).re+m 2*(b⁻¹*b).re=0 at north
  change m 0*(I/b*(-I*b)).re+m 1*(I/b*0).re+m 2*(I/b*b).re=0 at east
  have a:I/b*(I*b)= -1:=by field_simp;exact Complex.I_sq
  have a':I/b*(-I*b)=1:=by rw [neg_mul,mul_neg,a,neg_neg]
  have a₂:I/b*b=I:=div_mul_cancel₀ _ bn
  have a₃:b⁻¹*(I*b)=I:=by field_simp
  rw [a,a₂] at west
  rw [a',a₂] at east
  rw [a₃,inv_mul_cancel₀ bn] at north
  simp at west north east
  apply PiLp.ext
  intro j;fin_cases j <;> simp_all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_real_primitive_of_the_complete_exponential_gauss_associate_is_an_entire_harmonic_immersion_with_no_constant_nonzero_linear_height
