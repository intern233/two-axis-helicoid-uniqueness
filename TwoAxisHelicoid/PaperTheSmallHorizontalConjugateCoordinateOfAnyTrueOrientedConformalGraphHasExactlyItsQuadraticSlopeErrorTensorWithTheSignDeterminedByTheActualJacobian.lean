import TwoAxisHelicoid.PaperTheHorizontalConjugateCoordinateErrorTensorOfAMinimalGraphIsQuadraticInItsSlopeAndItsDifferenceOnTwoActualSlopesIsLinearInTheirSeparationGradient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Exact Jacobian algebra of a Cartesian graph in an arbitrary genuine conformal disk parameter. The sign chooses the small horizontal component and leaves a sign-independent exact slope tensor. -/
theorem the_signed_quarter_turn_of_the_true_conformal_inverse_graph_disk_gives_exactly_the_quadratic_horizontal_error_tensor
    (L V:ℂ→L[ℝ]ℂ)(p:ℂ)(c:ℝ)(lx:L (V 1)=1)(ly:L (V I)=I)
    (xx:c*‖V 1‖^2=1+p.re^2)(yy:c*‖V I‖^2=1+p.im^2)(xy:c*inner ℝ (V 1) (V I)=p.re*p.im):
    let j:=c*((V 1).re*(V I).im-(V 1).im*(V I).re)
    |j|=horizontalGraphAreaFactor p ∧ j≠0 ∧
      ∀σ:ℝ,j=σ*horizontalGraphAreaFactor p→∀v:ℂ,
      (v+(σ:ℂ)*I*L (I*V v))/2=horizontalGraphConjugateError p v:=by
  let u:=V 1
  let v:=V I
  let det:=u.re*v.im-u.im*v.re
  let j:=c*det
  have inn(a b:ℂ):inner ℝ a b=a.re*b.re+a.im*b.im:=by rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  have gram:det^2=‖u‖^2*‖v‖^2-(inner ℝ u v)^2:=by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,inn];dsimp only [det];ring
  have js:j^2=1+‖p‖^2:=by
    change (c*det)^2=_
    rw [mul_pow,gram]
    calc
      _=(c*‖V 1‖^2)*(c*‖V I‖^2)-(c*inner ℝ (V 1) (V I))^2:=by dsimp only [u,v];ring
      _=_:=by rw [xx,yy,xy,Complex.sq_norm,Complex.normSq_apply];ring
  have ja:|j|=horizontalGraphAreaFactor p:=(sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs,js,Real.sq_sqrt (by positivity)])
  have jp:0<horizontalGraphAreaFactor p:=by linarith [horizontalGraphAreaFactor_ge_one p]
  have jn:j≠0:=by intro h;rw [h,abs_zero] at ja;linarith
  refine ⟨ja,jn,?_⟩
  intro σ sig
  have sig':j=σ*horizontalGraphAreaFactor p:=sig
  have cx:det • (I*u)=‖u‖^2 • v-inner ℝ u v • u:=by
    rw [Complex.sq_norm,Complex.normSq_apply,inn];apply Complex.ext <;>simp [det,Complex.mul_re,Complex.mul_im] <;>ring
  have cy:det • (I*v)=inner ℝ u v • v-‖v‖^2 • u:=by
    rw [Complex.sq_norm,Complex.normSq_apply,inn];apply Complex.ext <;>simp [det,Complex.mul_re,Complex.mul_im] <;>ring
  have xout:(j:ℂ)*L (I*u)=((1+p.re^2:ℝ):ℂ)*I-((p.re*p.im:ℝ):ℂ):=by
    have lin:=congrArg L cx
    simp only [map_sub,map_smul,show L u=1 from lx,show L v=I from ly] at lin
    have t:=congrArg (fun z:ℂ=>(c:ℂ)*z) lin
    simp only [Complex.real_smul,mul_one,mul_sub,←mul_assoc,←Complex.ofReal_mul] at t
    exact t.trans (by rw [show c*‖u‖^2=_ from xx,show c*inner ℝ u v=_ from xy])
  have yout:(j:ℂ)*L (I*v)=((p.re*p.im:ℝ):ℂ)*I-((1+p.im^2:ℝ):ℂ):=by
    have lin:=congrArg L cy
    simp only [map_sub,map_smul,show L u=1 from lx,show L v=I from ly] at lin
    have t:=congrArg (fun z:ℂ=>(c:ℂ)*z) lin
    simp only [Complex.real_smul,mul_one,mul_sub,←mul_assoc,←Complex.ofReal_mul] at t
    exact t.trans (by rw [show c*‖v‖^2=_ from yy,show c*inner ℝ u v=_ from xy])
  intro t
  have coord(t:ℂ):t=t.re • (1:ℂ)+t.im • I:=by apply Complex.ext <;>simp
  have vt:V t=t.re • u+t.im • v:=by conv_lhs=>rw [coord t,map_add,map_smul,map_smul]
  have f:(j:ℂ)*L (I*V t)=
      (t.re:ℂ)*(((1+p.re^2:ℝ):ℂ)*I-((p.re*p.im:ℝ):ℂ))+
      (t.im:ℂ)*(((p.re*p.im:ℝ):ℂ)*I-((1+p.im^2:ℝ):ℂ)):=by
    rw [vt,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,mul_add,←xout,←yout];ring
  have scaled:(σ:ℂ)*L (I*V t)=((t.re:ℂ)*(((1+p.re^2:ℝ):ℂ)*I-((p.re*p.im:ℝ):ℂ))+
      (t.im:ℂ)*(((p.re*p.im:ℝ):ℂ)*I-((1+p.im^2:ℝ):ℂ)))/(horizontalGraphAreaFactor p:ℂ):=by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr jp.ne')).2
    rw [←f,sig',Complex.ofReal_mul]
    ring
  rw [mul_right_comm (σ:ℂ) I,scaled]
  apply Complex.ext <;> simp [horizontalGraphConjugateError,inn,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.real_smul,pow_two] <;>field_simp <;>ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_quarter_turn_of_the_true_conformal_inverse_graph_disk_gives_exactly_the_quadratic_horizontal_error_tensor
