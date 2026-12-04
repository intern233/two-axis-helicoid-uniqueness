import TwoAxisHelicoid.PaperConformalPhysicalFluxPrimitive

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped RealInnerProductSpace

/-- In any tilted conformal log graph the vertical co-normal is the
quarter-turn of the graph gradient divided by its area factor, up
to the sign of the conformal parameter. -/
theorem conformal_log_graph_conormal_pair
    (B:ℂ→L[ℝ]E3)(T:E3→L[ℝ]ℝ)(u v:ℂ)
    (orth:inner ℝ (B 1) (B I)=0)(equal:‖B 1‖=‖B I‖)
    {r:ℝ}(rp:0<r)
    (xx:‖B u‖^2=r^2+(T (B u))^2)(yy:‖B v‖^2=r^2+(T (B v))^2)
    (xy:inner ℝ (B u) (B v)=T (B u)*T (B v)):
    let j:=‖B 1‖^2*(u.re*v.im-u.im*v.re)
    let w:=Real.sqrt (1+((T (B u))^2+(T (B v))^2)/r^2)
    j≠0 ∧ |j|=r^2*w ∧
      j*(-T (B (I*u)))= -r^2*T (B v) ∧
      j*(-T (B (I*v)))=r^2*T (B u):=by
  let det:=u.re*v.im-u.im*v.re
  let scale:=‖B 1‖^2
  let j:=scale*det
  have inprod(a b:ℂ):inner ℝ a b=a.re*b.re+a.im*b.im:=by
    rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  have metric (u:ℂ):scale*‖u‖^2=‖B u‖^2:=by rw [complex_linear_parameter_conformal_speed B orth equal,mul_pow]
  have mixed:scale*inner ℝ u v=T (B u)*T (B v):=(conformal_linear_inner B orth equal u v).symm.trans xy
  have gram:det^2=‖u‖^2*‖v‖^2-(inner ℝ u v)^2:=by rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,inprod];dsimp [det];ring
  have jac:j^2=r^2*(r^2+(T (B u))^2+(T (B v))^2):=by
    change (scale*det)^2=_
    rw [mul_pow,gram]
    calc
      _=(scale*‖u‖^2)*(scale*‖v‖^2)-(scale*inner ℝ u v)^2:=by ring
      _=_:=by rw [metric,metric,xx,yy,mixed];ring
  have jj:j≠0:=by
    intro h
    have p:0<r^2*(r^2+(T (B u))^2+(T (B v))^2):=by positivity
    rw [←jac,h] at p
    norm_num at p
  have rw2:0≤1+((T (B u))^2+(T (B v))^2)/r^2:=by positivity
  have area:|j|=r^2*Real.sqrt (1+((T (B u))^2+(T (B v))^2)/r^2):=by
    apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [sq_abs,jac,mul_pow (r^2) (Real.sqrt _) 2,Real.sq_sqrt rw2]
    field_simp
    ring
  have a:det • (I*u)=‖u‖^2 • v-inner ℝ u v • u:=by
    rw [Complex.sq_norm,Complex.normSq_apply,inprod]
    apply Complex.ext <;> simp [det,Complex.mul_re,Complex.mul_im] <;> ring
  have b:det • (I*v)=inner ℝ u v • v-‖v‖^2 • u:=by
    rw [Complex.sq_norm,Complex.normSq_apply,inprod]
    apply Complex.ext <;> simp [det,Complex.mul_re,Complex.mul_im] <;> ring
  have fx:det*T (B (I*u))=‖u‖^2*T (B v)-inner ℝ u v*T (B u):=by
    simpa only [map_smul,map_sub,ContinuousLinearMap.comp_apply,smul_eq_mul] using congrArg (T.comp B) a
  have fy:det*T (B (I*v))=inner ℝ u v*T (B v)-‖v‖^2*T (B u):=by
    simpa only [map_smul,map_sub,ContinuousLinearMap.comp_apply,smul_eq_mul] using congrArg (T.comp B) b
  have upper:=congrArg (fun x:ℝ=>scale*x) fx
  have lower:=congrArg (fun x:ℝ=>scale*x) fy
  have su:scale*‖u‖^2=r^2+(T (B u))^2:=(metric u).trans xx
  have sv:scale*‖v‖^2=r^2+(T (B v))^2:=(metric v).trans yy
  refine ⟨jj,area,?_,?_⟩
  · change scale*det*(-T (B (I*u)))=_
    linear_combination -upper - T (B v)*su + T (B u)*mixed
  · change scale*det*(-T (B (I*v)))=_
    linear_combination -lower - T (B v)*mixed + T (B u)*sv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_log_graph_conormal_pair
