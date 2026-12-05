import TwoAxisHelicoid.PaperAnAnalyticInterpolationOfTheDistancesToTwoOppositeSlabFacePolesIsGloballyDominatedByEachDistanceIncludingAtInfinityAndAtBothPunctures
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Laplacian InnerProductSpace
open scoped Topology ContDiff

private theorem blend_deriv (a:ℝ):HasDerivAt twoFaceBlend (6*a*(1-a)) a:=by
  have d:HasDerivAt (fun t:ℝ=>t^2*(3-2*t)) _ a:=((hasDerivAt_id a).pow 2).mul ((hasDerivAt_const a (3:ℝ)).sub ((hasDerivAt_const a (2:ℝ)).mul (hasDerivAt_id a)))
  convert d using 1
  · rfl
  · simp [id];ring
private theorem blend_deriv₂ (a:ℝ):HasDerivAt (fun t:ℝ=>6*t*(1-t)) (6-12*a) a:=by
  have d:=((hasDerivAt_const a (6:ℝ)).mul (hasDerivAt_id a)).mul ((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a))
  convert d using 1
  · rfl
  · simp [id];ring

/-- Exact chain and product rule with the gradient cross term retained. -/
theorem exact_harmonic_height_cubic_log_interpolation_laplacian
    {u f g:ℂ→ℝ}{z:ℂ}(hh:HarmonicAt u z)(af:AnalyticAt ℝ f z)(ag:AnalyticAt ℝ g z)(C:ℝ):
    let h:=fun t=>(1-twoFaceBlend (u t))*f t+twoFaceBlend (u t)*g t+C*(u t)^2
    let e:=(planePartial 1 u z)^2+(planePartial I u z)^2
    let m:=planePartial 1 u z*(planePartial 1 g z-planePartial 1 f z)+
      planePartial I u z*(planePartial I g z-planePartial I f z)
    AnalyticAt ℝ h z ∧ (Δ h) z=(1-twoFaceBlend (u z))*(Δ f) z+twoFaceBlend (u z)*(Δ g) z+
      2*(6*u z*(1-u z))*m+(6-12*u z)*(g z-f z)*e+2*C*e:=by
  intro h e m
  have au:=_root_.HarmonicAt.analyticAt hh
  let b:=twoFaceBlend ∘ u
  have ab:AnalyticAt ℝ b z:=(au.pow 2).mul (analyticAt_const.sub (analyticAt_const.mul au))
  have uh0:(Δ u) z=0:=hh.2.self_of_nhds
  have grad (v:ℂ):planePartial v b z=(6*u z*(1-u z))*planePartial v u z:=by
    change fderiv ℝ b z v=_
    rw [((blend_deriv (u z)).comp_hasFDerivAt z au.differentiableAt.hasFDerivAt).fderiv]
    rfl
  have second (v:ℂ):planePartial v (planePartial v b) z=
      (6-12*u z)*(planePartial v u z)^2+(6*u z*(1-u z))*planePartial v (planePartial v u) z:=by
    have ge:planePartial v b=ᶠ[𝓝 z](fun t=>(6*u t*(1-u t))*planePartial v u t):=by
      filter_upwards [au.eventually_analyticAt] with t ht
      exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) ((blend_deriv (u t)).comp_hasFDerivAt t ht.differentiableAt.hasFDerivAt).fderiv
    have d:=((blend_deriv₂ (u z)).comp_hasFDerivAt z au.differentiableAt.hasFDerivAt)
    have dd:planePartial v (fun t=>6*u t*(1-u t)) z=(6-12*u z)*planePartial v u z:=congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) d.fderiv
    change fderiv ℝ _ z v=_
    rw [ge.fderiv_eq (𝕜:=ℝ)]
    change planePartial v (fun t=>(6*u t*(1-u t))*planePartial v u t) z=_
    rw [planePartial_mul (f:=fun t=>6*u t*(1-u t)) d.differentiableAt (planePartial_analyticAt au v).differentiableAt,dd]
    ring
  have lb:(Δ b) z=(6-12*u z)*e:=by
    rw [laplacian_plane_partials ab,second,second]
    rw [laplacian_plane_partials au] at uh0
    dsimp only [e]
    linear_combination (6*u z*(1-u z))*uh0
  have sq:AnalyticAt ℝ (fun t=>u t*u t) z:=au.mul au
  have ls:(Δ (fun t=>u t*u t)) z=2*e:=by rw [laplacian_mul_plane au au,uh0];dsimp [e];ring
  let j:=g-f
  have aj:AnalyticAt ℝ j z:=ag.sub af
  have lj:(Δ j) z=(Δ g) z-(Δ f) z:=ag.contDiffAt.laplacian_sub af.contDiffAt
  have dj (v:ℂ):planePartial v j z=planePartial v g z-planePartial v f z:=congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) (ag.differentiableAt.hasFDerivAt.sub af.differentiableAt.hasFDerivAt).fderiv
  let bj:=fun t=>b t*j t
  have abj:AnalyticAt ℝ bj z:=ab.mul aj
  have dec:h=f+bj+C • (fun t=>u t*u t):=by funext t;change _=f t+b t*j t+C*_;dsimp [h,b,j];ring
  rw [dec]
  refine ⟨(af.add abj).add (analyticAt_const.mul sq),?_⟩
  have cs:ContDiffAt ℝ 2 (C • (fun t=>u t*u t)) z:=sq.contDiffAt.const_smul C
  rw [(af.add abj).contDiffAt.laplacian_add cs,af.contDiffAt.laplacian_add abj.contDiffAt,laplacian_smul C sq.contDiffAt,smul_eq_mul,ls]
  dsimp only [bj]
  rw [laplacian_mul_plane ab aj,lb,lj,grad,grad,dj,dj]
  dsimp only [m,b,Function.comp_apply,j,Pi.sub_apply]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exact_harmonic_height_cubic_log_interpolation_laplacian
