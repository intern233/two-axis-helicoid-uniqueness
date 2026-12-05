import TwoAxisHelicoid.TwoAxisSingularLimitLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff
/-- The vertical displacement between actual turns is bounded by a radial
distance and an angular distance, with the latter measured at the starting
radius. This holds for any two points of the parameter strip. -/
theorem actual_multigraph_polar_height_increment
    {P:Type*} [TopologicalSpace P] {X:P→Fin 3→ℝ} {κ:P→ℝ}
    {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {φ:ℂ→P} {u:ℂ→ℝ} {ρ t α ε:ℝ} {N:ℕ}
    (g:AlmostFlatMultigraph X κ T φ u ρ t α N ε) (rp:0<ρ) (tp:0<t) (ep:0≤ε)
    {z w:ℂ} (hz:z∈almostFlatLogRegion ρ t α N) (hw:w∈almostFlatLogRegion ρ t α N) :
    |u w-u z|≤ε*|Real.exp w.re-Real.exp z.re|+(ε*Real.exp z.re)*|w.im-z.im| := by
  let rad:=Ioo ρ t
  let ang:=Ioo α (α+2*Real.pi*N)
  have radii(q:ℂ)(hq:q∈almostFlatLogRegion ρ t α N):Real.exp q.re∈rad:=by
    exact ⟨(Real.log_lt_iff_lt_exp rp).mp hq.1,(Real.lt_log_iff_exp_lt tp).mp hq.2.1⟩
  let mid:ℂ:=⟨z.re,w.im⟩
  have parts(q:ℂ)(hq:q∈almostFlatLogRegion ρ t α N):
      |fderiv ℝ u q 1|≤ε*Real.exp q.re ∧ |fderiv ℝ u q I|≤ε*Real.exp q.re:=by
    have b:=g.gradient q hq
    have eq:Real.exp (2*q.re)=(Real.exp q.re)^2:=by rw [two_mul,Real.exp_add,pow_two]
    rw [eq,←mul_pow] at b
    constructor <;> apply abs_le_of_sq_le_sq _ (by positivity)
    · nlinarith only [b,sq_nonneg (fderiv ℝ u q I)]
    · nlinarith only [b,sq_nonneg (fderiv ℝ u q 1)]
  let A:=fun y:ℝ=>u ⟨z.re,y⟩
  have aa(y:ℝ)(hy:y∈ang):HasDerivAt A (fderiv ℝ u ⟨z.re,y⟩ I) y:=by
    have mem:(⟨z.re,y⟩:ℂ)∈almostFlatLogRegion ρ t α N:=⟨hz.1,hz.2.1,hy⟩
    have cv:HasDerivAt (fun s:ℝ=>(⟨z.re,s⟩:ℂ)) I y:=by
      have h:HasDerivAt (fun s:ℝ=>(z.re:ℂ)+(s:ℂ)*I) (1*I) y:=
        ((ofRealCLM.hasFDerivAt.hasDerivAt.mul_const I).const_add (z.re:ℂ))
      simpa only [one_mul,Complex.mk_eq_add_mul_I] using h
    exact ((g.smooth _ mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y cv
  have ab(y:ℝ)(hy:y∈ang):‖deriv A y‖≤ε*Real.exp z.re:=by
    rw [(aa y hy).deriv,Real.norm_eq_abs]
    exact (parts (⟨z.re,y⟩:ℂ) ⟨hz.1,hz.2.1,hy⟩).2
  have alang:= (convex_Ioo α (α+2*Real.pi*N)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy=>(aa y hy).differentiableAt) ab hz.2.2 hw.2.2
  have da:|u mid-u z|≤ε*Real.exp z.re*|w.im-z.im|:=by
    simpa only [A,mid,Real.norm_eq_abs,Complex.eta] using alang
  let B:=fun x:ℝ=>u ⟨Real.log x,w.im⟩
  have incl(x:ℝ)(hx:x∈rad):(⟨Real.log x,w.im⟩:ℂ)∈almostFlatLogRegion ρ t α N:=
    ⟨Real.log_lt_log rp hx.1,Real.log_lt_log (rp.trans hx.1) hx.2,hw.2.2⟩
  have bb(x:ℝ)(hx:x∈rad):HasDerivAt B (x⁻¹*fderiv ℝ u ⟨Real.log x,w.im⟩ 1) x:=by
    have xp:=rp.trans hx.1
    have cv:HasDerivAt (fun s:ℝ=>(⟨Real.log s,w.im⟩:ℂ)) (x⁻¹ • (1:ℂ)) x:=by
      have h:HasDerivAt (fun s:ℝ=>(Real.log s:ℂ)+(w.im:ℂ)*I) (ofRealCLM (x⁻¹)) x:=
        (ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_log xp.ne')).add_const _
      have val:ofRealCLM (x⁻¹)=x⁻¹ • (1:ℂ):=by rw [Algebra.smul_def,mul_one];rfl
      rw [val] at h
      simpa only [Complex.mk_eq_add_mul_I] using h
    have d:=(((g.smooth _ (incl x hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x cv)
    have eq:fderiv ℝ u ⟨Real.log x,w.im⟩ (x⁻¹ • (1:ℂ))=x⁻¹*fderiv ℝ u ⟨Real.log x,w.im⟩ 1:=by rw [map_smul];rfl
    rw [←eq];exact d
  have bound(x:ℝ)(hx:x∈rad):‖deriv B x‖≤ε:=by
    have xp:=rp.trans hx.1
    rw [(bb x hx).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr xp)]
    have h:|fderiv ℝ u ⟨Real.log x,w.im⟩ 1|≤ε*x:=by
      simpa only [Real.exp_log xp] using (parts _ (incl x hx)).1
    calc
      _≤x⁻¹*(ε*x):=mul_le_mul_of_nonneg_left h (inv_nonneg.mpr xp.le)
      _=ε:=by field_simp
  have ray:=(convex_Ioo ρ t).norm_image_sub_le_of_norm_deriv_le
    (fun x hx=>(bb x hx).differentiableAt) bound (radii z hz) (radii w hw)
  have dr:|u w-u mid|≤ε*|Real.exp w.re-Real.exp z.re|:=by simpa only [B,mid,Real.norm_eq_abs,Real.log_exp,Complex.eta] using ray
  exact (abs_sub_le (u w) (u mid) (u z)).trans (add_le_add dr da)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_multigraph_polar_height_increment
