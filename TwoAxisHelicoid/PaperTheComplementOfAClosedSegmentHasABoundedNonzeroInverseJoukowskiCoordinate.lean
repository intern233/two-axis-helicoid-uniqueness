import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology
open scoped Topology ComplexOrder

/-- An explicit bounded nonvanishing holomorphic function on the
complement of a closed line segment. Its Joukowski identity controls
the original coordinate wherever its modulus stays away from zero. -/
theorem the_exterior_of_a_closed_complex_interval_has_a_bounded_nonzero_inverse_joukowski_coordinate :
    ∃g:ℂ→ℂ,∀z:ℂ,¬(z.im=0 ∧ z.re∈Icc (-1:ℝ) 1)→
      AnalyticAt ℂ g z ∧ g z≠0 ∧ ‖g z‖≤1 ∧ 2*z*g z=1+(g z)^2:=by
  let f:=fun z:ℂ=>(z-1)/(z+1)
  let w:=fun z:ℂ=>Complex.sqrt (f z)
  let g:=fun z:ℂ=>(1-w z)/(1+w z)
  refine ⟨g,?_⟩
  intro z outside
  have dz:z+1≠0:=by
    intro eq
    have val:z=-1:=by linear_combination eq
    exact outside (by simp [val])
  have law:f z*(z+1)=z-1:=div_mul_cancel₀ _ dz
  have slit:f z∈Complex.slitPlane:=by
    rw [Complex.mem_slitPlane_iff]
    by_contra! bad
    have jr:=congrArg Complex.re law
    have ji:=congrArg Complex.im law
    simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im,bad.2,zero_mul,add_zero,sub_zero] at jr ji
    apply outside
    constructor
    · by_contra hn
      have eq:((f z).re-1)*z.im=0:=by linarith only [ji]
      exact hn ((mul_eq_zero.mp eq).resolve_left (by linarith only [bad.1]))
    · constructor
      · by_contra! low
        nlinarith only [jr,low,mul_nonneg (neg_nonneg.mpr bad.1) (show 0≤-(z.re+1) by linarith)]
      · by_contra! high
        nlinarith only [jr,high,mul_nonpos_of_nonpos_of_nonneg bad.1 (show 0≤z.re+1 by linarith)]
  have root:(w z)^2=f z:=by simp [w,Complex.sqrt]
  have positive:0≤(w z).re:=by rw [show (w z).re=Real.sqrt ((‖f z‖+(f z).re)/2) from Complex.cpow_inv_two_re _];positivity
  have dw:1+w z≠0:=by
    intro eq
    have comp:=congrArg Complex.re eq
    simp only [add_re,one_re,zero_re] at comp
    linarith
  have fa:AnalyticAt ℂ f z:=(analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) dz
  have wa:AnalyticAt ℂ w z:=by
    have outer:AnalyticAt ℂ Complex.sqrt (f z):=Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)
    exact outer.comp fa
  have nr:g z≠0:=by
    apply div_ne_zero _ dw
    intro eq
    have eqw:w z=1:=by linear_combination -eq
    rw [eqw,one_pow] at root
    rw [←root,one_mul] at law
    have bad:(2:ℂ)=0:=by linear_combination law
    norm_num at bad
  refine ⟨(analyticAt_const.sub wa).div (analyticAt_const.add wa) dw,nr,?_,?_⟩
  · rw [show ‖g z‖=‖1-w z‖/‖1+w z‖ from norm_div _ _,div_le_one (norm_pos_iff.mpr dw)]
    have h:‖1-w z‖^2≤‖1+w z‖^2:=by
      simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,one_re,one_im]
      nlinarith only [positive]
    nlinarith only [h,norm_nonneg (1+w z),norm_nonneg (1-w z)]
  · dsimp only [g]
    field_simp [dw]
    have poly:(w z)^2*(z+1)=z-1:=root ▸ law
    linear_combination -2*poly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_exterior_of_a_closed_complex_interval_has_a_bounded_nonzero_inverse_joukowski_coordinate
