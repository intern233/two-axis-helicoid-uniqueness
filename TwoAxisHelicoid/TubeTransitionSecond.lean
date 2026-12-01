import TwoAxisHelicoid.TubeTransition

/-!
Second derivative of `Real.smoothTransition` and the drift log-concavity
inequality

`ψ ψ'' + c ψ ψ' ≤ ψ'²` on `(0, 1)` for `0 ≤ c ≤ 1/4`.

On `(0, 1)` the transition is the logistic function of
`u = 1/(1-x) - 1/x`, so `ψ' = ψ(1-ψ) v` and
`ψ'' = ψ(1-ψ)(1-2ψ) v² + ψ(1-ψ) w` with `v = u'` and `w = u''`; the
inequality becomes `w + c v ≤ ψ v²`, which is proved on `(0, 1/4]`,
`[1/4, 1/2]` and `[1/2, 1)` (the last by an explicit polynomial
certificate). At points `≥ 1` both derivatives vanish.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology Set
open scoped ContDiff

theorem tube_smoothTransition_eq {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    Real.smoothTransition x=Real.exp (-x⁻¹)/(Real.exp (-x⁻¹)+Real.exp (-(1-x)⁻¹)) := by
  unfold Real.smoothTransition
  rw [tube_expNegInvGlue_eq h0,tube_expNegInvGlue_eq (sub_pos.2 h1)]

theorem tube_smoothTransition_deriv_eq {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    deriv Real.smoothTransition x=
      Real.smoothTransition x*(1-Real.smoothTransition x)*((x^2)⁻¹+((1-x)^2)⁻¹) := by
  rw [(tube_smoothTransition_hasDerivAt h0 h1).deriv,tube_smoothTransition_eq h0 h1]
  have ea := Real.exp_pos (-x⁻¹)
  have eb := Real.exp_pos (-(1-x)⁻¹)
  have hx : x≠0 := h0.ne'
  have hy : 1-x≠0 := (sub_pos.2 h1).ne'
  field_simp
  ring

theorem tube_smoothTransition_second_eq {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    deriv (deriv Real.smoothTransition) x=
      Real.smoothTransition x*(1-Real.smoothTransition x)*(1-2*Real.smoothTransition x)*
          ((x^2)⁻¹+((1-x)^2)⁻¹)^2+
        Real.smoothTransition x*(1-Real.smoothTransition x)*(-2/x^3+2/(1-x)^3) := by
  have eq : deriv Real.smoothTransition=ᶠ[𝓝 x]
      fun y => Real.smoothTransition y*(1-Real.smoothTransition y)*((y^2)⁻¹+((1-y)^2)⁻¹) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact tube_smoothTransition_deriv_eq hy.1 hy.2
  rw [eq.deriv_eq]
  have hx : x≠0 := h0.ne'
  have hy : 1-x≠0 := (sub_pos.2 h1).ne'
  have hψ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (tube_smoothTransition_hasDerivAt h0 h1).differentiableAt.hasDerivAt
  rw [tube_smoothTransition_deriv_eq h0 h1] at hψ
  have hv : HasDerivAt (fun y : ℝ => (y^2)⁻¹+((1-y)^2)⁻¹) (-2/x^3+2/(1-x)^3) x := by
    have a : HasDerivAt (fun y : ℝ => (y^2)⁻¹) (-(↑2*x^(2-1))/(x^2)^2) x :=
      (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)
    have b : HasDerivAt (fun y : ℝ => ((1-y)^2)⁻¹) (-(↑2*(1-x)^(2-1)*-1)/((1-x)^2)^2) x :=
      (((hasDerivAt_id' x).const_sub 1).pow 2).inv (pow_ne_zero 2 hy)
    convert a.add b using 1
    norm_num
    field_simp
  have prod : HasDerivAt
      (fun y => Real.smoothTransition y*(1-Real.smoothTransition y)*((y^2)⁻¹+((1-y)^2)⁻¹))
      ((Real.smoothTransition x*(1-Real.smoothTransition x)*((x^2)⁻¹+((1-x)^2)⁻¹)*
          (1-Real.smoothTransition x)+
        Real.smoothTransition x*(-(Real.smoothTransition x*(1-Real.smoothTransition x)*
          ((x^2)⁻¹+((1-x)^2)⁻¹))))*((x^2)⁻¹+((1-x)^2)⁻¹)+
        Real.smoothTransition x*(1-Real.smoothTransition x)*(-2/x^3+2/(1-x)^3)) x :=
    (hψ.mul (hψ.const_sub 1)).mul hv
  rw [prod.deriv]
  ring

theorem tube_smoothTransition_deriv_of_one_le {x : ℝ} (h : 1≤x) :
    deriv Real.smoothTransition x=0 ∧ deriv (deriv Real.smoothTransition) x=0 := by
  have smooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have d1 := (contDiff_infty_iff_deriv.mp smooth)
  have d2 := (contDiff_infty_iff_deriv.mp d1.2)
  have open1 : ∀ y,1<y → deriv Real.smoothTransition y=0 := by
    intro y hy
    have : Real.smoothTransition=ᶠ[𝓝 y] fun _ => (1:ℝ) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact Real.smoothTransition.one_of_one_le hz.le
    rw [this.deriv_eq,deriv_const]
  have open2 : ∀ y,1<y → deriv (deriv Real.smoothTransition) y=0 := by
    intro y hy
    have : deriv Real.smoothTransition=ᶠ[𝓝 y] fun _ => (0:ℝ) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact open1 z hz
    rw [this.deriv_eq,deriv_const]
  have lim (g : ℝ → ℝ) (hg : Continuous g) (hz : ∀ y,1<y → g y=0) : g x=0 := by
    have : x∈closure (Ioi x) := by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
    have closed : IsClosed {y | g y=0} := isClosed_eq hg continuous_const
    exact closed.closure_subset_iff.mpr (fun y hy => hz y (lt_of_le_of_lt h hy)) this
  exact ⟨lim _ d1.2.continuous open1,lim _ d2.2.continuous open2⟩

theorem tube_logistic_poly {t c : ℝ} (t0 : 0≤t) (t1 : t≤1/2) (c0 : 0≤c) (c1 : c≤1/4) :
    0≤c*(-4*t^6+t^4+t^2/4-1/16)+8*t^5+4*t^4+4*t^3+2*t^2-3*t/2+1/4 := by
  have tt : t^2≤1/4 := by nlinarith
  have h0 : 0≤1/4+t^2-4*t^4 := by nlinarith [sq_nonneg t]
  have h1 : 0≤-4*t^6+t^4+t^2/4 := by nlinarith [mul_nonneg (sq_nonneg t) h0]
  have h2 : 0≤(t-9/40)^2*(4*t+19/5) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [mul_nonneg c0 h1,pow_nonneg t0 4,pow_nonneg t0 5]

/-- The core logistic inequality `w + c v ≤ ψ v²` on `(0, 1)`. -/
theorem tube_logistic_core {x c : ℝ} (h0 : 0<x) (h1 : x<1) (c0 : 0≤c) (c1 : c≤1/4) :
    c*((x^2)⁻¹+((1-x)^2)⁻¹)+(-2/x^3+2/(1-x)^3)≤
      Real.smoothTransition x*((x^2)⁻¹+((1-x)^2)⁻¹)^2 := by
  have hy0 : 0<1-x := sub_pos.2 h1
  have ψ0 := Real.smoothTransition.nonneg x
  obtain ⟨a,ha⟩ : ∃ a,a=x⁻¹ := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b,b=(1-x)⁻¹ := ⟨_,rfl⟩
  have apos : 0<a := by rw [ha]; positivity
  have bpos : 0<b := by rw [hb]; positivity
  have ev : (x^2)⁻¹+((1-x)^2)⁻¹=a^2+b^2 := by rw [ha,hb,inv_pow,inv_pow]
  have ew : -2/x^3+2/(1-x)^3=-2*a^3+2*b^3 := by
    rw [ha,hb,inv_pow,inv_pow,div_eq_mul_inv,div_eq_mul_inv]
  rw [ev,ew]
  have ab : a+b=a*b := by
    rw [ha,hb]
    field_simp
    ring
  rcases le_or_gt x (1/4) with q|q
  · -- near 0 the left side is negative
    have a4 : 4≤a := by
      rw [ha]
      rw [le_inv_comm₀ (by norm_num) h0]
      linarith
    have b43 : b≤4/3 := by
      rw [hb]
      rw [inv_le_comm₀ hy0 (by norm_num)]
      linarith
    have a3 : 4*a^2≤a^3 := by nlinarith [sq_nonneg a]
    have b3 : b^3≤64/27 := by
      have : b^3≤(4/3)^3 := pow_le_pow_left₀ bpos.le b43 3
      linarith
    have rhs : 0≤Real.smoothTransition x*(a^2+b^2)^2 := by positivity
    nlinarith [sq_nonneg b,sq_nonneg a]
  rcases le_or_gt x (1/2) with q'|q'
  · -- the middle range
    have ba : b≤a := by
      rw [ha,hb]
      exact inv_anti₀ h0 (by linarith)
    have w0 : -2*a^3+2*b^3≤0 := by
      have : b^3≤a^3 := pow_le_pow_left₀ bpos.le ba 3
      linarith
    have v8 : 8≤a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
    have ψq : 1/32≤Real.smoothTransition x := by
      have mono := Real.smoothTransition.monotone q.le
      have value : 1/32≤Real.smoothTransition (1/4) := by
        rw [tube_smoothTransition_eq (by norm_num) (by norm_num)]
        have e1 : ((1:ℝ)/4)⁻¹=4 := by norm_num
        have e2 : (1-(1:ℝ)/4)⁻¹=4/3 := by norm_num
        rw [e1,e2]
        have p4 := Real.exp_pos (-4)
        have split : Real.exp (-(4/3))=Real.exp (8/3)*Real.exp (-4) := by
          rw [← Real.exp_add]
          norm_num
        have big : Real.exp (8/3)<31 := by
          have m : Real.exp (8/3)≤Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
          have e3 : Real.exp 3=Real.exp 1*Real.exp 1*Real.exp 1 := by
            rw [← Real.exp_add,← Real.exp_add]
            norm_num
          have e := Real.exp_one_lt_d9
          have e0 := Real.exp_pos 1
          have : Real.exp 3<31 := by
            rw [e3]
            nlinarith
          linarith
        rw [split,le_div_iff₀ (by positivity)]
        nlinarith [Real.exp_pos (8/3)]
      linarith
    have rhs : c*(a^2+b^2)≤Real.smoothTransition x*(a^2+b^2)^2 := by
      have v0 : 0≤a^2+b^2 := by positivity
      nlinarith [mul_nonneg v0 v0]
    linarith
  · -- near 1
    have ψhalf : 1/2≤Real.smoothTransition x := by
      have mono := Real.smoothTransition.monotone q'.le
      have value : Real.smoothTransition (1/2)=1/2 := by
        unfold Real.smoothTransition
        have : (1:ℝ)-1/2=1/2 := by norm_num
        rw [this]
        have := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1/2)
        field_simp
        ring
      linarith
    have poly := tube_logistic_poly (t := x-1/2) (by linarith) (by linarith) c0 c1
    -- clear denominators: `a = 1/x`, `b = 1/(1-x)`
    have hxa : x*a=1 := by rw [ha]; field_simp
    have hyb : (1-x)*b=1 := by rw [hb]; field_simp
    have key : c*(a^2+b^2)+(-2*a^3+2*b^3)≤(a^2+b^2)^2/2 := by
      have P : 0≤(x^2+(1-x)^2)^2-4*x*(1-x)*(x^3-(1-x)^3)-2*c*x^2*(1-x)^2*(x^2+(1-x)^2) := by
        nlinarith [poly]
      have m4 : 0<x^4*(1-x)^4 := by positivity
      have expand : (x^4*(1-x)^4)*((a^2+b^2)^2/2-(c*(a^2+b^2)+(-2*a^3+2*b^3)))=
          ((x^2+(1-x)^2)^2-4*x*(1-x)*(x^3-(1-x)^3)-2*c*x^2*(1-x)^2*(x^2+(1-x)^2))/2 := by
        have e1 : x^4*(1-x)^4*a^4=(1-x)^4 := by
          have : x^4*a^4=1 := by rw [← mul_pow,hxa,one_pow]
          linear_combination (1-x)^4*this
        have e2 : x^4*(1-x)^4*b^4=x^4 := by
          have : (1-x)^4*b^4=1 := by rw [← mul_pow,hyb,one_pow]
          linear_combination x^4*this
        have e3 : x^4*(1-x)^4*(a^2*b^2)=x^2*(1-x)^2 := by
          have g1 : x^2*a^2=1 := by rw [← mul_pow,hxa,one_pow]
          have g2 : (1-x)^2*b^2=1 := by rw [← mul_pow,hyb,one_pow]
          linear_combination x^2*(1-x)^4*b^2*g1+x^2*(1-x)^2*g2
        have e4 : x^4*(1-x)^4*a^2=x^2*(1-x)^4 := by
          have : x^2*a^2=1 := by rw [← mul_pow,hxa,one_pow]
          linear_combination x^2*(1-x)^4*this
        have e5 : x^4*(1-x)^4*b^2=x^4*(1-x)^2 := by
          have : (1-x)^2*b^2=1 := by rw [← mul_pow,hyb,one_pow]
          linear_combination x^4*(1-x)^2*this
        have e6 : x^4*(1-x)^4*a^3=x*(1-x)^4 := by
          have : x^3*a^3=1 := by rw [← mul_pow,hxa,one_pow]
          linear_combination x*(1-x)^4*this
        have e7 : x^4*(1-x)^4*b^3=x^4*(1-x) := by
          have : (1-x)^3*b^3=1 := by rw [← mul_pow,hyb,one_pow]
          linear_combination x^4*(1-x)*this
        have lhs : (x^4*(1-x)^4)*((a^2+b^2)^2/2-(c*(a^2+b^2)+(-2*a^3+2*b^3)))=
            (x^4*(1-x)^4*a^4+2*(x^4*(1-x)^4*(a^2*b^2))+x^4*(1-x)^4*b^4)/2-
              c*(x^4*(1-x)^4*a^2+x^4*(1-x)^4*b^2)+2*(x^4*(1-x)^4*a^3)-2*(x^4*(1-x)^4*b^3) := by
          ring
        rw [lhs,e1,e2,e3,e4,e5,e6,e7]
        ring
      have : 0≤(x^4*(1-x)^4)*((a^2+b^2)^2/2-(c*(a^2+b^2)+(-2*a^3+2*b^3))) := by
        rw [expand]
        linarith
      have := (mul_nonneg_iff_of_pos_left m4).mp this
      linarith
    have v0 : 0≤(a^2+b^2)^2 := by positivity
    nlinarith

/-- Drift log-concavity of the transition. -/
theorem tube_smoothTransition_second_ineq {x c : ℝ} (h0 : 0<x) (h1 : x<1) (c0 : 0≤c)
    (c1 : c≤1/4) :
    Real.smoothTransition x*deriv (deriv Real.smoothTransition) x+
      c*Real.smoothTransition x*deriv Real.smoothTransition x≤(deriv Real.smoothTransition x)^2 := by
  rw [tube_smoothTransition_second_eq h0 h1,tube_smoothTransition_deriv_eq h0 h1]
  have core := tube_logistic_core h0 h1 c0 c1
  have p1 := Real.smoothTransition.lt_one_of_lt_one h1
  generalize Real.smoothTransition x=p at core p1 ⊢
  generalize (x^2)⁻¹+((1-x)^2)⁻¹=V at core ⊢
  generalize -2/x^3+2/(1-x)^3=W at core ⊢
  have f : 0≤p^2*(1-p) := mul_nonneg (sq_nonneg _) (by linarith)
  have key : (p*(1-p)*V)^2-(p*(p*(1-p)*(1-2*p)*V^2+p*(1-p)*W)+c*p*(p*(1-p)*V))=
      p^2*(1-p)*(p*V^2-(c*V+W)) := by ring
  have := mul_nonneg f (sub_nonneg.2 core)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_smoothTransition_second_ineq
#print axioms TwoAxisHelicoid.tube_smoothTransition_deriv_of_one_le
