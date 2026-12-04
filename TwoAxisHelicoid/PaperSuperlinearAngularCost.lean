import TwoAxisHelicoid.PaperDyadicApertureScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- A power-width interval of signed angles is affordable while
leaving a positive fraction of the radial logarithmic height margin. -/
theorem superlinear_dyadic_angular_cost {q D θ:ℝ}(qp:0 < q)(qs:q < 1)(dp:0 < D)(tp:0 < θ)(J:ℕ):
    ∃α X:ℝ,0 < α ∧ 1≤X ∧ ∀x:ℝ,X≤x → ∃j N:ℕ,J≤j ∧ 0 < N ∧
      x*x^α≤(N:ℝ) ∧ (1+D*q^j)^N*Real.exp (x/4)≤Real.exp (x/2) ∧
      (2*Real.exp 1)^(2^(2*j+1)+1)*((1+D*q^j)^N*Real.exp (x/4)) < θ*Real.exp x:=by
  let b:=2*Real.exp 1
  have b1:1 < b:=by dsimp [b];linarith [Real.one_le_exp zero_le_one]
  have bp:0 < b:=zero_lt_one.trans b1
  obtain ⟨α,X,ap,x1,scale⟩:=dyadic_scale_for_superlinear_aperture qp qs (Real.log_pos b1) dp (by norm_num : (0:ℝ)<1/8) J
  refine ⟨α,max X (1-2*Real.log θ),ap,x1.trans (le_max_left _ _),?_⟩
  intro x hx
  have xg:= (le_max_left _ _).trans hx
  have xx:1≤x:=x1.trans xg
  have xp:0 < x:=zero_lt_one.trans_le xx
  obtain ⟨j,hj,cost,angles⟩:=scale x xg
  let n:ℕ:=2^(2*j+1)+1
  let N:=⌈x*x^α⌉₊
  have rad:0 < x*x^α:=mul_pos xp (Real.rpow_pos_of_pos xp _)
  have cover:x*x^α≤(N:ℝ):=Nat.le_ceil _
  have np:0 < N:=by
    by_contra! zero
    have v:N=0:=by omega
    rw [v,Nat.cast_zero] at cover
    exact (not_lt_of_ge cover) rad
  have Nu:(N:ℝ)≤x*(x^α+1):=by have e:=Nat.ceil_lt_add_one rad.le;dsimp [N];linarith
  have p:0≤D*q^j:=by positivity
  have cost':Real.log b*(n:ℝ)≤x/8:=by push_cast [n];linarith
  have e₁:b^n≤Real.exp (x/8):=by
    rw [←Real.exp_log bp,←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have ang:D*q^j*N≤x/8:=by
    have t:=mul_le_mul_of_nonneg_left Nu p
    have u:=mul_le_mul_of_nonneg_right angles xp.le
    linarith
  have e₂:(1+D*q^j)^N≤Real.exp (x/8):=by
    calc
      _ ≤ (Real.exp (D*q^j))^N:=pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (D*q^j)]) _
      _ = Real.exp ((N:ℝ)*(D*q^j)):= (Real.exp_nat_mul _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  have h₂:(1+D*q^j)^N*Real.exp (x/4)≤Real.exp (3*x/8):=by
    apply (mul_le_mul_of_nonneg_right e₂ (Real.exp_pos _).le).trans
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr;linarith
  refine ⟨j,N,hj,np,cover,h₂.trans (Real.exp_le_exp.mpr (by linarith)),?_⟩
  have both:=mul_le_mul e₁ h₂ (by positivity : 0≤(1+D*q^j)^N*Real.exp (x/4)) (Real.exp_pos _).le
  change b^n*((1+D*q^j)^N*Real.exp (x/4)) < θ*Real.exp x
  apply both.trans_lt
  rw [←Real.exp_add,←Real.exp_log tp,←Real.exp_add]
  apply Real.exp_lt_exp.mpr
  linarith [(le_max_right X (1-2*Real.log θ)).trans hx]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.superlinear_dyadic_angular_cost
