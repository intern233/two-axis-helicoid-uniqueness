import TwoAxisHelicoid.PaperLogDifferenceExponentialCoefficients
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem the_difference_of_two_physical_logarithmic_minimal_graphs_has_exponentially_euclidean_coefficients_under_every_strictly_sublinear_power_slope_bound_and_linear_radius_hessian_bound {u v:ℂ→ℝ}{X α H K β:ℝ}(hp:0≤H)(kp:0≤K)(b1:β<1)
    (slopes:∀ᶠ x:ℝ in atTop,∀z∈parabolicWedge X α,z.re=x → ∀i,|parabolicD i u z|≤K*Real.exp (β*x) ∧ |parabolicD i v z|≤K*Real.exp (β*x))
    (hess:∀ᶠ x:ℝ in atTop,∀z∈parabolicWedge X α,z.re=x → ∀i j,|parabolicD i (parabolicD j v) z|≤H*Real.exp x):
    parabolicExponentialCoefficients (logSheetPrincipal u) (logSheetDrift u v) X α:=by
  let C:=4*K*H+4*K^2+1
  have cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,cp.le,1-β,sub_pos.mpr b1,?_⟩
  filter_upwards [slopes,hess,eventually_ge_atTop (0:ℝ)] with x slope jet xp
  intro z hz eq
  have p:=mul_nonneg kp (Real.exp_pos (β*x)).le
  have b:=physical_difference_coefficients_size (u:=u) (v:=v) (z:=z) p (mul_nonneg hp (Real.exp_pos x).le) (fun i=>(slope z hz eq i).1) (fun i=>(slope z hz eq i).2) (jet z hz eq)
  rw [eq] at b
  let g:=Real.exp (-(1-β)*x)
  have gp:0<g:=Real.exp_pos _
  have e₁:Real.exp (-2*x)*Real.exp (β*x)^2≤g:=by
    rw [←Real.exp_nat_mul]
    rw [←Real.exp_add]
    change Real.exp _≤Real.exp _
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr b1.le) xp]
  have e₂:Real.exp (-2*x)*(Real.exp (β*x)*Real.exp x)=g:=by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have ck:K^2≤C:=by dsimp only [C];nlinarith only [mul_nonneg kp hp,sq_nonneg K]
  constructor
  · intro i j
    apply (b.1 i j).trans
    calc
      _=K^2*(Real.exp (-2*x)*Real.exp (β*x)^2):=by ring
      _≤K^2*g:=mul_le_mul_of_nonneg_left e₁ (sq_nonneg _)
      _≤_:=mul_le_mul_of_nonneg_right ck gp.le
  · intro i
    apply (b.2 i).trans
    calc
      _=4*K*H*(Real.exp (-2*x)*(Real.exp (β*x)*Real.exp x))+(4*K^2)*(Real.exp (-2*x)*Real.exp (β*x)^2):=by ring
      _≤4*K*H*g+(4*K^2)*g:=by rw [e₂];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e₁ (by positivity : 0≤4*K^2))
      _≤_:=by change _≤C*g;dsimp only [C];nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_difference_of_two_physical_logarithmic_minimal_graphs_has_exponentially_euclidean_coefficients_under_every_strictly_sublinear_power_slope_bound_and_linear_radius_hessian_bound
