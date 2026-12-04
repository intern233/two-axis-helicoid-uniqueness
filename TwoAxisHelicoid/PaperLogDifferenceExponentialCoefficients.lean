import TwoAxisHelicoid.PaperLogDifferenceCoefficientAlgebra
import TwoAxisHelicoid.PaperParabolicPerturbedBarrier
import TwoAxisHelicoid.PaperJointLogHornContinuation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem log_horn_eq_parabolic_wedge {X α:ℝ}(xp:0≤X):logAngularHorn α X=parabolicWedge X α:=by
  ext z
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    rw [Real.rpow_add (xp.trans_lt hx),Real.rpow_one];exact hy
  · rintro ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    rwa [Real.rpow_add (xp.trans_lt hx),Real.rpow_one] at hy

/-- The algebraic coefficients of the difference of the two sheets
converge exponentially to the ordinary Laplacian if the physical
height slopes grow like exp(x/2) and the lower-sheet Hessian like exp(x). -/
theorem physical_log_difference_exponential_coefficients {u v:ℂ→ℝ}{X α H:ℝ}(xp:0≤X)(hp:0≤H)
    (slopes:∀z∈logAngularHorn α X,∀i,|parabolicD i u z|≤Real.exp (z.re/2) ∧ |parabolicD i v z|≤Real.exp (z.re/2))
    (hess:∀ᶠ x:ℝ in atTop,∀z∈logAngularHorn α X,z.re=x →
      ∀i j,|parabolicD i (parabolicD j v) z|≤H*Real.exp x):
    parabolicExponentialCoefficients (logSheetPrincipal u) (logSheetDrift u v) X α:=by
  refine ⟨4*H+4,by positivity,1/2,by norm_num,?_⟩
  filter_upwards [hess,eventually_ge_atTop (0:ℝ)] with x hx xs
  intro z hz same
  have hz':z∈logAngularHorn α X:=log_horn_eq_parabolic_wedge xp ▸ hz
  have ub:=physical_difference_coefficients_size (u:=u) (v:=v) (z:=z)
    (Real.exp_pos (x/2)).le (mul_nonneg hp (Real.exp_pos x).le)
    (fun i=>same ▸ (slopes z hz' i).1) (fun i=>same ▸ (slopes z hz' i).2) (hx z hz' same)
  rw [same] at ub
  have e₁:Real.exp (-2*x)*Real.exp (x/2)^2=Real.exp (-x):=by
    rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;norm_num;ring
  have e₂:Real.exp (-2*x)*(Real.exp (x/2)*Real.exp x)=Real.exp (-(1/2)*x):=by
    rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  have tilt:Real.exp (-x)≤Real.exp (-(1/2)*x):=Real.exp_le_exp.mpr (by linarith)
  have c1:1≤4*H+4:=by linarith
  constructor
  · intro i j
    apply (ub.1 i j).trans
    rw [e₁]
    exact tilt.trans (le_mul_of_one_le_left (Real.exp_pos _).le c1)
  · intro i
    apply (ub.2 i).trans
    calc
      _ = 4*H*(Real.exp (-2*x)*(Real.exp (x/2)*Real.exp x))+4*(Real.exp (-2*x)*Real.exp (x/2)^2):=by ring
      _ ≤ _:=by rw [e₁,e₂];linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_log_difference_exponential_coefficients
