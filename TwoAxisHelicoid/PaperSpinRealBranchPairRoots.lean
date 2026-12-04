import TwoAxisHelicoid.PaperSpinExplicitModelsAllGenera
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold

def spinBranchPairCenter (j:ℕ):ℂ:=2*(j:ℂ)+(1/2:ℂ)
def spinBranchPairPolynomial (j:ℕ) (z:ℂ):ℂ:=(z-2*(j:ℂ))*(z-(2*(j:ℂ)+1))

theorem spinBranchPairPolynomial_centered (j:ℕ) (z:ℂ):
    spinBranchPairPolynomial j z=(z-spinBranchPairCenter j)^2-(1/2:ℂ)^2:=by
  dsimp [spinBranchPairPolynomial,spinBranchPairCenter];ring

theorem spin_standard_polynomial_paired (g:ℕ) (z:ℂ):
    spinBranchPolynomial (SpinOddBranchModel.standardReal g).S z=
      (z-2*(g:ℂ))*(∏ j∈Finset.range g,spinBranchPairPolynomial j z):=by
  have product (m:ℕ):(∏k∈Finset.range (2*m),(z-(k:ℂ)))=∏j∈Finset.range m,spinBranchPairPolynomial j z:=by
    induction m with
    | zero=>simp
    | succ m ih=>
      calc _=(∏k∈Finset.range (2*m),(z-(k:ℂ)))*(z-((2*m:ℕ):ℂ))*(z-((2*m+1:ℕ):ℂ)):=by
              rw [show 2*(m+1)=2*m+1+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ]
           _=_:=by rw [ih,Finset.prod_range_succ];push_cast;dsimp [spinBranchPairPolynomial];ring
  simp only [spinBranchPolynomial,SpinOddBranchModel.standardReal,Finset.prod_map,Function.Embedding.coeFn_mk]
  rw [Finset.prod_range_succ,product,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

def spinBranchPairRoot (j:ℕ) (z:ℂ):ℂ:=
  (z-spinBranchPairCenter j)*Complex.sqrt (1-((1/2:ℂ)/(z-spinBranchPairCenter j))^2)

theorem spinBranchPairRoot_good {j:ℕ} {z:ℂ} (outside:1/2<‖z-spinBranchPairCenter j‖):
    AnalyticAt ℂ (spinBranchPairRoot j) z ∧ spinBranchPairRoot j z≠0 ∧
      (spinBranchPairRoot j z)^2=spinBranchPairPolynomial j z:=by
  let c:=spinBranchPairCenter j
  have nz:z-c≠0:=norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<1/2) outside)
  let w:=((1/2:ℂ)/(z-c))^2
  have small:‖w‖<1:=by
    dsimp [w]
    rw [norm_pow,norm_div]
    have half:‖(1/2:ℂ)‖=1/2:=by norm_num
    rw [half]
    exact pow_lt_one₀ (by positivity) ((div_lt_one (norm_pos_iff.mpr nz)).mpr outside) (by decide)
  have re:0<(1-w).re:=by
    rw [Complex.sub_re,Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).2]
  have slit:1-w∈Complex.slitPlane:=Or.inl re
  have reg:AnalyticAt ℂ (fun t:ℂ=>1-((1/2:ℂ)/(t-c))^2) z:=
    analyticAt_const.sub ((analyticAt_const.div (analyticAt_id.sub analyticAt_const) nz).pow _)
  have root:AnalyticAt ℂ (fun t:ℂ=>Complex.sqrt (1-((1/2:ℂ)/(t-c))^2)) z:=
    (Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)).comp (f:=fun t:ℂ=>1-((1/2:ℂ)/(t-c))^2) reg
  have val:1-w≠0:=by intro h;rw [h] at re;simp at re
  have rn:Complex.sqrt (1-w)≠0:=by intro h;apply val;rw [←complex_sqrt_square (1-w),h,zero_pow (by decide)]
  refine ⟨(analyticAt_id.sub analyticAt_const).mul root,mul_ne_zero nz rn,?_⟩
  rw [spinBranchPairPolynomial_centered]
  change ((z-c)*Complex.sqrt (1-w))^2=(z-c)^2-(1/2:ℂ)^2
  rw [mul_pow,complex_sqrt_square]
  dsimp [w];field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_standard_polynomial_paired
#print axioms TwoAxisHelicoid.Paper.spinBranchPairRoot_good
