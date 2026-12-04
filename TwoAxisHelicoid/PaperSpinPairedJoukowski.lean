import TwoAxisHelicoid.PaperSpinRealModelSheetUnits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold
def spinJoukowskiBase (j:ℕ) (v:ℂ):ℂ:=spinBranchPairCenter j+(v+v⁻¹)/4
def spinJoukowskiRoot (v:ℂ):ℂ:=(v-v⁻¹)/4
def spinJoukowskiInverse (j:ℕ) (x s:ℂ):ℂ:=2*(x-spinBranchPairCenter j+s)

theorem spinJoukowski_equation (j:ℕ) {v:ℂ} (nv:v≠0):
    (spinJoukowskiRoot v)^2=spinBranchPairPolynomial j (spinJoukowskiBase j v):=by
  rw [spinBranchPairPolynomial_centered]
  dsimp [spinJoukowskiBase,spinJoukowskiRoot]
  rw [add_sub_cancel_left]
  field_simp
  ring

theorem spinJoukowski_read (j:ℕ) (v:ℂ):
    spinJoukowskiInverse j (spinJoukowskiBase j v) (spinJoukowskiRoot v)=v:=by
  dsimp [spinJoukowskiInverse,spinJoukowskiBase,spinJoukowskiRoot]
  ring

theorem spinJoukowski_inverse_formula (j:ℕ) {x s:ℂ} (curve:s^2=spinBranchPairPolynomial j x):
    let v:=spinJoukowskiInverse j x s
    v≠0 ∧ v⁻¹=2*(x-spinBranchPairCenter j-s) ∧ spinJoukowskiBase j v=x ∧ spinJoukowskiRoot v=s:=by
  rw [spinBranchPairPolynomial_centered] at curve
  dsimp only
  let c:=spinBranchPairCenter j
  let v:=spinJoukowskiInverse j x s
  let u:=2*(x-c-s)
  have unit:v*u=1:=by
    change (2*(x-c+s))*(2*(x-c-s))=1
    change s^2=(x-c)^2-(1/2:ℂ)^2 at curve
    linear_combination -4*curve
  have nz:=left_ne_zero_of_mul_eq_one unit
  have reciprocal:v⁻¹=u:=by field_simp;linear_combination -unit
  refine ⟨nz,reciprocal,?_,?_⟩
  · change c+(v+v⁻¹)/4=x
    rw [reciprocal];dsimp [v,u,spinJoukowskiInverse,c];ring
  · change (v-v⁻¹)/4=s
    rw [reciprocal];dsimp [v,u,spinJoukowskiInverse,c];ring

theorem spinJoukowski_analytic (j:ℕ) {v:ℂ} (nv:v≠0):
    AnalyticAt ℂ (spinJoukowskiBase j) v ∧ AnalyticAt ℂ spinJoukowskiRoot v:=
  ⟨analyticAt_const.add ((analyticAt_id.add (analyticAt_id.inv nv)).div_const),
    (analyticAt_id.sub (analyticAt_id.inv nv)).div_const⟩

theorem spin_reduced_pair_unit_square {g j:ℕ} (hj:j<g) {x:ℂ} (hx:x∈spinCoreExterior g ((Finset.range g).erase j)):
    (spinCoreUnit g ((Finset.range g).erase j) x)^2*spinBranchPairPolynomial j x=
      spinBranchPolynomial (SpinOddBranchModel.standardReal g).S x:=by
  rw [(spinCoreUnit_good g _ hx).2.2,spin_standard_polynomial_paired]
  rw [←Finset.prod_erase_mul (Finset.range g) (fun k=>spinBranchPairPolynomial k x) (Finset.mem_range.mpr hj)]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinJoukowski_inverse_formula
#print axioms TwoAxisHelicoid.Paper.spin_reduced_pair_unit_square
