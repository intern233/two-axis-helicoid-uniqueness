import TwoAxisHelicoid.PaperRawOrderedQuadrantFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- At any point of an ordinary or reflected log quadrant, the radial
differential of the height and the angular differential of its flux
potential differ by at most the two prescribed Cauchy--Riemann
errors. Both directions are physical log-coordinate vectors. -/
theorem quarter_circle_radial_flux_differential
    (du dv:ℂ→L[ℝ]ℝ)(r t τ σ e:ℝ)(rp:0≤r)(tn:|τ|=1)
    (ex:|σ*dv 1+du I|≤e)(ey:|σ*dv I-du 1|≤e):
    let er:=Real.cos t • (1:ℂ)+(τ*Real.sin t) • I
    let ea:=(-r*Real.sin t) • (1:ℂ)+(τ*r*Real.cos t) • I
    |r*du er-(σ*τ)*dv ea|≤2*r*e:=by
  have tau:τ^2=1:=by rw [←sq_abs,tn,one_pow]
  have rho:‖Real.cos t‖≤1:=by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one t
  have rh:|Real.sin t|≤1:=Real.abs_sin_le_one t
  have en:0≤e:=(abs_nonneg _).trans ex
  dsimp only
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  have eq:r*(Real.cos t*du 1+τ*Real.sin t*du I)-(σ*τ)*(-r*Real.sin t*dv 1+τ*r*Real.cos t*dv I)=
      r*Real.cos t*(du 1-σ*dv I)+r*τ*Real.sin t*(σ*dv 1+du I):=by
    linear_combination -(σ*r*Real.cos t*dv I)*tau
  rw [eq]
  calc
    _≤|r*Real.cos t*(du 1-σ*dv I)|+|r*τ*Real.sin t*(σ*dv 1+du I)|:=abs_add_le _ _
    _≤r*e+r*e:=by
      simp only [abs_mul,abs_of_nonneg rp,tn,mul_one]
      have cy:|du 1-σ*dv I|≤e:=by rwa [abs_sub_comm]
      apply add_le_add
      · exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left rho rp) cy (abs_nonneg _) rp
      · exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left rh rp) ex (abs_nonneg _) rp
    _=2*r*e:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quarter_circle_radial_flux_differential
