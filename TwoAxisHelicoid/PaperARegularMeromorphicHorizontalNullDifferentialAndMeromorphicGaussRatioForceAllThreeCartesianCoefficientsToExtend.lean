import TwoAxisHelicoid.NullGaussAlgebra
import Mathlib.Analysis.Meromorphic.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology
open scoped Topology

theorem meromorphic_horizontal_minus_and_gauss_ratio_of_a_nonzero_meromorphic_null_frame_force_all_cartesian_differentials
    (P:ℂ→Fin 3→ℂ)(nul:∀ᶠ z in 𝓝[≠] (0:ℂ),ComplexNull (P z))
    (mL:MeromorphicAt (fun z=>nullHorizontalMinus (P z)) 0)
    (nz:∀ᶠ z in 𝓝[≠] (0:ℂ),nullHorizontalMinus (P z)≠0)
    (mQ:MeromorphicAt (fun z=>nullGauss (P z)) 0):
    ∀j:Fin 3,MeromorphicAt (fun z=>P z j) 0:=by
  have mH:MeromorphicAt (fun z=>P z 2) 0:=(mQ.mul mL).congr (by
    filter_upwards [nz] with z hn
    exact div_mul_cancel₀ _ hn)
  have mB:MeromorphicAt (fun z=>nullHorizontalPlus (P z)) 0:=(((mH.pow 2).neg).div mL).congr (by
    filter_upwards [nz,nul] with z hn null
    exact (div_eq_iff hn).mpr ((null_horizontal_product null).symm.trans (mul_comm _ _)))
  intro j
  fin_cases j
  · apply ((mL.add mB).div (MeromorphicAt.const (2:ℂ) 0)).congr
    filter_upwards with z
    change (P z 0-I*P z 1+(P z 0+I*P z 1))/2=P z 0
    ring
  · apply ((mB.sub mL).div (MeromorphicAt.const (2*I) 0)).congr
    filter_upwards with z
    change ((P z 0+I*P z 1)-(P z 0-I*P z 1))/(2*I)=P z 1
    field_simp
    ring
  · exact mH
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_horizontal_minus_and_gauss_ratio_of_a_nonzero_meromorphic_null_frame_force_all_cartesian_differentials
