import TwoAxisHelicoid.AnalyticSelectedScalarInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

theorem positive_square_root_analytic {x : ℝ} (positive : 0<x) :
    AnalyticAt ℝ Real.sqrt x := by
  apply analytic_selected_scalar_inverse (F:=fun t : ℝ => t^2)
    (I:=Ioi 0) (J:=Ioi 0) isOpen_Ioi isOpen_Ioi positive
    (fun t ht => ⟨Real.sqrt_pos.mpr ht,Real.sq_sqrt ht.le⟩)
  · intro a ha b hb equal
    exact (sq_eq_sq₀ ha.le hb.le).mp equal
  · fun_prop
  · have derivative := ((hasDerivAt_id (Real.sqrt x)).pow 2).deriv
    have d : deriv (fun t : ℝ => t^2) (Real.sqrt x)=2*Real.sqrt x := by
      simpa only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using! derivative
    rw [d]
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr positive).ne'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_square_root_analytic
