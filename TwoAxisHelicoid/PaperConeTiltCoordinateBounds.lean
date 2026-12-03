import TwoAxisHelicoid.PaperStereographicGauss

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped Topology

theorem component_bounds_of_small_normal_tilt {n : E3} (unit : ‖n‖=1)
    {k : ℝ} (small : Real.sqrt (1-(n 2)^2) ≤ k) (narrow : k≤1/4) :
    3/4≤|n 2| ∧ 4*(|n 0| + |n 1|)≤8*k := by
  have eq := unit_normal_coordinate_sq unit
  have nonneg : 0≤1-(n 2)^2 := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  have kp : 0≤k := (Real.sqrt_nonneg _).trans small
  have sq := Real.sq_sqrt nonneg
  have bd : 1-(n 2)^2≤k^2 := by
    rw [← sq];exact pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2
  have c₀ : |n 0|≤k := by nlinarith [sq_abs (n 0),abs_nonneg (n 0),sq_nonneg (n 1)]
  have c₁ : |n 1|≤k := by nlinarith [sq_abs (n 1),abs_nonneg (n 1),sq_nonneg (n 0)]
  constructor
  · have aa := abs_nonneg (n 2)
    nlinarith [sq_abs (n 2),mul_self_le_mul_self kp narrow,sq_nonneg (|n 2| - 3/4)]
  · linarith

end TwoAxisHelicoid.Paper
