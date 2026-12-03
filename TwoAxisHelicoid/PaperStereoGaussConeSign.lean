import TwoAxisHelicoid.PaperPhysicalConeWeakHeightSign
import TwoAxisHelicoid.PaperSingleNormalCap
import TwoAxisHelicoid.PaperNormalParameters

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian Bornology
open scoped Topology ComplexConjugate Manifold
noncomputable section

/-- The sign of either actual logarithmic stereographic modulus fixes the
hemisphere of a unit normal. An equatorial normal has modulus one. -/
theorem stereo_log_height_hemisphere {n : E3} (unit : ‖n‖=1) (nz : stereoGauss n≠0) :
    (n 2=0 → ‖stereoGauss n‖=1) ∧
    (0<Real.log ‖stereoGauss n‖ → 0≤n 2) ∧
    (0<Real.log ‖(stereoGauss n)⁻¹‖ → n 2≤0) := by
  let x:=‖stereoGauss n‖
  have xp : 0<x := norm_pos_iff.mpr nz
  have np : n≠e3 := by intro e;apply nz;simp [e,stereoGauss,e3]
  have eqn:=congrArg (fun u:E3=>u 2) (inverseStereoGauss_stereoGauss unit np)
  change (x^2+1)⁻¹*(x^2-1)=n 2 at eqn
  have val : (x^2-1)/(1+x^2)=n 2 := by simpa only [div_eq_mul_inv,mul_comm,add_comm] using eqn
  have den : 0<1+x^2 := by positivity
  constructor
  · intro eq
    rw [eq,div_eq_zero_iff] at val
    rcases val with h|h
    · change x=1
      nlinarith [sq_nonneg (x-1),mul_pos xp (by linarith : 0<x+1)]
    · exact (den.ne' h).elim
  constructor
  · intro large
    have high : 1<x := (Real.log_pos_iff xp.le).mp large
    rw [←val]
    exact div_nonneg (by nlinarith [sq_nonneg (x-1)]) den.le
  · intro small
    rw [norm_inv,Real.log_inv] at small
    have low : x<1 := (Real.log_neg_iff xp).mp (neg_pos.mp small)
    rw [←val]
    apply div_nonpos_of_nonpos_of_nonneg _ den.le
    nlinarith [mul_nonneg xp.le (sub_nonneg.mpr low.le)]
end
end TwoAxisHelicoid.Paper
