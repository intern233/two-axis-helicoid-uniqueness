import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace TwoAxisHelicoid
open Real Set Filter Topology
open scoped Topology

noncomputable def catenoidHeightRatio (u : ℝ) : ℝ := u/Real.cosh u

theorem catenoid_cosh_bound {u : ℝ} (small : |u|≤1) : Real.cosh u<3 := by
  have up : u≤1 := (le_abs_self u).trans small
  have down : -u≤1 := (neg_le_abs u).trans small
  rw [Real.cosh_eq]
  have a := (Real.exp_le_exp.mpr up).trans_lt Real.exp_one_lt_three
  have b := (Real.exp_le_exp.mpr down).trans_lt Real.exp_one_lt_three
  linarith

theorem catenoid_radial_derivative_positive {u : ℝ} (small : |u|<1) :
    0<Real.cosh u-u*Real.sinh u := by
  have sinhBound : |Real.sinh u|<Real.cosh u := by
    apply abs_lt.mpr
    constructor
    · have h := Real.exp_pos u
      rw [←Real.cosh_add_sinh] at h
      linarith
    · have h := Real.exp_pos (-u)
      rw [←Real.cosh_sub_sinh] at h
      linarith
  have bound : u*Real.sinh u<Real.cosh u := calc
    u*Real.sinh u≤|u*Real.sinh u| := le_abs_self _
    _=|u| * |Real.sinh u| := abs_mul _ _
    _≤|u| * Real.cosh u := mul_le_mul_of_nonneg_left sinhBound.le (abs_nonneg u)
    _<1*Real.cosh u := mul_lt_mul_of_pos_right small (Real.cosh_pos u)
    _=Real.cosh u := one_mul _
  linarith

theorem catenoidHeightRatio_hasDerivAt (u : ℝ) :
    HasDerivAt catenoidHeightRatio
      ((Real.cosh u-u*Real.sinh u)/(Real.cosh u)^2) u := by
  simpa only [catenoidHeightRatio,one_mul,id_eq,Pi.div_apply] using!
    (hasDerivAt_id u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'

theorem catenoidHeightRatio_strictMono : StrictMonoOn catenoidHeightRatio (Icc (-1/2) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u _ => (catenoidHeightRatio_hasDerivAt u).continuousAt.continuousWithinAt)
  intro u inside
  have iu : u∈Ioo (-1/2:ℝ) (1/2) := by simpa only [interior_Icc] using inside
  rw [(catenoidHeightRatio_hasDerivAt u).deriv]
  exact div_pos (catenoid_radial_derivative_positive (by rw [abs_lt]; constructor <;> linarith [iu.1,iu.2]))
    (sq_pos_of_pos (Real.cosh_pos u))

theorem catenoidHeightRatio_endpoints :
    catenoidHeightRatio (-1/2)< -1/10 ∧ 1/10<catenoidHeightRatio (1/2) := by
  have upper : Real.cosh (1/2)<3 := catenoid_cosh_bound (by norm_num)
  have positive := Real.cosh_pos (1/2)
  have right : 1/10<catenoidHeightRatio (1/2) := by
    unfold catenoidHeightRatio
    apply (lt_div_iff₀ positive).mpr
    linarith
  have odd : catenoidHeightRatio (-1/2)= -catenoidHeightRatio (1/2) := by
    change (-1/2)/Real.cosh (-1/2)= -((1/2)/Real.cosh (1/2))
    rw [show (-1/2:ℝ)= -(1/2) by ring,Real.cosh_neg,neg_div]
  exact ⟨by rw [odd]; linarith,right⟩

/-- The normalized height uniquely selects the comparison catenoid.
This is an actual intermediate-value construction on a fixed interval. -/
theorem catenoidHeightRatio_unique_root {t : ℝ} (small : |t|<1/10) :
    ∃! u, u∈Ioo (-1/2:ℝ) (1/2) ∧ catenoidHeightRatio u=t := by
  obtain ⟨left,right⟩ := catenoidHeightRatio_endpoints
  have bounds := abs_lt.mp small
  obtain ⟨u,inside,equal⟩ := intermediate_value_Icc (by norm_num : (-1/2:ℝ)≤1/2)
    (fun x _ => (catenoidHeightRatio_hasDerivAt x).continuousAt.continuousWithinAt)
    (show t∈Icc (catenoidHeightRatio (-1/2)) (catenoidHeightRatio (1/2)) from
      ⟨by linarith,by linarith⟩)
  have interior : u∈Ioo (-1/2:ℝ) (1/2) := by
    constructor
    · apply lt_of_le_of_ne inside.1
      intro endpoint
      rw [←endpoint] at equal
      linarith
    · apply lt_of_le_of_ne inside.2
      intro endpoint
      rw [endpoint] at equal
      linarith
  refine ⟨u,⟨interior,equal⟩,?_⟩
  rintro v ⟨iv,eq⟩
  exact catenoidHeightRatio_strictMono.injOn (Ioo_subset_Icc_self iv) inside (eq.trans equal.symm)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoidHeightRatio_unique_root
