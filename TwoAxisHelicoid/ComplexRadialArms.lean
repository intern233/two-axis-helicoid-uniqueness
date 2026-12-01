import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology
open scoped Topology

noncomputable def complexRadialPoint (x : ℂ) (r θ : ℝ) : ℂ :=
  x+r • circleMap 0 1 θ

def complexRadialArm (x : ℂ) (θ R : ℝ) : Set ℂ :=
  (fun r => complexRadialPoint x r θ) '' Icc 0 R

theorem complexRadialPoint_distance (x : ℂ) (r θ : ℝ) :
    dist (complexRadialPoint x r θ) x=|r| := by
  simp [complexRadialPoint,dist_eq_norm,Real.norm_eq_abs]

theorem complexRadialPoint_zero (x : ℂ) (θ : ℝ) : complexRadialPoint x 0 θ=x := by
  simp [complexRadialPoint]

theorem complexRadialPoint_periodic (x : ℂ) (r θ : ℝ) :
    complexRadialPoint x r (θ+2*Real.pi)=complexRadialPoint x r θ := by
  exact congrArg (fun z : ℂ => x+r • z) ((periodic_circleMap 0 1) θ)

/-- The radius is the actual distance, and directions in a single
period are unique for positive radius. -/
theorem complex_radial_angle_of_equal {x : ℂ} {r s α θ φ : ℝ}
    (positive : 0<r) (nonnegative : 0≤s)
    (theta : θ∈Ico α (α+2*Real.pi)) (phi : φ∈Ico α (α+2*Real.pi))
    (equal : complexRadialPoint x r θ=complexRadialPoint x s φ) : θ=φ := by
  have radii := congrArg (fun q => dist q x) equal
  rw [complexRadialPoint_distance,complexRadialPoint_distance,
    abs_of_pos positive,abs_of_nonneg nonnegative] at radii
  subst s
  have directions : circleMap 0 1 θ=circleMap 0 1 φ :=
    (smul_right_injective ℂ positive.ne') (add_left_cancel equal)
  exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
    theta phi directions

/-- Any noncentral point has an angular parameter in a prescribed
full turn, with its actual distance as the radial parameter. -/
theorem complex_point_at_radial_angle (x w : ℂ) (α : ℝ) :
    ∃ θ∈Ioc α (α+2*Real.pi), w=complexRadialPoint x (dist w x) θ := by
  let r := dist w x
  have member : w-x∈circleMap 0 r '' Ioc α (α+2*Real.pi) := by
    rw [(periodic_circleMap 0 r).image_Ioc Real.two_pi_pos α,range_circleMap]
    simp [r,dist_eq_norm]
  obtain ⟨θ,hθ,equal⟩ := member
  refine ⟨θ,hθ,?_⟩
  have scale : circleMap 0 r θ=r • circleMap 0 1 θ := by
    simp [circleMap_zero,Complex.real_smul]
  change w=x+r • circleMap 0 1 θ
  rw [←scale,equal]
  abel

/-- Distinct rays in one turn meet only at their center. -/
theorem complex_radial_arms_intersect_at_center {x q : ℂ} {α β R : ℝ}
    (ordered : α<β) (width : β<α+2*Real.pi)
    (first : q∈complexRadialArm x α R) (second : q∈complexRadialArm x β R) : q=x := by
  obtain ⟨r,hr,eqr⟩ := first
  obtain ⟨s,hs,eqs⟩ := second
  by_cases zero : r=0
  · simpa only [zero,complexRadialPoint_zero] using eqr.symm
  · have positive : 0<r := lt_of_le_of_ne hr.1 (fun equal => zero equal.symm)
    have equal := complex_radial_angle_of_equal positive hs.1
      (show α∈Ico α (α+2*Real.pi) from ⟨le_rfl,by linarith [Real.pi_pos]⟩)
      ⟨ordered.le,width⟩ (eqr.trans eqs.symm)
    exact (ordered.ne equal).elim

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complex_radial_arms_intersect_at_center
