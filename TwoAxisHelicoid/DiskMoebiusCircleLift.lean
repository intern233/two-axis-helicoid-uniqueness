import TwoAxisHelicoid.Vendor.Plateau.Topology.LoopSpace.DiskAutomorphism
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Real Set Metric
open DifferentialGeometry.Topology

theorem circle_map_add_circle_parameter (t : ℝ) :
    circleMap 0 1 (2*Real.pi*t)=(AddCircle.toCircle (t:loopCircle):ℂ) := by
  simp only [AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,circleMap,
    ofReal_one,one_mul,zero_add]

/-- A disk automorphism has an actual continuous strictly increasing
radian lift on the boundary. Its full-period equation and boundary
values are derived from the existing explicit Möbius construction. -/
theorem disk_moebius_has_radian_boundary_lift {a : ℂ} (inside : ‖a‖<1) :
    ∃ ρ : ℝ → ℝ,Continuous ρ ∧ StrictMono ρ ∧
      (∀ θ,ρ (θ+2*Real.pi)=ρ θ+2*Real.pi) ∧
      (∀ θ,diskMoebius a (circleMap 0 1 θ)=circleMap 0 1 (ρ θ)) := by
  obtain ⟨g,continuousG,monotoneG,lift⟩ :=
    exists_continuous_circleDeg1Lift_diskAutomorphismBoundary a 1 inside (by simp)
  let ρ : ℝ → ℝ := fun θ => 2*Real.pi*g (θ/(2*Real.pi))
  have positive : 0<2*Real.pi := Real.two_pi_pos
  refine ⟨ρ,continuous_const.mul (continuousG.comp (continuous_id.div_const _)),?_,?_,?_⟩
  · intro θ φ ordered
    exact mul_lt_mul_of_pos_left (monotoneG (div_lt_div_of_pos_right ordered positive)) positive
  · intro θ
    change 2*Real.pi*g ((θ+2*Real.pi)/(2*Real.pi))=2*Real.pi*g (θ/(2*Real.pi))+2*Real.pi
    rw [show (θ+2*Real.pi)/(2*Real.pi)=θ/(2*Real.pi)+1 by field_simp,g.map_add_one]
    ring
  · intro θ
    have equal := congrArg (fun x : loopCircle => (AddCircle.toCircle x:ℂ))
      (lift (θ/(2*Real.pi)))
    rw [diskAutomorphismBoundary_toCircle,Complex.coe_diskAutomorphismCircle_apply,one_mul,
      ←circle_map_add_circle_parameter,←circle_map_add_circle_parameter] at equal
    have cancel : 2*Real.pi*(θ/(2*Real.pi))=θ := by field_simp
    rw [cancel] at equal
    exact equal.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_moebius_has_radian_boundary_lift
