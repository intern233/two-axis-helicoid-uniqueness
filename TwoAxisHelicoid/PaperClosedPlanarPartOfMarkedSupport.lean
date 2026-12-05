import TwoAxisHelicoid.PaperClosedParallelConcentrationPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped RealInnerProductSpace
/-- The full planes in a closed set form a closed set of heights. If each
point away from an exceptional set has its entire plane present, exactly
the residual points in the exceptional set may lie outside these planes. -/
theorem closed_support_with_planar_regular_points {C P:Set E3} (cl:IsClosed C) (n:E3) (un:‖n‖=1)
    (all:∀x∈C,x∉P→∀y:E3,inner ℝ n y=inner ℝ n x→y∈C):
    ∃J:Set ℝ,IsClosed J ∧ (∀t:ℝ,t∈J ↔ ∀y:E3,inner ℝ n y=t→y∈C) ∧
      C={y:E3|inner ℝ n y∈J} ∪ (C∩P) :=by
  have one:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un];norm_num
  let J:Set ℝ:={t|∀v:E3,inner ℝ n v=0→t • n+v∈C}
  have closed:IsClosed J:=by
    have e:J=⋂v:E3,⋂(_h:inner ℝ n v=0),(fun t:ℝ=>t • n+v) ⁻¹' C:=by ext t;simp [J]
    rw [e]
    exact isClosed_iInter fun v=>isClosed_iInter fun _=>cl.preimage (Continuous.add (continuous_id.smul continuous_const) continuous_const)
  have equiv(t:ℝ):t∈J ↔ ∀y:E3,inner ℝ n y=t→y∈C:=by
    constructor
    · intro h y eq
      have zero:inner ℝ n (y-t • n)=0:=by rw [inner_sub_right,real_inner_smul_right,one,eq];ring
      simpa only [add_sub_cancel] using h (y-t • n) zero
    · intro h v hv
      exact h _ (by rw [inner_add_right,real_inner_smul_right,one,hv];ring)
  refine ⟨J,closed,equiv,?_⟩
  ext x
  constructor
  · intro hx
    by_cases bad:x∈P
    · exact Or.inr ⟨hx,bad⟩
    · exact Or.inl ((equiv _).mpr (all x hx bad))
  · rintro (h|h)
    · exact (equiv _).mp h x rfl
    · exact h.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_support_with_planar_regular_points
