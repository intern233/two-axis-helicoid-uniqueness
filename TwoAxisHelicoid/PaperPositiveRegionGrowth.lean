import TwoAxisHelicoid.PaperPositiveDiskBoundary

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- Bounding the true holomorphic derivative on the zero boundary of a
positive-real-part region controls its growth by the distance to the complement. -/
theorem positive_region_growth_from_level_derivative {F : ℂ → ℂ} {U : Set ℂ}
    (op : IsOpen U) (hol : DifferentiableOn ℂ F U) (pos : ∀ p∈U, 0<(F p).re) {C : ℝ}
     (level : ∀ q∈frontier U, (F q).re=0 ∧ DifferentiableAt ℂ F q ∧ ‖deriv F q‖≤C)
    {a : ℂ} (out : a∉U) (p : ℂ) (inside : p∈U) :
    (F p).re ≤ 2 * dist p a * C := by
  let R := infDist p Uᶜ
  have ne : Uᶜ.Nonempty := ⟨a,out⟩
  have rp : 0<R := (infDist_pos_iff_notMem_closure ne).mp (by rw [op.isClosed_compl.closure_eq]; exact not_not.mpr inside)
  obtain ⟨q,qout,qd⟩ := op.isClosed_compl.exists_infDist_eq_dist ne p
  have rad : dist q p=R := (dist_comm q p).trans qd.symm
  have cover : ball p R ⊆ U := ball_infDist_compl_subset
  have closureq : q∈closure (ball p R) := by rw [closure_ball _ rp.ne',mem_closedBall,rad]
  have fr : q ∈ frontier U := by
    rw [frontier,op.interior_eq]
    exact ⟨closure_mono cover closureq,qout⟩
  obtain ⟨zero,dq,bq⟩ := level q fr
  have low := positive_disk_boundary_gradient rp rad (hol.mono cover) (fun z hz => pos z (cover hz)) zero dq
  have upper : R ≤ dist p a := infDist_le_dist_of_mem out
  exact low.trans (mul_le_mul (mul_le_mul_of_nonneg_left upper (by norm_num)) bq (norm_nonneg _) (by positivity))

end TwoAxisHelicoid.Paper
