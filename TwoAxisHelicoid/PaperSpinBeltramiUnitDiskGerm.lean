import TwoAxisHelicoid.PaperSpinBeltramiExtendGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped ContDiff

theorem spinBeltrami_extend_disk_germ (μ : ℝ × ℂ → ℂ) {p : ℝ} (S : Set (ℝ × ℂ)) (hS : IsOpen S)
    (hp : (p,(0:ℂ))∈S) (hμ : ContDiffOn ℝ ∞ μ S) (hn : ‖μ (p,0)‖ < 1) :
    ∃ ν : ℝ × ℂ → ℂ, ContDiff ℝ ∞ ν ∧ (∀ x, ‖ν x‖<1) ∧ ν =ᶠ[𝓝 (p,0)] μ := by
  have near : ∀ᶠ v in 𝓝 (p,0), ‖μ v‖ < 1 :=
    (hμ.continuousOn.continuousAt (hS.mem_nhds hp)).norm.eventually_lt continuousAt_const hn
  have good : S ∩ {v | ‖μ v‖<1} ∈ 𝓝 (p,0) := Filter.inter_mem (hS.mem_nhds hp) near
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp good
  let b : ContDiffBump (p,(0:ℂ)) := {rIn:=r/2,rOut:=r,rIn_pos:=half_pos hr,rIn_lt_rOut:=half_lt_self hr}
  let ν : ℝ × ℂ → ℂ := fun v=> (b v : ℂ)*μ v
  have hclosed : IsClosed (closedBall (p,(0:ℂ)) r) := isClosed_closedBall
  have hzero {v : ℝ × ℂ} (hv : v∉closedBall (p,(0:ℂ)) r) : ν v = 0 := by
    have he := b.zero_of_le_dist (not_le.mp (show ¬dist v (p,0) ≤ r from hv)).le
    simp [ν,he]
  refine ⟨ν,contDiff_iff_contDiffAt.mpr (fun v => ?_),?_,?_⟩
  · by_cases hv : v ∈ closedBall (p,(0:ℂ)) r
    · exact (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul (hμ.contDiffAt (hS.mem_nhds (hball hv).1))
    · have he : ν =ᶠ[𝓝 v] (fun _ => 0) := Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hv) (fun _ hw=>hzero hw)
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro v
    by_cases hv : v∈closedBall (p,(0:ℂ)) r
    · change ‖(b v : ℂ) * μ v‖ < 1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt (hball hv).2
    · rw [hzero hv,norm_zero]
      norm_num
  · filter_upwards [b.eventuallyEq_one] with v hv
    change b v = 1 at hv
    simp [ν,hv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBeltrami_extend_disk_germ
