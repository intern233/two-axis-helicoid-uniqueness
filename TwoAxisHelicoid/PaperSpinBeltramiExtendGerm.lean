import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped ContDiff

theorem spinBeltrami_extend_germ (μ : ℝ × ℂ → ℂ) {p : ℝ} (S : Set (ℝ × ℂ)) (hS : IsOpen S)
    (hp : (p,(0:ℂ))∈S) (hμ : ContDiffOn ℝ ∞ μ S) (hz : ∀ z, (p,z)∈S → μ (p,z)=0) :
    ∃ ν : ℝ × ℂ → ℂ, ContDiff ℝ ∞ ν ∧ (∀ z, ν (p,z)=0) ∧ ν =ᶠ[𝓝 (p,0)] μ := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hp)
  let b : ContDiffBump (p,(0:ℂ)) := {rIn:=r/2,rOut:=r,rIn_pos:=half_pos hr,rIn_lt_rOut:=half_lt_self hr}
  let ν : ℝ × ℂ → ℂ := fun v=> (b v : ℂ)*μ v
  have hclosed : IsClosed (closedBall (p,(0:ℂ)) r) := isClosed_closedBall
  have hzero {v : ℝ × ℂ} (hv : v∉closedBall (p,(0:ℂ)) r) : ν v = 0 := by
    have he := b.zero_of_le_dist (not_le.mp (show ¬dist v (p,0) ≤ r from hv)).le
    simp [ν,he]
  refine ⟨ν,contDiff_iff_contDiffAt.mpr (fun v => ?_),?_,?_⟩
  · by_cases hv : v ∈ closedBall (p,(0:ℂ)) r
    · have hvs := hball hv
      exact (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul (hμ.contDiffAt (hS.mem_nhds hvs))
    · have he : ν =ᶠ[𝓝 v] (fun _ => 0) := Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hv) (fun _ hw=>hzero hw)
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro z
    by_cases h : (p,z)∈closedBall (p,(0:ℂ)) r
    · simp [ν,hz _ (hball h)]
    · exact hzero h
  · filter_upwards [b.eventuallyEq_one] with v hv
    change b v = 1 at hv
    simp [ν,hv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBeltrami_extend_germ
