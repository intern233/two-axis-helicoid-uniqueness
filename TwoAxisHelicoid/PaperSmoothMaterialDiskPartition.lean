import TwoAxisHelicoid.PaperFiniteMaterialDiskCover
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold

/-- Smooth compact weights supported strictly inside the physical chart
disks. Their values sum to one and every directional derivative sums to zero
throughout the open union of the inner disks. -/
theorem smooth_material_disk_partition {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) (rp : ∀ i, 0 < r i) :
    ∃ χ : I → ℂ → ℝ, (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
      tsupport (χ i) ⊆ ball (c i) (2*r i) ∧ ∀ z, 0 ≤ χ i z) ∧
      ∀ z ∈ ⋃ i, ball (c i) (r i),
        (∑ i, χ i z) = 1 ∧ ∀ e : ℂ, (∑ i, fderiv ℝ (χ i) z e) = 0 := by
  classical
  let K := ⋃ i, closedBall (c i) (r i)
  let U := fun i => ball (c i) (2*r i)
  let W := ⋃ i, ball (c i) (r i)
  have closed : IsClosed K := isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
  have within : W ⊆ K := iUnion_mono (fun _ => ball_subset_closedBall)
  have cover : K ⊆ ⋃ i, U i := iUnion_mono (fun i => closedBall_subset_ball (by linarith [rp i]))
  obtain ⟨p,sub⟩ : ∃ p : SmoothPartitionOfUnity I 𝓘(ℝ,ℂ) ℂ K, p.IsSubordinate U :=
    SmoothPartitionOfUnity.exists_isSubordinate _ closed U (fun _ => isOpen_ball) cover
  let χ : I → ℂ → ℝ := fun i => p i
  have smooth (i : I) : ContDiff ℝ ∞ (χ i) := contMDiff_iff_contDiff.mp (p i).contMDiff
  have sum (z : ℂ) (hz : z∈W) : (∑ i, χ i z) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (within hz)
  refine ⟨χ, fun i => ⟨smooth i, ?_, sub i, p.nonneg i⟩, ?_⟩
  · exact (isCompact_closedBall (c i) (2*r i)).of_isClosed_subset (isClosed_tsupport _) ((sub i).trans ball_subset_closedBall)
  · intro z hz
    refine ⟨sum z hz, ?_⟩
    have eq : (fun w => ∑ i, χ i w) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) :=
      Filter.eventually_of_mem ((isOpen_iUnion fun _ => isOpen_ball).mem_nhds hz) sum
    have der := eq.fderiv_eq (𝕜 := ℝ)
    simp only [fderiv_fun_const, Pi.zero_apply] at der
    have sumD := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((smooth i).differentiable (by simp) z).hasFDerivAt)
    intro e
    have applied := congrArg (fun L : ℂ →L[ℝ] ℝ => L e) (sumD.fderiv.symm.trans der)
    simpa using applied

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_material_disk_partition
