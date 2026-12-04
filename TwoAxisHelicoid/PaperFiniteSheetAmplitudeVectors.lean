import TwoAxisHelicoid.PaperIntegerRankBox
import TwoAxisHelicoid.PaperInterpolatedSheetAmplitudes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- A common finite set of integer material labels retains both the full
unit mass and the full discrepancy norm for each generator. -/
theorem finite_material_amplitude_vectors {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (D : I → ℤ) :
    let w := physicalRankAmplitude (physicalWordRank (n := n) D)
    ∃ T : Finset ℤ, ∃ a : EuclideanSpace ℝ T, ∃ v : I → EuclideanSpace ℝ T,
      (∀ s : T, a s = w s) ∧ (∀ i (s : T), v i s = w (s + D i)) ∧
      (∀ s ∉ T, w s = 0 ∧ ∀ i, w (s + D i) = 0) ∧
      ‖a‖ = 1 ∧ ∀ i, ‖v i - a‖ ≤ Real.sqrt (2 / ((n : ℝ) + 1)) := by
  classical
  intro w
  let f : (I → Fin (n+1)) → ℤ := physicalWordRank D
  let S := Finset.univ.image f
  let T := S ∪ (Finset.univ.biUnion fun i : I => S.image (fun k => k - D i))
  have off (s : ℤ) (hs : s ∉ S) : w s = 0 := by
    change physicalRankAmplitude f s = 0
    simp [physicalRankAmplitude, rankMass_off Finset.univ f hs]
  have outside (s : ℤ) (hs : s ∉ T) : w s = 0 ∧ ∀ i, w (s + D i) = 0 := by
    constructor
    · exact off s (fun h => hs (Finset.mem_union_left _ h))
    · intro i
      apply off
      intro active
      apply hs
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨s + D i, active, by omega⟩⟩)
  let a : EuclideanSpace ℝ T := WithLp.toLp 2 (fun s : T => w s)
  let v (i : I) : EuclideanSpace ℝ T := WithLp.toLp 2 (fun s : T => w (s + D i))
  refine ⟨T, a, v, fun _ => rfl, fun _ _ => rfl, outside, ?_, ?_⟩
  · have unit := physicalRankAmplitude_unit f
    change ∑' s : ℤ, (w s)^2 = 1 at unit
    rw [tsum_eq_sum (s := T) (fun s h => by simp [(outside s h).1])] at unit
    have eq : ‖a‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ s : T, (w s)^2) = 1
      exact (Finset.sum_attach T (fun k => (w k)^2)).trans unit
    nlinarith only [eq, norm_nonneg a]
  · intro i
    have bound := physicalWordRank_folner n D i
    change ∑' s : ℤ, (w s-w (s+D i))^2 ≤ _ at bound
    rw [tsum_eq_sum (s := T) (fun s h => by simp [(outside s h).1, (outside s h).2 i])] at bound
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ s : T, (w (s+D i)-w s)^2) ≤ _
    calc
      _ = ∑ s : T, (w s - w (s + D i))^2 := Finset.sum_congr rfl (fun s _ => by ring)
      _ = ∑ s ∈ T, (w s - w (s + D i))^2 := Finset.sum_attach T (fun s : ℤ => (w s - w (s + D i))^2)
      _ ≤ _ := bound

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_material_amplitude_vectors
