import TwoAxisHelicoid.PaperGluedChartRankWeights
import TwoAxisHelicoid.PaperMaterialChartFiniteSupport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- Linear flux corrections on an overlap may be summed in one chart:
an integer relabeling preserves their full fiber sum. The derivative
of a partition of unity then cancels them exactly. -/
theorem cancel_translated_material_traces {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S:Finset ℤ) (L:ι→ℤ→F→L[ℝ]ℝ) (v:ι→F) (o:ι) (shift:ι→ℤ)
    (outside:∀ i s,s∉S → L i s=0)
    (compatible:∀ i,v i≠0 → ∀ s,L i s=L o (s+shift i))
    (zero:∑ i,v i=0) : ∑ i,∑ s∈S,L i s (v i)=0 := by
  classical
  have trace (i:ι) : (∑ s∈S,L i s (v i))=∑ s∈S,L o s (v i):=by
    by_cases h:v i=0
    · simp [h]
    · have src : (∑' s:ℤ,L i s (v i))=∑ s∈S,L i s (v i) := tsum_eq_sum
        (fun s hs=>by rw [outside i s hs];rfl)
      have dst : (∑' s:ℤ,L o s (v i))=∑ s∈S,L o s (v i) := tsum_eq_sum
        (fun s hs=>by rw [outside o s hs];rfl)
      rw [←src,←dst]
      simp_rw [compatible i h]
      exact (Equiv.addRight (shift i)).tsum_eq (fun s=>L o s (v i))
  simp_rw [trace]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [←map_sum,zero,map_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cancel_translated_material_traces
