import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
theorem finite_separate_components_force_marked_area {Y ι:Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [Fintype ι] (μ:Measure Y) (k b:ℝ≥0∞)
    (V:Set Y) (op:IsOpen V) (p:ι→Y) (inside:∀i,p i∈V)
    (different:∀i j,p j∈connectedComponentIn V (p i)→i=j)
    (W:Set Y) (marked:∀i,connectedComponentIn V (p i)⊆W)
    (lower:∀i,b≤k*μ (connectedComponentIn V (p i))):
    (Fintype.card ι:ℝ≥0∞)*b≤k*μ W:=by
  classical
  let C:=fun i=>connectedComponentIn V (p i)
  have dis:Pairwise (Disjoint on C):=by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro y yi yj
    have eq:C i=C j:=(connectedComponentIn_eq yi).trans (connectedComponentIn_eq yj).symm
    have pjc:p j∈C i:=eq.symm ▸ (show p j∈C j from mem_connectedComponentIn (inside j))
    exact ne (different i j pjc)
  have meas(i:ι):MeasurableSet (C i):=op.connectedComponentIn.measurableSet
  calc
    _ = ∑_i:ι,b:=by simp [nsmul_eq_mul]
    _ ≤ ∑i:ι,k*μ (C i):=Finset.sum_le_sum (fun i _=>lower i)
    _ = k*μ (⋃ i,C i):=by rw [measure_iUnion dis meas,tsum_fintype,Finset.mul_sum]
    _ ≤ _:=mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset marked)) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_separate_components_force_marked_area
