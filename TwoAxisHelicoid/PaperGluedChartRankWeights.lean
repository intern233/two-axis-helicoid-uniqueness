import TwoAxisHelicoid.PaperPhysicalRankCocycle
import TwoAxisHelicoid.PaperBufferedMaterialRanks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff

/-- In chart i, a cutoff is the weighted sum of the local material
amplitudes after the original transition to each neighboring chart. -/
def materialChartWeight {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G : MaterialDiskRoutes ι o Ω) (D : G.Edge→ℤ) (χ : ι→ℂ→ℝ)
    (w : ℤ→ℝ) (i : ι) (s : ℤ) (z : ℂ) : ℝ :=
  ∑ k,χ k z*w (s+G.displacement D i k)

theorem materialChartWeight_smooth {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G : MaterialDiskRoutes ι o Ω) (D : G.Edge→ℤ) (χ : ι→ℂ→ℝ)
    (smooth : ∀ k,ContDiff ℝ ∞ (χ k)) (w : ℤ→ℝ) (i : ι) (s : ℤ) :
    ContDiff ℝ ∞ (materialChartWeight G D χ w i s) := by
  unfold materialChartWeight
  fun_prop

theorem MaterialWordCharts.weights_match {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G : MaterialDiskRoutes ι o Ω} {N : ℕ} {D : G.Edge→ℤ} {H : ℂ→Set ℝ}
    {P : ι→(ℂ→ℝ)→Prop} (C : MaterialWordCharts G N D H P) (pos : 1≤N)
    (χ : ι→ℂ→ℝ) (supported : ∀ i,tsupport (χ i)⊆G.disk i) (w : ℤ→ℝ) (i j : ι) (s : ℤ) :
    EqOn (materialChartWeight G D χ w i s) (materialChartWeight G D χ w j (s+G.displacement D i j))
      (G.disk i ∩ G.disk j) := by
  intro z hz
  apply Finset.sum_congr rfl
  intro k _
  by_cases zero : χ k z=0
  · simp [zero]
  · have zk:=supported k (subset_tsupport (χ k) (show z∈Function.support (χ k) from zero))
    rw [add_assoc,C.displacement_cocycle pos i j k hz.1 hz.2 zk]

theorem MaterialWordCharts.weight_jets_match {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G : MaterialDiskRoutes ι o Ω} {N : ℕ} {D : G.Edge→ℤ} {H : ℂ→Set ℝ}
    {P : ι→(ℂ→ℝ)→Prop} (C : MaterialWordCharts G N D H P) (pos : 1≤N)
    (χ : ι→ℂ→ℝ) (supported : ∀ i,tsupport (χ i)⊆G.disk i) (w : ℤ→ℝ) (i j : ι) (s : ℤ)
    {z : ℂ} (hz : z∈G.disk i ∩ G.disk j) :
    fderiv ℝ (materialChartWeight G D χ w i s) z =
      fderiv ℝ (materialChartWeight G D χ w j (s+G.displacement D i j)) z := by
  have near : G.disk i ∩ G.disk j ∈ 𝓝 z := (isOpen_ball.inter isOpen_ball).mem_nhds hz
  have eq : materialChartWeight G D χ w i s =ᶠ[𝓝 z] materialChartWeight G D χ w j (s+G.displacement D i j) :=
    Filter.eventually_of_mem near (fun _ u => C.weights_match pos χ supported w i j s u)
  exact eq.fderiv_eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.materialChartWeight_smooth
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.weights_match
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.weight_jets_match
