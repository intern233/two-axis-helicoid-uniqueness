import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Topology
/-- Homothetically normalized physical area restricted to a specified portion of the original surface. -/
def PaperSurface.rescaledAreaFrom (s:PaperSurface) (T:Set s.carrier) (a:ℕ→ℝ) (j:ℕ) (U:Set E3):ℝ≥0∞:=
  (ENNReal.ofReal (a j))^2*s.physicalRiemannianArea
    (T ∩ (fun q=>a j • coordinateToEuclidean (s.position q)) ⁻¹' U)

theorem PaperSurface.compact_large_area_from_has_concentration_point (s:PaperSurface)
    (T:Set s.carrier) (a:ℕ→ℝ) (l:Ultrafilter ℕ) {K:Set E3} (c:IsCompact K)
    (h:Tendsto (fun j=>s.rescaledAreaFrom T a j K) (l:Filter ℕ) (𝓝 ⊤)):
    ∃x∈K,x∈areaConcentrationSet (s.rescaledAreaFrom T a) (l:Filter ℕ):=by
  apply compact_unbounded_mass_meets_concentration_set (s.rescaledAreaFrom T a)
    (fun j=>by simp [PaperSurface.rescaledAreaFrom])
    (fun j _ _ sub=>mul_le_mul_of_nonneg_left (measure_mono (inter_subset_inter_right _ (preimage_mono sub))) bot_le)
    _ l c h
  intro j U V
  dsimp only [PaperSurface.rescaledAreaFrom]
  rw [preimage_union,inter_union_distrib_left,←mul_add]
  exact mul_le_mul_of_nonneg_left (measure_union_le _ _) bot_le

theorem PaperSurface.concentrationFrom_mono (s:PaperSurface) (a:ℕ→ℝ) (l:Filter ℕ):
    Monotone (fun T:Set s.carrier=>areaConcentrationSet (s.rescaledAreaFrom T a) l):=by
  intro T T' sub x hx U hu
  apply ENNReal.tendsto_nhds_top
  intro n
  filter_upwards [(ENNReal.tendsto_nhds_top_iff_nat.mp (hx U hu)) n] with j h
  exact h.trans_le (mul_le_mul_of_nonneg_left (measure_mono (inter_subset_inter_left _ sub)) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.compact_large_area_from_has_concentration_point
#print axioms TwoAxisHelicoid.Paper.PaperSurface.concentrationFrom_mono
