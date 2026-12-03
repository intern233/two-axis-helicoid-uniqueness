import TwoAxisHelicoid.PaperSecantGraphHessian
import TwoAxisHelicoid.PaperUniformJetNeighborhood

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

theorem graph_segment_stays_small {J:Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {p q:J} {δ t:ℝ} (a:‖p‖<δ/4) (b:‖q‖<δ/4) (ht:t∈Icc (0:ℝ) 1) :
    ‖graphJetSegment p q t‖<δ := by
  have nm:‖t‖≤1:=by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  calc
    ‖graphJetSegment p q t‖ ≤ ‖p‖+‖t • (q-p)‖:=norm_add_le _ _
    _ = ‖p‖+‖t‖*‖q-p‖:=by rw [norm_smul]
    _ ≤ ‖p‖+1*‖q-p‖:=by gcongr
    _ ≤ ‖p‖+(‖q‖+‖p‖):=by simpa using add_le_add_right (norm_sub_le q p) ‖p‖
    _ < δ:=by linarith [norm_nonneg p]

theorem unit_average_norm_distance {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G:ℝ→E} (co:ContinuousOn G (Icc (0:ℝ) 1)) {K:E} {ε:ℝ}
    (bd:∀ t∈Icc (0:ℝ) 1,‖G t-K‖≤ε) : ‖(∫ t in (0:ℝ)..1,G t)-K‖≤ε := by
  have id:(∫ t in (0:ℝ)..1,G t-K)=(∫ t in (0:ℝ)..1,G t)-K:=by
    rw [intervalIntegral.integral_sub (co.intervalIntegrable_of_Icc zero_le_one (μ:=volume)) intervalIntegrable_const]
    simp
  rw [←id]
  have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t=>G t-K) (a:=(0:ℝ)) (b:=1) (C:=ε)
    (fun t ht=>bd t ((uIoc_subset_uIcc ht) |> fun h=>uIcc_of_le (show (0:ℝ)≤1 by norm_num) ▸ h))
  simpa using b

end TwoAxisHelicoid.Paper
