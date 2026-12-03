import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Any compact lifted set avoiding the blowdown origin eventually avoids
every prescribed compact core in the unscaled original surface. -/
theorem raw_compact_uniform_lifts_escape_original_compact_sets
    {s:PaperSurface} {K:Set E3} (compact:IsCompact K) (kn:K.Nonempty) (away:(0:E3)∉K)
    {l:Filter ℕ} {a:ℕ→ℝ} (shrinks:Tendsto a l (𝓝 0)) {π:ℕ→E3→s.carrier}
    (conv:TendstoUniformlyOn (fun j y=>a j • coordinateToEuclidean (s.position (π j y))) id l K)
    {C:Set s.carrier} (core:IsCompact C) : ∀ᶠ j in l,∀ y∈K,π j y∉C := by
  obtain ⟨x,xk,minx⟩:=compact.exists_isMinOn kn continuous_norm.continuousOn
  have ep:0<‖x‖:=norm_pos_iff.mpr (fun eq=>away (eq ▸ xk))
  by_cases cn:C.Nonempty
  · let Y:=coordinateToEuclidean ∘ s.position
    have yc:Continuous Y:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
    obtain ⟨q₀,qc,bound⟩:=core.exists_isMaxOn cn (continuous_norm.comp yc).continuousOn
    have scales:Tendsto (fun j=>‖a j‖*‖Y q₀‖) l (𝓝 0):=by
      simpa only [norm_zero,zero_mul] using shrinks.norm.mul_const ‖Y q₀‖
    have small:=Metric.tendsto_nhds.mp scales (‖x‖/2) (half_pos ep)
    filter_upwards [small,Metric.tendstoUniformlyOn_iff.mp conv (‖x‖/2) (half_pos ep)] with j smallj approx
    intro y yk mem
    have low:‖x‖≤‖y‖:=minx yk
    have ceiling:‖Y (π j y)‖≤‖Y q₀‖:=bound mem
    have near:dist y (a j • Y (π j y))<‖x‖/2:=approx y yk
    have tri:=dist_triangle y (a j • Y (π j y)) 0
    rw [dist_zero_right,dist_zero_right,norm_smul] at tri
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at smallj
    linarith only [low,near,tri,mul_le_mul_of_nonneg_left ceiling (norm_nonneg (a j)),smallj]
  · exact .of_forall fun j y _ mem=>cn ⟨π j y,mem⟩
end
end TwoAxisHelicoid.Paper
