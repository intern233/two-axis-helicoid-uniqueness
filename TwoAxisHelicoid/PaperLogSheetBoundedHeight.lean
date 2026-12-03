import TwoAxisHelicoid.PaperLogCoveringExterior
import TwoAxisHelicoid.LogarithmicGraphRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff

/-- On any fixed strip of radii of a proper physical sheet, bounded
physical height forces a bounded *lifted* polar angle. This uses the
position in the original ambient Euclidean space, hence applies to both
infinite tails of its angular seam. -/
theorem proper_log_sheet_bounded_height_bounds_angle {a : ℝ} {u : ℂ → ℝ}
    (proper : IsProperMap (fun q : {z:ℂ // 0≤z.re} =>
      logarithmicGraph u (insideLogHalfPlane a q))) (R H : ℝ) :
    ∃ C : ℝ, ∀ q : {z:ℂ // 0≤z.re}, (q:ℂ).re≤R → |u (insideLogHalfPlane a q)|≤H →
      |(q:ℂ).im|≤C := by
  let F := fun q : {z:ℂ // 0≤z.re} => logarithmicGraph u (insideLogHalfPlane a q)
  let D := max (Real.exp (R+(a+1))) H
  let K := Set.Icc (fun _ : Fin 3 => -D) (fun _ : Fin 3 => D)
  have compact : IsCompact (F ⁻¹' K) := proper.isCompact_preimage isCompact_Icc
  obtain ⟨C,c⟩ := compact.exists_bound_of_continuousOn (f:=fun q => (q:ℂ).im)
    (continuous_im.comp continuous_subtype_val).continuousOn
  refine ⟨C,?_⟩
  intro q qr h
  let z : ℂ := insideLogHalfPlane a q
  have er : ‖exp z‖ ≤ D := by
    apply le_trans _ (le_max_left _ _)
    rw [norm_exp,Real.exp_le_exp]
    change ((q:ℂ)+((a+1:ℝ):ℂ)).re≤R+(a+1)
    simp only [add_re,ofReal_re]
    linarith
  have est (i:Fin 3) : |F q i|≤D := by
    fin_cases i
    · exact (abs_re_le_norm (exp z)).trans er
    · exact (abs_im_le_norm (exp z)).trans er
    · exact h.trans (le_max_right _ _)
  have hit : q∈F ⁻¹' K := ⟨fun i => (abs_le.mp (est i)).1,fun i => (abs_le.mp (est i)).2⟩
  simpa only [Real.norm_eq_abs] using c q hit

end TwoAxisHelicoid.Paper
