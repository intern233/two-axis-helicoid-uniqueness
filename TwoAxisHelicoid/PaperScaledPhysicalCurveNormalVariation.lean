import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.MinimalNormalCurveEstimate
import TwoAxisHelicoid.CurvatureScaleDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
theorem original_scaled_curve_normal_variation
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){γ:ℝ→s.carrier}{w:ℝ→E3}{B V:ℝ}(bp:0≤B):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t∈Icc (0:ℝ) 1,HasDerivAt (fun t=>a • X (γ t)) (w t) t)→
    (∀t∈Icc (0:ℝ) 1,surfaceCurvatureScale (fun q=>a • s.position q) (γ t)≤B)→
    (∀t∈Icc (0:ℝ) 1,‖w t‖≤V)→
      ‖N (X (γ 1))-N (X (γ 0))‖≤B*V:=by
  intro X curve curv speed
  obtain ⟨cont,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have d(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (X ∘ γ) (a⁻¹ • w t) t:=by
    have v0:=(curve t ht).const_smul a⁻¹
    change HasDerivAt (fun t=>a⁻¹ • a • X (γ t)) _ t at v0
    simpa only [Function.comp_def,smul_smul,inv_mul_cancel₀ ap.ne',one_smul] using v0
  have upper(t:ℝ)(ht:t∈Icc (0:ℝ) 1):surfaceCurvatureScale s.position (γ t)≤B*a:=by
    have eq:surfaceCurvatureScale (fun q=>a • s.position q) (γ t)=surfaceCurvatureScale s.position (γ t)/a:=by
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 (γ t)
    exact (div_le_iff₀ ap).mp (eq ▸ curv t ht)
  have v(t:ℝ)(ht:t∈Icc (0:ℝ) 1):‖a⁻¹ • w t‖≤a⁻¹*V:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ap.le)]
    exact mul_le_mul_of_nonneg_left (speed t ht) (inv_nonneg.mpr ap.le)
  have h:=minimal_normal_curve_variation s.closedEmbedding.isEmbedding s.regular_charts s.minimal cont un orth (mul_nonneg bp ap.le) d upper v 1 (right_mem_Icc.mpr zero_le_one)
  change ‖N (X (γ 1))-N (X (γ 0))‖≤(B*a)*(a⁻¹*V)*1 at h
  exact h.trans_eq (by field_simp [ap.ne'])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_scaled_curve_normal_variation
