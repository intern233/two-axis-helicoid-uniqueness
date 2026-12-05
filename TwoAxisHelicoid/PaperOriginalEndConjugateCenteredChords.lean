import TwoAxisHelicoid.PaperEqualDifferentialSpeedsControlAllSufficientlyShortMaterialChords
import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped ContDiff Manifold Topology
/-- Arbitrarily sharp local chord comparison on the original parametrized surface.
Only the differential speed of the companion in original charts is used. -/
theorem original_end_conjugate_centered_chords (s:PaperSurface) (K:Set s.carrier)
    (Y:s.carrier → Fin 3 → ℝ)
    (companion:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ ≤
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {p:s.carrier} (off:p∉K) {C:ℝ} (hc:1<C) (a:ℝ):
    ∀ᶠ q in 𝓝 p,dist (a • coordinateToEuclidean (Y q)) (a • coordinateToEuclidean (Y p)) ≤
      C*dist (a • coordinateToEuclidean (s.position q)) (a • coordinateToEuclidean (s.position p)):=by
  let e:=chartAt ℂ p
  let z:=e p
  have ps:p∈e.source:=mem_chart_source ℂ p
  have ez:e.symm z=p:=e.left_inv ps
  have data:=s.regular_charts p z (e.map_source ps)
  have dx:DifferentiableAt ℝ (s.position ∘ e.symm) z:=data.1.differentiableAt (by simp)
  obtain ⟨dy,law⟩:=companion e.symm z (ez ▸ off) dx
  let F:=coordinateToEuclidean ∘ (s.position ∘ e.symm)
  let G:=coordinateToEuclidean ∘ (Y ∘ e.symm)
  have df:DifferentiableAt ℝ F z:=coordinateToEuclidean.differentiableAt.comp z dx
  have dg:DifferentiableAt ℝ G z:=coordinateToEuclidean.differentiableAt.comp z dy
  have inj:Injective (fderiv ℝ F z):=by
    dsimp only [F]
    rw [fderiv_comp z coordinateToEuclidean.differentiableAt dx,coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp data.2
  have speed(v:ℂ):‖fderiv ℝ G z v‖≤‖fderiv ℝ F z v‖:=by
    dsimp only [F,G]
    rw [fderiv_comp z coordinateToEuclidean.differentiableAt dx,
      fderiv_comp z coordinateToEuclidean.differentiableAt dy]
    simpa only [coordinateToEuclidean.fderiv,ContinuousLinearMap.comp_apply] using law v
  have near:=equal_differential_speeds_bound_centered_chords df.hasFDerivAt dg.hasFDerivAt inj speed hc
  have et:Tendsto e (𝓝 p) (𝓝 z):=e.continuousAt ps
  filter_upwards [et.eventually near,e.open_source.mem_nhds ps] with q bound qs
  simp only [F,G,comp_apply,e.left_inv qs,ez] at bound
  simp only [dist_eq_norm,←smul_sub,norm_smul] at bound ⊢
  nlinarith only [mul_le_mul_of_nonneg_left bound (norm_nonneg a)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_end_conjugate_centered_chords
