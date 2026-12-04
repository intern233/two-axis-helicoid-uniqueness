import TwoAxisHelicoid.PaperBBLocalMeasuredGaussPatch
import TwoAxisHelicoid.PaperBBGaussBothPoles

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

private theorem closed_gauss_halfplane_goes_to_puncture {ρ : ℝ} {p : ℂ→BBClosedRoundTail 0 ρ}
    (cl : IsClosedEmbedding (({z : ℂ | 0≤z.re}).domRestrict p)) {δ : ℝ} (dp : 0<δ) :
    ∃ D : ℝ, ∀ z : ℂ, 0≤z.re → D<z.re → ‖(p z).val‖<δ := by
  let K := {x : BBClosedRoundTail 0 ρ | δ≤‖x.val‖}
  have eq : Subtype.val '' K=closedBall (0:ℂ) ρ ∩ {z : ℂ | δ≤‖z‖} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by simpa [mem_closedBall,dist_zero_right] using x.property.2,hx⟩
    · intro h
      have small : ‖z‖≤ρ := by simpa [mem_closedBall,dist_zero_right] using h.1
      exact ⟨⟨z,dp.trans_le h.2,small⟩,h.2,rfl⟩
  have ck : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [eq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨D,bd⟩ := (cl.isCompact_preimage ck).exists_bound_of_continuousOn
    (continuous_subtype_val (p:=fun z : ℂ=>0≤z.re)).continuousOn
  refine ⟨D,?_⟩
  intro z hz big
  by_contra! fail
  have b : ‖z‖≤D := bd ⟨z,hz⟩ fail
  linarith [Complex.re_le_norm z]

/-- A parametrization of the high-|g| region by a single local
logarithm forces a previously constructed punctured logarithm F to be
univalent over a high half-plane, even if F was only obtained after
the conformal compactification. -/
theorem punctured_log_data_of_closed_measured_gauss_halfplane {ρ δ k : ℝ} (dp : 0<δ)
    {F g : ℂ→ℂ}
    (logg : ∀ z : ℂ,0<‖z‖ → ‖z‖<δ → ContinuousAt F z ∧ g z=exp (F z))
    (p : ℂ→BBClosedRoundTail 0 ρ) (cl : IsClosedEmbedding (({z : ℂ | 0≤z.re}).domRestrict p))
    (val : ∀ z : ℂ,0≤z.re → g (p z).val=exp (z+(k:ℂ)))
    (onto : ∀ x : BBClosedRoundTail 0 ρ,Real.exp k≤‖g x.val‖ → ∃ z : ℂ,0≤z.re ∧ p z=x) :
    (∀ A : ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ), A<(F z).re) ∧
      ∃ B : ℝ, InjOn F {z : ℂ | 0<‖z‖ ∧ ‖z‖<min δ ρ ∧ B<(F z).re} := by
  exact punctured_log_data_of_coercive_measured_gauss_halfplane dp logg p
    (continuousOn_iff_continuous_domRestrict.mpr cl.continuous)
    (fun _ s=>closed_gauss_halfplane_goes_to_puncture cl s) val onto

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_log_data_of_closed_measured_gauss_halfplane
