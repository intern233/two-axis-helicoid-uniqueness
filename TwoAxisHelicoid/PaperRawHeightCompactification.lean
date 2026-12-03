import TwoAxisHelicoid.RawRoundAnnularCollar
import TwoAxisHelicoid.PaperEscapingHeightModulus
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Order

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology Manifold ContDiff

/-- A coercive holomorphic scalar function on some tail of a topological punctured torus
forces its given complex structure to compactify. No coordinate or conformal compactification
is assumed on the tail, and no differentiability is required on the compact core. -/
theorem punctured_torus_conformal_puncture_of_escaping_holomorphic_function
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (W : M → ℂ)
    (hol : ∀ᶠ x in cocompact M, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω W x)
    (escape : Tendsto (fun x => ‖W x‖) (cocompact M) atTop) :
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
  let _ := periodTorus_compactSpace L
  let _ := punctured_complex_curve_noncompact (0 : PeriodTorus L)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus L) (by
    simpa only [image_univ, top.surjective.range_eq] using h.image top.continuous)⟩
  obtain ⟨d, r, R, h0, hr, hd, core, target, hlim, hinv⟩ :=
    paper_punctured_torus_round_end_chart L top
  obtain ⟨K, hK, hc⟩ := mem_cocompact.mp hol
  obtain ⟨t, ht, htail⟩ := hinv K hK
  have van : r = 0 := by
    apply inner_radius_eq_zero_of_holomorphic_escape h0 (lt_min hr ht) (W ∘ d.symm)
    · intro z hl hu
      have hu' := lt_min_iff.mp hu
      have hz : z ∈ d.target := target ▸ ⟨hl, hu'.1⟩
      have hW := hc (htail z hl hu'.2)
      exact (contMDiffAt_iff_contDiffAt.mp (hW.comp z (contMDiffAt_symm_of_mem_maximalAtlas hd hz))).differentiableAt (by simp)
    · intro C
      obtain ⟨Q, hQ, bound⟩ := mem_cocompact.mp (escape.eventually_gt_atTop C)
      obtain ⟨u, hu, hfar⟩ := hinv Q hQ
      exact ⟨u, hu, fun z lower upper => bound (hfar z lower upper)⟩
  subst r
  exact paper_zero_radius_round_collar_iff_conformal_puncture.mp ⟨d, R, hr, hd, core, target, hlim⟩

/-- Norm escape makes a holomorphic function meromorphic at the puncture, with negative order;
the reciprocal extends holomorphically with value zero. -/
theorem escaping_holomorphic_puncture_pole {W : ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ W z)
    (escape : Tendsto (fun z => ‖W z‖) (𝓝[≠] (0 : ℂ)) atTop) :
    MeromorphicAt W 0 ∧ meromorphicOrderAt W 0 < 0 ∧
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
        u =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => (W z)⁻¹) := by
  let u := fun z : ℂ => if z = 0 then 0 else (W z)⁻¹
  have hzero : u 0 = 0 := by simp [u]
  have eq : u =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => (W z)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [u, show z ≠ 0 from hz]
  have big := tendsto_norm_atTop_iff_cobounded.mp escape
  have cont : ContinuousAt u 0 := by
    rw [continuousAt_iff_punctured_nhds, hzero]
    exact (tendsto_inv₀_cobounded.comp big).congr' eq.symm
  have an : AnalyticAt ℂ u 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ cont
    filter_upwards [hol, escape.eventually_gt_atTop 0, self_mem_nhdsWithin] with z hz hnorm hne
    have localEq : u =ᶠ[𝓝 z] (fun x => (W x)⁻¹) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with y hy
      simp [u, show y ≠ 0 from hy]
    exact (hz.inv (norm_pos_iff.mp hnorm)).congr_of_eventuallyEq localEq
  have mer : MeromorphicAt W 0 := an.meromorphicAt.inv.congr (by
    filter_upwards [eq] with z hz
    change (u z)⁻¹ = W z
    rw [hz, inv_inv])
  exact ⟨mer, (tendsto_cobounded_iff_meromorphicOrderAt_neg mer).mp big, u, an, hzero, eq⟩

end TwoAxisHelicoid.Paper
