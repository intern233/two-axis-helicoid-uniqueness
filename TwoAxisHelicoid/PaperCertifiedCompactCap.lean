import TwoAxisHelicoid.PaperCompactCapProperty
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.AxisNormalizationSmooth
import TwoAxisHelicoid.PeriodicManifoldDifferential
import TwoAxisHelicoid.ImmersionChartReparametrization
import TwoAxisHelicoid.CoordinateTubeHomeomorph

/-! The actual certified embedded torus admits smooth compact caps
preserving arbitrary compact ambient sets. No cap or embedding is an input. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000

theorem certifiedTorusImmersion_smooth_compact_caps : HasSmoothCompactCaps certifiedTorusImmersion := by
  let p := certifiedClosedParameters
  let L := certifiedPeriodPair
  let _ : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  let _ : CompactSpace (PeriodTorus L) := periodTorus_compactSpace L
  let Y := actualGlobalImmersion p.t p.a 1 p.height_pos
  let hp := actualGlobalImmersion_add_lattice p.height_pos p.abscissa_mem one_ne_zero
    p.vertical_closed p.horizontal_closed
  let X := actualTorusImmersion p.height_pos p.abscissa_mem one_ne_zero p.vertical_closed p.horizontal_closed
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let X₀ := C.symm ∘ X
  have hY := actual_global_conformal_harmonic_immersion p.height_pos p.abscissa_mem one_ne_zero
    p.vertical_closed p.horizontal_closed
  have hs : ∀ q≠(0 : PeriodTorus L),ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X q :=
    fun _ hq => (actualTorusImmersion_contMDiffAt p.height_pos p.abscissa_mem one_ne_zero
      p.vertical_closed p.horizontal_closed hq).of_le (by simp)
  have hi : ∀ q≠(0 : PeriodTorus L),Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q) := by
    intro q hq
    have hz : chartAt ℂ q q∉L.lattice := by
      intro hz
      apply hq
      rw [← periodTorus_chart_representative L q]
      exact (periodTorusProjection_eq_zero _ _).mpr hz
    exact periodTorusLift_mfderiv_injective L Y hp q (hY.2.2.2 _ hz).1.differentiableAt (hY.2.2.2 _ hz).2.1
  have hf : ∀ q≠(0 : PeriodTorus L),∃ e : OpenPartialHomeomorph (PeriodTorus L) (ℝ×ℝ),
      RegularImmersionChart X₀ e ∧ 0∉e.source ∧ q∈e.source := by
    intro q hq
    have t1 : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
    obtain ⟨e,he,h0,hq'⟩ := @punctured_complex_immersion_real_charts (PeriodTorus L) (Fin 3 → ℝ) _ _ _ t1
      (periodTorusChartedSpace L) ((periodTorusRealAnalyticManifold L).of_le (by simp)) X 0 hs hi q hq
    exact ⟨e,cap_regular_chart_coordinate_change he C.symm.toHomeomorph C.symm.contDiff C.contDiff,h0,hq'⟩
  let D := axisSpatialNormalization certified_normalization_scale_ne_zero (Y 1)
  let A := (C.toHomeomorph.trans D).trans coordinateTubeHomeomorph
  have hA : ContDiff ℝ ∞ A := coordinateToTube.contDiff.comp
    ((axisSpatialNormalization_contDiff certified_normalization_scale_ne_zero (Y 1)).comp C.contDiff)
  have hTube : ContDiff ℝ ∞ tubeCartesian := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> dsimp [tubeCartesian] <;> fun_prop
  have hAi : ContDiff ℝ ∞ A.symm := C.symm.contDiff.comp
    ((axisSpatialNormalization_symm_contDiff certified_normalization_scale_ne_zero (Y 1)).comp hTube)
  have hEnd : HasHelicoidC1End (fun q : PuncturedPeriodTorus L => A (X₀ q.1)) := by
    have heq : (fun q : PuncturedPeriodTorus L => A (X₀ q.1))=
        coordinateToTube ∘ certifiedNormalizedTorusImmersion := by
      funext q
      change coordinateToTube (D (C (C.symm (X q.1))))=coordinateToTube (certifiedNormalizedTorusImmersion q)
      rw [C.apply_symm_apply,certifiedNormalizedTorusImmersion_eq_fixed_similarity certified_normalization_scale_ne_zero]
    rw [heq]
    exact certifiedTorusImmersion_C1_helicoid_end
  have hproper : IsProperMap (fun q : PuncturedPeriodTorus L => X₀ q.1) :=
    C.symm.toHomeomorph.isProperMap.comp
      (actualTorusImmersion_isProperMap p.height_pos p.abscissa_mem one_ne_zero p.vertical_closed p.horizontal_closed)
  have hemb : IsClosedEmbedding (fun q : PuncturedPeriodTorus L => X₀ q.1) :=
    manuscript_theorem_one_one.2.2.1
  intro K hK
  exact smooth_helicoidal_cap_in_original_coordinates A hA hAi hEnd hproper hemb.injective hf hK

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.certifiedTorusImmersion_smooth_compact_caps
