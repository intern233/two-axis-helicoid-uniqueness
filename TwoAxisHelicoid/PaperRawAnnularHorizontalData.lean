import TwoAxisHelicoid.PaperRawUnboundedGauss
import TwoAxisHelicoid.ThreeCoordinateEndPeriods
import TwoAxisHelicoid.PaperEmbeddedHorizontalPolePair

set_option maxHeartbeats 450000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- The actual coordinate chart of the prescribed oriented end supplies all the data
needed to apply the horizontal self-intersection test. -/
theorem raw_annular_horizontal_chart_data {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    E.coord.target ∈ 𝓝[≠] (0:ℂ) ∧ Set.InjOn Y E.coord.target ∧
    ContinuousOn (fun z => Y z 2) E.coord.target ∧
    (∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z)) ∧
    ∃ P : Fin 3 → ℂ → ℂ, ∀ i, ∀ᶠ z in 𝓝[≠] (0:ℂ),
       (P i z).re = Y z i ∧ HasDerivAt (P i) (immersionComplexCoefficient Y z i) z := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have null : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z ne small
    have reg := harmonic_immersion_chart_maximal charts hE z (E.mem_target_of_ball_ne small ne)
    exact immersionComplexCoefficient_null reg.2.1
  have target : E.coord.target = {z : ℂ | 0<‖z‖ ∧ ‖z‖<E.radius} := by
    rw [E.target_eq]
    ext z
    simp only [Set.mem_sdiff,mem_ball_zero_iff,mem_singleton_iff,mem_ofPred_eq,norm_pos_iff]
    tauto
  obtain ⟨t,tp,_,P,raw,_⟩ := paper_three_annular_coordinate_periods hM normal hS
    E.coord 0 E.radius le_rfl E.radius_pos hE E.compact_core target (by simpa only [norm_zero] using E.to_zero.norm)
  have data (i : Fin 3) : ∀ᶠ z in 𝓝[≠] (0:ℂ), (P i z).re=Y z i ∧
      HasDerivAt (P i) (immersionComplexCoefficient Y z i) z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) tp)] with z nz small
    exact raw i z (norm_pos_iff.mpr nz) (mem_ball_zero_iff.mp small)
  have around : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z ne small
    exact E.mem_target_of_ball_ne small ne
  have injF : Function.Injective F := by
    intro u v heq
    exact Subtype.ext (congrArg (WithLp.toLp 2) heq)
  have hinj := injF.injOn.comp E.coord.symm.injOn (mapsTo_univ _ _)
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have cont : Continuous F := C.continuous.comp continuous_subtype_val
  have height : ContinuousOn (fun z => Y z 2) E.coord.target :=
    (continuous_apply 2).continuousOn.comp ((cont.comp_continuousOn E.coord.continuousOn_symm)) (mapsTo_univ _ _)
  exact ⟨around,hinj,height,null,P,data⟩

end TwoAxisHelicoid.Paper
