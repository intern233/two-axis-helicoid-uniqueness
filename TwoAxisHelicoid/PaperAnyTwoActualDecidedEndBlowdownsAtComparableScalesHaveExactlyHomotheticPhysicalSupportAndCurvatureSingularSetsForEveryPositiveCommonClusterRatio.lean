import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperOnACommonFilterConvergingRatiosOfGenuineOriginalDilationsTransportEveryPhysicalMaterialWitnessAndEveryTrueCurvatureConcentrationWithTheExactChangeOfSpatialScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

private theorem raw_material_marks_survive_a_positive_cluster_ratio
    {s:PaperSurface} {a b:ℕ→ℝ} (D:RawEndLimit s a) (E:RawEndLimit s b) {f:Filter ℕ} [NeBot f]
    (fine:f≤atTop) {k:ℝ} (ratio:Tendsto (fun i=>b i/a i) f (𝓝 k)) (x:E3) :
    (x∈D.P → k • x∈E.P) ∧ (x∈D.L → k • x∈E.L) := by
  constructor
  · intro member
    by_contra bad
    obtain ⟨V,hv,B,cap⟩ := E.regular _ bad
    have marks := converging_positive_ratios_of_original_dilations_transport_all_true_material_curvature_concentrations s D.atlas.positive E.atlas.positive ratio
      (x:=x) (fun U hu C => (D.singular x member U hu C).filter_mono fine) V hv B
    obtain ⟨i,⟨p,atV,large⟩,bound⟩ := (marks.and (cap.filter_mono fine)).exists
    exact large.not_ge (bound p atV)
  · intro member
    by_contra bad
    obtain ⟨V,hv,empty⟩ := E.outside _ bad
    let X := coordinateToEuclidean ∘ s.position
    have marks := converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter D.atlas.positive ratio X (fun _ _=>True)
      (x:=x) (fun U hu => ((D.hits _ member U hu).filter_mono fine).mono (fun i ⟨p,hp⟩=>⟨p,hp,True.intro⟩)) V hv
    obtain ⟨i,⟨p,atV,_⟩,none⟩ := (marks.and (empty.filter_mono fine)).exists
    exact none p atV

/-- The ordinary curvature and support decisions are stronger than a choice of
ultrafilter for the analytic atlas. Every common positive cluster ratio gives
exactly the same two dilated sets, even for independent atlas ultrafilters. -/
theorem RawEndLimit.every_positive_cluster_ratio_identifies_the_two_true_spatial_supports_and_curvature_singular_sets_at_comparable_original_scales
    {s:PaperSurface} {a b:ℕ→ℝ} (D:RawEndLimit s a) (E:RawEndLimit s b) {f:Filter ℕ} [NeBot f]
    (fine:f≤atTop) {k:ℝ} (kp:0<k) (ratio:Tendsto (fun i=>b i/a i) f (𝓝 k)) :
    ∀x:E3, (x∈D.P ↔ k • x∈E.P) ∧ (x∈D.L ↔ k • x∈E.L) := by
  intro x
  have forward := raw_material_marks_survive_a_positive_cluster_ratio D E fine ratio x
  have ir : Tendsto (fun i=>a i/b i) f (𝓝 k⁻¹) := by simpa only [inv_div] using ratio.inv₀ kp.ne'
  have back := raw_material_marks_survive_a_positive_cluster_ratio E D fine ir (k • x)
  rw [smul_smul,inv_mul_cancel₀ kp.ne',one_smul] at back
  exact ⟨⟨forward.1,back.1⟩,⟨forward.2,back.2⟩⟩

/-- A compact positive ratio interval already supplies one simultaneous exact
identification of both sets on the caller's chosen cofinal ultrafilter. -/
theorem RawEndLimit.uniformly_comparable_original_scales_have_a_common_positive_homothety_of_both_actual_singular_sets_and_spatial_supports
    {s:PaperSurface} {a b:ℕ→ℝ} (D:RawEndLimit s a) (E:RawEndLimit s b) (l:Ultrafilter ℕ)
    (fine:(l:Filter ℕ)≤atTop) {lo hi:ℝ} (lp:0<lo)
    (compact:∀ᶠ i in (l:Filter ℕ),b i/a i∈Icc lo hi) :
    ∃ k∈Icc lo hi,Tendsto (fun i=>b i/a i) (l:Filter ℕ) (𝓝 k) ∧
      ∀x:E3,(x∈D.P ↔ k • x∈E.P) ∧ (x∈D.L ↔ k • x∈E.L) := by
  obtain ⟨k,band,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map (fun i=>b i/a i)) compact
  exact ⟨k,band,lim,D.every_positive_cluster_ratio_identifies_the_two_true_spatial_supports_and_curvature_singular_sets_at_comparable_original_scales E fine (lp.trans_le band.1) lim⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_positive_cluster_ratio_identifies_the_two_true_spatial_supports_and_curvature_singular_sets_at_comparable_original_scales
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.uniformly_comparable_original_scales_have_a_common_positive_homothety_of_both_actual_singular_sets_and_spatial_supports
