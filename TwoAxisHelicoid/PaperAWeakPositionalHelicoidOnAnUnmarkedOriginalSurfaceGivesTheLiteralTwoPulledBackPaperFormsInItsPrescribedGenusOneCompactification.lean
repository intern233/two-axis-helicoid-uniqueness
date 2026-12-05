import TwoAxisHelicoid.PaperAnyWeakHelicoidAsymptoteFillsTheGivenOriginalComplexStructureAndYieldsMeasuredDoublePolesInAnActualRigidFrame
import TwoAxisHelicoid.PaperAnyMeasuredRigidEndFrameCanBeReplacedOnTheVerySameParameterChartByAnOriginFixingProperEuclideanRotation
import TwoAxisHelicoid.PaperEveryProperSpatialRotationPullsTheLiteralWeierstrassEndFormsBackToTheMeasuredOriginalParameterCoefficients
import TwoAxisHelicoid.CompactPunctureHomeomorphism
import TwoAxisHelicoid.PaperTheOriginalFinitePartOfEveryGeometricComplexEndFillingIsBiholomorphicToThePuncturedCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric
open scoped Topology Manifold ContDiff

/-- Parts (2) and (3) of Construction-Theorem 2.9 for the prescribed
normal whenever a weak positional helicoid exists. The two differential
forms are the physical pullbacks in the paper. The same chart and the
same genus-one compactification work for both forms. -/
theorem a_weak_helicoid_on_an_original_surface_gives_a_genus_one_filling_and_the_two_literal_rotated_paper_forms
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) {H : Set E3} (hh : IsHelicoid H) (near : DistTendsToZero M H) :
    letI := S
    ∃ (E : PuncturedComplexEnd M) (J : OnePoint M ≃ₜ PeriodTorus s.modelTorus)
      (R : E3 ≃ₗᵢ[ℝ] E3) (β : ℝ),
      E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ J OnePoint.infty = 0 ∧
      (letI := compactifiedEndAtlas E
       IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
         IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) ∧
         InjOn (OnePoint.some : M → OnePoint M) univ ∧
         range (OnePoint.some : M → OnePoint M) = {OnePoint.infty}ᶜ) ∧
      paperRotationDeterminant R = 1 ∧ β ≠ 0 ∧
      let h := rotatedMaterialHeightCoefficient N R E.coord
      let w := paperChartRotatedOmega N R E.coord
      MeromorphicAt h 0 ∧ meromorphicOrderAt h 0 = -2 ∧
      MeromorphicAt w 0 ∧ meromorphicOrderAt w 0 = -2 ∧
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), w z - I*(β:ℂ)*h z = Q z := by
  let _ := S
  let _ := hS.1
  obtain ⟨F,α,pos,D,_,_,A,filled,measured⟩ :=
    a_single_weak_helicoid_asymptote_gives_the_prescribed_conformal_filling_and_rigid_frame_end_poles s hs normal hS hh near
  let E := A.endChart
  let Y := fun z => WithLp.ofLp (E.coord.symm z:E3)
  have poles : HasDoublePolesWithDifference (F.homeo ∘ Y) α :=
    ⟨A.height,A.heightOrder,A.gauss,A.gaussOrder,deriv D.correction,D.analytic.deriv,measured⟩
  obtain ⟨R,β,proper,sgn,hm,ho,wm,wo,Q,qa,diff⟩ := proper_rotation_of_measured_end_frame Y F poles
  have nz : β ≠ 0 := sgn.elim (fun h => h.symm ▸ pos.ne') (fun h => h.symm ▸ neg_ne_zero.mpr pos.ne')
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) := C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let J := (j.symm.trans s.topologicalType).onePointCongr.trans (punctureCompactification (0:PeriodTorus s.modelTorus))
  refine ⟨E,J,R,β,A.holomorphic,rfl,⟨filled.1,the_canonical_inclusion_of_a_geometrically_filled_end_is_a_biholomorphism_onto_the_finite_part E A.holomorphic⟩,proper,nz,?_⟩
  let V := fun z => WithLp.ofLp (R (E.coord.symm z:E3))
  have target : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ E.coord.target := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos),self_mem_nhdsWithin] with z small nz
    exact E.mem_target_of_ball_ne small nz
  have match_forms := target.mono fun z hz =>
    a_proper_rotation_identifies_the_literal_pulled_back_chart_forms_with_both_measured_coefficients
      ⟨s,hs⟩ normal hS R proper E.coord A.holomorphic z hz
  have he : rotatedMaterialHeightCoefficient N R E.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z => immersionComplexCoefficient V z 2 :=
    match_forms.mono fun z h => h.1
  have we : paperChartRotatedOmega N R E.coord =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative V :=
    match_forms.mono fun z h => h.2
  refine ⟨hm.congr he.symm,(meromorphicOrderAt_congr he).trans ho,wm.congr we.symm,(meromorphicOrderAt_congr we).trans wo,Q,qa,?_⟩
  filter_upwards [he,we,diff] with z hz wz rel
  rw [hz,wz]
  exact rel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_weak_helicoid_on_an_original_surface_gives_a_genus_one_filling_and_the_two_literal_rotated_paper_forms
