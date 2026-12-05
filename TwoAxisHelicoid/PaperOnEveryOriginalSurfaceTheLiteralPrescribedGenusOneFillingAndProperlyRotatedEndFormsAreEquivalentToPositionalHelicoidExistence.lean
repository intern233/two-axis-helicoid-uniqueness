import TwoAxisHelicoid.PaperAWeakPositionalHelicoidOnAnUnmarkedOriginalSurfaceGivesTheLiteralTwoPulledBackPaperFormsInItsPrescribedGenusOneCompactification
import TwoAxisHelicoid.PaperTheExistenceOfAnyWeakUnmarkedHelicoidAsymptoteIsEquivalentToTheOriginalMeasuredCompactDoublePoleModel
import TwoAxisHelicoid.PaperEveryOriginalPairOfOrthogonalContainedLinesGivesTheHelicoidAndAllConclusionsOfProposition45
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The original normal-induced Riemann surface is biholomorphic to the
full finite part of a compact genus-one surface. In the same puncture
chart its actual height and logarithmic Gauss forms after a determinant-one
rotation have double poles and holomorphic difference. -/
def PrescribedGenusOneFillingWithRotatedPaperForms (s : PaperSurface) (M : Set E3)
    (N : E3 → E3) (S : ChartedSpace ℂ M) : Prop :=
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
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), w z - I*(β:ℂ)*h z = Q z

/-- On the given normal-induced atlas of each original surface, the
literal clauses (2) and (3) follow from clause (4) and imply it. -/
theorem on_each_original_surface_positional_helicoid_existence_iff_the_prescribed_genus_one_filling_and_rotated_paper_forms
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    (∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero M H) ↔ PrescribedGenusOneFillingWithRotatedPaperForms s M N S := by
  constructor
  · rintro ⟨H,hh,near⟩
    exact a_weak_helicoid_on_an_original_surface_gives_a_genus_one_filling_and_the_two_literal_rotated_paper_forms s hs normal hS hh near
  let _ := S
  let _ := hS.1
  rintro ⟨E,_,R,_,hol,_,_,det,_,hm,ho,wm,wo,_⟩
  let X := fun q : M => WithLp.ofLp (q:E3)
  let V := fun z => WithLp.ofLp (R (E.coord.symm z:E3))
  have raw : IsEmbeddedMinimalPuncturedTorus M := ⟨s,hs⟩
  have target : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ E.coord.target := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos),self_mem_nhdsWithin] with z small nz
    exact E.mem_target_of_ball_ne small nz
  have both := target.mono fun z hz =>
    a_proper_rotation_identifies_the_literal_pulled_back_chart_forms_with_both_measured_coefficients
      raw normal hS R det E.coord hol z hz
  have he : rotatedMaterialHeightCoefficient N R E.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z => immersionComplexCoefficient V z 2 := both.mono fun _ h => h.1
  have we : paperChartRotatedOmega N R E.coord =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative V := both.mono fun _ h => h.2
  let F : HelicoidSpatialFrame := ⟨paperRotationCoordinates R,paperRotationCoordinates_inner R,0⟩
  have law : (F.homeo ∘ X) ∘ E.coord.symm = V := by
    funext z
    exact zero_add _
  have A : GeometricDoublePoleEnd (F.homeo ∘ X) :=
    ⟨E,hol,law.symm ▸ hm.congr he,law.symm ▸ ((meromorphicOrderAt_congr he).symm.trans ho),
      law.symm ▸ wm.congr we,law.symm ▸ ((meromorphicOrderAt_congr we).symm.trans wo)⟩
  have harmonic : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e := by
    intro e he z hz
    obtain ⟨reg,h⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit e he
    exact ⟨fun i => (h z hz).1.comp_CLM (ContinuousLinearMap.proj i),(h z hz).2,(reg z hz).2⟩
  obtain ⟨D⟩ := compactDoublePoles_of_geometricEnd harmonic F A
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) := C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨A'⟩ := compact_double_pole_reparametrize j (fun _ => rfl) D
  obtain ⟨B,_,_,_⟩ := s.compactDoublePoles_parts23 A'
  exact hs ▸ paper_construction_2_9_part_4_of_parts_2_3 s B

/-- Every original member with two orthogonal lines has all four
conclusions of Construction-Theorem 2.9 in its given orientation. -/
theorem the_raw_two_line_subclass_has_the_literal_prescribed_genus_one_filling_and_rotated_paper_forms
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) (lines : ContainsOrthogonalLines M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) : PrescribedGenusOneFillingWithRotatedPaperForms s M N S :=
  (on_each_original_surface_positional_helicoid_existence_iff_the_prescribed_genus_one_filling_and_rotated_paper_forms
    s hs normal hS).mp (two_lines_asymptotic_helicoid M ⟨s,hs⟩ lines)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_original_surface_positional_helicoid_existence_iff_the_prescribed_genus_one_filling_and_rotated_paper_forms
#print axioms TwoAxisHelicoid.Paper.the_raw_two_line_subclass_has_the_literal_prescribed_genus_one_filling_and_rotated_paper_forms
