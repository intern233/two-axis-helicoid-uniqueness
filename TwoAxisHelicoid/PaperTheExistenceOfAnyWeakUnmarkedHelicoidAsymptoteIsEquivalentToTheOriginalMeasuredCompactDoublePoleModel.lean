import TwoAxisHelicoid.PaperAnyWeakHelicoidAsymptoteFillsTheGivenOriginalComplexStructureAndYieldsMeasuredDoublePolesInAnActualRigidFrame
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PaperQualitativeEndCompactModel

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology
open scoped Topology Manifold ContDiff

/-- The prescribed complex structure fills at its own end whenever the
physical surface approaches a helicoid in Euclidean distance. -/
theorem paper_construction_2_9_part_2_of_an_actual_weak_helicoidal_asymptote
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    {H : Set E3} (hh : IsHelicoid H) (near : DistTendsToZero M H) :
    letI := S
    ∃ T : ChartedSpace ℂ (OnePoint M), letI := T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
        ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) := by
  let _ := S
  obtain ⟨_,_,_,_,_,_,E,filled,_⟩ :=
    a_single_weak_helicoid_asymptote_gives_the_prescribed_conformal_filling_and_rigid_frame_end_poles s hs normal hS hh near
  exact ⟨compactifiedEndAtlas E.endChart,filled⟩

/-- On each raw punctured torus the existence of a positional helicoid
is equivalent to the compact model with the two actual pole orders in
a rigid frame and a holomorphic remainder of unique nonzero pitch. -/
theorem an_original_unmarked_surface_admits_a_weak_positional_helicoid_iff_it_has_a_measured_compact_double_pole_model
    (s : PaperSurface) :
    (∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero s.image H) ↔
      ∃ B : Construction29Parts23Model s.position, B.pitch ≠ 0 ∧
        ∀ β : ℝ, modelHasRegularDifference B.toCompactDoublePoleModel β → β = B.pitch := by
  constructor
  · rintro ⟨H,hh,near⟩
    have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
    obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal raw
    obtain ⟨S,hS⟩ := geometric_unit_normal_has_induced_atlas raw normal
    let _ := S
    let _ := hS.1
    obtain ⟨F,_,_,_,_,_,E,_,_⟩ :=
      a_single_weak_helicoid_asymptote_gives_the_prescribed_conformal_filling_and_rigid_frame_end_poles s rfl normal hS hh near
    let X := fun q : s.image => WithLp.ofLp (q:E3)
    have harmonic : ∀ e ∈ atlas ℂ s.image, HarmonicImmersionChart X e := by
      intro e he z hz
      obtain ⟨reg,h⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit e he
      exact ⟨fun i => (h z hz).1.comp_CLM (ContinuousLinearMap.proj i),(h z hz).2,(reg z hz).2⟩
    obtain ⟨D⟩ := compactDoublePoles_of_geometricEnd harmonic F E
    let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
      C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
    let j : s.carrier ≃ₜ s.image := emb.isEmbedding.toHomeomorph
    obtain ⟨A⟩ := compact_double_pole_reparametrize j (fun _ => rfl) D
    obtain ⟨B,eq,nz,unique⟩ := s.compactDoublePoles_parts23 A
    exact ⟨B,nz,eq ▸ unique⟩
  · rintro ⟨B,_,_⟩
    exact paper_construction_2_9_part_4_of_parts_2_3 s B

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_an_actual_weak_helicoidal_asymptote
#print axioms TwoAxisHelicoid.Paper.an_original_unmarked_surface_admits_a_weak_positional_helicoid_iff_it_has_a_measured_compact_double_pole_model
