import TwoAxisHelicoid.PaperRawQualitativeLogOrder
import TwoAxisHelicoid.PaperGraphPairCompactModel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- On the original parametrization, a conformal puncture, a double height
pole and qualitative Gauss meromorphicity suffice for the marked model of
2.9(2)-(3), its unique nonzero pitch, and the positional end of 2.9(4). -/
theorem PaperSurface.parts23_and_asymptote_of_qualitative_poles (s : PaperSurface)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {S : ChartedSpace ℂ s.image} (hS : IsComplexStructureOf s.image N S) :
    letI := S
    ∀ E : PuncturedComplexEnd s.image, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image →
      let Y := (fun x : s.image => WithLp.ofLp (x:E3)) ∘ E.coord.symm
      MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
      meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
      MeromorphicAt (immersionGaussLogDerivative Y) 0 →
      ∃ B : Construction29Parts23Model s.position, B.pitch≠0 ∧
        (∀ β : ℝ, modelHasRegularDifference B.toCompactDoublePoleModel β → β=B.pitch) ∧
        ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero s.image H := by
  let _ := S
  let _ := hS.1
  intro E he Y hm ho gm
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  let X := fun x : s.image => WithLp.ofLp (x:E3)
  have go := raw_meromorphic_gauss_differential_order_of_height_double_pole raw normal hS E he hm ho gm
  have model : GeometricDoublePoleEnd X := ⟨E,he,hm,ho,gm,go⟩
  have harmonic : ∀ d ∈ atlas ℂ s.image, HarmonicImmersionChart X d := by
    intro d hd z hz
    obtain ⟨reg,h⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun i => (h z hz).1.comp_CLM (ContinuousLinearMap.proj i),(h z hz).2,(reg z hz).2⟩
  have framed : GeometricDoublePoleEnd (HelicoidSpatialFrame.standard.homeo ∘ X) := by
    simpa [Function.comp_def] using model
  obtain ⟨D⟩ := compactDoublePoles_of_geometricEnd harmonic HelicoidSpatialFrame.standard framed
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ s.image := emb.isEmbedding.toHomeomorph
  obtain ⟨A⟩ := compact_double_pole_reparametrize j (fun _ => rfl) D
  obtain ⟨B,eq,nz,unique⟩ := s.compactDoublePoles_parts23 A
  exact ⟨B,nz,eq ▸ unique,paper_construction_2_9_part_4_of_parts_2_3 s B⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.parts23_and_asymptote_of_qualitative_poles
