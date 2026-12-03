import TwoAxisHelicoid.PaperRawTwoGraphHeightAndGauss
import TwoAxisHelicoid.PaperPunctureDoublePoleModel
import TwoAxisHelicoid.PaperCompactDoublePoleBridge

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- Pull a compact model back along the actual parametrization of its
embedded image. The compact Riemann surface and its end chart are preserved. -/
theorem compact_double_pole_reparametrize {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    {X : M → Fin 3 → ℝ} {Y : P → Fin 3 → ℝ} (j : M ≃ₜ P) (eq : ∀ x, Y (j x) = X x)
    (D : CompactDoublePoleModel Y) : Nonempty (CompactDoublePoleModel X) :=
  ⟨{ model := D.model, point := D.point, marking := j.trans D.marking, spatial := D.spatial,
     agrees := fun x => (D.agrees (j x)).trans (eq x), isothermal := D.isothermal,
     frame := D.frame, chart := D.chart, holomorphic := D.holomorphic, end_mem := D.end_mem,
     centered := D.centered, height := D.height, heightOrder := D.heightOrder,
     gauss := D.gauss, gaussOrder := D.gaussOrder }⟩

/-- The two outstanding geometric inputs produce the compact double-pole
model of the *original parametrized surface*, not just an abstract torus. -/
theorem PaperSurface.compact_model_of_graph_pair_and_cap (s : PaperSurface)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {S : ChartedSpace ℂ s.image} (hS : IsComplexStructureOf s.image N S)
    (pair : HasPhysicalTwistingGraphPair s.image)
    (cap : letI := S
      ∀ E : PuncturedComplexEnd s.image, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image →
        ∃ ν C : ℝ, ν < 1 ∧ 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
          ν ≤ |(N (E.coord.symm z:E3)) 2| →
            |chartGaussianCurvature ((fun x : s.image => WithLp.ofLp (x:E3)) ∘ E.coord.symm) z| ≤ C) :
    Nonempty (CompactDoublePoleModel s.position) := by
  let _ := S
  let _ := hS.1
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  let X := fun x : s.image => WithLp.ofLp (x:E3)
  obtain ⟨E,hE,⟨dh,oh⟩,_,crit⟩ := raw_graph_pair_height_and_gauss raw normal hS pair
  obtain ⟨dg,og⟩ := crit (cap E hE)
  have model : GeometricDoublePoleEnd X := ⟨E,hE,dh,oh,dg,og⟩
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
  exact compact_double_pole_reparametrize j (fun _ => rfl) D

end TwoAxisHelicoid.Paper
