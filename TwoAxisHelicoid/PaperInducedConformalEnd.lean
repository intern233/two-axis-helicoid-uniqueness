import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.OriginalAnnalsTheorem
import TwoAxisHelicoid.PhysicalAnnulusFilling
import TwoAxisHelicoid.HelicoidEndReparameterization

/-! A genuine holomorphic end coordinate is CONSTRUCTED for the given
normal-induced atlas of a standard-position surface. Neither a chosen
model atlas nor a conformal compactification is an input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

theorem paper_standard_induced_conformal_end {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∃ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      (let Y:=(fun x : M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
       (MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
         meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=(-2:ℤ)) ∧
       MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
         meromorphicOrderAt (immersionGaussLogDerivative Y) 0=(-2:ℤ)) ∧
      ∃ G : GeometricExteriorCoordinate (fun x : M=>WithLp.ofLp (x:E3)),G.correction 0=0 := by
  let _:=S
  let _:=hS.1
  obtain ⟨hC,hp,hgraph,hvertical,hhorizontal⟩ := standard
  obtain ⟨s,hs⟩ := hC.1
  let C:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top:=j.symm.trans s.topologicalType
  let F : M → Fin 3→ℝ:=fun x=>WithLp.ofLp (x:E3)
  have fj : s.position ∘ j.symm=F := by
    funext x
    have hx : (j (j.symm x):E3)=(x:E3) := congrArg Subtype.val (j.apply_symm_apply x)
    exact congrArg WithLp.ofLp hx
  have clM : IsClosed M:=hs ▸ emb.isClosed_range
  have cl : IsClosedEmbedding F:=C.toHomeomorph.isClosedEmbedding.comp clM.isClosedEmbedding_subtypeVal
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace M:=top.symm.surjective.connectedSpace top.symm.continuous
  let _:=punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal unit d hd
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have horiz (r : ℝ) : (![r,0,0] : Fin 3→ℝ)∈range F :=
    ⟨⟨coordinateToEuclidean ![r,0,0],hhorizontal ⟨r,rfl⟩⟩,rfl⟩
  have vert (r : ℝ) : (![0,0,r] : Fin 3→ℝ)∈range F :=
    ⟨⟨coordinateToEuclidean ![0,0,r],hvertical ⟨r,rfl⟩⟩,rfl⟩
  let axes : OriginalHelicoidAxes (range F):=
    { horizontalDirection:=1
      unit:=by simp
      horizontalPoint:=0
      horizontal:=fun r=>by simpa using horiz r
      vertical:=vert
      pitch:=p⁻¹
      pitch_ne:=inv_ne_zero hp }
  have same : range s.position=range F := by rw [← fj];exact (j.symm.surjective.range_comp s.position).symm
  let originalAxes : OriginalHelicoidAxes (range s.position):=
    { horizontalDirection:=1
      unit:=by simp
      horizontalPoint:=0
      horizontal:=fun r=>by rw [same];simpa using horiz r
      vertical:=fun r=>same.symm ▸ vert r
      pitch:=p⁻¹
      pitch_ne:=inv_ne_zero hp }
  have dist : DistTendsToZero s.image (helicoidSurface p) :=
    graph_end_dist s hp (hs.symm ▸ hgraph)
  have pos : ApproachesSetAtInfinity (range s.position) (range (axisRuledHelicoid I p⁻¹ 0)) := by
    rw [← helicoid_preimage p hp]
    exact approaches_of_dist s (range_nonempty (helicoidMap p)) dist
  let σ:=s.toPositional originalAxes pos
  have oldGraph:=positional_c1_graph_of_bounded_shape σ (original_positional_bounded_physical_end_curvature σ)
  have newGraph:=oldGraph.comp_homeomorph j.symm
  have eq : (coordinateToTube ∘ axisSpatialNormalization σ.axes.pitch_ne ![0,0,0] ∘ σ.position) ∘ j.symm=
      coordinateToTube ∘ axisSpatialNormalization axes.pitch_ne ![0,0,0] ∘ F := by
    change (coordinateToTube ∘ axisSpatialNormalization (inv_ne_zero hp) ![0,0,0]) ∘
      (s.position ∘ j.symm)=_
    rw [fj]
    rfl
  have graph : HasHelicoidC1End (coordinateToTube ∘ axisSpatialNormalization axes.pitch_ne ![0,0,0] ∘ F) := eq ▸ newGraph
  exact original_graph_exterior_of_annular_classification cl charts axes graph
    annular_riemann_surface_uniformization_proved

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_standard_induced_conformal_end
