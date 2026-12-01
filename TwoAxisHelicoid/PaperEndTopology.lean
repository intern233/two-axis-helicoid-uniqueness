import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.ProperImmersedPlaneRigidity
import TwoAxisHelicoid.FiniteTopologyEndStatements

/-!
The topological and metric prerequisites in Construction-Theorem 2.9 of the
final paper. These conclusions use `PaperSurface` itself, without axes,
positional asymptotics, a curvature bound, or a conformal compactification.
The end compactification and asymptotic helicoid conclusion remain separate
mathematical obligations; this file does not assume them as structure fields.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Topology Manifold
open scoped Topology ContDiff Manifold

theorem PaperSurface.not_simply_connected (s : PaperSurface) :
    ¬ SimplyConnectedSpace s.carrier := fun h =>
  punctured_period_torus_not_simply_connected _
    (s.topologicalType.toHomotopyEquiv.simplyConnectedSpace_iff.mp h)

/-- Construction-Theorem 2.9(1): a paper surface is not contained in an
affine plane, even before any end theorem is applied. -/
theorem PaperSurface.not_contained_in_parametric_plane (s : PaperSurface)
    (T : ℂ →L[ℝ] (Fin 3 → ℝ)) (ti : Function.Injective T) (o : Fin 3 → ℝ) :
    ¬ range s.position ⊆ range (fun z => o + T z) := by
  let := punctured_torus_is_path_connected s.modelTorus
  let : Nonempty s.carrier := Nonempty.map s.topologicalType.symm inferInstance
  intro contained
  obtain ⟨e, _⟩ := closed_immersed_surface_in_affine_plane
    s.closedEmbedding s.smooth s.immersion T ti o contained
  exact s.not_simply_connected
    (e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance)

theorem PaperSurface.finite_one_end (s : PaperSurface) :
    HasSinglePuncturedSurfaceTopology s.carrier := by
  let L := s.modelTorus
  let : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  have connected : ConnectedSpace (PeriodTorus L) :=
    (Quotient.mk_surjective : Function.Surjective (periodTorusProjection L)).connectedSpace
      QuotientAddGroup.continuous_mk
  exact ⟨PeriodTorus L, inferInstance, inferInstance, periodTorus_compactSpace L,
    connected, ⟨inferInstance⟩, 0, ⟨s.topologicalType⟩⟩

theorem PaperSurface.euclidean_smooth (s : PaperSurface) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 (coordinateToEuclidean ∘ s.position) :=
  coordinateToEuclidean.contMDiff.comp (s.smooth.of_le (by simp))

theorem PaperSurface.euclidean_immersion (s : PaperSurface) (x : s.carrier) :
    Function.Injective (mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ s.position) x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) s.position x :=
    s.smooth.mdifferentiable (by simp) x
  have h2 : MDifferentiableAt 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,E3)
      coordinateToEuclidean (s.position x) :=
    coordinateToEuclidean.differentiableAt.mdifferentiableAt
  unfold mvfderiv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    ((coordinateToEuclidean ∘ s.position) x)).injective.comp
  change Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3)
    (coordinateToEuclidean ∘ s.position) x)
  rw [mfderiv_comp x h2 h1, ContinuousLinearMap.mfderiv_eq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective.comp
    (s.immersion x)

/-- Completeness is derived for the induced length metric, not stipulated. -/
theorem PaperSurface.intrinsic_complete (s : PaperSurface) :
    let : T3Space s.carrier := s.closedEmbedding.isEmbedding.t3Space
    let := euclideanImmersionEMetricSpace (coordinateToEuclidean ∘ s.position)
      s.euclidean_smooth s.euclidean_immersion
    CompleteSpace s.carrier := by
  let : T3Space s.carrier := s.closedEmbedding.isEmbedding.t3Space
  exact proper_euclideanImmersion_complete (coordinateToEuclidean ∘ s.position)
    s.euclidean_smooth s.euclidean_immersion
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp
      s.closedEmbedding).isProperMap)

/-- The actual paper surface supplies every topological, nonplanarity and
metric hypothesis of the finite-topology end problem. No end conclusion is
part of the input or silently included in this construction. -/
def PaperSurface.toCompleteOneEnd (s : PaperSurface) : CompleteOneEndMinimalEmbedding := by
  let : T3Space s.carrier := s.closedEmbedding.isEmbedding.t3Space
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  exact {
    carrier := s.carrier
    position := s.position
    embedded := s.closedEmbedding.isEmbedding
    smooth := s.smooth
    immersion := s.immersion
    finiteOneEnd := s.finite_one_end
    nonplanar := s.not_contained_in_parametric_plane
    minimal := s.minimal
    complete := ⟨s.euclidean_smooth, s.euclidean_immersion, s.intrinsic_complete⟩ }

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.not_contained_in_parametric_plane
#print axioms TwoAxisHelicoid.Paper.PaperSurface.intrinsic_complete
#print axioms TwoAxisHelicoid.Paper.PaperSurface.toCompleteOneEnd
