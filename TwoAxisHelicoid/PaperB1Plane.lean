import TwoAxisHelicoid.PaperGeometricQuadraticDescentCriterion
import TwoAxisHelicoid.PaperOpenPlaneSpin
import TwoAxisHelicoid.PaperSection8GeneralSurfaceSpin

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

/-- Biholomorphic pullback on the homology quadratic functions of connected
open plane domains, for every singular mod-two class. -/
theorem openPlaneSpinQuadratic_pullback_connected
    (U V : TopologicalSpace.Opens ℂ) [ConnectedSpace U]
    (F : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V)
    (E : V → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := V)) (hμ : IsSurfaceSpinSquare E μ)
    (x : geometricSingularH1 U) :
    let hpb := paper_definition_8_1_part_2 F E μ hμ
    openPlaneSpinQuadratic U (BiholomorphicSpinPullbackFiber F E) (surfaceSpinPullbackTotal F E μ) hpb x =
      openPlaneSpinQuadratic V E μ hμ (geometricHomeomorphSingularH1Equiv F.toHomeomorph x) := by
  intro hpb
  let q := (openPlaneSpinQuadratic U _ _ hpb).hom
  let q' := (openPlaneSpinQuadratic V _ _ hμ).hom
  let f := geometricHomeomorphSingularH1Equiv F.toHomeomorph
  change q x = q' (f x)
  obtain ⟨J, inst, u, _, eq⟩ := every_class_is_disjoint_embedded_sum _ _ hpb x
  have each (j : J) : q (u j).homology = q' (f (u j).homology) := by
    let v := (u j).curve
    have emb : IsEmbedding v.map := (v.map.continuous.isClosedEmbedding (u j).injective).isEmbedding
    obtain ⟨sm, reg, eqv⟩ := paper_lemma_8_2_part_5_general_surface_curve F E μ hμ v.map v.smooth v.regular
    change openPlaneSpinQuadratic U _ _ hpb (geometricCircleHomologyClass v.map) =
      openPlaneSpinQuadratic V E μ hμ (geometricHomeomorphSingularH1Equiv F.toHomeomorph
        (geometricCircleHomologyClass v.map))
    rw [paper_definition_8_1_part_4_open_plane U _ _ hpb v.map emb v.smooth v.regular,eqv,
      geometricHomeomorphSingularH1Equiv_apply,geometricCircleHomologyClass_map]
    exact (paper_definition_8_1_part_4_open_plane V E μ hμ _ (F.toHomeomorph.isEmbedding.comp emb) sm reg).symm
  rw [← eq]
  change q (∑ j, (u j).homology) = q' (f (∑ j, (u j).homology))
  rw [map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => each j)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.openPlaneSpinQuadratic_pullback_connected
