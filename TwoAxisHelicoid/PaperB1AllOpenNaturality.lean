import TwoAxisHelicoid.PaperB1OpenTorus
import TwoAxisHelicoid.PaperSpinMulticurveAllComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

/-- Naturality for every singular class on arbitrary planar open subsets. -/
theorem paper_lemma_8_2_part_5_open_plane
    (U V : TopologicalSpace.Opens ℂ)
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
  obtain ⟨J, inst, u, _, eq⟩ := every_class_is_disjoint_embedded_sum_all_components _ _ hpb x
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

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- Naturality for every singular class on arbitrary open subsets of compact genus-one Riemann surfaces. -/
theorem paper_lemma_8_2_part_5_open_genus_one
    (hY : IsCompactGenusOne Y) (hZ : IsCompactGenusOne Z)
    (U : TopologicalSpace.Opens Y) (V : TopologicalSpace.Opens Z)
    (F : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V)
    (E : V → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := V)) (hμ : IsSurfaceSpinSquare E μ)
    (x : geometricSingularH1 U) :
    let hpb := paper_definition_8_1_part_2 F E μ hμ
    openGenusOneSpinQuadratic hY U (BiholomorphicSpinPullbackFiber F E) (surfaceSpinPullbackTotal F E μ) hpb x =
      openGenusOneSpinQuadratic hZ V E μ hμ (geometricHomeomorphSingularH1Equiv F.toHomeomorph x) := by
  classical
  intro hpb
  obtain ⟨J, inst, u, apart, eq⟩ := every_class_is_disjoint_embedded_sum_all_components _ _ hpb x
  let f := geometricHomeomorphSingularH1Equiv F.toHomeomorph
  let v (j : J) : C(OrientationCircle,V) := (⟨F,F.continuous⟩ : C(U,V)).comp (u j).curve.map
  have push (j : J) : f (u j).homology = geometricCircleHomologyClass (v j) := by
    apply geometricCircleHomologyClass_map
  have dest : Pairwise (fun i j => Disjoint (range (v i)) (range (v j))) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact Set.disjoint_left.mp (apart ne) (mem_range_self s) ⟨t,F.injective e⟩
  have each (j : J) : openGenusOneSpinQuadratic hY U _ _ hpb (u j).homology =
      openGenusOneSpinQuadratic hZ V E μ hμ (geometricCircleHomologyClass (v j)) := by
    rw [←push]
    exact paper_lemma_8_2_part_5_open_genus_one_curves hY hZ U V F E μ hμ (u j).curve.map
      ((u j).curve.map.continuous.isClosedEmbedding (u j).injective).isEmbedding (u j).curve.smooth (u j).curve.regular
  rw [←eq]
  change openGenusOneSpinQuadratic hY U _ _ hpb (∑ j, (u j).homology) =
    openGenusOneSpinQuadratic hZ V E μ hμ (f (∑ j, (u j).homology))
  rw [map_sum]
  simp only [push]
  exact (openGenusOneSpinQuadratic_disjoint_sum hY U _ _ hpb (fun j => (u j).curve.map) apart Finset.univ).trans
    ((Finset.sum_congr rfl (fun j _ => each j)).trans
      (openGenusOneSpinQuadratic_disjoint_sum hZ V _ _ hμ v dest Finset.univ).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_open_plane
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_open_genus_one
