import TwoAxisHelicoid.PaperB1Plane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

theorem openGenusOneIntersection_disjoint_circles (hY : IsCompactGenusOne Y) (U : TopologicalSpace.Opens Y)
    (a b : C(OrientationCircle,U)) (disj : Disjoint (range a) (range b)) :
    openGenusOneIntersection hY U (geometricCircleHomologyClass a) (geometricCircleHomologyClass b)=0 := by
  let inc := openSubsetContinuousInclusion U
  have away : Disjoint (range (inc.comp a)) (range (inc.comp b)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact Set.disjoint_left.mp disj (mem_range_self s) ⟨t,Subtype.ext e⟩
  change markedGenusOneIntersection (genusOneUniformizationPair hY) (genusOneUniformization hY).toHomeomorph
    (geometricSingularH1Map inc (geometricCircleHomologyClass a))
    (geometricSingularH1Map inc (geometricCircleHomologyClass b))=0
  rw [geometricCircleHomologyClass_map,geometricCircleHomologyClass_map]
  exact markedGenusOneIntersection_disjoint _ _ _ _ away

/-- The ambient intersection polarization vanishes between different components
of the same embedded multicurve. -/
theorem openGenusOneSpinQuadratic_disjoint_sum (hY : IsCompactGenusOne Y) (U : TopologicalSpace.Opens Y)
    (E : U → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U)) (hμ : IsSurfaceSpinSquare E μ)
    {J : Type} (u : J → C(OrientationCircle,U)) (disj : Pairwise (fun i j => Disjoint (range (u i)) (range (u j))))
    (s : Finset J) :
    openGenusOneSpinQuadratic hY U E μ hμ (∑ j∈s,geometricCircleHomologyClass (u j)) =
      ∑ j∈s,openGenusOneSpinQuadratic hY U E μ hμ (geometricCircleHomologyClass (u j)) := by
  classical
  let i := (geometricSingularH1Map (openSubsetContinuousInclusion U)).hom
  let P := (genusOneIntersection hY).comp i i
  induction s using Finset.induction_on with
  | empty => simp [openGenusOneSpinQuadratic]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,paper_lemma_8_2_part_2_open_genus_one,ih]
    apply add_zero _
      |> Eq.trans ?_
    congr 1
    change P (geometricCircleHomologyClass (u a)) (∑ j∈s,geometricCircleHomologyClass (u j)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    exact openGenusOneIntersection_disjoint_circles hY U _ _ (disj (fun h => ha (h ▸ hj)))

theorem openGenusOneSpinQuadratic_pullback_connected
    (hY : IsCompactGenusOne Y) (hZ : IsCompactGenusOne Z)
    (U : TopologicalSpace.Opens Y) (V : TopologicalSpace.Opens Z) [ConnectedSpace U]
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
  obtain ⟨J, inst, u, apart, eq⟩ := every_class_is_disjoint_embedded_sum _ _ hpb x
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
#print axioms TwoAxisHelicoid.Paper.openGenusOneSpinQuadratic_pullback_connected
