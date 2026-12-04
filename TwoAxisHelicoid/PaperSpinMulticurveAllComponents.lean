import TwoAxisHelicoid.PaperSpinFiniteComponentH1

noncomputable section
namespace TwoAxisHelicoid.Paper
open Classical Set Topology TopologicalSpace CategoryTheory Bundle
open scoped Topology Manifold ContDiff BigOperators

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- All mod-two homology classes on an arbitrary spin Riemann surface have a
finite smooth embedded multicurve representative, with pairwise disjoint images.
No connectedness or inhabitedness assumption on the surface is needed. -/
theorem every_class_is_disjoint_embedded_sum_all_components
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (x : geometricSingularH1 Y) :
    ∃ (J : Type) (_ : Fintype J) (u : J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u ∧ spinEmbeddedTotalH1 u=x := by
  classical
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  obtain ⟨T,eq⟩ := spin_singularH1_finite_component_sum x
  let V (i : T) := i.1.1
  have reps (i : T) :
      ∃ (J : Type) (_ : Fintype J) (u : J→SpinEmbeddedCircle (V i)),spinEmbeddedFamilyApart u ∧
        spinEmbeddedTotalH1 u=geometricSingularH1Map (spinComponentRetract i.1) x := by
    let : ConnectedSpace (V i) := spinComponentOpen_connected i.1
    let hpb := openSubsetSpinSquare_isSurfaceSpinSquare (V i) E μ hμ
    exact every_class_is_disjoint_embedded_sum _ _ hpb _
  choose J inst u apart rep using reps
  let (i : T) : Fintype (J i) := inst i
  let w : (Σ i, J i)→SpinEmbeddedCircle Y := fun p=>(u p.1 p.2).includeOpen (V p.1)
  refine ⟨Σ i,J i,inferInstance,w,?_,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ ne
    by_cases h : i=j
    · subst j
      exact (apart i).includeOpen (V i) _ (fun st=>ne (congrArg (Sigma.mk i) st))
    · apply Set.disjoint_left.mpr
      rintro _ ⟨a,rfl⟩ ⟨b,e⟩
      let y := (u i s).curve.map a
      have hi : (y:Y)∈i.1.1 := y.2
      have hj : (y:Y)∈j.1.1 := by
        have ea : ((u j t).curve.map b : Y) = (y : Y) := e
        exact ea ▸ ((u j t).curve.map b).2
      exact h (Subtype.ext ((spinComponentAt_eq_of_mem _ hi).symm.trans (spinComponentAt_eq_of_mem _ hj)))
  · change (∑ p : Σ i,J i,(w p).homology)=x
    rw [Fintype.sum_sigma]
    have inside (i : T) : (∑ j,(w ⟨i,j⟩).homology)=
        geometricSingularH1Map (openSubsetContinuousInclusion (V i)) (geometricSingularH1Map (spinComponentRetract i.1) x) := by
      rw [←rep i]
      change _ = geometricSingularH1Map (openSubsetContinuousInclusion (V i)) (∑ j,(u i j).homology)
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _=>(geometricCircleHomologyClass_map _ (u i j).curve.map).symm)
    simp only [inside]
    exact (Finset.sum_attach T _).trans eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_class_is_disjoint_embedded_sum_all_components
