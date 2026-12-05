import TwoAxisHelicoid.PaperAllOriginalVectorConjugateBlowdownsHaveTheExactOrientedPhysicalQuarterTurnProfile
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

theorem the_two_original_axes_select_one_common_frame_for_the_complete_oriented_vector_conjugate_profile
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    :∃m:E3,(m=e1 ∨ m=e3) ∧
   ∀(K:Set s.carrier)(Y R:s.carrier→Fin 3→ℝ),IsCompact K →
    (∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)

    → Continuous (coordinateToEuclidean ∘ R) → (∀p,‖coordinateToEuclidean (R p)‖=1) →
    (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) →
    (∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (_A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
    ∃G:ℝ→E3,G 0=0 ∧ LipschitzWith 1 G ∧ (∀t,inner ℝ m (G t)=0) ∧
      ∀x:E3,x≠0 → ∀q:ℕ→s.carrier,
        Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x) →
        Tendsto (fun i=>a i • coordinateToEuclidean (Y (q i))+
          originalPoleOrientationSign m (coordinateToEuclidean (R (q i))) •
            originalPhysicalPlaneQuarterTurn m (a i • coordinateToEuclidean (s.position (q i)))) (l:Filter ℕ) (𝓝 (G (inner ℝ x m)))):=by
  obtain ⟨m,axis,_,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hT no horizontal vertical
  refine ⟨m,axis,?_⟩
  intro K Y R ck law rc ru ro
  apply every_original_material_sheet_of_the_nonfillable_surface_has_the_exact_signed_vector_conjugate_profile s hs normal hT no horizontal vertical axis _ ck Y R law rc ru ro
  intro a sh l finer S L A org blow reg hits outside
  exact (all a sh finer A org blow reg hits outside).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_original_axes_select_one_common_frame_for_the_complete_oriented_vector_conjugate_profile
