import TwoAxisHelicoid.PaperOriginalConjugateHeightsPropagateAcrossTheCentralPuncturedPlane
import TwoAxisHelicoid.PaperOriginalLinearCompanionGrowthForcesZeroScaledValuesAtTheCore
import TwoAxisHelicoid.PaperEveryFlatLevelWithASingleSingularityIsOneDensePuncturedLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- A linear bound for only the original axial companion suffices for every
original sheet over the full central plane to have zero scaled conjugate
height. No convergence or boundedness of an individual sheet is assumed. -/
theorem linear_original_axial_companion_growth_annihilates_every_central_plane_sample
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (sh:Tendsto a (l:Filter ℕ) (𝓝 0)){S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (unit:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v = -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ =
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)(origin:(0:E3)∈S)
    (unique:∀y∈S, inner ℝ y m=0 → y=0)
    {B:ℝ}(growth:∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖))
    {x:E3}(height:inner ℝ x m=0)(p:ℕ→s.carrier)
    (cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x)):
    Tendsto (fun i=>inner ℝ m (a i • coordinateToEuclidean (Y (p i)))) (l:Filter ℕ) (𝓝 0):=by
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let D:=fun i (q:s.carrier)=>inner ℝ m (a i • coordinateToEuclidean (Y q))
  have core(q:ℕ→s.carrier)(cq:Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 0)):
      Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 0):=
    linear_original_companion_growth_forces_vanishing_on_every_scaled_sample_at_the_origin A.positive sh _ _ m growth q cq
  by_cases atCore:x=0
  · exact core p (atCore ▸ cv)
  obtain ⟨xr,leaf,_,endIn⟩:=every_flat_level_with_one_singularity_is_one_dense_punctured_leaf finer A regular hits outside flat origin (inner_zero_left _) unique x height atCore
  have all(y:E3)(hy:y∈A.leaf x):inner ℝ y m=0:=by rw [leaf] at hy;exact hy.1
  let b:=fun i=>D i (p i)
  have zero:Tendsto (fun i=>D i (p i)-b i) (l:Filter ℕ) (𝓝 0):=by
    simpa only [b,sub_self] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=(l:Filter ℕ)))
  obtain ⟨q,cq,cD⟩:=original_moving_conjugate_heights_propagate_on_a_regular_flat_leaf_away_from_the_core s finer sh A regular hits outside ck Y R unit orth law origin flat xr all b 0 ⟨p,cv,zero⟩ 0 endIn
  have combined:Tendsto (fun i=>D i (q i)-(D i (q i)-b i)) (l:Filter ℕ) (𝓝 (0-0:ℝ)):=(core q cq).sub cD
  simpa only [sub_sub_cancel,sub_self] using combined
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.linear_original_axial_companion_growth_annihilates_every_central_plane_sample
