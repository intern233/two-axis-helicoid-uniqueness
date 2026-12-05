import TwoAxisHelicoid.PaperAnyFiniteOriginalConjugateHeightOnARegularPlanePropagatesToItsEntireClosure
import TwoAxisHelicoid.PaperEveryFlatLevelWithASingleSingularityIsOneDensePuncturedLeaf
import TwoAxisHelicoid.PaperAtANonzeroTrueAxialSingularityAllOriginalConjugateHeightsVanish
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- At every original sequence over every point of the entire nonzero plane, the
unshifted, rescaled axial conjugate height tends to zero. Its boundedness is derived. -/
theorem all_original_samples_of_an_entire_nonzero_axial_singular_plane_have_zero_limiting_companion_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (shr:Tendsto a atTop (𝓝 0)){S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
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
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3){c:ℝ}(nz:c≠0)(mark:c • m∈S)
    (sing:∀V∈𝓝 (c • m),∀k:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      k<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (flat:IsFlatBlowdownPlane A m c)(unique:∀y∈S,inner ℝ y m=c → y=c • m)
    {x:E3}(height:inner ℝ x m=c)(p:ℕ→s.carrier)
    (cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x)):
    Tendsto (fun i=>inner ℝ m (a i • coordinateToEuclidean (Y (p i)))) (l:Filter ℕ) (𝓝 0):=by
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let D:=fun i (q:s.carrier)=>inner ℝ m (a i • coordinateToEuclidean (Y q))
  have pole:∀q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 (c • m)) →
      Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 0):=
    (all_actual_original_companion_heights_vanish_at_a_nonzero_flat_axial_singularity s ck Y R law normal horizontal vertical finer shr A regular hits outside axis c nz sing flat unique).2
  by_cases atPole:x=c • m
  · exact pole p (atPole ▸ cv)
  have poleH:inner ℝ (c • m) m=c:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1];ring
  obtain ⟨xr,leaf,_,endIn⟩:=every_flat_level_with_one_singularity_is_one_dense_punctured_leaf finer A regular hits outside flat mark poleH unique x height atPole
  have all(y:E3)(hy:y∈A.leaf x):inner ℝ y m=c:=by rw [leaf] at hy;exact hy.1
  let b:=fun i=>D i (p i)
  have zero:Tendsto (fun i=>D i (p i)-b i) (l:Filter ℕ) (𝓝 0):=by simpa only [b,sub_self] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=(l:Filter ℕ)))
  obtain ⟨q,cq,cD⟩:=original_axial_conjugate_values_saturate_the_closure_of_a_flat_leaf s finer (shr.mono_left finer) A regular hits outside ck Y R unit orth law nz flat xr all b 0 ⟨p,cv,zero⟩ (c • m) endIn
  have combined: Tendsto (fun i=>D i (q i)-(D i (q i)-b i)) (l:Filter ℕ) (𝓝 (0-0:ℝ)):=(pole q cq).sub cD
  simpa only [sub_sub_cancel,sub_self] using combined
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_samples_of_an_entire_nonzero_axial_singular_plane_have_zero_limiting_companion_height
