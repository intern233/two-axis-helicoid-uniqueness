import TwoAxisHelicoid.PaperEveryOriginalSampleAtEveryPointOfANonzeroAxialSingularPlaneHasVanishingConjugateHeight
import TwoAxisHelicoid.PaperAnyBoundOnNonzeroPlaneCompanionSpreadForcesSingularAxisConnectedness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Any finite difference of scaled physical companion heights between original
samples on the same nonzero singular level equals zero. -/
theorem every_nonzero_singular_axial_level_has_zero_original_companion_spread
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {c:ℝ}(nz:c≠0)(mark:c • m∈S):
    OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m c:=by
  have rawN:IsGeometricUnitNormalField s.image N:=hs.symm ▸ normal
  obtain ⟨_,flat⟩:=conf _ mark
  have cm:inner ℝ (c • m) m=c:=by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1];ring
  rw [cm] at flat
  have unique(x:E3)(hx:x∈S)(h:inner ℝ x m=c):x=c • m:=by rw [←h];exact (conf x hx).1
  refine ⟨0,?_⟩
  intro q z _ _ hq hz _ _ p w cp cw u du
  have first:=all_original_samples_of_an_entire_nonzero_axial_singular_plane_have_zero_limiting_companion_height s finer shrinks A regular hits outside ck Y R ru ro companion rawN horizontal vertical axis nz mark (blowup _ mark) flat unique hq p cp
  have second:=all_original_samples_of_an_entire_nonzero_axial_singular_plane_have_zero_limiting_companion_height s finer shrinks A regular hits outside ck Y R ru ro companion rawN horizontal vertical axis nz mark (blowup _ mark) flat unique hz w cw
  have zd:=first.sub second
  simp only [sub_zero] at zd
  have zd':Tendsto (fun i=>inner ℝ (a i • coordinateToEuclidean (Y (p i))-a i • coordinateToEuclidean (Y (w i))) m) (l:Filter ℕ) (𝓝 0):=by
    apply zd.congr
    intro i
    rw [inner_sub_left,real_inner_comm m (a i • coordinateToEuclidean (Y (p i))),real_inner_comm m (a i • coordinateToEuclidean (Y (w i)))]
  exact (tendsto_nhds_unique du zd').le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singular_axial_level_has_zero_original_companion_spread
