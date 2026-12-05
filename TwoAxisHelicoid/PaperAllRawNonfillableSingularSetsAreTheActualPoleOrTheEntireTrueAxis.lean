import TwoAxisHelicoid.PaperOriginalConjugateBoundsForceFullSingularAxisOrTheOrigin
import TwoAxisHelicoid.PaperEveryNonzeroSingularAxialPlaneHasZeroOriginalConjugateSpread
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The singular set of every two-axis blowdown of a nonfillable original
surface, in its actual polar direction, is exactly the origin or the whole
polar axis. No hypothesis on the original companion or its size remains. -/
theorem no_fill_every_true_axial_singular_set_is_the_origin_or_the_whole_line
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
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    : S={0} ∨ S=range (fun t:ℝ=>t • m):=by
  obtain ⟨K,Y,R,ck,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  apply original_companion_spread_bounds_force_the_origin_or_the_entire_true_singular_axis s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS no axis fp conf K Y R ck rc ru ro law
  intro c nz mark
  exact every_nonzero_singular_axial_level_has_zero_original_companion_spread s horizontal vertical finer shrinks
    A blowup regular hits outside hs normal axis conf K Y R ck ru ro law nz mark
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_every_true_axial_singular_set_is_the_origin_or_the_whole_line
