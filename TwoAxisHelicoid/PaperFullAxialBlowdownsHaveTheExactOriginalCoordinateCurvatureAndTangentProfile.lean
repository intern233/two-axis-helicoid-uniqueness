import TwoAxisHelicoid.PaperACompleteSingularAxisFoliatesTheEntireRawAmbientSpaceByItsPerpendicularPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The complete planar lamination on an axial singular line gives the
original coordinate-curvature predicate on this very scale. If its line
is vertical it gives exactly the regular horizontal profile used by the
global axis-exchange reduction. -/
theorem a_full_singular_coordinate_line_gives_the_original_curvature_and_planar_profile
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(line:S=range (fun t:ℝ=>t • m))
    (orth:∀x∈L\S,∀v:Fin 3→ℝ,v∈A.tangentPlane x ↔ inner ℝ (coordinateToEuclidean v) m=0):
    (m=e1 ∧ HasCoordinateBlowdownCurvature s a 0) ∨
      (m=e3 ∧ HasCoordinateBlowdownCurvature s a 2 ∧ HasVerticalBlowdownLimit s a):=by
  have profile(i:Fin 3)(same:S=blowdownCoordinateLine i):HasCoordinateBlowdownCurvature s a i:=by
    exact ⟨fun x h=>blow x (same.symm ▸ h),fun x h=>regular x (same ▸ h)⟩
  rcases axis with rfl|rfl
  · have same:S=blowdownCoordinateLine 0:=by
      rw [line,blowdown_coordinate_line_names.1]
      apply congrArg range
      funext t
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [e1,PiLp.smul_apply]
    exact Or.inl ⟨rfl,profile 0 same⟩
  · have same:S=blowdownCoordinateLine 2:=by
      rw [line,blowdown_coordinate_line_names.2.2]
      apply congrArg range
      funext t
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [e3,PiLp.smul_apply]
    refine Or.inr ⟨rfl,profile 2 same,S,L,l,A,finer,regular,outside,?_⟩
    intro x hx hn
    have hS:x∉S:=by rwa [same]
    refine ⟨hS,(orth x ⟨hx,hS⟩ _).mpr ?_,(orth x ⟨hx,hS⟩ _).mpr ?_⟩ <;>
      rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] <;> simp [e3,dotProduct,Fin.sum_univ_three]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_full_singular_coordinate_line_gives_the_original_curvature_and_planar_profile
