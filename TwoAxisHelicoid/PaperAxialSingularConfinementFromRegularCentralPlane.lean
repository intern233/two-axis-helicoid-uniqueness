import TwoAxisHelicoid.PaperRawPolarSingularSetOnCoordinateAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Regularity of the punctured central plane alone confines every raw
singularity to the corresponding physical axis, including at arbitrary
heights. No global cone aperture or density of offset heights is needed. -/
theorem raw_central_plane_regularity_confines_all_singularities_to_true_axis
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
    (closed:IsClosed L)(m:E3)(axis:m=e1 ∨ m=e3)(equator:IsFlatBlowdownPlane A m 0)
    (zero:∀z∈S,inner ℝ z m=0→z=0):
    ∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m):=by
  have ax(z:E3):inner ℝ z e1=z 0:=by rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e1,dotProduct,Fin.sum_univ_three]
  have az(z:E3):inner ℝ z e3=z 2:=by rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e3,dotProduct,Fin.sum_univ_three]
  intro z sz
  by_cases nz:z=0
  · subst z;simp only [inner_zero_left,zero_smul];exact ⟨True.intro,equator⟩
  have nonzero:(inner ℝ z m)≠0:=fun eq=>nz (zero z sz eq)
  have flat:=raw_singular_heights_are_actual_flat_planes s finer shrinks A blowup regular hits outside
    closed equator z sz nz
  refine ⟨?_,flat⟩
  rcases axis with rfl|rfl
  · have eq:=x1_plane_unique_singular_point paper_unconditional_one_sided_disk_estimate
      paper_unconditional_two_near_sheets_estimate s horizontal vertical a shrinks finer A blowup regular hits outside nonzero flat
    have member:z∈S∩{w:E3|w 0=inner ℝ z e1}:=⟨sz,(ax z).symm⟩
    rw [eq] at member
    have e:z=coordinateToEuclidean ![inner ℝ z e1,0,0]:=member
    exact e.trans (by apply PiLp.ext;intro i;fin_cases i <;> simp [e1,coordinateToEuclidean])
  · have eq:=horizontal_plane_unique_singular_point paper_unconditional_one_sided_disk_estimate
      paper_unconditional_two_near_sheets_estimate s horizontal vertical a shrinks finer A blowup regular hits outside nonzero flat
    have member:z∈S∩{w:E3|w 2=inner ℝ z e3}:=⟨sz,(az z).symm⟩
    rw [eq] at member
    have e:z=coordinateToEuclidean ![0,0,inner ℝ z e3]:=member
    exact e.trans (by apply PiLp.ext;intro i;fin_cases i <;> simp [e3,coordinateToEuclidean])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_central_plane_regularity_confines_all_singularities_to_true_axis
