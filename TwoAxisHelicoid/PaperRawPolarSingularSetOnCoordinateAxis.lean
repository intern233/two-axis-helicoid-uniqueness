import TwoAxisHelicoid.PaperPhysicalFullPlaneIsFlat
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- In the presence of a coordinate flat equator, the full double planes
through every nonzero singularity are perpendicular to precisely that
same axis. This holds without an isolated-origin or cone assumption. -/
theorem raw_singular_heights_are_actual_flat_planes
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (closed:IsClosed L){m:E3}(equator:IsFlatBlowdownPlane A m 0):
    ∀z∈S,z≠0 → IsFlatBlowdownPlane A m (inner ℝ z m):=by
  intro z sz nz
  obtain ⟨N,nc,nu,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨n,unit,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes
    nc nu orth a shrinks finer A blowup regular hits outside ⟨z,sz,nz⟩
  obtain ⟨x,xr,_,_,leaf,cl⟩:=all z sz nz
  have fp:=A.physical_full_plane_is_flat closed xr unit leaf cl
  have par:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks finer A
    blowup regular hits outside fp equator
  rcases par with eq|neg
  · simpa only [eq,real_inner_comm m z] using fp
  · rw [neg] at fp
    simpa only [neg_neg,inner_neg_left,real_inner_comm m z] using flat_plane_neg_normal A fp

private theorem axisInnerOne (z:E3):inner ℝ z e1=z 0:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  simp [e1,dotProduct,Fin.sum_univ_three]

private theorem axisInnerThree (z:E3):inner ℝ z e3=z 2:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  simp [e3,dotProduct,Fin.sum_univ_three]

/-- A polar singular set for a blowdown with a horizontal or vertical
coordinate equator actually lies on the corresponding original axis;
each singular point away from the origin is the unique singular point
of its full flat leaf closure. -/
theorem raw_singular_polar_cone_reduces_to_coordinate_axis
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
    {μ:ℝ}(mp:0<μ)(cone:∀z∈S,μ*‖z‖ ≤ |inner ℝ z m|):
    ∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m):=by
  intro z sz
  by_cases nz:z=0
  · subst z;simp only [inner_zero_left,zero_smul];exact ⟨True.intro,equator⟩
  have nonzero:(inner ℝ z m)≠0:=by
    intro zero
    have h:=cone z sz
    rw [zero,abs_zero] at h
    exact (mul_pos mp (norm_pos_iff.mpr nz)).not_ge h
  have flat:=raw_singular_heights_are_actual_flat_planes s finer shrinks A blowup regular hits outside
    closed equator z sz nz
  refine ⟨?_,flat⟩
  rcases axis with rfl|rfl
  · have eq:=x1_plane_unique_singular_point paper_unconditional_one_sided_disk_estimate
      paper_unconditional_two_near_sheets_estimate s horizontal vertical a shrinks finer A blowup regular hits outside nonzero flat
    have member:z∈S∩{w:E3|w 0=inner ℝ z e1}:=⟨sz,(axisInnerOne z).symm⟩
    rw [eq] at member
    have e:z=coordinateToEuclidean ![inner ℝ z e1,0,0]:=member
    exact e.trans (by apply PiLp.ext;intro i;fin_cases i <;> simp [e1,coordinateToEuclidean])
  · have eq:=horizontal_plane_unique_singular_point paper_unconditional_one_sided_disk_estimate
      paper_unconditional_two_near_sheets_estimate s horizontal vertical a shrinks finer A blowup regular hits outside nonzero flat
    have member:z∈S∩{w:E3|w 2=inner ℝ z e3}:=⟨sz,(axisInnerThree z).symm⟩
    rw [eq] at member
    have e:z=coordinateToEuclidean ![0,0,inner ℝ z e3]:=member
    exact e.trans (by apply PiLp.ext;intro i;fin_cases i <;> simp [e3,coordinateToEuclidean])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_heights_are_actual_flat_planes
#print axioms TwoAxisHelicoid.Paper.raw_singular_polar_cone_reduces_to_coordinate_axis

