import TwoAxisHelicoid.PaperTwoAxisFlatNormalSingleCoordinate
import TwoAxisHelicoid.PaperOriginalAxesPlaneChoice
import TwoAxisHelicoid.PaperSignedCoordinateNormalOfUnitVector
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Every original two-axis blowdown has a genuine flat affine coordinate
plane, without any assumption on conformal type, axis, or height pole. If
the only singularity is the origin the plane goes through the origin. -/
theorem every_raw_blowdown_of_the_original_two_axis_surface_has_some_genuine_affine_coordinate_plane
    (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    :
    ∃(k:Fin 3)(c:ℝ),IsFlatBlowdownPlane A (EuclideanSpace.single k 1) c:=by
  obtain ⟨N,nc,nu,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  by_cases other:∃z∈S,z≠0
  · obtain ⟨n,unit,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes nc nu orth a shrinks finer A blowup regular hits outside other
    obtain ⟨z,sz,nz⟩:=other
    obtain ⟨x,xr,_,_,leaf,cl⟩:=all z sz nz
    have fp:=A.physical_full_plane_is_flat A.closedL xr unit leaf cl
    obtain ⟨k,_,off,_⟩:=two_axis_raw_flat_plane_normal_has_one_nonzero_coordinate s horizontal vertical a shrinks finer A blowup regular hits outside fp
    rcases unit_vector_supported_on_one_coordinate unit off with eq|eq
    · exact ⟨k,inner ℝ n z,by rwa [←eq]⟩
    · refine ⟨k,-inner ℝ n z,?_⟩
      simpa only [eq,neg_neg] using flat_plane_neg_normal A fp
  · have iso:S⊆{0}:=fun z sz=>by by_contra nz;exact other ⟨z,sz,nz⟩
    rcases raw_isolated_axes_normal_plane_choice s horizontal vertical finer shrinks A iso blowup regular hits outside N nc nu orth with f|f
    · refine ⟨0,0,?_⟩
      have eq:e1=EuclideanSpace.single (0:Fin 3) (1:ℝ):=by apply PiLp.ext;intro i;fin_cases i <;> simp [e1]
      rwa [←eq]
    · refine ⟨2,0,?_⟩
      have eq:e3=EuclideanSpace.single (2:Fin 3) (1:ℝ):=by apply PiLp.ext;intro i;fin_cases i <;> simp [e3]
      rwa [←eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raw_blowdown_of_the_original_two_axis_surface_has_some_genuine_affine_coordinate_plane
