import TwoAxisHelicoid.PaperRawSingularSetCannotSupportTwoPlaneMaximumPrinciple
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- If all regular concentration points already belong to complete planes,
the actual two-plane maximum principle removes every possible singular
residual, including the origin. The original closed height set is preserved. -/
theorem raw_planar_concentration_has_no_singular_residual
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 
    {Z:Set E3} (closed:IsClosed Z) {n:E3} {J:Set ℝ} (jc:IsClosed J)
    (decomp:Z={y:E3|inner ℝ n y∈J}∪(Z∩S))
    (allR:∀r:ℝ,0<r→∃z∈Z,‖z‖=r)
    (maximum:∀p∈Z,p≠0→¬HasStrictTwoPlaneMaximum Z p) :
    Z={y:E3|inner ℝ n y∈J} ∧ 0∈J ∧ ∀w:E3,inner ℝ n w=0→w∈Z := by
  let H:Set E3:={y:E3|inner ℝ n y∈J}
  have clH:IsClosed H:=jc.preimage (innerSL ℝ n).continuous
  have off:=raw_two_plane_maximum_principle_implies_regular_points_dense_off_origin
    s a shrinks finer A blowup regular hits outside Z closed maximum
  have eq:=closed_set_is_closure_of_regular_part_of_all_spheres closed off allR
  have sub:Z \ S ⊆ H:=by
    rintro z ⟨zz,ns⟩
    have d: z∈H∪(Z∩S):=(Set.ext_iff.mp decomp z).mp zz
    exact d.resolve_right (fun h=>ns h.2)
  have full:Z=H:=Subset.antisymm (eq ▸ closure_minimal sub clH) (fun z hz=>(Set.ext_iff.mp decomp z).mpr (Or.inl hz))
  have zero:(0:E3)∈Z:=by
    rw [←closed.closure_eq,Metric.mem_closure_iff]
    intro ε ep
    obtain ⟨y,yz,hy⟩:=allR (ε/2) (half_pos ep)
    exact ⟨y,yz,by rw [dist_zero_left,hy];exact half_lt_self ep⟩
  have j0:0∈J:=by
    have zh:inner ℝ n (0:E3)∈J:=(Set.ext_iff.mp full _).mp zero
    simpa using zh
  exact ⟨full,j0,fun w hw=>(Set.ext_iff.mp full w).mpr (show inner ℝ n w∈J from hw ▸ j0)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_planar_concentration_has_no_singular_residual
