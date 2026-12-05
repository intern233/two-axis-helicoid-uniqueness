import TwoAxisHelicoid.PaperEveryActualRegularDoublePointOfAnOriginalBlowdownIsApproachedByBothSignedChartNormals
import TwoAxisHelicoid.PaperEveryPositiveSphereOfAnArbitraryOriginalBlowdownContainsAnActualCurvatureSingularityOrATrueDoubleSheet
import TwoAxisHelicoid.PaperNonzeroSingularPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Even if the sphere contact is singular, genuine regular double points occur
in every prescribed open spherical shell about that radius in the same atlas. -/
theorem every_open_spherical_shell_contains_a_regular_double_point_of_the_same_original_blowdown
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (ρ δ:ℝ)(rp:0<ρ)(dp:0<δ):
    ∃x:E3,|‖x‖-ρ|<δ ∧ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x:=by
  obtain ⟨z,rz,alt⟩:=every_positive_sphere_in_every_actual_blowdown_of_an_arbitrary_original_surface_has_a_singular_or_genuine_double_point s normal finer sh A regular hits outside ρ rp
  rcases alt with sz|dbl
  · have nz:z≠0:=norm_pos_iff.mp (rz ▸ rp)
    obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
    obtain ⟨m,_,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes nc nu orth a sh finer A blow regular hits outside ⟨z,sz,nz⟩
    obtain ⟨w,_,_,ds,_,cl⟩:=all z sz nz
    have close:z∈closure (A.leaf w):=by rw [cl];rfl
    obtain ⟨x,leaf,near⟩:=Metric.mem_closure_iff.mp close δ dp
    exact ⟨x,by rw [←rz];exact (abs_norm_sub_norm_le x z).trans_lt (by rw [←dist_eq_norm,dist_comm];exact near),ds x leaf⟩
  · exact ⟨z,by simpa only [rz,sub_self,abs_zero] using dp,dbl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_open_spherical_shell_contains_a_regular_double_point_of_the_same_original_blowdown
