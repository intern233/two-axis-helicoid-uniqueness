import TwoAxisHelicoid.PaperARegularLeafOfConstantPhysicalHeightFillsItsCompleteAffinePlaneAcrossAnyCountableSingularSlice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- On an arbitrary original surface an isolated origin cannot be the
only singularity of an everywhere single-sheeted blowdown. If there is
no nonzero singularity, an actual double-sheet point lies on the unit
sphere. Neither the conformal filling nor any straight line is assumed. -/
theorem every_blowdown_of_an_arbitrary_original_surface_has_a_nonzero_singularity_or_a_true_double_sheet_on_the_unit_sphere
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    : (∃z∈S,z≠(0:E3)) ∨ ∃x:E3,‖x‖=1 ∧ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x:=by
  by_cases singular:∃z∈S,z≠(0:E3)
  · exact Or.inl singular
  right
  by_contra absent
  obtain ⟨i,j,ij,detect⟩:=two_different_fixed_coordinate_equators_have_singular_double_or_entire_planar_leaf_contacts_on_every_blowdown_of_any_original_surface s normal
  let m(k:Fin 3):E3:=EuclideanSpace.single k 1
  have full(k:Fin 3)(sel:k=i ∨ k=j):IsFlatBlowdownPlane A (m k) 0:=by
    obtain ⟨x,nx,_,support,contact⟩:=detect k sel A finer sh regular hits outside
    have free:x∉S:=fun sx=>singular ⟨x,sx,fun eq=>by simp [eq] at nx⟩
    have flat:∀y∈A.leaf x,y k=0:=(contact.resolve_left free).resolve_left (fun dbl=>absent ⟨x,nx,dbl⟩)
    apply an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s finer A blow regular hits outside ⟨support,free⟩ (by simp [m])
    · intro y hy
      rw [real_inner_comm,show m k=EuclideanSpace.single k 1 from rfl,EuclideanSpace.inner_single_left,map_one,one_mul]
      exact flat y hy
    · apply (countable_singleton (0:E3)).mono
      intro z hz
      by_contra nz
      exact singular ⟨z,hz.1,nz⟩
  have ne:m i≠m j:=by
    intro eq
    have cr:=congrArg (fun v:E3=>v i) eq
    simp [m,ij] at cr
  have neg:m i≠ -(m j):=by
    intro eq
    have cr:=congrArg (fun v:E3=>v i) eq
    simp [m,ij] at cr
  exact (flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside (full i (Or.inl rfl)) (full j (Or.inr rfl))).elim ne neg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_blowdown_of_an_arbitrary_original_surface_has_a_nonzero_singularity_or_a_true_double_sheet_on_the_unit_sphere

