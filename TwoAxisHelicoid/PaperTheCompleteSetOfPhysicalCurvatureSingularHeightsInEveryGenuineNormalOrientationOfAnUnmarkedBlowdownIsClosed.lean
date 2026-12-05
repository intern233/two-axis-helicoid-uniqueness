import TwoAxisHelicoid.PaperTheClosureOfAllNonzeroHeightSingularitiesIsAGlobalBilipschitzGraphOverAClosedSetOfRealHeights
import TwoAxisHelicoid.PaperEveryFlatPlaneBeyondAnyOneSidedNonzeroSingularEndpointOfAnyOriginalBlowdownForcesAnotherGenuineSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Including the central height, no set of singular heights in a genuine
flat orientation of this raw original blowdown loses any of its finite limits. -/
theorem the_whole_singular_height_image_is_closed_in_any_genuine_flat_normal_orientation
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)(zero:(0:E3)∈S):
    IsClosed ((fun z:E3=>inner ℝ z m) '' S):=by
  by_cases any:∃v∈S,v≠0
  · obtain ⟨v,vs,vn⟩:=any
    obtain ⟨n,_,_,_,planes,sub,_,_,_,closed⟩:=the_closure_of_the_noncentral_singular_set_of_any_original_blowdown_is_a_global_bilipschitz_graph_over_a_closed_set_of_heights s fine sh A blow reg hits off
    let h:=fun z:E3=>inner ℝ z n
    let D:=closure (S∩{z|h z≠0})
    have eq:h '' S=insert 0 (h '' D):=by
      ext t
      constructor
      · rintro ⟨z,zs,rfl⟩
        by_cases at0:h z=0
        · exact Or.inl at0
        · exact Or.inr ⟨z,subset_closure ⟨zs,at0⟩,rfl⟩
      · rintro (rfl|⟨z,hz,rfl⟩)
        · exact ⟨0,zero,inner_zero_left n⟩
        · exact ⟨z,sub hz,rfl⟩
    have cn:IsClosed (h '' S):=by rw [eq,←singleton_union];exact isClosed_singleton.union closed
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh fine A blow reg hits off flat (planes v vs vn) with same|opp
    · rw [same];exact cn
    · rw [opp]
      have rev:(fun z:E3=>inner ℝ z (-n)) '' S=(fun u:ℝ=> -u) ⁻¹' (h '' S):=by
        ext t;constructor
        · rintro ⟨z,zs,rfl⟩;exact ⟨z,zs,by simp [h]⟩
        · rintro ⟨z,zs,eq⟩;refine ⟨z,zs,?_⟩
          change h z= -t at eq
          change inner ℝ z (-n)=t
          rw [inner_neg_right,show inner ℝ z n= -t from eq,neg_neg]
      rw [rev];exact cn.preimage continuous_neg
  · have eq:S={0}:=by
      ext v
      exact ⟨fun vs=>by by_contra! miss;exact any ⟨v,vs,miss⟩,fun eq=>eq ▸ zero⟩
    rw [eq,image_singleton];exact isClosed_singleton
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_singular_height_image_is_closed_in_any_genuine_flat_normal_orientation
