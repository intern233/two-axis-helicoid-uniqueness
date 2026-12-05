import TwoAxisHelicoid.PaperEveryFlatPlaneBeyondAnyOneSidedNonzeroSingularEndpointOfAnyOriginalBlowdownForcesAnotherGenuineSingularity
import TwoAxisHelicoid.PaperTheClosureOfAllNonzeroHeightSingularitiesIsAGlobalBilipschitzGraphOverAClosedSetOfRealHeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- For each genuine central normal the heights of the entire raw singular
set, including its central fiber, form a closed subset of the real line. -/
theorem the_complete_set_of_singular_heights_of_an_actual_unmarked_blowdown_is_closed_in_every_genuine_central_normal
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(central:IsFlatBlowdownPlane A n 0):IsClosed ((fun z:E3=>inner ℝ z n) '' S) := by
  by_cases marked:∃p∈S,p≠(0:E3)
  · obtain ⟨p,sp,pz⟩:=marked
    obtain ⟨m,_,_,_,fm,Din,_,_,_,closed⟩:=the_closure_of_the_noncentral_singular_set_of_any_original_blowdown_is_a_global_bilipschitz_graph_over_a_closed_set_of_heights
      s finer sh A blow regular hits outside
    let g:=fun z:E3=>inner ℝ z m
    let D:=closure (S∩{z:E3|g z≠0})
    change IsClosed (g '' D) at closed
    have nonzero(c:ℝ)(hc:c∈g '' S)(cn:c≠0):c∈g '' D:=by
      obtain ⟨z,sz,rfl⟩:=hc
      exact ⟨z,subset_closure ⟨sz,cn⟩,rfl⟩
    have cls:IsClosed (g '' S):=by
      by_cases zero:(0:ℝ)∈g '' S
      · have eq:g '' S=g '' D∪{0}:=by
          apply Subset.antisymm
          · intro c hc
            by_cases cn:c=0
            · exact Or.inr cn
            · exact Or.inl (nonzero c hc cn)
          · exact union_subset (image_mono Din) (singleton_subset_iff.mpr zero)
        rw [eq];exact closed.union isClosed_singleton
      · have eq:g '' S=g '' D:=Subset.antisymm (fun c hc=>nonzero c hc (fun e=>zero (e ▸ hc))) (image_mono Din)
        rwa [eq]
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside (fm p sp pz) central with same|rev
    · simpa only [g,same] using cls
    have eq:((fun z:E3=>inner ℝ z n) '' S)=(fun t:ℝ=>-t) ⁻¹' (g '' S):=by
      ext t
      constructor
      · rintro ⟨z,sz,rfl⟩;exact ⟨z,sz,by dsimp [g];rw [rev,inner_neg_right]⟩
      · rintro ⟨z,sz,eq⟩;exact ⟨z,sz,by simpa only [g,rev,inner_neg_right,neg_inj] using eq⟩
    rw [eq];exact cls.preimage continuous_neg
  have small:S⊆{0}:=fun z hz=>by by_contra ne;exact marked ⟨z,hz,ne⟩
  exact ((finite_singleton (0:E3)).subset small).image _ |>.isClosed

/-- Genuine flat heights above a nonzero true singular point are all singular
until one crosses the collapsed core height. No intervening-height flatness
or connectedness of the set of genuine planes is required. -/
theorem every_higher_genuine_flat_level_without_the_core_height_strictly_in_between_has_a_true_singularity
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n p:E3}(central:IsFlatBlowdownPlane A n 0)(sp:p∈S)(pn:p≠0)
    {c:ℝ}(up:inner ℝ p n≤c)(safe:(0:ℝ)∉Ioo (inner ℝ p n) c)(fc:IsFlatBlowdownPlane A n c):
    ∃v∈S,inner ℝ v n=c := by
  let h:=fun z:E3=>inner ℝ z n
  have closed:=the_complete_set_of_singular_heights_of_an_actual_unmarked_blowdown_is_closed_in_every_genuine_central_normal
    s finer sh A blow regular hits outside central
  let K:=(h '' S)∩Icc (h p) c
  have kc:IsCompact K:=isCompact_Icc.inter_left closed
  have kp:(h p)∈K:=⟨mem_image_of_mem h sp,le_rfl,up⟩
  obtain ⟨e,ke,maximal⟩:=kc.exists_isMaxOn ⟨h p,kp⟩ continuous_id.continuousOn
  obtain ⟨q,sq,qe⟩:=ke.1
  by_cases reached:e=c
  · exact ⟨q,sq,qe.trans reached⟩
  have lower:h p≤e:=ke.2.1
  have upper:e<c:=lt_of_le_of_ne ke.2.2 reached
  obtain ⟨o,so,nzo,oe⟩:∃o∈S,o≠(0:E3) ∧ h o=e:=by
    by_cases atp:h p=e
    · exact ⟨p,sp,pn,atp⟩
    have en:e≠0:=fun eq=>safe (eq ▸ (show e∈Ioo (h p) c from ⟨lt_of_le_of_ne lower atp,upper⟩))
    refine ⟨q,sq,?_,qe⟩
    intro z;apply en;rw [←qe,z];exact inner_zero_left _
  have positive:0<c-e:=sub_pos.mpr upper
  have terminal(z:E3)(sz:z∈S)(near:dist z o<c-e):inner ℝ z n≤ inner ℝ o n:=by
    by_contra! higher
    have unit:=abs_real_inner_le_norm (z-o) n
    rw [inner_sub_left,central.1,mul_one] at unit
    have hdist:h z-h o≤dist z o:=(le_abs_self _).trans (by simpa only [dist_eq_norm] using unit)
    have hhi:h o<h z:=higher
    have zc:h z≤c:=by linarith only [oe,hdist,near]
    have zK:h z∈K:=⟨mem_image_of_mem h sz,lower.trans (oe ▸ hhi.le),zc⟩
    exact hhi.not_ge (oe ▸ (show h z≤e from maximal zK))
  obtain ⟨v,sv,lo,hi⟩:=a_genuine_flat_plane_above_a_one_sided_nonzero_singular_endpoint_forces_a_second_genuine_singularity_no_higher_than_that_plane
    s finer sh A blow regular hits outside central so nzo positive terminal (show h o<c from oe ▸ upper) fc
  have vK:h v∈K:=⟨mem_image_of_mem h sv,lower.trans (oe ▸ (show h o<h v from lo).le),hi⟩
  exact False.elim ((show h o<h v from lo).not_ge (oe ▸ (show h v≤e from maximal vK)))

/-- A nonzero actual singular point forces a genuine singularity at every
true flat height on its same closed side of the central plane. A nonzero
point on the central plane applies on both sides. -/
theorem one_nonzero_original_singularity_forces_a_true_singularity_on_every_genuine_flat_height_on_its_same_closed_side
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n p:E3}(central:IsFlatBlowdownPlane A n 0)(sp:p∈S)(pn:p≠0)
    {c:ℝ}(sameSide:0≤ inner ℝ p n*c)(fc:IsFlatBlowdownPlane A n c):
    ∃v∈S,inner ℝ v n=c := by
  by_cases above:inner ℝ p n≤c
  · exact every_higher_genuine_flat_level_without_the_core_height_strictly_in_between_has_a_true_singularity s finer sh A blow regular hits outside central sp pn above
      (fun hit=> (mul_neg_of_neg_of_pos hit.1 hit.2).not_ge sameSide) fc
  have cen:IsFlatBlowdownPlane A (-n) 0:=by simpa only [neg_zero] using
    (reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr central)
  obtain ⟨v,sv,eq⟩:=every_higher_genuine_flat_level_without_the_core_height_strictly_in_between_has_a_true_singularity s finer sh A blow regular hits outside cen sp pn
    (show inner ℝ p (-n)≤ -c by rw [inner_neg_right];exact neg_le_neg (lt_of_not_ge above).le)
    (by intro bad;rcases bad with ⟨lo,hi⟩;rw [inner_neg_right] at lo;have pp:=neg_neg_iff_pos.mp lo;have cn:=neg_pos.mp hi;exact (mul_neg_of_pos_of_neg pp cn).not_ge sameSide)
    (reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr fc)
  exact ⟨v,sv,by simpa only [inner_neg_right,neg_inj] using eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_complete_set_of_singular_heights_of_an_actual_unmarked_blowdown_is_closed_in_every_genuine_central_normal
#print axioms TwoAxisHelicoid.Paper.every_higher_genuine_flat_level_without_the_core_height_strictly_in_between_has_a_true_singularity
#print axioms TwoAxisHelicoid.Paper.one_nonzero_original_singularity_forces_a_true_singularity_on_every_genuine_flat_height_on_its_same_closed_side
