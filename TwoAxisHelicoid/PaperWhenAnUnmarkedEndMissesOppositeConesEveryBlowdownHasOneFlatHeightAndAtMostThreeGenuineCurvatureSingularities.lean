import TwoAxisHelicoid.PaperAnOmittedPhysicalConeOfAnUnmarkedOriginalSurfaceOrientsAllTrueBlowdownPlanesAndExcludesPositiveSingularOrDoubleLevels
import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- If two opposite open cones are eventually missed, the same central plane
contains every singularity and every genuine double point of each chosen
blowdown. Its singularities comprise the origin and at most two other points. -/
theorem an_unmarked_end_missing_opposite_cones_has_only_one_flat_height_and_at_most_three_singularities_in_each_actual_blowdown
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
    {v : E3} (unit : ‖v‖ = 1) {k B : ℝ} (kp : 0 ≤ k) (k1 : k < 1)
    (cones : ∀ q : s.carrier, B ≤ ‖coordinateToEuclidean (s.position q)‖ →
      |inner ℝ (coordinateToEuclidean (s.position q)) v| ≤ k*‖coordinateToEuclidean (s.position q)‖) :
    ∃ n u w : E3, IsFlatBlowdownPlane A n 0 ∧ 0 < inner ℝ v n ∧ 1-k^2 ≤ (inner ℝ v n)^2 ∧
      (∀ c : ℝ, IsFlatBlowdownPlane A n c ↔ c=0) ∧
      (∀ x ∈ S, inner ℝ x n = 0 ∧ (x=0 ∨ x=u ∨ x=w)) ∧
      ∀ (N : s.carrier → E3), Continuous N → (∀ q, ‖N q‖ = 1) →
        (∀ q z, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) z)) (N q)=0) →
        ∀ x : E3, HasDoubleNormalSheets s N a l S L x → inner ℝ x n = 0 := by
  obtain ⟨n,central,pos,angle,upper,_,_⟩ :=
    an_omitted_physical_cone_orients_all_flat_blowdown_heights_and_keeps_every_singularity_and_double_sheet_on_one_side
      s finer shrinks A blowup regular hits outside unit kp k1 (fun q h => (le_abs_self _).trans (cones q h))
  have cap := an_eventual_physical_cone_inequality_passes_to_every_original_blowdown_support_point
    s A.positive shrinks hits (v := -v) (by simpa using unit) kp (B:=B) (by
      intro q h
      rw [inner_neg_right]
      exact (neg_le_abs _).trans (cones q h))
  have zero (c : ℝ) (plane : IsFlatBlowdownPlane A n c) : c = 0 := by
    apply le_antisymm (upper c plane)
    by_contra! neg
    let t := c / inner ℝ v n
    have tn : t < 0 := div_neg_of_neg_of_pos neg pos
    have hit : inner ℝ (t • v) n = c := by rw [real_inner_smul_left,div_mul_cancel₀ c pos.ne']
    have bound := cap _ (plane.2.1 hit)
    have self : inner ℝ v v = 1 := by simp [unit]
    rw [inner_neg_right,real_inner_smul_left,self,mul_one,norm_smul,Real.norm_of_nonpos tn.le,unit,mul_one] at bound
    nlinarith [mul_pos (neg_pos.mpr tn) (sub_pos.mpr k1)]
  obtain ⟨u,w,small⟩ := every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities
    s finer shrinks A blowup regular hits outside central
  refine ⟨n,u,w,central,pos,angle,(fun c => ⟨zero c,fun e => e ▸ central⟩),?_,?_⟩
  · intro x hs
    have level : inner ℝ x n = 0 := by
      by_cases x0 : x=0
      · simp [x0]
      · exact zero _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
          s finer shrinks A blowup regular hits outside A.closedL central x hs x0)
    exact ⟨level,small x hs level⟩
  · intro N cN uN perp x ds
    exact zero _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
      s finer shrinks A blowup regular hits outside cN uN perp central ds)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_unmarked_end_missing_opposite_cones_has_only_one_flat_height_and_at_most_three_singularities_in_each_actual_blowdown
