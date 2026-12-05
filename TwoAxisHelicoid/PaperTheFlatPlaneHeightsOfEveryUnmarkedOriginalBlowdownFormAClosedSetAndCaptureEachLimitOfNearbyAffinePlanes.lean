import TwoAxisHelicoid.PaperRawBlowdownSingularDimension
import TwoAxisHelicoid.PaperClosedAffinePlaneMeetsTrueAxisAboveBarrier
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

/-- The flat heights are closed on both sides. A regular point of each
limiting plane follows from the one-dimensional singular-set bound. -/
theorem the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line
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
    {m : E3} (unit : ‖m‖ = 1) : IsClosed {h : ℝ | IsFlatBlowdownPlane A m h} := by
  let T : Set ℝ := {h | IsFlatBlowdownPlane A m h}
  change IsClosed T
  rw [← closure_eq_iff_isClosed]
  apply Subset.antisymm _ subset_closure
  intro h hc
  by_contra absent
  have dim := (raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  have center : h • m ∈ {y : E3 | inner ℝ m y = h} := by
    change inner ℝ m (h • m) = h
    simp [real_inner_smul_right,unit]
  have limit := physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set dim unit h center
  obtain ⟨y,ym,_⟩ := Metric.mem_closure_iff.mp limit 1 one_pos
  have yh : inner ℝ y m = h := (real_inner_comm m y).trans ym.1
  have split : T = (T ∩ Iio h) ∪ (T ∩ Ioi h) := by
    ext z
    constructor
    · intro zT
      have ne : z ≠ h := fun eq => absent (eq ▸ zT)
      exact ne.lt_or_gt.elim (fun a => Or.inl ⟨zT,a⟩) (fun b => Or.inr ⟨zT,b⟩)
    · rintro (⟨zT,_⟩|⟨zT,_⟩) <;> exact zT
  rw [split,closure_union] at hc
  apply absent
  rcases hc with low | high
  · obtain ⟨u,inside,conv⟩ := mem_closure_iff_seq_limit.mp low
    exact isFlatBlowdownPlane_of_tendsto_lt A unit (fun k => (inside k).2) conv (fun k => (inside k).1) yh ym.2
  · obtain ⟨u,inside,conv⟩ := mem_closure_iff_seq_limit.mp high
    exact isFlatBlowdownPlane_of_tendsto_gt A unit (fun k => (inside k).2) conv (fun k => (inside k).1) yh ym.2

/-- Different normals may be supplied at every scale. Parallelism and
closedness force a true plane through the prescribed spatial point. -/
theorem arbitrarily_near_genuine_affine_flat_planes_force_a_genuine_flat_plane_through_the_same_spatial_point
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
    (p : E3) (near : ∀ ε : ℝ, 0 < ε → ∃ n : E3, ∃ c : ℝ, IsFlatBlowdownPlane A n c ∧ |inner ℝ p n-c| < ε) :
    ∃ m : E3, IsFlatBlowdownPlane A m (inner ℝ p m) := by
  obtain ⟨m,h₀,base,_⟩ := near 1 one_pos
  have closed := the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line
    s finer shrinks A blowup regular hits outside base.1
  refine ⟨m,?_⟩
  change inner ℝ p m ∈ {h : ℝ | IsFlatBlowdownPlane A m h}
  rw [←closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  obtain ⟨n,c,flat,small⟩ := near ε ep
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks finer A
      blowup regular hits outside flat base with eq | eq
  · subst n
    exact ⟨c,flat,by simpa only [Real.dist_eq] using small⟩
  · have signed := flat_plane_neg_normal A flat
    rw [eq,neg_neg] at signed
    rw [eq,inner_neg_right] at small
    exact ⟨-c,signed,by rw [Real.dist_eq]; rwa [show -inner ℝ p m-c= -(inner ℝ p m- -c) by ring,abs_neg] at small⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line
#print axioms TwoAxisHelicoid.Paper.arbitrarily_near_genuine_affine_flat_planes_force_a_genuine_flat_plane_through_the_same_spatial_point
