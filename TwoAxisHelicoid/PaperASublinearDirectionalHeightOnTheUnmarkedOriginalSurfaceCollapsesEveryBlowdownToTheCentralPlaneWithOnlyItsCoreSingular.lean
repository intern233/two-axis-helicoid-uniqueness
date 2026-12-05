import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusContainsAGenuineAffinePlane
import TwoAxisHelicoid.PaperEveryNonzeroOriginalCurvatureSingularityHasQuantitativePhysicalMaterialOnBothSidesOfEveryPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem a_sublinear_scalar_height_converges_uniformly_to_zero_in_every_bounded_rescaled_region
    {T : Type*} (X : T → E3) {m : E3} (unit : ‖m‖ = 1)
    (small : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ q : T, B ≤ ‖X q‖ → |inner ℝ (X q) m| ≤ ε*‖X q‖)
    {a : ℕ → ℝ} (ap : ∀ i, 0 < a i) (sh : Tendsto a atTop (𝓝 0))
    {R ε : ℝ} (rp : 0 < R) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ q : T, ‖a i • X q‖ ≤ R → |inner ℝ (a i • X q) m| < ε := by
  obtain ⟨B,bound⟩ := small (ε/(2*R)) (by positivity)
  have shB : Tendsto (fun i => a i * B) atTop (𝓝 0) := by simpa using sh.mul_const B
  filter_upwards [shB.eventually_lt_const ep] with i near
  intro q qr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ap i)] at qr
  rw [real_inner_smul_left,abs_mul,abs_of_pos (ap i)]
  by_cases far : B ≤ ‖X q‖
  · calc
      _ ≤ a i * (ε/(2*R)*‖X q‖) := mul_le_mul_of_nonneg_left (bound q far) (ap i).le
      _ = ε/(2*R)*(a i*‖X q‖) := by ring
      _ ≤ ε/(2*R)*R := mul_le_mul_of_nonneg_left qr (by positivity)
      _ < ε := by field_simp; nlinarith
  · have cs := abs_real_inner_le_norm (X q) m
    rw [unit,mul_one] at cs
    exact (mul_le_mul_of_nonneg_left cs (ap i).le).trans_lt ((mul_lt_mul_of_pos_left (lt_of_not_ge far) (ap i)).trans near)

/-- Sublinear height on an arbitrary raw surface forces both the entire
geometric blowdown and the true singular locus into their stated sets. -/
theorem sublinear_original_height_forces_every_actual_blowdown_to_be_exactly_its_central_plane_with_no_nonzero_singularities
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
    {m : E3} (unit : ‖m‖ = 1)
    (small : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ q : s.carrier, B ≤ ‖coordinateToEuclidean (s.position q)‖ →
      |inner ℝ (coordinateToEuclidean (s.position q)) m| ≤ ε*‖coordinateToEuclidean (s.position q)‖) :
    S ⊆ {(0:E3)} ∧ IsFlatBlowdownPlane A m 0 ∧ L = {x:E3 | inner ℝ x m=0} := by
  let X := coordinateToEuclidean ∘ s.position
  have local_zero (x : E3)
      (hit : ∀ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ q : s.carrier, a i • X q ∈ U) : inner ℝ x m = 0 := by
    by_contra nonzero
    let δ := |inner ℝ x m|/2
    have dp : 0 < δ := half_pos (abs_pos.mpr nonzero)
    have nh : {y:E3 | δ < |inner ℝ y m|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const).abs).mem_nhds (by dsimp [δ];linarith [abs_pos.mpr nonzero])
    have inball : x ∈ ball (0:E3) (‖x‖+1) := by simp
    obtain ⟨i,⟨q,hq⟩,bound⟩ := ((hit _ (inter_mem nh (Metric.isOpen_ball.mem_nhds inball))).and
      (a_sublinear_scalar_height_converges_uniformly_to_zero_in_every_bounded_rescaled_region X unit small A.positive shrinks
        (show 0 < ‖x‖+1 by positivity) dp)).exists
    exact hq.1.not_gt (bound q (mem_ball_zero_iff.mp hq.2).le)
  have zero : L ⊆ {x:E3 | inner ℝ x m=0} := fun x hx => local_zero x (hits x hx)
  have iso : S ⊆ {(0:E3)} := by
    intro x hx
    by_contra nz
    have xz := local_zero x (fun U hu => (blowup x hx U hu 0).mono fun _ ⟨q,qh,_⟩ => ⟨q,qh⟩)
    obtain ⟨η,hη,side⟩ := every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side
      s A.positive shrinks nz (blowup x hx) m unit (R:=1) one_pos
    obtain ⟨i,⟨q,inside,above⟩,bound⟩ := (side.and
      (a_sublinear_scalar_height_converges_uniformly_to_zero_in_every_bounded_rescaled_region X unit small A.positive shrinks
        (show 0 < ‖x‖+1 by positivity) hη)).exists
    rw [inner_sub_left,xz,sub_zero] at above
    have low := above.trans (le_abs_self _)
    exact low.not_gt (bound q (by
      have h : dist (a i • X q) x < 1 := mem_ball.mp inside
      have tri := dist_triangle (a i • X q) x 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [h,tri]))
  obtain ⟨_,_,x,_,reg,_,_⟩ := every_actual_blowdown_of_every_unmarked_original_embedded_minimal_punctured_torus_contains_a_genuine_affine_plane
    s finer shrinks A blowup regular hits outside
  have flat := an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane
    s finer A blowup regular hits outside reg unit (fun y hy => zero (A.leaf_subset_regular reg hy).1)
    ((countable_singleton (0:E3)).mono (inter_subset_left.trans iso))
  exact ⟨iso,flat,Subset.antisymm zero flat.2.1⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_sublinear_scalar_height_converges_uniformly_to_zero_in_every_bounded_rescaled_region
#print axioms TwoAxisHelicoid.Paper.sublinear_original_height_forces_every_actual_blowdown_to_be_exactly_its_central_plane_with_no_nonzero_singularities
