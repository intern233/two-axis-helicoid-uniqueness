import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A cone missed sufficiently far out induces the same closed angular
inequality at every point of any actual spatial limit. -/
theorem an_eventual_physical_cone_inequality_passes_to_every_original_blowdown_support_point
    (s : PaperSurface) {a : ℕ → ℝ} (ap : ∀ i, 0 < a i) (sh : Tendsto a atTop (𝓝 0))
    {L : Set E3} (hits : ∀ x ∈ L, ∀ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ q : s.carrier, a i • coordinateToEuclidean (s.position q) ∈ U)
    {v : E3} (unit : ‖v‖ = 1) {k B : ℝ} (kp : 0 ≤ k)
    (outsideCone : ∀ q : s.carrier, B ≤ ‖coordinateToEuclidean (s.position q)‖ →
      inner ℝ (coordinateToEuclidean (s.position q)) v ≤ k*‖coordinateToEuclidean (s.position q)‖) :
    ∀ x ∈ L, inner ℝ x v ≤ k*‖x‖ := by
  let X := coordinateToEuclidean ∘ s.position
  have global (q : s.carrier) : inner ℝ (X q) v - k*‖X q‖ ≤ max B 0 := by
    by_cases far : B ≤ ‖X q‖
    · exact (sub_nonpos.mpr (outsideCone q far)).trans (le_max_right _ _)
    · have h := real_inner_le_norm (X q) v
      rw [unit,mul_one] at h
      exact ((sub_le_self _ (mul_nonneg kp (norm_nonneg _))).trans (h.trans (le_of_not_ge far))).trans (le_max_left _ _)
  intro x hx
  by_contra! pos
  let δ := (inner ℝ x v-k*‖x‖)/2
  have dp : 0 < δ := half_pos (sub_pos.mpr pos)
  have nh : {z:E3 | δ < inner ℝ z v-k*‖z‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const ((continuous_id.inner continuous_const).sub (continuous_const.mul continuous_norm))).mem_nhds
      (show δ < inner ℝ x v-k*‖x‖ by dsimp [δ];linarith)
  have shrink : Tendsto (fun i => a i * max B 0) atTop (𝓝 0) := by simpa using sh.mul_const (max B 0)
  obtain ⟨i,⟨q,qh⟩,tiny⟩ := ((hits x hx _ nh).and (shrink.eventually_lt_const dp)).exists
  change δ < inner ℝ (a i • X q) v-k*‖a i • X q‖ at qh
  rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg (ap i).le] at qh
  have h := mul_le_mul_of_nonneg_left (global q) (ap i).le
  linarith only [qh,tiny,show a i*inner ℝ (X q) v-k*(a i*‖X q‖) ≤ a i*max B 0 by convert h using 1; ring]

/-- Every genuine central plane is quantitatively transverse to a missed
outgoing cone. With its normal oriented toward the omitted direction, all
flat heights, nonzero singular heights, and regular double heights are
nonpositive. No marked straight line is used. -/
theorem an_omitted_physical_cone_orients_all_flat_blowdown_heights_and_keeps_every_singularity_and_double_sheet_on_one_side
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
    (outsideCone : ∀ q : s.carrier, B ≤ ‖coordinateToEuclidean (s.position q)‖ →
      inner ℝ (coordinateToEuclidean (s.position q)) v ≤ k*‖coordinateToEuclidean (s.position q)‖) :
    ∃ n : E3, IsFlatBlowdownPlane A n 0 ∧ 0 < inner ℝ v n ∧ 1-k^2 ≤ (inner ℝ v n)^2 ∧
      (∀ c : ℝ, IsFlatBlowdownPlane A n c → c ≤ 0) ∧
      (∀ x ∈ S, inner ℝ x n ≤ 0) ∧
      ∀ (N : s.carrier → E3), Continuous N → (∀ q, ‖N q‖ = 1) →
        (∀ q w, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) w)) (N q)=0) →
        ∀ x : E3, HasDoubleNormalSheets s N a l S L x → inner ℝ x n ≤ 0 := by
  have cap := an_eventual_physical_cone_inequality_passes_to_every_original_blowdown_support_point s A.positive shrinks hits unit kp outsideCone
  obtain ⟨m,central,_⟩ := every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
    s finer shrinks A blowup regular hits outside
  obtain ⟨n,flat,nn⟩ : ∃ n : E3, IsFlatBlowdownPlane A n 0 ∧ 0 ≤ inner ℝ v n := by
    rcases le_total 0 (inner ℝ v m) with good | bad
    · exact ⟨m,central,good⟩
    · refine ⟨-m,by simpa using flat_plane_neg_normal A central,?_⟩
      rw [inner_neg_right];linarith
  let w := v - inner ℝ v n • n
  have dn : inner ℝ n n = 1 := by simp [flat.1]
  have dv : inner ℝ v v = 1 := by simp [unit]
  have ort : inner ℝ w n = 0 := by unfold w; rw [inner_sub_left,real_inner_smul_left,dn,mul_one,sub_self]
  have vw : inner ℝ w v = 1-(inner ℝ v n)^2 := by
    rw [show w=v-inner ℝ v n • n from rfl,inner_sub_left,real_inner_smul_left,dv,real_inner_comm n v]
    ring
  have ww : ‖w‖^2 = inner ℝ w v := by
    rw [←real_inner_self_eq_norm_sq]
    conv_lhs => rhs; change v-inner ℝ v n • n
    rw [inner_sub_right,real_inner_smul_right,ort,mul_zero,sub_zero]
  have bound := cap w (flat.2.1 ort)
  rw [←ww] at bound
  have wk : ‖w‖ ≤ k := by nlinarith [norm_nonneg w]
  have lower : 1-k^2 ≤ (inner ℝ v n)^2 := by nlinarith [sq_nonneg (k-‖w‖),mul_self_le_mul_self (norm_nonneg _) wk,ww,vw]
  have pos : 0 < inner ℝ v n := by nlinarith [mul_pos (sub_pos.mpr k1) (show 0 < 1+k by linarith)]
  have nolevel (c : ℝ) (plane : IsFlatBlowdownPlane A n c) : c ≤ 0 := by
    by_contra! cp
    let t := c/inner ℝ v n
    have tp : 0 < t := div_pos cp pos
    have hit : inner ℝ (t • v) n = c := by rw [real_inner_smul_left,div_mul_cancel₀ c pos.ne']
    have bound := cap _ (plane.2.1 hit)
    rw [real_inner_smul_left,dv,norm_smul,Real.norm_of_nonneg tp.le,unit,mul_one] at bound
    nlinarith [mul_pos tp (sub_pos.mpr k1)]
  refine ⟨n,flat,pos,lower,nolevel,?_,?_⟩
  · intro x hs
    by_cases x0 : x = 0
    · simp [x0]
    · exact nolevel _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
        s finer shrinks A blowup regular hits outside A.closedL flat x hs x0)
  · intro N cN uN perp x ds
    exact nolevel _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
      s finer shrinks A blowup regular hits outside cN uN perp flat ds)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_eventual_physical_cone_inequality_passes_to_every_original_blowdown_support_point
#print axioms TwoAxisHelicoid.Paper.an_omitted_physical_cone_orients_all_flat_blowdown_heights_and_keeps_every_singularity_and_double_sheet_on_one_side
