import TwoAxisHelicoid.PaperInEverySingularityFreeSignedHalfspaceOfAGenuineUnmarkedBlowdownEachNonflatPositiveLeafStaysStrictlyPositiveAndMeetsEveryHigherPlane
import TwoAxisHelicoid.PaperAnyNonflatLeafUnboundedAboveOfAnUnmarkedOriginalBlowdownLiesAboveAGreatestGenuineFlatPlaneAndHasRegularContactsAtDenseFiniteConjugateValues
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The highest face of any nonflat material on a regular side above a
positive flat plane is itself regular everywhere. Even the full Euclidean
closure of the leaf misses the complete singular set. -/
theorem any_nonflat_leaf_above_a_positive_flat_face_on_a_singularity_free_side_has_an_entirely_regular_highest_plane_and_only_regular_finite_cluster_points
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(central:IsFlatBlowdownPlane A m 0)(below:∀w∈S,inner ℝ w m≤0)
    {b:ℝ}(bp:0<b)(face:IsFlatBlowdownPlane A m b)
    {x:E3}(xl:x∈L)(xp:b< inner ℝ x m)(gap:¬IsFlatBlowdownPlane A m (inner ℝ x m)):
    ∃c:ℝ,b≤c ∧ c< inner ℝ x m ∧ IsFlatBlowdownPlane A m c ∧
      (∀d:ℝ,IsFlatBlowdownPlane A m d→d≤c) ∧
      (∀z:E3,inner ℝ z m=c→z∈L\S) ∧ (∀z∈A.leaf x,c< inner ℝ z m) ∧
      closure (A.leaf x)⊆L\S:=by
  let H:=fun z:E3=>inner ℝ z m
  have cont:Continuous H:=continuous_id.inner continuous_const
  have xr:x∈L\S:=⟨xl,fun xs=>(bp.trans xp).not_ge (below x xs)⟩
  obtain ⟨_,meets⟩:=on_a_singularity_free_side_each_nonflat_leaf_stays_above_the_central_plane_and_attains_every_higher_height s fine sh A blow reg hits off central below xl (bp.trans xp) gap
  have unb(T:ℝ):∃z∈A.leaf x,T< inner ℝ z m:=by
    obtain ⟨z,zl,e⟩:=meets (max (H x) T+1) (by linarith [le_max_left (H x) T])
    exact ⟨z,zl,e ▸ (by linarith [le_max_right (H x) T])⟩
  obtain ⟨c,_,cx,flat,top,above,_⟩:=any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane s fine sh A blow reg hits off central xr gap unb
  have bc:=top b face
  have cp:=bp.trans_le bc
  have cl:closure (A.leaf x)⊆{z:E3|c≤H z}:=closure_minimal (fun z hz=>(above z hz).le) (isClosed_le continuous_const cont)
  have closedL:IsClosed L:=by
    rw [←isOpen_compl_iff,Metric.isOpen_iff]
    intro w hw
    obtain ⟨V,vn,avoid⟩:=off w hw
    obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp vn
    refine ⟨r,rp,?_⟩
    intro y yb yl
    obtain ⟨i,⟨⟨q,hit⟩,all⟩⟩:=((hits y yl _ (isOpen_ball.mem_nhds yb)).and avoid).exists
    exact all q (inside hit)
  refine ⟨c,bc,cx,flat,top,fun z eq=>⟨flat.2.1 eq,fun zs=>cp.not_ge (eq ▸ below z zs)⟩,above,?_⟩
  intro z hz
  exact ⟨(closure_minimal (fun w hw=>(A.leaf_subset_regular xr hw).1) closedL) hz,fun zs=>(cp.trans_le (cl hz)).not_ge (below z zs)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nonflat_leaf_above_a_positive_flat_face_on_a_singularity_free_side_has_an_entirely_regular_highest_plane_and_only_regular_finite_cluster_points
