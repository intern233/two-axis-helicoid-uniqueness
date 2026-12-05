import TwoAxisHelicoid.PaperAFlatLevelNormalToTheCommonPerpendicularForcesAllRawSingularitiesIntoTheCentralPlaneWithUniformPhysicalSeparation
import TwoAxisHelicoid.PaperTheOriginalProjectionOntoThePlaneOfItsTwoActualLinesIsProperWheneverItsThirdAxisConesAreEmpty
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- Relative radial isolation implies literal finiteness of the singularities
in every compact annulus; the origin need not be isolated. -/
theorem uniformly_radially_separated_closed_singularities_are_finite_in_every_compact_annulus
    {S:Set E3}(closed:IsClosed S){δ:ℝ}(dp:0<δ)
    (gap:∀z∈S,z≠0 → ∀w∈S,w≠z → δ*‖z‖≤dist w z)
    {b B:ℝ}(bp:0<b):{z:E3|z∈S ∧ b≤‖z‖ ∧ ‖z‖≤B}.Finite:=by
  let K: Set E3:={z|z∈S ∧ b≤‖z‖ ∧ ‖z‖≤B}
  have ck:IsClosed K:=closed.inter ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have compact:IsCompact K:=(isCompact_closedBall (0:E3) B).of_isClosed_subset ck (fun _ h=>mem_closedBall_zero_iff.mpr h.2.2)
  apply compact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro z hz
  have nn:z≠0:=norm_pos_iff.mp (bp.trans_le hz.2.1)
  have pos:=mul_pos dp (norm_pos_iff.mpr nn)
  refine ⟨ball z (δ*‖z‖),isOpen_ball,?_⟩
  ext w
  constructor
  · rintro ⟨inside,sw⟩
    by_contra ne
    exact (gap z hz.1 nn w sw.1 ne).not_gt (mem_ball.mp inside)
  · rintro rfl
    exact ⟨mem_ball_self pos,hz⟩

/-- In any nonempty positive range of radii there is a complete band of
cylinders, in both unbounded height directions, disjoint from the actual
raw singular set in the common-perpendicular branch. -/
theorem a_third_axis_flat_normal_gives_whole_regular_circular_cylinders_in_every_radial_window
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {c:ℝ}(plane:IsFlatBlowdownPlane A e2 c) {b B:ℝ}(bp:0<b)(interval:b<B):
    ∃r∈Ioo b B,∃η>0,∀z∈S,η≤|‖(⟨z 0,z 2⟩:ℂ)‖-r|:=by
  obtain ⟨cent,δ,dp,gap⟩:=a_third_axis_flat_normal_forces_all_original_blowdown_singularities_to_be_coplanar_and_uniformly_separated
    s horizontal vertical sh finer A blow reg hits outside plane
  let K:Set E3:={z|z∈S ∧ b≤‖z‖ ∧ ‖z‖≤B}
  have fin:K.Finite:=uniformly_radially_separated_closed_singularities_are_finite_in_every_compact_annulus A.closedS dp gap bp
  let T:Set ℝ:=(fun x:E3=>‖x‖) '' K
  have finite:T.Finite:=fin.image _
  obtain ⟨r,rb,off⟩:=(Set.Ioo_infinite interval).exists_notMem_finite finite
  obtain ⟨h,hp,avoid⟩:=Metric.mem_nhds_iff.mp (finite.isClosed.isOpen_compl.mem_nhds off)
  let η:=min h (min (r-b) (B-r))
  have ep:0<η:=lt_min hp (lt_min (sub_pos.mpr rb.1) (sub_pos.mpr rb.2))
  refine ⟨r,rb,η,ep,?_⟩
  intro z sz
  have eq:‖(⟨z 0,z 2⟩:ℂ)‖=‖z‖:=by
    have yy:z 1=0:=by simpa [e2,PiLp.inner_apply,Fin.sum_univ_three] using cent z sz
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_three,yy]
    simp [Real.norm_eq_abs,pow_two]
  rw [eq]
  by_contra! close
  have near:=abs_lt.mp close
  have lo:η≤r-b:=(min_le_right h _).trans (min_le_left _ _)
  have hi:η≤B-r:=(min_le_right h _).trans (min_le_right _ _)
  have zk:z∈K:=⟨sz,by linarith [near.1],by linarith [near.2]⟩
  have inT:‖z‖∈T:=⟨z,zk,rfl⟩
  apply (avoid ?_) inT
  simpa only [mem_ball,Real.dist_eq] using close.trans_le (min_le_left h _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_radially_separated_closed_singularities_are_finite_in_every_compact_annulus
#print axioms TwoAxisHelicoid.Paper.a_third_axis_flat_normal_gives_whole_regular_circular_cylinders_in_every_radial_window
