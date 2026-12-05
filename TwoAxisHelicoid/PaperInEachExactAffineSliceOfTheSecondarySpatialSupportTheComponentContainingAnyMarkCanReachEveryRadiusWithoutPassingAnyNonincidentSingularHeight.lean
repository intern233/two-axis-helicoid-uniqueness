import TwoAxisHelicoid.PaperEveryCommonFilterLimitOfBoundedConnectedOriginalMaterialSetsContainedInAnExactLimitingAffineSliceCanMeetASecondarySingularHeightAndLeaveItOnlyWhenTheSlicePassesThroughThePuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Nearest points are selected on the same ultrafilter. -/
theorem a_material_trace_of_nonempty_closed_images_selects_a_marked_sequence_at_every_one_of_its_points
    {I M E:Type*}[MetricSpace E][ProperSpace E](l:Ultrafilter I)(Z:I→M→E)
    (p:I→M)(closed:∀i,IsClosed (range (Z i))){x:E}(present:x∈materialSetTrace l (fun i=>range (Z i))):
    ∃q:I→M,Tendsto (fun i=>Z i (q i)) (l:Filter I) (𝓝 x) := by
  classical
  have pick(i:I):∃v:M,infDist x (range (Z i))=dist x (Z i v):=by
    obtain ⟨_,⟨v,rfl⟩,eq⟩:=(closed i).exists_infDist_eq_dist ⟨Z i (p i),p i,rfl⟩ x
    exact ⟨v,eq⟩
  choose q eq using pick
  refine ⟨q,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [present (ball x ε) (ball_mem_nhds x ep)] with i marks
  obtain ⟨y,yr,yx⟩:=marks
  rw [dist_comm,←eq]
  exact (infDist_le_dist_of_mem yr).trans_lt (by simpa only [dist_comm x y] using mem_ball.mp yx)

/-- The component is clipped both to the exact physical slice and to the
same open sides of *all* nonincident singular levels as the starting mark.
It is unbounded through that mark and, at every prescribed radius, there is
already a connected continuum from the mark to the sphere inside that ball. -/
theorem the_exact_affine_slice_component_through_each_secondary_support_point_reaches_every_radius_while_preserving_its_position_relative_to_all_nonincident_singular_levels
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀{x:E3},x∈L → ∀{m:E3},‖m‖=1 →
    let G:=fun y:E3=>inner ℝ m y
    let A:={v:E3|v∈L ∧ G v=G x ∧ ∀z∈S,G z≠G x →
      ((H v<H z ↔ H x<H z) ∧ (H z<H v ↔ H z<H x))}
    ∀R>0,∃W:Set E3,IsCompact W ∧ IsConnected W ∧ x∈W ∧ W⊆A∩closedBall x R ∧ ∃y∈W,dist y x=R := by
  intro o b Z L S H here x xl m mu G A R rp
  have cl(i:ℕ):IsClosed (range (Z i)):=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (D.marks.positive i) (tp i)))).isClosed_range
  obtain ⟨q,lim⟩:=a_material_trace_of_nonempty_closed_images_selects_a_marked_sequence_at_every_one_of_its_points D.l Z p cl xl
  obtain ⟨W,cp,con,xw,wb,law,side⟩:=show ∃W:Set E3,IsCompact W ∧ IsConnected W ∧ x∈W ∧ (W∩frontier (closedBall x R)).Nonempty ∧ W⊆L∩closedBall x R∩{y:E3|G y=G x} ∧ ∀z∈S,G z≠G x → (∀y∈W,H y<H z) ∨ (∀y∈W,H y=H z) ∨ (∀y∈W,H z<H y) from ⟨_,every_true_material_mark_in_a_remote_first_merger_zoom_has_in_each_compact_window_a_connected_boundary_reaching_exact_affine_section_wholly_on_one_side_of_each_nonincident_singular_height D nz wh flat normal p q tp tz here lim mu (isCompact_closedBall x R) (closedBall_mem_nhds x rp)⟩
  refine ⟨W,cp,con,xw,?_,?_⟩
  · intro v vw
    refine ⟨⟨(law vw).1.1,(law vw).2,?_⟩,(law vw).1.2⟩
    intro z zs miss
    rcases side z zs miss with below|same|above
    · exact ⟨iff_of_true (below v vw) (below x xw),iff_of_false (below v vw).not_gt (below x xw).not_gt⟩
    · simp only [same v vw,same x xw,iff_self,and_self]
    · exact ⟨iff_of_false (above v vw).not_gt (above x xw).not_gt,iff_of_true (above v vw) (above x xw)⟩
  · obtain ⟨y,yw,yf⟩:=wb
    refine ⟨y,yw,le_antisymm (mem_closedBall.mp (law yw).1.2) ?_⟩
    by_contra! inside
    exact yf.2 (interior_maximal ball_subset_closedBall isOpen_ball (mem_ball.mpr inside))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_exact_affine_slice_component_through_each_secondary_support_point_reaches_every_radius_while_preserving_its_position_relative_to_all_nonincident_singular_levels
