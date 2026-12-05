import TwoAxisHelicoid.PaperTrueMaterialPathsAvoidingTheProjectedCircleCannotEscapeItsEntireOriginalSchoenfliesFilling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- At a transverse point of a Jordan rim, the whole inward side of the local projection chart belongs to the filling. Only weak confinement of the filling is used. -/
theorem the_whole_inward_side_near_a_transverse_rim_point_belongs_to_the_genuine_open_jordan_disk
    {M:Type*}[TopologicalSpace M][T2Space M](F:ℂ→M)(emb:IsOpenEmbedding F)
    (P:M→ℂ){c:ℂ}{R:ℝ}(rp:0<R)
    (edge:∀z∈sphere (0:ℂ) 1,P (F z)∈sphere c R)
    (inside:∀z∈closedBall (0:ℂ) 1,P (F z)∈closedBall c R)
    {y:M}(rim:y∈F '' sphere (0:ℂ) 1)(e:OpenPartialHomeomorph M ℂ)
    (ys:y∈e.source)(agree:EqOn P e e.source):
    ∃U∈𝓝 y,∀z∈U,P z∈ball c R→z∈F '' ball (0:ℂ) 1:=by
  let I:=F '' ball (0:ℂ) 1
  have io:IsOpen I:=emb.isOpenMap _ isOpen_ball
  have nearI:y∈closure I:=by
    apply image_closure_subset_closure_image emb.continuous
    obtain ⟨z,hz,rfl⟩:=rim
    exact ⟨z,by rw [closure_ball (0:ℂ) one_ne_zero];exact sphere_subset_closedBall hz,rfl⟩
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source ys))
  let U:=e.source∩e ⁻¹' ball (e y) δ
  have uo:IsOpen U:=e.isOpen_inter_preimage isOpen_ball
  have yu:y∈U:=⟨ys,mem_ball_self dp⟩
  let V:=ball (e y) δ ∩ ball c R
  have vc:IsPreconnected V:=((convex_ball (e y) δ).inter (convex_ball c R)).isPreconnected
  have target:V⊆e.target:=fun _ h=>small h.1
  let W:=e.symm '' V
  have wc:IsPreconnected W:=vc.image _ (e.continuousOn_symm.mono target)
  have comp:W⊆I:=by
    apply a_connected_material_set_avoiding_a_true_round_rim_stays_in_its_original_filling F emb W wc
    · obtain ⟨a,aU,aI⟩:=mem_closure_iff.mp nearI U uo yu
      let O:=e '' (U∩I)
      have oo:IsOpen O:=e.isOpen_image_of_subset_source (uo.inter io) (fun _ h=>h.1.1)
      have incl:O⊆closedBall c R:=by
        rintro _ ⟨v,⟨vU,⟨z,zh,eq⟩⟩,rfl⟩
        rw [←agree vU.1,←eq]
        exact inside _ (ball_subset_closedBall zh)
      have ic:O⊆ball c R:=by
        rw [←interior_closedBall c rp.ne']
        exact interior_maximal incl oo
      have one:e a∈O:=⟨a,⟨aU,aI⟩,rfl⟩
      exact ⟨a,⟨e a,⟨aU.2,ic one⟩,e.left_inv aU.1⟩,aI⟩
    · apply Set.disjoint_left.mpr
      rintro a ⟨z,zV,rfl⟩ ⟨v,vr,eq⟩
      have same:P (F v)=z:=(congrArg P eq).trans ((agree (e.map_target (target zV))).trans (e.right_inv (target zV)))
      exact (mem_ball.mp zV.2).ne (same ▸ mem_sphere.mp (edge v vr))
  refine ⟨U,uo.mem_nhds yu,?_⟩
  intro z zU zB
  exact comp ⟨e z,⟨zU.2,(agree zU.1) ▸ zB⟩,e.left_inv zU.1⟩
/-- No member of the connected set is assumed inside the parameter disk. Contact of its closure with one transverse rim point, approached from strictly smaller projected radius, puts every member in the open disk. -/
theorem a_connected_set_strictly_inside_the_projected_cylinder_and_accumulating_at_a_transverse_rim_point_lies_in_the_true_jordan_filling
    {M:Type*}[TopologicalSpace M][T2Space M](F:ℂ→M)(emb:IsOpenEmbedding F)
    (P:M→ℂ){c:ℂ}{R:ℝ}(rp:0<R)
    (edge:∀z∈sphere (0:ℂ) 1,P (F z)∈sphere c R)
    (inside:∀z∈closedBall (0:ℂ) 1,P (F z)∈closedBall c R)
    {y:M}(rim:y∈F '' sphere (0:ℂ) 1)(e:OpenPartialHomeomorph M ℂ)
    (ys:y∈e.source)(agree:EqOn P e e.source)
    {T:Set M}(connected:IsPreconnected T)(limit:y∈closure T)(inward:∀z∈T,P z∈ball c R):
    T⊆F '' ball (0:ℂ) 1:=by
  obtain ⟨U,near,side⟩:=the_whole_inward_side_near_a_transverse_rim_point_belongs_to_the_genuine_open_jordan_disk F emb P rp edge inside rim e ys agree
  apply a_connected_material_set_avoiding_a_true_round_rim_stays_in_its_original_filling F emb T connected
  · obtain ⟨a,ua,ta⟩:=mem_closure_iff_nhds.mp limit U near
    exact ⟨a,ta,side a ua (inward a ta)⟩
  · apply Set.disjoint_left.mpr
    rintro _ t ⟨z,hz,rfl⟩
    exact (mem_ball.mp (inward _ t)).ne (mem_sphere.mp (edge z hz))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_inward_side_near_a_transverse_rim_point_belongs_to_the_genuine_open_jordan_disk
#print axioms TwoAxisHelicoid.Paper.a_connected_set_strictly_inside_the_projected_cylinder_and_accumulating_at_a_transverse_rim_point_lies_in_the_true_jordan_filling
