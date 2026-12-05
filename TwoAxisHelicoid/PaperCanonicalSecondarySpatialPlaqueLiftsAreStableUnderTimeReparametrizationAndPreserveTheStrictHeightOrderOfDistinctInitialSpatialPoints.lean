import TwoAxisHelicoid.PaperAnyTwoSpatialPathsFollowingActualCommonFilterLimitDiskGermsWithLocallyInjectiveProjectionAndStartingAtTheSamePointAgreeEverywhere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology unitInterval
theorem FollowsActualProjectedLimitDiskGerms.comp_time
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{P:E3→ℂ}{F:I→E3}
    (h:FollowsActualProjectedLimitDiskGerms s p b l P F)(j:I→I)(cj:Continuous j):
    FollowsActualProjectedLimitDiskGerms s p b l P (F ∘ j) := by
  intro u
  obtain ⟨Q,center,inc,rad⟩:=h (j u)
  refine ⟨Q,center,?_,rad⟩
  rw [←Filter.map_map]
  exact (Filter.map_mono (cj.tendsto u)).trans inc

theorem genuine_spatial_plaque_lifts_over_the_same_projected_path_preserve_strict_height_order_from_any_one_time_to_every_time
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i){n:E3}(un:‖n‖=1)
    {F G:I→E3}(cf:Continuous F)(cg:Continuous G):
    let P:=concentrationPlaneProjection un
    let H:=fun y:E3=>inner ℝ n y
    FollowsActualProjectedLimitDiskGerms s p b l P F → FollowsActualProjectedLimitDiskGerms s p b l P G →
      (∀u,P (F u)=P (G u)) → ∀{a:I},H (F a)<H (G a) → ∀u,H (F u)<H (G u) := by
  intro P H goodF goodG proj a atA
  have ch:Continuous H:=continuous_const.inner continuous_id
  have ne(u:I):H (F u)≠H (G u):=by
    intro eq
    have spatial:=plane_projection_and_height_separate_points un (proj u) (by rw [real_inner_comm n (F u),real_inner_comm n (G u)];exact eq)
    have all:=two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value bp cf cg goodF goodG proj spatial
    exact atA.ne (congrArg H (congrFun all a))
  let A:Set I:={u|H (F u)<H (G u)}
  have op:IsOpen A:=isOpen_lt (ch.comp cf) (ch.comp cg)
  have cl:IsClosed A:=by
    have eq:A={u|H (F u)≤H (G u)}:=ext fun u=>lt_iff_le_and_ne.trans (and_iff_left (ne u))
    rw [eq];exact isClosed_le (ch.comp cf) (ch.comp cg)
  have all:A=univ:=IsClopen.eq_univ ⟨cl,op⟩ ⟨a,atA⟩
  exact fun u=>show u∈A from all.symm ▸ mem_univ u
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FollowsActualProjectedLimitDiskGerms.comp_time
#print axioms TwoAxisHelicoid.Paper.genuine_spatial_plaque_lifts_over_the_same_projected_path_preserve_strict_height_order_from_any_one_time_to_every_time
