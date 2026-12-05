import TwoAxisHelicoid.PaperEveryLateFlatCoreComponentOfAnOriginalUnmarkedSurfaceHasALargeNormalTiltSomewhereInItsTransverseShell
import TwoAxisHelicoid.PaperParallelNormalBlowdownsFlattenBothSignedHeightsThroughoutTheirWholeOriginalCoreComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- At no sequence or nontrivial filter of shrinking scales can all the original normal
lines converge to one fixed line uniformly on every compact set away from the origin.
The surface has no assumed axes, end conformal coordinate or curvature bound. -/
theorem no_shrinking_filter_of_any_original_surface_has_parallel_material_normal_lines_on_all_punctured_compacts
    {ι:Type*}(f:Filter ι)[f.NeBot](s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ι→ℝ)(ap:∀i,0<a i)(sh:Tendsto a f (𝓝 0)){n:E3}(un:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    ¬∀K:Set E3,IsCompact K→(0:E3)∉K→∀η>0,∀ᶠ i in f,∀q:s.carrier,a i • X q∈K→
       ‖N (X q)-n‖<η ∨ ‖N (X q)+n‖<η:=by
  classical
  intro X all
  let core:s.carrier:=Classical.choice s.topologicalType.surjective.nonempty
  obtain ⟨b,bp,wall⟩:=on_every_late_flat_core_scale_of_an_original_unmarked_surface_some_shell_normal_is_not_transverse_to_the_plane s core normal un
  have thin:=parallel_normal_lines_on_punctured_compacts_flatten_the_entire_original_core_component f s core normal a ap sh un all 4 (1/8) (by norm_num)
  let K:Set E3:={x|1/2≤‖x‖ ∧ ‖x‖≤2}
  have ck:IsCompact K:=(isCompact_closedBall (0:E3) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun x hx=>mem_closedBall_zero_iff.mpr hx.2)
  have zero:(0:E3)∉K:=by intro h;have k:=h.1;norm_num at k
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have estimate(v:E3):|inner ℝ n v|≤‖v‖:=by simpa only [un,one_mul] using abs_real_inner_le_norm n v
  obtain ⟨i,⟨small,h⟩,near⟩:=(((sh.eventually_lt_const bp).and thin).and (all K ck zero (1/4) (by norm_num))).exists
  obtain ⟨q,lo,hi,bad⟩:=wall (a i) (ap i) small h
  rcases near q ⟨lo,hi⟩ with pos|neg
  · have e:|inner ℝ n (N (X q)-n)|<1/4:=(estimate _).trans_lt pos
    rw [inner_sub_right,nn] at e
    linarith only [(abs_lt.mp e).1,(abs_le.mp bad).2]
  · have e:|inner ℝ n (N (X q)+n)|<1/4:=(estimate _).trans_lt neg
    rw [inner_add_right,nn] at e
    linarith only [(abs_lt.mp e).2,(abs_le.mp bad).1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_shrinking_filter_of_any_original_surface_has_parallel_material_normal_lines_on_all_punctured_compacts
