import TwoAxisHelicoid.PaperEveryPrescribedStrictInteriorOriginalMarkNearEitherSecondarySlabFaceExtendsOnTheSameMaterialSheetOverAUniformDiskAlongItsEntireExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- Bounded heights and one exact projected fiber give compactness on the
original ultrafilter, preserving the positive separation from both faces. -/
theorem original_marks_in_one_exact_projected_fiber_and_a_uniform_strict_height_band_have_a_same_filter_strict_interior_limit
    {ι:Type*}(l:Ultrafilter ι)(F:ι→E3){n:E3}(un:‖n‖=1){z:ℂ}{lo hi face a ε:ℝ}(ap:0<a):
    let P:=concentrationPlaneProjection un
    let H:=fun x:E3=>inner ℝ n x
    (∀ᶠ i in (l:Filter ι),P (F i)=z ∧ H (F i)∈Ioo (lo+a) (hi-a) ∧ |H (F i)-face|<ε) →
      ∃x:E3,P x=z ∧ H x∈Ioo lo hi ∧ |H x-face|≤ε ∧ Tendsto F (l:Filter ι) (𝓝 x) := by
  intro P H row
  have bounded:∀ᶠ i in (l:Filter ι),F i∈closedBall (0:E3) (‖z‖+|face|+ε):=by
    filter_upwards [row] with i ⟨proj,_,height⟩
    have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (F i) 0
    change dist (F i) 0≤dist (P (F i)) (P 0)+|H (F i)-H 0| at tri
    have v:H 0=0:=inner_zero_right _
    rw [proj,map_zero,dist_zero_right,v,sub_zero] at tri
    have diff:=abs_add_le (H (F i)-face) face
    rw [sub_add_cancel] at diff
    apply mem_closedBall.mpr
    simp only [dist_zero_right] at tri ⊢
    linarith only [tri,diff,height]
  obtain ⟨x,_,cv⟩:=(isCompact_closedBall (0:E3) (‖z‖+|face|+ε)).ultrafilter_le_nhds' (l.map F) bounded
  have cx:Tendsto F (l:Filter ι) (𝓝 x):=cv
  have hH:Continuous H:=continuous_const.inner continuous_id
  have hHt:=hH.continuousAt.tendsto.comp cx
  have yheight:H x∈Icc (lo+a) (hi-a):=isClosed_Icc.mem_of_tendsto hHt (row.mono fun _ h=>⟨h.2.1.1.le,h.2.1.2.le⟩)
  refine ⟨x,tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp cx) (tendsto_const_nhds.congr' (row.mono fun _ h=>h.1.symm)),?_,?_,cx⟩
  · constructor <;> linarith only [yheight.1,yheight.2,ap]
  · exact le_of_tendsto (hHt.sub_const face |>.abs) (row.mono fun _ h=>h.2.2.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_marks_in_one_exact_projected_fiber_and_a_uniform_strict_height_band_have_a_same_filter_strict_interior_limit
