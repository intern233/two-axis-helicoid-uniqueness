import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Curvature doubling at the square root of the starting curvature gives growing
control in the new core's own units while spending vanishing actual physical length.
The input marks, the new cores and the estimates use the same indices and filter. -/
theorem any_diverging_sequence_of_original_curvature_marks_has_cores_with_growing_own_scale_intrinsic_control_within_vanishing_true_physical_path_length_on_the_same_filter
    {I M:Type*}[TopologicalSpace M]{l:Filter I}(X:I→M→E3)(proper:∀i,IsProperMap (X i))
    (κ:I→M→ℝ)(cont:∀i,Continuous (κ i))(p:I→M)(high:Tendsto (fun i=>κ i (p i)) l atTop):
    ∃(q:I→M)(c e:I→ℝ),(∀i,0<c i) ∧ Tendsto c l atTop ∧ Tendsto e l (𝓝 0) ∧
      (∀ᶠ i in l,κ i (q i)=c i ∧ κ i (p i)≤c i ∧ HasShortPhysicalPath (X i) (p i) (q i) (e i)) ∧
      ∀K>0,∀ᶠ i in l,∀w:M,HasShortPhysicalPath (X i) (q i) w (K/c i)→κ i w≤2*c i:=by
  classical
  let h:=fun i=>Real.sqrt (κ i (p i))
  let e:=fun i=>2/h i
  have grow:Tendsto h l atTop:=Real.tendsto_sqrt_atTop.comp high
  have zero:Tendsto e l (𝓝 0):=tendsto_const_nhds.div_atTop grow
  let P:=fun i (q:M)=>κ i (p i)≤κ i q ∧ HasShortPhysicalPath (X i) (p i) q (e i) ∧
    ∀w:M,HasShortPhysicalPath (X i) q w (h i/κ i q)→κ i w≤2*κ i q
  have each:∀ᶠ i in l,∃q:M,P i q:=by
    filter_upwards [high.eventually_gt_atTop 0] with i kp
    have hp:0<h i:=Real.sqrt_pos.mpr kp
    obtain ⟨q,inc,short,cap⟩:=curvature_doubling_in_arbitrary_intrinsic_physical_units (X i) (proper i) (κ i) (cont i) (p i) hp kp
    have eq:2*h i/κ i (p i)=e i:=by
      change 2*h i/κ i (p i)=2/h i
      apply (div_eq_div_iff kp.ne' hp.ne').mpr
      nlinarith only [Real.sq_sqrt kp.le,(show h i=Real.sqrt (κ i (p i)) from rfl)]
    exact ⟨q,inc,eq ▸ short,cap⟩
  let q:=fun i=>if ex:∃w:M,P i w then ex.choose else p i
  let c:=fun i=>max 1 (κ i (q i))
  have pos(i:I):0<c i:=zero_lt_one.trans_le (le_max_left _ _)
  have info:∀ᶠ i in l,P i (q i):=each.mono fun i ex=>by simpa only [q,dite_eq_left ex] using ex.choose_spec
  have same:∀ᶠ i in l,c i=κ i (q i):=(info.and (high.eventually_ge_atTop 1)).mono fun i all=>max_eq_right (all.2.trans all.1.1)
  have ge:∀ᶠ i in l,κ i (p i)≤c i:=info.mono fun i hi=>hi.1.trans (le_max_right _ _)
  refine ⟨q,c,e,pos,tendsto_atTop_mono' l ge high,zero,((same.and ge).and info).mono (fun _ h=>⟨h.1.1.symm,h.1.2,h.2.2.1⟩),?_⟩
  intro K _
  filter_upwards [info,same,grow.eventually_ge_atTop K] with i ok eq big w path
  have stronger:=path.mono ((div_le_div_iff_of_pos_right (pos i)).mpr big)
  rw [eq] at stronger ⊢
  exact ok.2.2 w stronger
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_diverging_sequence_of_original_curvature_marks_has_cores_with_growing_own_scale_intrinsic_control_within_vanishing_true_physical_path_length_on_the_same_filter

