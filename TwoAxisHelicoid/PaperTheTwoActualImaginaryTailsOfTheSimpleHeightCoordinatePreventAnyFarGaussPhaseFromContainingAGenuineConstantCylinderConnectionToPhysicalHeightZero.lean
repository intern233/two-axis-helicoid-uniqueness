import TwoAxisHelicoid.PaperEveryRemoteGenuineStrictGaussPhaseInASimpleHeightCoordinateWithConstantFiniteBoundaryMustEnterEveryPrescribedFarPhysicalEquatorialCone
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
noncomputable section

theorem a_preconnected_trace_meeting_an_open_phase_and_missing_its_frontier_lies_wholly_in_the_phase
    {α : Type*} [TopologicalSpace α] {U K : Set α} (op : IsOpen U) (conn : IsPreconnected K)
    (meet : (K∩U).Nonempty) (miss : ∀z∈K,z∉frontier U) : K⊆U := by
  apply conn.subset_left_of_subset_union op isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hu out=>out (subset_closure hu))) _ meet
  intro q hq
  by_cases qu : q∈U
  · exact Or.inl qu
  · exact Or.inr (fun cl=>miss q hq ⟨cl,fun hi=>qu (interior_subset hi)⟩)

/-- Any connected trace in a far exterior height region that reaches the
zero physical height ray can then be continued down that same ray to the inner
circle, provided neither the trace nor the ray meets the boundary level. -/
theorem the_two_actual_imaginary_height_tails_exclude_every_far_open_phase_reached_by_a_true_constant_cylinder_connection_to_height_zero
    {U : Set ℂ} (op : IsOpen U) {R : ℝ} (rp : 0<R)
    (far : ∀z∈U,R<‖z‖) (off : ∀z:ℂ, R≤‖z‖→z.re=0→z∉frontier U)
    {K : Set ℂ} (conn : IsPreconnected K) (meet : (K∩U).Nonempty)
    (miss : ∀z∈K,z∉frontier U) {w : ℂ} (wk : w∈K) (zero : w.re=0) : False := by
  have wu := a_preconnected_trace_meeting_an_open_phase_and_missing_its_frontier_lies_wholly_in_the_phase op conn meet miss wk
  have large := far w wu
  have wp : 0<‖w‖ := rp.trans large
  let a:=R/‖w‖
  have ap : 0<a := div_pos rp wp
  have ao : a≤1 := (div_le_one wp).mpr large.le
  let f : ℝ→ℂ := fun t=>t • w
  have fc : Continuous f := continuous_id.smul continuous_const
  have normF (t : ℝ) (tp : 0≤t) : ‖f t‖=t*‖w‖ := by simp [f,Real.norm_of_nonneg tp]
  have na : a*‖w‖=R := div_mul_cancel₀ _ wp.ne'
  have fh : ∀z∈f '' Icc a 1,z∉frontier U := by
    rintro _ ⟨t,ht,rfl⟩
    apply off _
    · rw [normF t (ap.le.trans ht.1),←na]; exact mul_le_mul_of_nonneg_right ht.1 wp.le
    · simp [f,zero]
  have fin : f '' Icc a 1⊆U := a_preconnected_trace_meeting_an_open_phase_and_missing_its_frontier_lies_wholly_in_the_phase
    op (isPreconnected_Icc.image f fc.continuousOn) ⟨w,⟨1,⟨ao,le_rfl⟩,by simp [f]⟩,wu⟩ fh
  have bad := far _ (fin (mem_image_of_mem f (left_mem_Icc.mpr ao)))
  rwa [normF a ap.le,na,lt_self_iff_false] at bad
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_preconnected_trace_meeting_an_open_phase_and_missing_its_frontier_lies_wholly_in_the_phase
#print axioms TwoAxisHelicoid.Paper.the_two_actual_imaginary_height_tails_exclude_every_far_open_phase_reached_by_a_true_constant_cylinder_connection_to_height_zero
