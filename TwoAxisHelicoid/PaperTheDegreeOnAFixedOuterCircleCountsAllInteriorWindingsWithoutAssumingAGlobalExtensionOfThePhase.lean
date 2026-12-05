import TwoAxisHelicoid.FinitePlaneWinding
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- Degree on a fixed outer circle counts the enclosed indices when the
phase is only given continuously in the punctured closed disk. -/
theorem the_outer_circle_counts_all_material_indices_inside_its_own_closed_disk
    {R:ℝ}(rp:0<R)(S:Finset ℂ)(F:ℂ→OrientationCircle)(d:ℂ→ℤ)
    (inside:∀p∈S,‖p‖<R)(cont:ContinuousOn F (closedBall 0 R \ (S:Set ℂ)))
    (loc:∀p∈S,HasLocalWinding F p (d p)):
    HasOrientationCircleDegree (fun a=>F (R • orientationRay a)) (∑ p∈S,d p):=by
  let P:=fun z:ℂ=>(R/max R ‖z‖) • z
  have pos(z:ℂ):0<max R ‖z‖:=rp.trans_le (le_max_left _ _)
  have pc:Continuous P:=(continuous_const.div (continuous_const.max continuous_norm) (fun z=>(pos z).ne')).smul continuous_id
  have pid(z:ℂ)(h:‖z‖≤R):P z=z:=by simp [P,max_eq_left h,rp.ne']
  have pout(z:ℂ)(h:R≤‖z‖):‖P z‖=R:=by
    rw [show P z=(R/‖z‖) • z by simp [P,max_eq_right h],norm_smul,Real.norm_of_nonneg (div_nonneg rp.le (norm_nonneg _)),div_mul_cancel₀ _ (rp.trans_le h).ne']
  have mp(z:ℂ)(hz:z∉S):P z∈closedBall 0 R \ (S:Set ℂ):=by
    by_cases le:‖z‖≤R
    · rw [pid z le]
      exact ⟨mem_closedBall_zero_iff.mpr le,hz⟩
    · have eq:=pout z (le_of_not_ge le)
      exact ⟨mem_closedBall_zero_iff.mpr eq.le,fun inc=>eq.not_lt (inside _ inc)⟩
  have proof:=winding_sum_of_finite_plane_singularities S (F ∘ P) d (cont.comp pc.continuousOn mp)
    (fun p hp=>(loc p hp).congr (by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (inside p hp)] with z hz
      change F (P z)=F z
      rw [pid z (le_of_lt hz)])) rp inside
  have edge(a:OrientationCircle):P (R • orientationRay a)=R • orientationRay a:=
    pid _ (by simp [Real.norm_of_nonneg rp.le])
  simpa only [Function.comp_apply,edge] using proof

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_outer_circle_counts_all_material_indices_inside_its_own_closed_disk
