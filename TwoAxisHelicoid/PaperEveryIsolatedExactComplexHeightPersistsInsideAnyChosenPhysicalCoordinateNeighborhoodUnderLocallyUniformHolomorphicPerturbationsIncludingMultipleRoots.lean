import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Module.FiniteDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
/-- A strict minimum of the complex modulus against its boundary forces a genuine zero, including for a multiple limiting zero. -/
theorem a_holomorphic_function_whose_modulus_at_the_center_is_strictly_below_every_boundary_modulus_has_a_zero_in_the_closed_disk
    (G:ℂ→ℂ)(p:ℂ){r a:ℝ}(rp:0<r)(ap:0<a)
    (an:AnalyticOnNhd ℂ G (closedBall p r))(mid:‖G p‖ < a)
    (edge:∀z∈sphere p r,a≤‖G z‖):∃z∈closedBall p r,G z=0:=by
  by_contra! no
  have nz:=no p (mem_closedBall_self rp.le)
  let f(z:ℂ):ℂ:=(G z)⁻¹
  have df:DifferentiableOn ℂ f (closedBall p r):=fun z hz=>((an z hz).differentiableAt.inv (no z hz)).differentiableWithinAt
  have bd:‖f p‖ ≤ a⁻¹:=by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (df.diffContOnCl_ball subset_rfl) _ (subset_closure (mem_ball_self rp))
    intro z hz
    exact (norm_inv _).le.trans (inv_anti₀ ap (edge z (frontier_ball_subset_sphere hz)))
  rw [show ‖f p‖=‖G p‖⁻¹ from norm_inv _] at bd
  exact (one_div_lt_one_div_of_lt (norm_pos_iff.mpr nz) mid).not_ge (by simpa only [one_div] using bd)
/-- The parameter is arbitrary. Uniform convergence is only needed on compact disks in the given open set. -/
theorem every_actual_isolated_complex_height_survives_joint_locally_uniform_holomorphic_perturbations_in_each_of_its_original_neighborhoods
    {ι:Type*}(L:Filter ι)(U:Set ℂ)(op:IsOpen U)(p:ℂ)(hp:p∈U)(F:ℂ→ℂ)(y:ℂ)(fy:F p=y)
    (an:AnalyticOnNhd ℂ F U)(isol:∀ᶠ z in 𝓝[≠] p,F z≠y)
    (f:ι→ℂ→ℂ)(hf:∀ᶠ i in L,AnalyticOnNhd ℂ (f i) U)
    (converge:∀K:Set ℂ,IsCompact K → K⊆U → ∀ε>0,∀ᶠ i in L,∀z∈K,‖f i z-F z‖<ε)
    {V:Set ℂ}(nh:V∈𝓝 p):∀ᶠ i in L,∃z∈V∩U,f i z=y:=by
  obtain ⟨d,dp,off⟩:=Metric.mem_nhdsWithin_iff.mp isol
  obtain ⟨r,rp,sub⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (inter_mem nh (op.mem_nhds hp)) (ball_mem_nhds p dp))
  have inc:closedBall p r⊆U:=fun z hz=>(sub hz).1.2
  have none(z:ℂ)(hz:z∈sphere p r):F z≠y:=off ⟨(sub (sphere_subset_closedBall hz)).2,ne_of_mem_sphere hz rp.ne'⟩
  have non:(sphere p r).Nonempty:=by
    exact ⟨p+(r:ℂ),by simp [mem_sphere_iff_norm,abs_of_pos rp]⟩
  obtain ⟨q,hq,minq⟩:=(isCompact_sphere p r).exists_isMinOn non ((an.continuousOn.sub continuousOn_const).norm.mono (sphere_subset_closedBall.trans inc))
  let a:=‖F q-y‖
  have ap:0<a:=norm_pos_iff.mpr (sub_ne_zero.mpr (none q hq))
  have bound(z:ℂ)(hz:z∈sphere p r):a≤‖F z-y‖:=minq hz
  filter_upwards [hf,converge (closedBall p r) (isCompact_closedBall _ _) inc (a/3) (by positivity)] with i hol close
  have atp:=close p (mem_closedBall_self rp.le)
  rw [fy] at atp
  obtain ⟨z,hz,eq⟩:=a_holomorphic_function_whose_modulus_at_the_center_is_strictly_below_every_boundary_modulus_has_a_zero_in_the_closed_disk (fun z=>f i z-y) p rp (half_pos ap) (fun z hz=>(hol z (inc hz)).sub analyticAt_const) (by linarith only [atp,ap]) (by
    intro w hw
    have tri:=dist_triangle (F w) (f i w) y
    rw [dist_comm (F w) (f i w)] at tri
    simp only [dist_eq_norm] at tri
    have e:=close w (sphere_subset_closedBall hw)
    have low:=bound w hw
    linarith only [tri,e,low,ap])
  exact ⟨z,(sub hz).1,sub_eq_zero.mp eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_isolated_complex_height_survives_joint_locally_uniform_holomorphic_perturbations_in_each_of_its_original_neighborhoods
