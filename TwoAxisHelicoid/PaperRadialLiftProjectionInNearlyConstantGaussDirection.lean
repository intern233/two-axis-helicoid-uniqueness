import TwoAxisHelicoid.MinimalCurvatureProjectionSection
import TwoAxisHelicoid.PaperPreconnectedNormalSignChoice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace unitInterval
theorem continuous_nearby_gauss_lines_have_small_oriented_diameter
    {M:Type*}[TopologicalSpace M][PreconnectedSpace M]{V:M→E3}(ct:Continuous V)
    {n:E3}(unit:‖n‖=1){r:ℝ}(bound:r≤1)
    (close:∀x,‖V x-n‖<r ∨ ‖V x+n‖<r)(p q:M):‖V q-V p‖<2*r:=by
  have side (m:E3)(un:‖m‖=1)(all:∀x,‖V x-m‖<r ∨ ‖V x+m‖<r)(near:‖V p-m‖<r):‖V q-V p‖<2*r:=by
    have init:dist (V p) m<r:=by simpa only [dist_eq_norm] using near
    have qp:=preconnected_oriented_normal_choice isPreconnected_univ ct un bound
      (fun x _=>min_lt_iff.mpr (all x)) (mem_univ p) init q (mem_univ q)
    rw [←dist_eq_norm]
    exact (dist_triangle (V q) m (V p)).trans_lt (by rw [dist_comm m];linarith only [qp,init])
  rcases close p with yes|no
  · exact side n unit close yes
  · apply side (-n) (by rw [norm_neg,unit]) (fun x=>by simpa only [sub_neg_eq_add,←sub_eq_add_neg] using (close x).symm)
    simpa only [sub_neg_eq_add] using no

theorem radial_lift_displacement_projects_exactly {Z:ℝ→E3}{V:ℝ→E3}{m u:E3}(unit:‖m‖=1)
    (tangent:inner ℝ u m=0)(der:∀t∈Icc (0:ℝ) 1,HasDerivAt Z (normalPlaneLift m (V t) u) t)
    (turn:∀t∈Icc (0:ℝ) 1,‖V t-m‖≤1/4):
    fixedNormalProjection m (Z 1-Z 0)=u:=by
  let P:=fixedNormalProjection m
  have projected(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (P ∘ Z) u t:=by
    have hd:=P.hasFDerivAt.comp_hasDerivAt t (der t ht)
    have value:P (normalPlaneLift m (V t) u)=u:=by
      rw [fixedNormalProjection_apply]
      exact normalPlaneLift_projects_to_reference unit tangent (unit_normal_close_implies_lift_cutoff unit (turn t ht))
    rwa [value] at hd
  let h:=fun t:ℝ=>P (Z t)-t • u
  have zero(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt h 0 t:=by
    simpa only [h,Function.comp_def,id_eq,one_smul,sub_self] using
      (projected t ht).fun_sub ((hasDerivAt_id t).smul_const u)
  have constant:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht=>(zero t ht).hasDerivWithinAt)
    (C:=0) (fun _ _=>by simp) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [h,one_smul,zero_smul,sub_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at constant
  rw [map_sub]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp constant).trans (add_comm _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_nearby_gauss_lines_have_small_oriented_diameter
#print axioms TwoAxisHelicoid.Paper.radial_lift_displacement_projects_exactly
