import TwoAxisHelicoid.EmbeddedPlaneCircleWinding
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric Function
open scoped Topology

/-- A continuous filling with the identity parametrization on the
Euclidean circle hits every point inside that circle. This follows
from the zero degree of a filled circle and the unit degree of the
normalized boundary map about any missingted interior point. -/
theorem a_continuous_disk_filling_fixing_its_entire_circle_contains_the_open_disk_in_its_image
    (g:ℂ→ℂ)(cg:ContinuousOn g (closedBall 0 1))(fix:∀z∈sphere (0:ℂ) 1,g z=z):
    ball (0:ℂ) 1⊆g '' ball 0 1:=by
  intro y yi
  have yn:‖y‖<1:=mem_ball_zero_iff.mp yi
  by_contra missing
  have avoid(z:ℂ)(zc:z∈closedBall (0:ℂ) 1):g z-y≠0:=by
    intro eq
    have val:g z=y:=sub_eq_zero.mp eq
    rcases (mem_closedBall_zero_iff.mp zc).lt_or_eq with small|circle
    · exact missing ⟨z,mem_ball_zero_iff.mpr small,val⟩
    · rw [fix z (mem_sphere_zero_iff_norm.mpr circle)] at val
      exact yn.ne (val ▸ circle)
  let G:=fun z:ℂ=>planeOrientationDirection (g z-y)
  have map:ContinuousOn G (closedBall (0:ℂ) 1):=fun z zc=>
    (planeOrientationDirection_continuousAt (avoid z zc)).comp_continuousWithinAt (f:=fun x=>g x-y) ((cg z zc).sub_const y)
  have zdeg:=disk_boundary_winding_zero (F:=G) (p:=0) (r:=1) zero_le_one map
  let D:=fun a:OrientationCircle=>planeOrientationDirection (orientationRay a-y)
  have eq:(fun a=>G (0+(1:ℝ) • orientationRay a))=D:=by
    funext a
    simp only [zero_add,one_smul,G,D,fix _ (mem_sphere_zero_iff_norm.mpr (orientationRay_norm _))]
  rw [eq] at zdeg
  have deg:HasOrientationCircleDegree D 1:=by
    apply circle_degree_small_perturbation (orientationRay_continuous.sub continuous_const) orientationRay_continuous
    · have idr:(fun a=>planeOrientationDirection (orientationRay a))=id:=by
        funext a
        change planeOrientationDirection (orientationRay a)=a
        simpa only [one_smul] using planeOrientationDirection_scaled_ray zero_lt_one a
      rw [idr];exact orientationCircle_degree_id
    · intro a
      change ‖orientationRay a-y-orientationRay a‖<‖orientationRay a‖
      rw [sub_sub_cancel_left,norm_neg,orientationRay_norm]
      exact yn
  have bad:=zdeg.unique deg
  norm_num at bad

/-- A continuous injection of the complex plane preserves open sets.
The conclusion uses the proved parameter-preserving Schoenflies theorem
and the filling of a round disk, so no differentiability of a material
section is required. -/
theorem a_continuous_injection_of_the_complex_plane_is_an_open_embedding
    (f:ℂ→ℂ)(cf:Continuous f)(inj:Injective f):IsOpenEmbedding f:=by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap cf inj
  intro U uo
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,pu,rfl⟩
  obtain ⟨r,rp,small⟩:=Metric.isOpen_iff.mp uo p pu
  let L:=fun z:ℂ=>p+(r:ℂ)*z
  let g:=f ∘ L
  have cl:Continuous L:=continuous_const.add (continuous_const.mul continuous_id)
  have il:Injective L:=by intro a b eq;exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr rp.ne') (add_left_cancel eq)
  have cg:Continuous g:=cf.comp cl
  have ig:Injective g:=inj.comp il
  let γ:=fun z:sphere (0:ℂ) 1=>g z
  have emb:IsEmbedding γ:=((cg.comp continuous_subtype_val).isClosedEmbedding (ig.comp Subtype.val_injective)).isEmbedding
  obtain ⟨e,normalize⟩:=planar_schoenflies_between_parametrizations γ Subtype.val emb IsEmbedding.subtypeVal
  let k:=e ∘ g
  have ck:Continuous k:=e.continuous.comp cg
  have ik:Injective k:=e.injective.comp ig
  have fix(z:ℂ)(zc:z∈sphere (0:ℂ) 1):k z=z:=normalize ⟨z,zc⟩
  have cover:=a_continuous_disk_filling_fixing_its_entire_circle_contains_the_open_disk_in_its_image k ck.continuousOn fix
  obtain ⟨a,ab,av⟩:=cover (mem_ball_self zero_lt_one)
  have inside:k 0∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff]
    by_contra! outer
    have zero:‖k a‖≤1:=by rw [av,norm_zero];norm_num
    obtain ⟨s,sb,ss⟩:=(convex_ball (0:ℂ) 1).isPreconnected.intermediate_value ab (mem_ball_self zero_lt_one) ck.norm.continuousOn
      (show (1:ℝ)∈Icc ‖k a‖ ‖k 0‖ from ⟨zero,outer⟩)
    have same:=ik (fix (k s) (mem_sphere_zero_iff_norm.mpr ss))
    exact (mem_ball_zero_iff.mp sb).ne (same ▸ ss)
  have center:k 0=e (f p):=by simp [k,g,L,Function.comp_apply]
  have near:e ⁻¹' ball (0:ℂ) 1∈𝓝 (f p):=(isOpen_ball.preimage e.continuous).mem_nhds (show e (f p)∈ball (0:ℂ) 1 from center ▸ inside)
  apply mem_of_superset near
  rintro y hy
  obtain ⟨z,zb,zv⟩:=cover hy
  refine ⟨L z,small ?_,e.injective zv⟩
  rw [mem_ball,dist_eq_norm,show L z-p=(r:ℂ)*z from add_sub_cancel_left _ _,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos rp]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp zb) rp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_disk_filling_fixing_its_entire_circle_contains_the_open_disk_in_its_image
#print axioms TwoAxisHelicoid.Paper.a_continuous_injection_of_the_complex_plane_is_an_open_embedding
