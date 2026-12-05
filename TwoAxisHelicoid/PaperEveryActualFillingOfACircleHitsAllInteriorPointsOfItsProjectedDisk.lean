import TwoAxisHelicoid.PaperAnyActualClosedCircularProjectionFillsItsTrueProjectedCenterWithTheFullOriginalMaterialHeightBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology

/-- The image of a continuous filling of the parametrized Euclidean circle
contains its entire open disk. The boundary need not be centered on the
specific target to which the result is applied. -/
theorem every_continuous_disk_with_the_prescribed_circular_boundary_hits_every_interior_point
    {f:ℂ→ℂ}(cont:ContinuousOn f (closedBall (0:ℂ) 1)){c y:ℂ}{r:ℝ}
    (inside:‖y-c‖<r)(edge:∀v:sphere (0:ℂ) 1,f (v:ℂ)=c+r • (v:ℂ)):
    ∃z∈ball (0:ℂ) 1,f z=y:=by
  have rp:0<r:=(norm_nonneg _).trans_lt inside
  have onCircle(z:ℂ)(hz:‖z‖=1):‖(r • z)‖=r:=by rw [norm_smul,Real.norm_of_nonneg rp.le,hz,mul_one]
  have all:∃z∈closedBall (0:ℂ) 1,f z=y:=by
    by_contra! misses
    let F:=fun z:ℂ=>planeOrientationDirection (f z-y)
    have cf:ContinuousOn F (closedBall 0 1):=fun z hz=>
      (planeOrientationDirection_continuousAt (sub_ne_zero.mpr (misses _ hz))).comp_continuousWithinAt
        (f:=fun z:ℂ=>f z-y) ((cont z hz).sub continuousWithinAt_const)
    have deg:=disk_boundary_winding_zero (p:=0) (r:=1) (by norm_num) cf
    let G:=fun t:ℝ×OrientationCircle=>r • orientationRay t.2-orientationBlend t.1 • (y-c)
    have gcont:Continuous G:=((orientationRay_continuous.comp continuous_snd).const_smul r).sub
      ((orientationBlend_continuous.comp continuous_fst).smul continuous_const)
    have non(t:ℝ×OrientationCircle):G t≠0:=by
      intro eq
      have pair:=sub_eq_zero.mp eq
      have sz:‖r • orientationRay t.2‖=r:=onCircle _ (orientationRay_norm _)
      have smaller:‖orientationBlend t.1 • (y-c)‖<r:=by
        rw [norm_smul,Real.norm_of_nonneg (orientationBlend_mem _).1]
        exact ((mul_le_mul_of_nonneg_right (orientationBlend_mem _).2 (norm_nonneg _)).trans_eq (one_mul _)).trans_lt inside
      exact smaller.ne ((congrArg norm pair).symm.trans sz)
    let J:=planeOrientationDirection ∘ G
    have cj:Continuous J:=continuous_iff_continuousAt.mpr fun t=>(planeOrientationDirection_continuousAt (non t)).comp gcont.continuousAt
    have zero:(fun v:OrientationCircle=>J (0,v))=id:=by
      funext v
      simpa [J,G] using planeOrientationDirection_scaled_ray rp v
    have d0:HasOrientationCircleDegree (fun v:OrientationCircle=>J (0,v)) 1:=zero ▸ orientationCircle_degree_id
    have atOne:HasOrientationCircleDegree (fun v:OrientationCircle=>J (1,v)) 1:=d0.family (t:=1) cj
    have eq:(fun v:OrientationCircle=>F (0+(1:ℝ) • orientationRay v))=fun v=>J (1,v):=by
      funext v
      let w:sphere (0:ℂ) 1:=⟨orientationRay v,mem_sphere_zero_iff_norm.mpr (orientationRay_norm v)⟩
      simp only [one_smul,zero_add,F,J,Function.comp_apply,G,orientationBlend_one]
      rw [show f (orientationRay v)=c+r • orientationRay v from edge w]
      congr 1
      abel
    rw [eq] at deg
    exact zero_ne_one (deg.unique atOne)
  obtain ⟨z,zc,eq⟩:=all
  refine ⟨z,mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp zc) ?_),eq⟩
  intro zh
  have edgez:=edge ⟨z,mem_sphere_zero_iff_norm.mpr zh⟩
  change f z=c+r • z at edgez
  have bad:y-c=r • z:=by rw [←eq,edgez];abel
  exact inside.ne (bad ▸ onCircle z zh)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_disk_with_the_prescribed_circular_boundary_hits_every_interior_point
