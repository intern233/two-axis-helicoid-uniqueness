import TwoAxisHelicoid.PaperInEveryNonemptySecondarySingularHeightGapRealOriginalOneTurnLiftsRunEntirelyInsideAnyPrescribedStrictFaceBandAndHaveUnequalEndpointHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Topology unitInterval
theorem each_point_distinct_from_the_puncture_on_its_plane_is_the_basepoint_of_an_exact_once_projected_round_circle_about_it
    {n:E3}(un:‖n‖=1)(z y:E3)(yh:inner ℝ n y=inner ℝ n z)(ne:y≠z):
    let P:=concentrationPlaneProjection un
    ∃r:ℝ,0<r ∧ ∃e:OrientationCircle ≃ₜ sphere (0:ℂ) 1,∃γ:I→E3,Continuous γ ∧ γ 0=y ∧ γ 1=y ∧
      ∀u,inner ℝ n (γ u)=inner ℝ n z ∧ γ u≠z ∧ P (γ u)=P z+r • (e ((u.val:ℝ):OrientationCircle):ℂ) := by
  intro P
  have py:P y≠P z:=fun eq=>ne (plane_projection_and_height_separate_points un eq ((real_inner_comm n y).trans (yh.trans (real_inner_comm z n))))
  let diff:=P y-P z
  let r:=‖diff‖
  have rp:0<r:=norm_pos_iff.mpr (sub_ne_zero.mpr py)
  let ξ:sphere (0:ℂ) 1:=⟨r⁻¹ • diff,mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le];exact inv_mul_cancel₀ rp.ne')⟩
  let e:OrientationCircle ≃ₜ sphere (0:ℂ) 1:=(Homeomorph.addLeft (orientationCircleHomeomorph.symm ξ)).trans orientationCircleHomeomorph
  have at0:e 0=ξ:=by change orientationCircleHomeomorph (orientationCircleHomeomorph.symm ξ+0)=ξ;rw [add_zero];exact orientationCircleHomeomorph.apply_symm_apply ξ
  let ray:=fun u:I=>(e ((u.val:ℝ):OrientationCircle):ℂ)
  let J:=concentrationPlaneInclusion un
  let γ:=fun u:I=>z+J (r • ray u)
  have cr:Continuous ray:=continuous_subtype_val.comp (e.continuous.comp (by fun_prop))
  have cγ:Continuous γ:=continuous_const.add (J.continuous.comp (cr.const_smul r))
  have proj(u:I):P (γ u)=P z+r • ray u:=by change P (z+J _)=_;rw [P.map_add,(concentrationPlaneProjection_properties un).1]
  have height(u:I):inner ℝ n (γ u)=inner ℝ n z:=by
    have perp:inner ℝ (J (r • ray u)) n=0:=(normalReferencePlane_mem _ _).mp ((normalReferencePlaneCoordinates un) _).property
    change inner ℝ n (z+J _)=_
    rw [inner_add_right,real_inner_comm (J _) n,perp,add_zero]
  have start:γ 0=y:=by
    apply plane_projection_and_height_separate_points un
    · rw [proj]
      have r0:ray 0=ξ.val:=by change (e ((0:ℝ):OrientationCircle):ℂ)=(ξ:ℂ);rw [AddCircle.coe_zero,at0]
      rw [r0]
      change P z+r • r⁻¹ • (P y-P z)=P y
      rw [smul_inv_smul₀ rp.ne'];abel
    · exact (real_inner_comm n (γ 0)).trans ((height 0).trans (yh.symm.trans (real_inner_comm y n)))
  have finish:γ 1=γ 0:=by
    change z+J (r • (e ((1:ℝ):OrientationCircle):ℂ))=z+J (r • (e ((0:ℝ):OrientationCircle):ℂ))
    simp only [AddCircle.coe_zero,AddCircle.coe_period]
  refine ⟨r,rp,e,γ,cγ,start,finish.trans start,?_⟩
  intro u
  refine ⟨height u,?_,proj u⟩
  intro zero
  have eq:=proj u
  rw [zero] at eq
  have vanish:r • ray u=0:=by simpa only [add_eq_left] using eq.symm
  have norm:‖ray u‖=1:=mem_sphere_zero_iff_norm.mp (e ((u.val:ℝ):OrientationCircle)).property
  rw [(smul_eq_zero.mp vanish).resolve_left rp.ne',norm_zero] at norm
  norm_num at norm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_point_distinct_from_the_puncture_on_its_plane_is_the_basepoint_of_an_exact_once_projected_round_circle_about_it
