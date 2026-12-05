import TwoAxisHelicoid.PaperEveryFirstMergerSeedHasItsOwnActualPlanarHarmonicDiskAndTransverseSmallMaterialSectionsRelativeToEveryCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Further magnification by any vanishing positive scale retains the whole affine
plane at the signed normalized anchor height, uniformly over every compact projected
disk. The approximating samples belong to the very same original projection section. -/
theorem the_same_low_slope_projected_material_sections_converge_to_the_entire_offset_plane_when_magnified_about_their_signed_axis_height
    {ι:Type*}{l:Filter ι}{n:E3}(nu:‖n‖=1)(Y:ι→ℂ→E3){r:ℝ}(rp:0<r)
    (project:∀ᶠ i in l,∀z∈closedBall (0:ℂ) r,concentrationPlaneProjection nu (Y i z)=z)
    (slope:∀ε>0,∀ᶠ i in l,∀z∈closedBall (0:ℂ) r,∀w∈closedBall (0:ℂ) r,|inner ℝ n (Y i z)-inner ℝ n (Y i w)|≤ε*dist z w)
    (t:ι→ℝ)(tp:∀i,0<t i)(sh:Tendsto t l (𝓝 0)){σ:ℝ}(anchor:∀ᶠ i in l,inner ℝ n (Y i 0)=t i*σ):
    ∀K>0,∀ε>0,∀ᶠ i in l,∀z∈closedBall (0:ℂ) K,
      dist ((t i)⁻¹ • Y i (t i • z)) (concentrationPlaneInclusion nu z+σ • n)<ε:=by
  let J:=concentrationPlaneInclusion nu
  let P:=concentrationPlaneProjection nu
  have proj(v:E3):J (P v)=v-inner ℝ n v • n:=by
    rw [real_inner_comm v n]
    change (((normalReferencePlaneCoordinates nu) ((normalReferencePlaneCoordinates nu).symm ((normalReferencePlane n).orthogonalProjectionOnto v)):normalReferencePlane n):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection nu,fixedNormalProjection_apply];rfl
  intro K kp ε ep
  let η:=ε/(K+1)
  have ηp:0<η:=div_pos ep (by positivity)
  have ηeq:η*(K+1)=ε:=div_mul_cancel₀ _ (by positivity)
  have tk:Tendsto (fun i=>t i*K) l (𝓝 0):=by simpa only [zero_mul] using sh.mul_const K
  filter_upwards [project,slope η ηp,anchor,tk.eventually_lt_const rp] with i pi si at0 small
  intro z hz
  have inside:t i • z∈closedBall (0:ℂ) r:=by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (tp i).le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (tp i).le).trans small.le
  let h:=inner ℝ n (Y i (t i • z))
  have decomp:Y i (t i • z)=t i • J z+h • n:=by
    have e:=proj (Y i (t i • z))
    rw [pi _ inside,map_smul] at e
    exact (eq_sub_iff_add_eq.mp e).symm
  have tiny:=si _ inside 0 (mem_closedBall_self rp.le)
  rw [at0,dist_zero_right,norm_smul,Real.norm_of_nonneg (tp i).le] at tiny
  have smallh:|h/t i-σ|<ε:=by
    rw [div_sub',abs_div,abs_of_pos (tp i),div_lt_iff₀ (tp i)]
    · have bound:η*‖z‖<ε:=by nlinarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ηp.le]
      dsimp only [h]
      nlinarith only [tiny,mul_lt_mul_of_pos_left bound (tp i)]
    · exact (tp i).ne'
  rw [decomp,smul_add,inv_smul_smul₀ (tp i).ne',smul_smul,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,nu,mul_one,Real.norm_eq_abs]
  simpa only [div_eq_inv_mul] using smallh
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_low_slope_projected_material_sections_converge_to_the_entire_offset_plane_when_magnified_about_their_signed_axis_height
