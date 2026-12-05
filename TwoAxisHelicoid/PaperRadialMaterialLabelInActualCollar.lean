import TwoAxisHelicoid.PaperRoundIdealCircleBoundaryContinuity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
def roundMaterialDirection {r:ℝ}(rp:0<r)(base:RoundEndIdealCircle r)(z:ℂ):RoundEndIdealCircle r:=by
  classical
  exact if h:z=0 then base else ⟨(r/‖z‖) • z,by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg rp.le (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]⟩

theorem round_material_direction_realizes_distance {r:ℝ}(rp:0<r)(base:RoundEndIdealCircle r){z:ℂ}(nz:z≠0):
    dist z ((roundMaterialDirection rp base z):ℂ)=|‖z‖-r|:=by
  classical
  have h:((roundMaterialDirection rp base z):ℂ)=(r/‖z‖) • z:=by simp [roundMaterialDirection,nz]
  rw [h,dist_eq_norm]
  have eq:z-(r/‖z‖) • z=(1-r/‖z‖) • z:=by rw [sub_smul,one_smul]
  rw [eq,norm_smul,Real.norm_eq_abs]
  have hr:‖z‖≠0:=norm_ne_zero_iff.mpr nz
  calc
    |1-r/‖z‖| * ‖z‖=|(1-r/‖z‖)*‖z‖|:=by rw [abs_mul,abs_of_nonneg (norm_nonneg z)]
    _=|‖z‖-r|:=by congr 1;field_simp [hr]
theorem round_material_direction_continuous_at_ideal_point {r:ℝ}(rp:0<r)(base u:RoundEndIdealCircle r):
    ContinuousAt (roundMaterialDirection rp base) (u:ℂ) ∧ roundMaterialDirection rp base (u:ℂ)=u:=by
  have nz:(u:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq u.property.symm)
  have val:roundMaterialDirection rp base (u:ℂ)=u:=Subtype.ext (by simp [roundMaterialDirection,nz,u.property,div_self rp.ne'])
  refine ⟨?_,val⟩
  apply tendsto_subtype_rng.mpr
  change ContinuousAt (fun z:ℂ=>(roundMaterialDirection rp base z:ℂ)) (u:ℂ)
  have eq:(fun z:ℂ=>(r/‖z‖) • z)=ᶠ[𝓝 (u:ℂ)] fun z=>(roundMaterialDirection rp base z:ℂ):=by
    filter_upwards [eventually_ne_nhds nz] with z n; simp [roundMaterialDirection,n]
  exact (((continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr nz)).smul continuousAt_id)).congr_of_eventuallyEq eq.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_material_direction_realizes_distance
#print axioms TwoAxisHelicoid.Paper.round_material_direction_continuous_at_ideal_point
