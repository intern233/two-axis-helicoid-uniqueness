import TwoAxisHelicoid.PaperExceptionsToEquatorialAffineHeightOscillation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace

def TrueSpatialDirectionOnOneMaterialRadius {M:Set E3}(d:OpenPartialHomeomorph M ℂ){r:ℝ}
    (w:RoundEndIdealCircle r)(x:E3):Prop:=
  ∃c:ℕ→ℝ,(∀k,r<c k) ∧ Tendsto c atTop (𝓝 r) ∧
    let X:=fun k=>(d.symm (roundIdealRadialPoint w (c k)):E3)
    Tendsto (fun k=>‖X k‖) atTop atTop ∧ Tendsto (fun k=>‖X k‖⁻¹ • X k) atTop (𝓝 x)

theorem opposite_true_radial_directions_force_all_transverse_original_affine_heights
    {M:Set E3}(d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(U:E3≃ₗᵢ[ℝ]E3){x:E3}(plus:TrueSpatialDirectionOnOneMaterialRadius d w x)
    (minus:TrueSpatialDirectionOnOneMaterialRadius d w (-x))(nz:(U x) 2≠0)(t:ℝ):
    ExactPhysicalHeightOnEveryTerminalRadius d w U t:=by
  let Z:=roundIdealRadialPoint w
  let Y:=fun a:ℝ=>(d.symm (Z a):E3)
  let H:=fun a:ℝ=>(U (Y a)) 2
  have extrem(v:E3)(cl:TrueSpatialDirectionOnOneMaterialRadius d w v)(σ:ℝ)(sg:0<σ*(U v) 2)
      {h:ℝ}(rh:r<h)(B:ℝ):∃a∈Ioo r h,B<σ*H a:=by
    obtain ⟨c,lo,near,far,dir⟩:=cl
    have cf:Continuous (fun x:E3=>σ*(U x) 2):=continuous_const.mul ((_root_.PiLp.continuous_apply 2 _ 2).comp U.continuous)
    have scaled:=((cf.tendsto v).comp dir).pos_mul_atTop sg far
    have all:Tendsto (fun k=>σ*H (c k)) atTop atTop:=by
      apply scaled.congr'
      filter_upwards [far.eventually (eventually_gt_atTop 0)] with k hp
      change σ*(U (‖Y (c k)‖⁻¹ • Y (c k))) 2*‖Y (c k)‖=σ*(U (Y (c k))) 2
      rw [map_smul]
      change σ*(‖Y (c k)‖⁻¹*(U (Y (c k))) 2)*‖Y (c k)‖=_
      have nn:‖Y (c k)‖≠0:=(show 0<‖Y (c k)‖ from hp).ne'
      field_simp
    obtain ⟨k,small,big⟩:=((near.eventually (gt_mem_nhds rh)).and (all.eventually (eventually_gt_atTop B))).exists
    exact ⟨c k,⟨lo k,small⟩,big⟩
  have opp:(U (-x)) 2= -(U x) 2:=by rw [map_neg];rfl
  intro h rh
  let b:=min R h
  have rb:r<b:=lt_min rr rh
  have bracket:(∃a∈Ioo r b,H a<t) ∧ ∃a∈Ioo r b,t<H a:=by
    rcases lt_or_gt_of_ne nz with neg|pos
    · obtain ⟨a,ai,low⟩:=extrem x plus (-1) (by linarith) rb (-t)
      obtain ⟨b,bi,hi⟩:=extrem (-x) minus 1 (by rw [opp];linarith) rb t
      exact ⟨⟨a,ai,by linarith⟩,⟨b,bi,by linarith⟩⟩
    · obtain ⟨a,ai,low⟩:=extrem (-x) minus (-1) (by rw [opp];linarith) rb (-t)
      obtain ⟨b,bi,hi⟩:=extrem x plus 1 (by linarith) rb t
      exact ⟨⟨a,ai,by linarith⟩,⟨b,bi,by linarith⟩⟩
  have cv:Continuous Z:=(continuous_id.div_const r).smul continuous_const
  have into:MapsTo Z (Ioo r b) d.target:=by
    intro a ha
    rw [target]
    change r<‖roundIdealRadialPoint w a‖ ∧ ‖roundIdealRadialPoint w a‖<R
    rw [roundIdealRadialPoint_norm rp w (rp.trans ha.1)];exact ⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩
  have hc:ContinuousOn H (Ioo r b):=(((_root_.PiLp.continuous_apply 2 _ 2).comp U.continuous).comp continuous_subtype_val).comp_continuousOn
    (d.continuousOn_symm.comp cv.continuousOn into)
  obtain ⟨⟨a,ai,low⟩,b',bi,hi⟩:=bracket
  obtain ⟨u,ui,eq⟩:=isPreconnected_Ioo.intermediate_value ai bi hc (show t∈Icc (H a) (H b') from ⟨low.le,hi.le⟩)
  exact ⟨u,ui.1,ui.2.trans_le (min_le_right _ _),into ui,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.opposite_true_radial_directions_force_all_transverse_original_affine_heights
