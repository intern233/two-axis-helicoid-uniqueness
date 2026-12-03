import TwoAxisHelicoid.PaperActualPatchApproximantImmersion
import TwoAxisHelicoid.HarmonicChartWeingartenFrame
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff
noncomputable section

/-- An immersed minimal patch which is radially tangent away from the
origin has vanishing actual Weingarten map. Both normal derivatives are
orthogonal to the nonzero radius vector as well as to the unit normal. -/
theorem radial_minimal_patch_normal_derivative_zero {X:ℂ→Fin 3→ℝ} {z:ℂ}
    (reg:∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun u=>X u j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Injective (fderiv ℝ X w))
    (away:X z≠0) (radial:∀ᶠ w in 𝓝 z,harmonicChartNormal X w ⬝ᵥ X w=0):
    fderiv ℝ (harmonicChartNormal X) z=0:=by
  let N:=harmonicChartNormal X
  let A:=planePartial 1 X z
  let B:=planePartial I X z
  let U:=planePartial 1 N z
  let V:=planePartial I N z
  have frame:=harmonic_chart_weingarten_frame reg
  have d:=reg.self_of_nhds
  have an:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (d.1 j))
  have dn:DifferentiableAt ℝ N z:=(harmonicChartNormal_data an d.2.1 d.2.2).1.differentiableAt
  have u:U ⬝ᵥ X z=0:=by
    have h:=derivative_of_constant_pairing dn an.differentiableAt radial (1:ℂ)
    change N z ⬝ᵥ A + U ⬝ᵥ X z=0 at h
    rw [frame.na,zero_add] at h
    exact h
  have v:V ⬝ᵥ X z=0:=by
    have h:=derivative_of_constant_pairing dn an.differentiableAt radial I
    change N z ⬝ᵥ B + V ⬝ᵥ X z=0 at h
    rw [frame.nb,zero_add] at h
    exact h
  have pos:0≤U ⬝ᵥ U:=by simpa only [star_trivial] using dotProduct_star_self_nonneg U
  have uu:U ⬝ᵥ U=0:=by
    by_contra bad
    have same:V ⬝ᵥ V=U ⬝ᵥ U:=frame.nyny.trans frame.nxnx.symm
    exact away (conformal_triple_orthogonal_zero (lt_of_le_of_ne pos (Ne.symm bad)) rfl same
      frame.nxny frame.nn frame.nnx frame.nny u v radial.self_of_nhds)
  have us:U=0:=dotProduct_self_eq_zero.mp uu
  have vs:V=0:=dotProduct_self_eq_zero.mp (frame.nyny.trans (frame.nxnx.symm.trans uu))
  apply ContinuousLinearMap.ext
  intro t
  rw [real_linear_complex_expansion]
  change t.re • U+t.im • V=0
  rw [us,vs,smul_zero,smul_zero,zero_add]

/-- Every true regular blowdown patch with radial tangency near a
nonzero center contains an actual open subpatch in one plane through
the origin, with the patch's own center normal. -/
theorem radially_tangent_actual_blowdown_patch_is_planar {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {L:Set E3} {x:E3} (Q:ActualRegularLimitPatch s a l L x) (nz:x≠0)
    (radial:∀ᶠ w in 𝓝 (0:ℂ),harmonicChartNormal Q.position w ⬝ᵥ Q.position w=0):
    ∃ r:ℝ,0<r ∧ r<1/4096 ∧ ∀ w∈ball 0 r,harmonicChartNormal Q.position 0 ⬝ᵥ Q.position w=0:=by
  let N:=harmonicChartNormal Q.position
  let O:=ball (0:ℂ) (1/4096)
  have zO:(0:ℂ)∈O:=mem_ball_self (by norm_num)
  have con:ContinuousAt Q.position 0:=(Q.analytic 0 zO).continuousAt
  have at0:Q.position 0≠0:=fun eq=>nz (by rw [←Q.center,eq,map_zero])
  have near:∀ᶠ w in 𝓝 (0:ℂ),Q.position w≠0:=con.tendsto.eventually (isOpen_ne.mem_nhds at0)
  obtain ⟨t,tp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem radial near)
  let r:=min (t/2) ((1/4096)/2)
  have rp:0<r:=lt_min (half_pos tp) (by norm_num)
  have sd:r<1/4096:=by linarith only [show r≤(1/4096)/2 from min_le_right _ _]
  have rt:r<t:=by linarith only [show r≤t/2 from min_le_left _ _,tp]
  have tangent (w:ℂ) (h:w∈ball 0 r):N w ⬝ᵥ Q.position w=0:= (sub (ball_subset_ball rt.le h)).1
  have reg (w:ℂ) (h:w∈ball 0 r): (∀ j,HarmonicAt (fun u=>Q.position u j) w) ∧
      ConformalCoordinateDerivatives Q.position w ∧ Injective (fderiv ℝ Q.position w):=by
    have hw:=ball_subset_ball sd.le h
    exact ⟨fun j=>(Q.harmonic w hw).comp_CLM (ContinuousLinearMap.proj j),Q.conformal w hw,Q.regular w hw⟩
  have dn (w:ℂ) (hw:w∈ball 0 r):fderiv ℝ N w=0:=by
    have nearw:∀ᶠ u in 𝓝 w,u∈ball (0:ℂ) r:=isOpen_ball.mem_nhds hw
    exact radial_minimal_patch_normal_derivative_zero (nearw.mono (fun u hu=>reg u hu))
      (sub (ball_subset_ball rt.le hw)).2 (nearw.mono (fun u hu=>tangent u hu))
  have nd (w:ℂ) (hw:w∈ball 0 r):DifferentiableAt ℝ N w:=
    (harmonicChartNormal_data (Q.analytic w (ball_subset_ball sd.le hw)) (reg w hw).2.1 (reg w hw).2.2).1.differentiableAt
  refine ⟨r,rp,sd,?_⟩
  intro w hw
  have bound (z:ℂ) (hz:z∈ball 0 r):‖fderiv ℝ N z‖≤0:=by rw [dn z hz,norm_zero]
  have h:‖N w-N 0‖≤0*‖w-0‖:=(convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le nd bound (mem_ball_self rp) hw
  have equal:N w=N 0:=sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using h))
  change N 0 ⬝ᵥ Q.position w=0
  rw [←equal]
  exact tangent w hw
end
end TwoAxisHelicoid.Paper
