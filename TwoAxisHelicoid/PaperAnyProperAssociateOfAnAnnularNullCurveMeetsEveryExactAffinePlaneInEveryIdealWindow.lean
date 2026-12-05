import TwoAxisHelicoid.PaperTheActualPrescribedChartNullVectorControlsEveryHolomorphicAssociateOfTheOriginalEnd
import TwoAxisHelicoid.PaperEveryAffinePlaneMeetsAProperConformalWindowAtAnActualPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A properly escaping associate of a genuine annular null curve hits
each affine plane at actual points cofinally inside *every* prescribed
open ideal window, irrespective of injectivity of the associate. -/
theorem every_proper_associate_of_an_annular_null_curve_hits_every_exact_plane_in_each_ideal_window
    {F:ℂ→Fin 3→ℂ}{r t:ℝ}(rp:0<r)(rt:r<t)
    (an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (null:∀z:ℂ,r<‖z‖→‖z‖<t→ ComplexNull (deriv F z) ∧ deriv F z≠0)
    {c:ℂ}(cn:c≠0)
    (esc:∀B:ℝ,∃b>r,∀z:ℂ,r<‖z‖→‖z‖<b→B<‖coordinateToEuclidean (coordinateRealPart (c • F z))‖)
    {u:ℂ}(hu:‖u‖=r){V:Set ℂ}(nv:V∈𝓝 u){d:ℝ}(rd:r<d)
    (U:E3≃ₗᵢ[ℝ]E3)(v:E3):
    ∃z∈V,r<‖z‖ ∧ ‖z‖< min d t ∧ (U (coordinateToEuclidean (coordinateRealPart (c • F z)))-v) 2=0:=by
  let J:=fun w:ℂ=>u*Complex.exp w
  have normJ(w:ℂ):‖J w‖=r*Real.exp w.re:=by rw [norm_mul,hu,Complex.norm_exp]
  have j0:J 0=u:=by simp [J]
  have ja(w:ℂ):AnalyticAt ℂ J w:=analyticAt_const.mul (Complex.differentiable_exp.analyticAt _)
  have dj(w:ℂ):deriv J w≠0:=by
    have dr:HasDerivAt J (u*Complex.exp w) w:=(Complex.hasDerivAt_exp w).const_mul u
    rw [dr.deriv];exact mul_ne_zero (norm_pos_iff.mp (rp.trans_eq hu.symm)) (Complex.exp_ne_zero _)
  have nj:J ⁻¹' (V∩{z:ℂ|‖z‖< min d t})∈𝓝 (0:ℂ):=by
    apply (ja 0).continuousAt.preimage_mem_nhds
    rw [j0]
    exact inter_mem nv ((isOpen_lt continuous_norm continuous_const).mem_nhds (hu.trans_lt (lt_min rd rt)))
  obtain ⟨ρ,ρp,inside⟩:=Metric.mem_nhds_iff.mp nj
  let a:=ρ/4
  have ap:0<a:=by dsimp [a];positivity
  have win(w:ℂ)(xr:w.re∈Ioc (0:ℝ) a)(yi:w.im∈Icc (-a) a):J w∈V ∧ r<‖J w‖ ∧ ‖J w‖< min d t:=by
    have lower:r<‖J w‖:=by rw [normJ];simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr xr.1) rp
    have small:w∈ball (0:ℂ) ρ:=by
      rw [mem_ball_zero_iff];have g:=Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos xr.1] at g
      have h:|w.im|≤a:=abs_le.mpr yi
      dsimp [a] at h xr
      linarith only [g,h,xr.2,ρp]
    have ⟨iv,up⟩:=inside small
    exact ⟨iv,lower,up⟩
  let Z:=fun w:ℂ=>coordinateToEuclidean (coordinateRealPart (c • F (J w)))
  have geo(w:ℂ)(xr:w.re∈Ioc (0:ℝ) a)(yi:w.im∈Icc (-a) a):HarmonicAt Z w ∧ inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖:=by
    obtain ⟨_,lo,hi⟩:=win w xr yi
    have jt:‖J w‖<t:=hi.trans_le (min_le_right _ _)
    obtain ⟨nu,reg⟩:=null (J w) lo jt
    exact real_part_of_any_reparametrized_associate_has_the_actual_conformal_harmonic_differential cn (an _ ⟨lo,jt⟩) nu reg (ja w) (dj w)
  have escape(B:ℝ):∃δ>0,∀w:ℂ,w.re∈Ioo (0:ℝ) δ → w.re<a → w.im∈Ioo (-a) a → B<‖Z w‖:=by
    obtain ⟨b,rb,big⟩:=esc B
    have ct:Continuous (fun x:ℝ=>r*Real.exp x):=continuous_const.mul Real.continuous_exp
    obtain ⟨δ,dp,near⟩:=Metric.mem_nhds_iff.mp (ct.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show r*Real.exp 0<b by simpa using rb)))
    refine ⟨δ,dp,?_⟩
    intro w wr wa wi
    have lo:=(win w ⟨wr.1,wa.le⟩ (Ioo_subset_Icc_self wi)).2.1
    apply big _ lo
    rw [normJ];apply near
    simpa only [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos wr.1] using wr.2
  obtain ⟨w,wr,wi,eq⟩:=proper_harmonic_conformal_window_takes_each_exact_physical_height ap Z
    (fun w wr wi=>(geo w wr wi).1) (fun w wr wi=>(geo w wr wi).2) escape U v
  obtain ⟨here,lo,hi⟩:=win w wr wi
  exact ⟨J w,here,lo,hi,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_proper_associate_of_an_annular_null_curve_hits_every_exact_plane_in_each_ideal_window
