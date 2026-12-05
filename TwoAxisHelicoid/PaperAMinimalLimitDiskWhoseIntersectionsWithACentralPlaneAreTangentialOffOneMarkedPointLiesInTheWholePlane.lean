import TwoAxisHelicoid.PaperHarmonicCriticalZeroFiber
import TwoAxisHelicoid.PaperActualPlaneLimitCollision
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A single exceptional point may be omitted when testing whether the
zero level of a real harmonic function on a disk is critical everywhere. -/
theorem a_harmonic_height_with_only_critical_zeros_away_from_one_zero_is_identically_zero_on_the_disk
    {h:ℂ→ℝ}{c z:ℂ}{r:ℝ}(harm:HarmonicOnNhd h (ball c r))(hz:z∈ball c r)(zero:h z=0)
    (critical:∀w∈ball c r,w≠z→h w=0→fderiv ℝ h w=0):∀w∈ball c r,h w=0:=by
  apply harmonic_zero_on_disk_of_only_critical_zeros harm hz zero
  intro w hw hw0
  by_cases ne:w=z
  · subst w
    by_contra nz
    obtain ⟨F,an,rep⟩:=harm.exists_analyticOnNhd_ball_re_eq
    have onto:𝓝 (F z)≤ Filter.map F (𝓝 z):=by
      rcases (an z hz).eventually_constant_or_nhds_le_map_nhds with lc|op
      · have eq:h=ᶠ[𝓝 z] fun _=> (F z).re:=by
          filter_upwards [isOpen_ball.mem_nhds hz,lc] with x hx hF
          exact (rep hx).symm.trans (congrArg Complex.re hF)
        exact False.elim (nz (eq.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv))
      · exact op
    have dif:ContinuousAt (fderiv ℝ h) z:=(harm z hz).1.continuousAt_fderiv (by norm_num)
    let V:={w:ℂ|w∈ball c r ∧ fderiv ℝ h w≠0}
    have near:V∈𝓝 z:=inter_mem (isOpen_ball.mem_nhds hz) (dif.eventually_ne nz)
    have image:F '' V∈𝓝 (F z):=onto (image_mem_map near)
    obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp image
    let ξ:=F z+(ε/2) • I
    have close:ξ∈ball (F z) ε:=by
      rw [mem_ball,dist_eq_norm]
      simp only [ξ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos ep),Complex.norm_I,mul_one]
      linarith
    obtain ⟨y,hy,eq⟩:=sub close
    have notz:y≠z:=by
      intro e
      have imag:=congrArg Complex.im (e ▸ eq)
      simp [ξ] at imag
      linarith
    have yz:h y=0:=by
      have re0:(F z).re=0:=(rep hz).trans zero
      exact (rep hy.1).symm.trans ((congrArg Complex.re eq).trans (by simp [ξ,re0]))
    exact hy.2 (critical y hy.1 notz yz)
  · exact critical w hw ne hw0

/-- A harmonic minimal parameter disk through a marked point in a given
plane lies in that plane when all other points in the plane have their
tangent vectors in it. No tangent-space control at the marked point is
required. -/
theorem an_immersed_harmonic_parameter_disk_through_the_origin_is_central_if_all_its_other_plane_intersections_are_tangential
    (Z:ℂ→E3)(n:E3){c z:ℂ}{r:ℝ}
    (harm:HarmonicOnNhd (fun w=>inner ℝ (Z w) n) (ball c r))
    (smooth:∀w∈ball c r,DifferentiableAt ℝ Z w)
    (hz:z∈ball c r)(base:Z z=0)
    (tangent:∀w∈ball c r,w≠z→inner ℝ (Z w) n=0→∀v:ℂ,inner ℝ (fderiv ℝ Z w v) n=0):
    ∀w∈ball c r,inner ℝ (Z w) n=0:=by
  apply a_harmonic_height_with_only_critical_zeros_away_from_one_zero_is_identically_zero_on_the_disk harm hz (by simp [base])
  intro w hw ne level
  let L:E3→L[ℝ]ℝ:=innerSL ℝ n
  have id:(fun w=>inner ℝ (Z w) n)=L ∘ Z:=funext fun w=>real_inner_comm _ _
  rw [id,fderiv_comp w L.differentiableAt (smooth w hw),L.fderiv]
  ext v
  change inner ℝ n (fderiv ℝ Z w v)=0
  rw [real_inner_comm]
  exact tangent w hw ne level v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_harmonic_height_with_only_critical_zeros_away_from_one_zero_is_identically_zero_on_the_disk
#print axioms TwoAxisHelicoid.Paper.an_immersed_harmonic_parameter_disk_through_the_origin_is_central_if_all_its_other_plane_intersections_are_tangential
