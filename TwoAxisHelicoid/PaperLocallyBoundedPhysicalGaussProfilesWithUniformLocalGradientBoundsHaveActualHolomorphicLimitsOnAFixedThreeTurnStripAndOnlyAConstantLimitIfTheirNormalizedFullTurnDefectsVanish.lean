import TwoAxisHelicoid.PaperLocallyUniformLimitsOfActualPhysicalGaussFieldsWhoseCauchyRiemannErrorsVanishUniformlyOnCompactRectanglesAreHolomorphicOnTheOriginalOpenWindow
import TwoAxisHelicoid.PaperAnAngularlyPeriodicHolomorphicLimitKnownOnlyOnAnOpenThreeTurnLogarithmicStripHasAGlobalHolomorphicPeriodicExtensionWithExactlyTheSameBoundsOnItsCentralTurn
import TwoAxisHelicoid.PaperEveryFullTurnPeriodicEntireHolomorphicFunctionWithGrowthBelowTheFirstExponentialAngularModeIsConstant
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff
theorem a_family_of_physical_gauss_fields_with_local_bounds_on_its_differentials_and_vanishing_cauchy_riemann_errors_has_a_holomorphic_limit_on_its_actual_open_window
    {ι:Type*}(l:Ultrafilter ι)(F:ι→ℂ→ℂ){U:Set ℂ}(op:IsOpen U)
    (disks:∀x∈U,∃r>0,ball x r⊆U ∧ ∃C:ℝ,∀ᶠ i in (l:Filter ι),∀y∈ball x r,
      ‖F i y‖≤C ∧ DifferentiableAt ℝ (F i) y ∧ ‖fderiv ℝ (F i) y‖≤C)
    (err:∀K:Set ℂ,IsCompact K→K⊆U→∀ε>0,∀ᶠ i in (l:Filter ι),∀z∈K,ContDiffAt ℝ 1 (F i) z ∧ ‖I*fderiv ℝ (F i) z 1-fderiv ℝ (F i) z I‖≤ε):
    ∃f:ℂ→ℂ,TendstoLocallyUniformlyOn F f (l:Filter ι) U ∧ DifferentiableOn ℂ f U:=by
  classical
  have point(x:ℂ)(hx:x∈U):∃y:ℂ,Tendsto (fun i=>F i x) (l:Filter ι) (𝓝 y):=by
    obtain ⟨r,rp,_,C,data⟩:=disks x hx
    obtain ⟨y,_,lim⟩:=(isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' (l.map (fun i=>F i x)) (data.mono fun i hi=>mem_closedBall_zero_iff.mpr (hi x (mem_ball_self rp)).1)
    exact ⟨y,lim⟩
  choose g gl using point
  let f:=fun x=>if hx:x∈U then g x hx else 0
  have lim(x:ℂ)(hx:x∈U):Tendsto (fun i=>F i x) (l:Filter ι) (𝓝 (f x)):=by simpa only [f,dite_eq_left hx] using gl x hx
  have lips(x:ℂ)(hx:x∈U):∃r>0,ball x r⊆U ∧ ∃C:ℝ,(∀ᶠ i in (l:Filter ι),∀y∈ball x r,dist (F i y) (F i x)≤C*dist y x) ∧
      ∀y∈ball x r,dist (f y) (f x)≤C*dist y x:=by
    obtain ⟨r,rp,sub,C,data⟩:=disks x hx
    have lip:∀ᶠ i in (l:Filter ι),∀y∈ball x r,dist (F i y) (F i x)≤C*dist y x:=by
      filter_upwards [data] with i hi y hy
      simpa only [dist_eq_norm] using (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (fun w hw=>(hi w hw).2.1) (fun w hw=>(hi w hw).2.2) (mem_ball_self rp) hy
    exact ⟨r,rp,sub,C,lip,fun y hy=>le_of_tendsto ((lim y (sub hy)).dist (lim x hx)) (lip.mono fun i hi=>hi y hy)⟩
  have conv:TendstoLocallyUniformlyOn F f (l:Filter ι) U:=by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε ep x hx
    obtain ⟨r,rp,_,C,lip,endp⟩:=lips x hx
    let S:=ball x r ∩ {y:ℂ|C*dist y x<ε/3}
    have atx:S∈𝓝 x:= inter_mem (ball_mem_nhds x rp) ((isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const)) continuous_const).mem_nhds (by simpa using (show 0<ε/3 by positivity)))
    refine ⟨S,mem_nhdsWithin_of_mem_nhds atx,?_⟩
    filter_upwards [lip,(Metric.tendsto_nhds.mp (lim x hx) (ε/3) (by positivity))] with i li close y hy
    have h:=dist_triangle (f y) (f x) (F i y)
    have j:=dist_triangle (f x) (F i x) (F i y)
    rw [dist_comm (f x) (F i x),dist_comm (F i x) (F i y)] at j
    linarith only [h,j,endp y hy.1,li y hy.1,close,show C*dist y x<ε/3 from hy.2]
  have c:ContinuousOn f U:=by
    intro x hx
    obtain ⟨r,rp,_,C,_,steady⟩:=lips x hx
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have near:{y:ℂ|C*dist y x<ε}∈𝓝 x:=(isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const)) continuous_const).mem_nhds (by simpa using ep)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x rp),mem_nhdsWithin_of_mem_nhds near] with y hy sy
    exact (steady y hy).trans_lt sy
  refine ⟨f,conv,local_uniform_limits_of_real_smooth_gauss_fields_with_vanishing_compact_cauchy_riemann_errors_are_holomorphic op F f c ?_ err⟩
  intro K compact sub ε ep
  have H:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp (conv.mono sub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp H ε ep] with i hi z hz
  simpa only [←dist_eq_norm,dist_comm (F i z) (f z)] using (hi z hz).le

theorem on_a_fixed_three_turn_strip_a_holomorphic_limit_of_physical_gauss_profiles_with_vanishing_full_turn_difference_and_subcritical_radial_growth_is_constant
    {ι:Type*}{l:Filter ι}[l.NeBot](G:ι→ℂ→ℂ)(g:ℂ→ℂ){β B:ℝ}(subcritical:β<1):
    let k:=2*Real.pi
    let U:Set ℂ:={z|z.im∈Ioo (-k) (2*k)}
    let τ:ℂ:=(k:ℂ)*I
    DifferentiableOn ℂ g U → (∀z∈U,Tendsto (fun i=>G i z) l (𝓝 (g z))) →
    (∀z∈U,z+τ∈U→Tendsto (fun i=>G i (z+τ)-G i z) l (𝓝 0)) →
    (∀z∈U,‖g z‖≤B*Real.exp (β*|z.re|)) →
    ∃c:ℂ,∀z∈U,g z=c:=by
  intro k U τ hol lim seam bounds
  have per(z:ℂ)(hz:z∈U)(hz':z+τ∈U):g (z+τ)=g z:=sub_eq_zero.mp (tendsto_nhds_unique ((lim _ hz').sub (lim _ hz)) (seam z hz hz'))
  obtain ⟨F,df,period,eq,rep⟩:=a_holomorphic_function_on_three_turns_with_matching_adjacent_turns_extends_to_an_entire_periodic_function_which_uses_only_its_central_turn g (by dsimp [k];positivity : 0<k) hol per
  have bound(z:ℂ):‖F z‖≤B*Real.exp (β*|z.re|):=by
    obtain ⟨w,re,im,v⟩:=rep z
    have kp:0<k:=by dsimp [k];positivity
    rw [v,←re];exact bounds w ⟨by linarith only [kp,im.1],by linarith only [kp,im.2]⟩
  obtain ⟨c,hc⟩:=an_entire_full_turn_periodic_function_controlled_by_a_strictly_subunit_exponential_of_absolute_log_radius_is_constant F df (by simpa only [τ,k,Complex.ofReal_mul,Complex.ofReal_ofNat] using period) subcritical bound
  exact ⟨c,fun z hz=>(eq hz).symm.trans (hc z)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_fixed_three_turn_strip_a_holomorphic_limit_of_physical_gauss_profiles_with_vanishing_full_turn_difference_and_subcritical_radial_growth_is_constant
