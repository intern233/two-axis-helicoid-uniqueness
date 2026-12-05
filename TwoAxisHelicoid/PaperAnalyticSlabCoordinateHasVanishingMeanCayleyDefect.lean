import TwoAxisHelicoid.PaperUpperHalfplaneCayleyDefectBoundOnAnEntireStrip
import TwoAxisHelicoid.PaperTrueAxialDiskHeightsConcentrateAtBothBoundaryPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology ComplexConjugate
/-- Centered biholomorphic coordinate on a vertical strip. -/
def centeredVerticalStripDiskMap (lo hi:ℝ)(base w:ℂ):ℂ:=
  let E:=fun z:ℂ=>Complex.exp (((Real.pi/(hi-lo):ℝ):ℂ)*I*(z-(lo:ℂ)))
  (E w-E base)/(E w-conj (E base))
/-- For the normalized conformal height, disjoint boundary faces imply
that the image disk coordinate approaches its own boundary circle in
angular mean. Its central value is exactly zero. -/
theorem physical_disjoint_slab_cayley_coordinate_is_inner_in_angular_mean
    {H:ℂ→ℂ}{lo hi:ℝ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)
    (disj:∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤(H z).re-lo ∧ u z≤hi-(H z).re) →
      ∀z∈complexUnitDisk,u z=0):
    let F:=centeredVerticalStripDiskMap lo hi (H 0) ∘ H
    F 0=0 ∧ AnalyticOnNhd ℂ F complexUnitDisk ∧ MapsTo F complexUnitDisk complexUnitDisk ∧
      Tendsto (fun r=>Real.circleAverage (fun z=>1-‖F z‖^2) 0 r) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  intro F
  let s:=Real.pi/(hi-lo)
  let W:=fun z:ℂ=>Complex.exp ((s:ℂ)*I*(H z-(lo:ℂ)))
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have order:=lt_trans (range 0 zero).1 (range 0 zero).2
  have sp:0<s:=div_pos Real.pi_pos (sub_pos.mpr order)
  have span:s*(hi-lo)=Real.pi:=div_mul_cancel₀ _ (sub_ne_zero.mpr order.ne')
  have data(z:ℂ)(hz:z∈complexUnitDisk):
      0<(W z).im ∧ (W z).im/‖W z‖≤ s*((H z).re-lo) ∧ (W z).im/‖W z‖≤ s*(hi-(H z).re):=by
    let b:=s*((H z).re-lo)
    have bp:0<b:=mul_pos sp (sub_pos.mpr (range z hz).1)
    have rem:Real.pi-b=s*(hi-(H z).re):=by dsimp [b];linarith only [span]
    have bπ:b<Real.pi:=sub_pos.mp (rem ▸ mul_pos sp (sub_pos.mpr (range z hz).2))
    have value:(W z).im=Real.exp (-(s*(H z).im))*Real.sin b:=by
      dsimp only [W,b];rw [Complex.exp_im];simp [Complex.mul_re,Complex.mul_im]
    have norm:‖W z‖=Real.exp (-(s*(H z).im)):=by dsimp only [W];rw [Complex.norm_exp];simp [Complex.mul_re,Complex.mul_im]
    rw [value,norm,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    refine ⟨mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi bp bπ),Real.sin_le bp.le,?_⟩
    rw [←rem,←Real.sin_pi_sub b];exact Real.sin_le (sub_nonneg.mpr bπ.le)
  let c:=W 0
  have pc:0<c.im:=(data 0 zero).1
  let K:=4*c.im*((c.im+‖c‖)/c.im^2)
  have kp:0<K:=by dsimp only [K];positivity
  let b:=fun z:ℂ=>min ((H z).re-lo) (hi-(H z).re)
  have pdef(z:ℂ)(hz:z∈complexUnitDisk):‖F z‖<1 ∧ 0≤1-‖F z‖^2 ∧ 1-‖F z‖^2≤(K*s)*b z:=by
    have main:=upper_halfplane_centered_disk_radial_defect_le_sine (W z) c (data z hz).1 pc
    refine ⟨main.1,main.2.1,main.2.2.trans ?_⟩
    change K*((W z).im/‖W z‖)≤(K*s)*b z
    rw [mul_assoc K s]
    apply mul_le_mul_of_nonneg_left _ kp.le
    dsimp only [b]
    rw [mul_min_of_nonneg _ _ sp.le]
    exact le_min (data z hz).2.1 (data z hz).2.2
  have fa:AnalyticOnNhd ℂ F complexUnitDisk:=by
    intro z hz
    have wa:AnalyticAt ℂ W z:=((analyticAt_const.mul ((an z hz).sub analyticAt_const))).cexp
    have nz:W z-conj c≠0:=by
      intro eq
      have yy:=congrArg Complex.im (sub_eq_zero.mp eq)
      rw [conj_im] at yy;linarith [(data z hz).1]
    exact (wa.sub analyticAt_const).div (wa.sub analyticAt_const) nz
  refine ⟨by simp [F,centeredVerticalStripDiskMap],fa,fun z hz=>by simpa using (pdef z hz).1,?_⟩
  have ph:HarmonicOnNhd (fun z=>(H z).re) complexUnitDisk:=fun z hz=>(an z hz).harmonicAt_re
  have conc:=circle_means_of_distance_to_either_slab_face_tend_to_zero ph range disj
  have ub:Tendsto (fun r=>(K*s)*Real.circleAverage b 0 r) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa only [mul_zero] using conc.const_mul (K*s)
  apply squeeze_zero' _ _ ub
  all_goals
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with r r1 rp
    have sph:sphere (0:ℂ) r⊆complexUnitDisk:=sphere_subset_closedBall.trans (closedBall_subset_ball r1)
    have fc:ContinuousOn F (sphere 0 r):=fun z hz=>(fa z (sph hz)).continuousAt.continuousWithinAt
    have fi:CircleIntegrable (fun z=>1-‖F z‖^2) 0 r:=(continuousOn_const.sub (fc.norm.pow 2)).circleIntegrable rp.le
  · have non:=Real.circleAverage_mono (circleIntegrable_const (0:ℝ) 0 r) fi (fun z hz=>(pdef z (sph (by rwa [abs_of_pos rp] at hz))).2.1)
    simpa only [Real.circleAverage_const] using non
  · have hc:ContinuousOn (fun z=>(H z).re) (sphere 0 r):=fun z hz=>(ph _ (sph hz)).1.continuousAt.continuousWithinAt
    have bc:ContinuousOn b (sphere 0 r):=continuous_min.comp_continuousOn (f:=fun z:ℂ=>((H z).re-lo,hi-(H z).re)) ((hc.sub continuousOn_const).prodMk (continuousOn_const.sub hc))
    have bi:CircleIntegrable (fun z=>(K*s)*b z) 0 r:=(continuousOn_const.mul bc).circleIntegrable rp.le
    have up:=Real.circleAverage_mono fi bi (fun z hz=>(pdef z (sph (by rwa [abs_of_pos rp] at hz))).2.2)
    simpa only [show Real.circleAverage (fun z=>(K*s)*b z) 0 r=(K*s)*Real.circleAverage b 0 r from Real.circleAverage_fun_smul (a:=K*s) (f:=b)] using up
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_disjoint_slab_cayley_coordinate_is_inner_in_angular_mean
