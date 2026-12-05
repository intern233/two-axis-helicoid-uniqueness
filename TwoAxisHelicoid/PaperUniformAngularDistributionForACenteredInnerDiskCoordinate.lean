import TwoAxisHelicoid.PaperContinuousTestsVanishingOnCircleBoundedByRadialDefect
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology
/-- A centered analytic disk map with vanishing angular radial defect
pushes the limiting circular averages to normalized Lebesgue measure on
the entire target circle, for every continuous test on the closed disk. -/
theorem centered_analytic_disk_with_vanishing_defect_has_uniform_full_boundary_law
    {F:ℂ→ℂ}(zero:F 0=0)(an:AnalyticOnNhd ℂ F complexUnitDisk)(m:MapsTo F complexUnitDisk complexUnitDisk)
    (defect:Tendsto (fun r=>Real.circleAverage (fun z=>1-‖F z‖^2) 0 r) (𝓝[<] (1:ℝ)) (𝓝 0))
    (f:ℂ→ℝ)(cf:ContinuousOn f (closedBall 0 1)):
    Tendsto (fun r=>Real.circleAverage (f ∘ F) 0 r) (𝓝[<] (1:ℝ)) (𝓝 (Real.circleAverage f 0 1)):=by
  obtain ⟨u,uh,uc,ub⟩:=continuous_disk_dirichlet_solution (c:=(0:ℂ)) zero_lt_one (cf.mono sphere_subset_closedBall)
  have ucl:HarmonicContOnCl u (ball (0:ℂ) |(1:ℝ)|):=by
    rw [abs_one];exact ⟨uh,by rw [closure_ball _ one_ne_zero];exact uc⟩
  have avgf:Real.circleAverage f 0 1=u 0:=by
    rw [←ucl.circleAverage_eq]
    exact Real.circleAverage_congr_sphere (fun z hz=>(ub (by simpa only [abs_one] using hz)).symm)
  obtain ⟨g,ga,gr⟩:=uh.exists_analyticOnNhd_ball_re_eq
  have perm:HarmonicOnNhd (u ∘ F) complexUnitDisk:=by
    intro z hz
    have a:AnalyticAt ℂ (g ∘ F) z:=(ga _ (m hz)).comp (f:=F) (an z hz)
    have e:u ∘ F=ᶠ[𝓝 z] fun w=>(g (F w)).re:=Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>(gr (m hw)).symm)
    exact (harmonicAt_congr_nhds e).mpr a.harmonicAt_re
  let d:=fun z=>f z-u z
  have dc:ContinuousOn d (closedBall 0 1):=cf.sub uc
  have bd:∀z∈sphere (0:ℂ) 1,d z=0:=fun z hz=>sub_eq_zero.mpr (ub hz).symm
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨K,_,ctrl⟩:=continuous_boundary_zero_test_is_bounded_by_radial_defect d dc bd (half_pos ep)
  let B:=fun z:ℂ=>1-‖F z‖^2
  have tail:Tendsto (fun r=>K*Real.circleAverage B 0 r) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa only [mul_zero] using defect.const_mul K
  filter_upwards [tail (Iio_mem_nhds (half_pos ep)),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with r small r1 rp
  have sph:sphere (0:ℂ) r⊆complexUnitDisk:=sphere_subset_closedBall.trans (closedBall_subset_ball r1)
  have fs:ContinuousOn F (sphere 0 r):=fun z hz=>(an z (sph hz)).continuousAt.continuousWithinAt
  have rng:MapsTo F (sphere 0 r) (closedBall 0 1):=fun z hz=>ball_subset_closedBall (m (sph hz))
  have fc:ContinuousOn (f ∘ F) (sphere 0 r):=cf.comp fs rng
  have cu:ContinuousOn (u ∘ F) (sphere 0 r):=uc.comp fs rng
  have cd:ContinuousOn (d ∘ F) (sphere 0 r):=dc.comp fs rng
  have cb:ContinuousOn B (sphere 0 r):=continuousOn_const.sub (fs.norm.pow 2)
  have cr:ContinuousOn (fun z=>K*B z) (sphere 0 r):=continuousOn_const.mul cb
  have cr':ContinuousOn (fun z=>ε/2+K*B z) (sphere 0 r):=continuousOn_const.add cr
  have bnd:=Real.circleAverage_mono (cd.abs.circleIntegrable rp.le) (cr'.circleIntegrable rp.le)
    (fun z hz=>ctrl (F z) (rng (by rwa [abs_of_pos rp] at hz)))
  have sub:Real.circleAverage (d ∘ F) 0 r=Real.circleAverage (f ∘ F) 0 r-Real.circleAverage (u ∘ F) 0 r:=
    Real.circleAverage_fun_sub (fc.circleIntegrable rp.le) (cu.circleIntegrable rp.le)
  have umean:Real.circleAverage (u ∘ F) 0 r=u 0:=by
    have uh':HarmonicOnNhd (u ∘ F) (closedBall 0 |r|):=by rw [abs_of_pos rp];exact perm.mono (closedBall_subset_ball r1)
    simpa only [Function.comp_apply,zero] using uh'.circleAverage_eq
  have plus:Real.circleAverage (fun z=>ε/2+K*B z) 0 r=ε/2+K*Real.circleAverage B 0 r:=by
    rw [Real.circleAverage_fun_add (circleIntegrable_const (ε/2) 0 r) (cr.circleIntegrable rp.le),Real.circleAverage_const]
    congr 1
    exact Real.circleAverage_fun_smul (a:=K) (f:=B)
  have absavg:=(Real.abs_circleAverage_le_circleAverage_abs (f:=d ∘ F) (c:=0) (R:=r)).trans (bnd.trans_eq plus)
  rw [Real.dist_eq,avgf,←umean,←sub]
  exact absavg.trans_lt (by change K*Real.circleAverage B 0 r<ε/2 at small;linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.centered_analytic_disk_with_vanishing_defect_has_uniform_full_boundary_law
