import TwoAxisHelicoid.PoissonDiskBoundary
import TwoAxisHelicoid.DiskMobiusDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Real MeasureTheory
open scoped Topology

/-- Poisson extension on any strictly interior circle of the smaller
distance to either face of a bounded harmonic strip. Pulling its radius
back to one gives a family on a single fixed conformal disk. -/
theorem minorant_poisson_extension_on_interior_circles
    {h:ℂ→ℝ}{lo hi:ℝ}(ph:HarmonicOnNhd h complexUnitDisk)
    (range:∀z∈complexUnitDisk,h z∈Ioo lo hi){r:ℝ}(rp:0<r)(r1:r<1):
    let b:=fun w=>min (h w-lo) (hi-h w)
    let V:=fun z:ℂ=>diskPoissonValue b 0 r ((r:ℂ)*z)
    HarmonicOnNhd V complexUnitDisk ∧ V 0=Real.circleAverage b 0 r ∧
      ∀z∈complexUnitDisk,0≤V z ∧ V z≤h ((r:ℂ)*z)-lo ∧ V z≤hi-h ((r:ℂ)*z):=by
  intro b V
  have closedSub:closedBall (0:ℂ) r⊆complexUnitDisk:=closedBall_subset_ball r1
  have sph:sphere (0:ℂ) r⊆complexUnitDisk:=sphere_subset_closedBall.trans closedSub
  have left:HarmonicOnNhd (fun z=>h z-lo) (closedBall 0 r):=fun z hz=>(ph z (closedSub hz)).sub (harmonicAt_const lo)
  have right:HarmonicOnNhd (fun z=>hi-h z) (closedBall 0 r):=fun z hz=>(harmonicAt_const hi).sub (ph z (closedSub hz))
  have bc:ContinuousOn b (sphere 0 r):=by
    intro z hz
    have l:ContinuousAt (fun q=>h q-lo) z:=(left z (sphere_subset_closedBall hz)).1.continuousAt
    have r':ContinuousAt (fun q=>hi-h q) z:=(right z (sphere_subset_closedBall hz)).1.continuousAt
    exact (show ContinuousAt b z from continuous_min.continuousAt.comp (l.prodMk r')).continuousWithinAt
  have inner(z:ℂ)(hz:z∈complexUnitDisk):(r:ℂ)*z∈ball (0:ℂ) r:=by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    exact mul_lt_of_lt_one_right rp (by simpa using hz)
  have hv:HarmonicOnNhd (diskPoissonValue b 0 r) (ball 0 r):=disk_poisson_value_harmonic rp bc
  obtain ⟨F,an,re⟩:=hv.exists_analyticOnNhd_ball_re_eq
  have vp:HarmonicOnNhd V complexUnitDisk:=by
    intro z hz
    let P:=fun v:ℂ=>(r:ℂ)*v
    have a:AnalyticAt ℂ (F ∘ P) z:=(an _ (inner z hz)).comp (f:=P) (analyticAt_const.mul analyticAt_id)
    have e:V=ᶠ[𝓝 z] fun w=>(F (P w)).re:=Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>(re (inner w hw)).symm)
    exact (harmonicAt_congr_nhds e).mpr a.harmonicAt_re
  refine ⟨vp,?_,?_⟩
  · change diskPoissonValue b 0 r ((r:ℂ)*0)=_
    rw [mul_zero]
    unfold diskPoissonValue
    apply Real.circleAverage_congr_sphere
    intro z hz
    have nz:z≠0:=by
      intro eq;subst z
      have heq:dist (0:ℂ) 0=|r|:=hz
      rw [dist_self,abs_of_pos rp] at heq
      exact rp.ne' heq.symm
    simp [poissonKernel_def,nz]
  · intro z hz
    let w:=(r:ℂ)*z
    have wr:w∈ball (0:ℂ) r:=inner _ hz
    let P:=poissonKernel (0:ℂ) w
    have pc:ContinuousOn P (sphere 0 r):=continuousOn_disk_poisson_kernel wr
    have lc:ContinuousOn (fun z=>h z-lo) (sphere 0 r):=fun q hq=>(left q (sphere_subset_closedBall hq)).1.continuousAt.continuousWithinAt
    have rc:ContinuousOn (fun z=>hi-h z) (sphere 0 r):=fun q hq=>(right q (sphere_subset_closedBall hq)).1.continuousAt.continuousWithinAt
    have bi:CircleIntegrable (fun q=>P q*b q) 0 r:=(pc.mul bc).circleIntegrable rp.le
    have li:CircleIntegrable (fun q=>P q*(h q-lo)) 0 r:=(pc.mul lc).circleIntegrable rp.le
    have ri:CircleIntegrable (fun q=>P q*(hi-h q)) 0 r:=(pc.mul rc).circleIntegrable rp.le
    have L:Real.circleAverage (fun q=>P q*(h q-lo)) 0 r=h w-lo:=left.circleAverage_poissonKernel_smul wr
    have R:Real.circleAverage (fun q=>P q*(hi-h q)) 0 r=hi-h w:=right.circleAverage_poissonKernel_smul wr
    have orig{q:ℂ}(qr:q∈sphere (0:ℂ) |r|):q∈sphere (0:ℂ) r:=by rwa [abs_of_pos rp] at qr
    have positive(q:ℂ)(qr:q∈sphere (0:ℂ) |r|):0≤P q:=disk_poisson_kernel_nonnegative wr (orig qr)
    have nonneg:=Real.circleAverage_mono (circleIntegrable_const (0:ℝ) 0 r) bi (fun q qr=>mul_nonneg (positive _ qr) (le_min (sub_nonneg.mpr (range _ (sph (orig qr))).1.le) (sub_nonneg.mpr (range _ (sph (orig qr))).2.le)))
    rw [Real.circleAverage_const] at nonneg
    exact ⟨nonneg,(Real.circleAverage_mono bi li (fun q qr=>mul_le_mul_of_nonneg_left (min_le_left _ _) (positive q qr))).trans_eq L,
      (Real.circleAverage_mono bi ri (fun q qr=>mul_le_mul_of_nonneg_left (min_le_right _ _) (positive q qr))).trans_eq R⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minorant_poisson_extension_on_interior_circles
