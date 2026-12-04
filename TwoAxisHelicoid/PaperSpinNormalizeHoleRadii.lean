import TwoAxisHelicoid.PaperSpinSphereDiskNormalization
import TwoAxisHelicoid.PaperSpinTransportSphereDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
namespace SpinParamDisk
variable (C:SpinParamDisk Y)

def unitAt {r:ℝ} (rp:0<r):SpinParamDisk Y:=by
  let M:=(spinComplexScale (r:ℂ) (Complex.ofReal_ne_zero.mpr rp.ne')).symm.toPartialDiffeomorph
  let S:=spinUnderlyingRealChart M
  let P:=C.chart.trans S
  have applied (z:ℂ):S.symm z=z*(r:ℂ):=rfl
  have origin:S.symm 0=0:=(applied _).trans (zero_mul _)
  have sdet:0<LinearMap.det (mfderiv Rp Rp S.symm 0).toLinearMap:=spinHolomorphicChart_positive M (mem_univ _)
  have dc:MDifferentiableAt Rp Rp C.chart.symm (S.symm 0):=by
    rw [origin];exact (C.inverse_smooth C.zero_target).mdifferentiableAt (by simp)
  refine ⟨P,C.radius/r,div_pos C.radius_pos rp,?_,?_⟩
  · intro z hz
    refine ⟨mem_univ _,C.domain ?_⟩
    change S.symm z∈closedBall (0:ℂ) C.radius
    rw [applied,mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
    exact (le_div_iff₀ rp).mp (by simpa only [mem_closedBall,dist_zero_right] using hz)
  · change 0<LinearMap.det (mfderiv Rp Rp (C.chart.symm ∘ S.symm) 0).toLinearMap
    rw [spinPlaneDet_comp (0:ℂ) dc (((S.symm.contMDiffOn_toFun _ (mem_univ _)).contMDiffAt (S.open_target.mem_nhds (mem_univ _))).mdifferentiableAt (by simp)),origin]
    exact mul_pos C.orientation sdet

theorem unitAt_inverse {r:ℝ} (rp:0<r) (z:ℂ):(C.unitAt rp).chart.symm z=C.chart.symm (z*(r:ℂ)):=rfl

theorem unitAt_full_disk {r:ℝ} (rp:0<r):(C.unitAt rp).disk (C.unitAt rp).radius=C.disk C.radius:=by
  ext p;constructor
  · rintro ⟨z,hz,rfl⟩
    change dist z 0≤C.radius/r at hz
    refine ⟨z*(r:ℂ),?_,rfl⟩
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
    exact (le_div_iff₀ rp).mp (by simpa only [dist_zero_right] using hz)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z/(r:ℂ),?_,congrArg C.chart.symm (div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr rp.ne'))⟩
    change dist (z/(r:ℂ)) 0≤C.radius/r
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le]
    exact div_le_div_of_nonneg_right (by simpa only [mem_closedBall,dist_zero_right] using hz) rp.le

theorem unitAt_room {r:ℝ} (rp:0<r) (hr:r<C.radius):1<(C.unitAt rp).radius:=by
  change 1<C.radius/r
  exact (one_lt_div rp).mpr hr

end SpinParamDisk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.unitAt_full_disk
