import TwoAxisHelicoid.PaperSpinParametrizedDiskCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
namespace SpinParamDisk
variable (c d:SpinParamDisk Y) (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y)

def transfer:ℂ→ℂ:=d.chart ∘ H ∘ c.chart.symm

theorem transfer_center (same:H c.center=d.center):c.transfer d H 0=0:=
  (congrArg d.chart same).trans d.center_zero

theorem transfer_read_smooth (same:H c.center=d.center):∀ᶠ z in 𝓝 (0:ℂ),ContDiffAt ℝ ∞ (c.transfer d H) z:=by
  have good:H (c.chart.symm 0)∈d.chart.source:=same ▸ d.center_source
  have ct:=H.continuous.continuousAt.comp (c.chart.toOpenPartialHomeomorph.continuousAt_symm c.zero_target)
  filter_upwards [c.chart.open_target.mem_nhds c.zero_target,ct (d.chart.open_source.mem_nhds good)] with z cz dz
  exact ((d.chart_smooth dz).comp z ((H.contMDiff _).comp z (c.inverse_smooth cz))).contDiffAt

theorem transfer_positive (same:H c.center=d.center)
    (ori:0<LinearMap.det (mfderiv Rp Rp H c.center).toLinearMap):
    0<LinearMap.det (fderiv ℝ (c.transfer d H) 0).toLinearMap := by
  let F:SpinPlaneLinear:=mfderiv Rp Rp d.chart d.center
  let G:SpinPlaneLinear:=mfderiv Rp Rp H c.center
  let J:SpinPlaneLinear:=mfderiv Rp Rp c.chart.symm (0:ℂ)
  have dc:MDifferentiableAt Rp Rp d.chart (H c.center):=same ▸ (d.chart_smooth d.center_source).mdifferentiableAt (by simp)
  have dh:MDifferentiableAt Rp Rp H (c.chart.symm (0:ℂ)):=H.contMDiff.mdifferentiable (by simp) c.center
  have di:MDifferentiableAt Rp Rp c.chart.symm (0:ℂ):=(c.inverse_smooth c.zero_target).mdifferentiableAt (by simp)
  have eq:(fderiv ℝ (c.transfer d H) 0).toLinearMap=F.toLinearMap.comp (G.toLinearMap.comp J.toLinearMap):=by
    ext v
    have chain:=mfderiv_comp_apply (0:ℂ) dc (dh.comp (0:ℂ) di) v
    have inside:=mfderiv_comp_apply (0:ℂ) dh di v
    have combine:=chain.trans (congrArg (fun (u:ℂ)=>mfderiv Rp Rp d.chart (H c.center) u) inside)
    change mfderiv Rp Rp (c.transfer d H) 0 v=mfderiv Rp Rp d.chart (H c.center)
      (mfderiv Rp Rp H c.center (mfderiv Rp Rp c.chart.symm (0:ℂ) v)) at combine
    rw [mfderiv_eq_fderiv,same] at combine
    exact combine
  rw [eq,LinearMap.det_comp,LinearMap.det_comp]
  exact mul_pos d.forward_orientation (mul_pos ori c.orientation)

variable [T2Space Y]

/-- A compactly supported correction in the target disk matches both
parametrizations on a neighborhood of zero, after the centers agree. -/
theorem align_germ (same:H c.center=d.center) (ori:0<LinearMap.det (mfderiv Rp Rp H c.center).toLinearMap):
    ∃ J:Y ≃ₘ^∞⟮Rp,Rp⟯ Y,
      (∀ᶠ z in 𝓝 (0:ℂ),J (H (c.chart.symm z))=d.chart.symm z) ∧
      ∀p∉d.disk d.radius,J p=p:= by
  obtain ⟨F,germ,off⟩:=spin_extend_positive_plane_germ (c.transfer_center d H same) (c.transfer_read_smooth d H same)
    (c.transfer_positive d H same ori) d.radius_pos
  have fixed:∀z∉closedBall (0:ℂ) d.radius,F z=z:=fun z hz=>off z
    (le_of_lt (lt_of_not_ge (fun h=>hz (by simpa only [mem_closedBall,dist_zero_right] using h))))
  have invfixed:=fun z h=>spinDiffeo_inverse_fixed F fixed (z:=z) h
  let J:=spinExtendChartDiffeomorphism d.chart F.symm (isCompact_closedBall _ _) d.domain invfixed
  have in0:H (c.chart.symm 0)∈d.chart.source:=same ▸ d.center_source
  have ct:=H.continuous.continuousAt.comp (c.chart.toOpenPartialHomeomorph.continuousAt_symm c.zero_target)
  refine ⟨J,?_,?_⟩
  · filter_upwards [germ,ct (d.chart.open_source.mem_nhds in0)] with z fz dz
    change spinChartAct d.chart F.symm (H (c.chart.symm z))=d.chart.symm z
    have source:H (c.chart.symm z)∈d.chart.source:=dz
    rw [spinChartAct_in d.chart F.symm source]
    apply congrArg (fun w=>d.chart.symm w)
    exact (congrArg (fun w=>F.symm w) fz.symm).trans (F.symm_apply_apply z)
  · intro p hp
    change spinChartAct d.chart F.symm p=p
    by_cases ps:p∈d.chart.source
    · have nk:d.chart p∉closedBall (0:ℂ) d.radius:=fun h=>hp ⟨d.chart p,h,d.chart.left_inv ps⟩
      rw [spinChartAct_in d.chart F.symm ps,invfixed _ nk]
      exact d.chart.left_inv ps
    · exact spinChartAct_out d.chart F.symm ps

end SpinParamDisk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.align_germ
