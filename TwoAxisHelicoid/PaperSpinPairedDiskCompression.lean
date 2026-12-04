import TwoAxisHelicoid.PaperSpinFiniteDisjointDiskActions
import TwoAxisHelicoid.PaperSpinFullDiskCompression
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

theorem SpinParamDisk.apply_parameter_diffeomorphism (c:SpinParamDisk Y)
    (F:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ) {r:ℝ} (rr:r≤c.radius) (fix:∀z,r≤‖z‖→F z=z):
    ∃ H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y,(∀z∈c.chart.target,H (c.chart.symm z)=c.chart.symm (F z)) ∧
      ∀p∉c.disk c.radius,H p=p:=by
  have kt:closedBall (0:ℂ) r⊆c.chart.target:=(closedBall_subset_closedBall rr).trans c.domain
  have off:∀ z∉closedBall (0:ℂ) r,F z=z:=fun z hz=>fix z
    (le_of_lt (lt_of_not_ge (fun h=>hz (by simpa only [mem_closedBall,dist_zero_right] using h))))
  let H:=spinExtendChartDiffeomorphism c.chart F (isCompact_closedBall _ _) kt off
  refine ⟨H,?_,?_⟩
  · intro z hz
    change spinChartAct c.chart F (c.chart.symm z)=c.chart.symm (F z)
    exact (spinChartAct_in c.chart F (c.chart.map_target hz)).trans
      (congrArg (fun w=>c.chart.symm (F w)) (c.chart.right_inv hz))
  · intro p hp
    change spinChartAct c.chart F p=p
    by_cases h:p∈c.chart.source
    · have no:c.chart p∉closedBall (0:ℂ) r:=fun z=>hp ((c.disk_subset rr) ⟨c.chart p,z,c.chart.left_inv h⟩)
      rw [spinChartAct_in c.chart F h,off _ no]
      exact c.chart.left_inv h
    · exact spinChartAct_out c.chart F h

theorem spin_paired_disk_compression (c d:SpinParamDisk Y) {a e:ℝ} (ap:0<a) (ep:0<e)
    (ac:a<c.radius) (ad:a<d.radius):
    ∃ (C D:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (s:ℝ),0<s ∧ s<1 ∧ s*a<e ∧
      (∀z,‖z‖≤a→C (c.chart.symm z)=c.chart.symm (s • z)) ∧
      (∀z,‖z‖≤a→D (d.chart.symm z)=d.chart.symm (s • z)) ∧
      (∀p∉c.disk c.radius,C p=p) ∧ (∀p∉d.disk d.radius,D p=p):=by
  obtain ⟨F,s,sp,s1,se,eqF,off⟩:=spin_full_disk_compression ap (lt_min ac ad) ep
  obtain ⟨C,Cnear,Coff⟩:=c.apply_parameter_diffeomorphism F (min_le_left _ _) off
  obtain ⟨D,Dnear,Doff⟩:=d.apply_parameter_diffeomorphism F (min_le_right _ _) off
  have domain (p:SpinParamDisk Y) (ineq:a<p.radius) (z:ℂ) (h:‖z‖≤a):z∈p.chart.target:=
    p.domain (by simpa only [mem_closedBall,dist_zero_right] using h.trans ineq.le)
  exact ⟨C,D,s,sp,s1,se,
    fun z h=>(Cnear z (domain c ac z h)).trans (congrArg (fun w=>c.chart.symm w) (eqF z h)),
    fun z h=>(Dnear z (domain d ad z h)).trans (congrArg (fun w=>d.chart.symm w) (eqF z h)),Coff,Doff⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_paired_disk_compression
