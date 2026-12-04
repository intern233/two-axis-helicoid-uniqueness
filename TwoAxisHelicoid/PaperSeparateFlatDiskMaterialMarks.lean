import TwoAxisHelicoid.PaperTwoFlatDisksForceSeparateComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem PhysicalPlanarDiskFamily.separate_components_at_center
    {M:Type*} [TopologicalSpace M] [T2Space M] {Z:M→E3} {c n:E3} {unit:‖n‖=1} {r ε:ℝ} {k:ℕ}
    (F:PhysicalPlanarDiskFamily Z c unit r ε k) {x:E3} {d t:ℝ} (rp:0<r)
    (near:ε+dist c x<d) (dt:d≤t) (room:t+dist c x<r):
    (∀q:Fin k,dist (Z (F.mark q 0)) x<d) ∧
      (∀i j:Fin k,F.mark j 0∈connectedComponentIn (Z ⁻¹' ball x t) (F.mark i 0)→i=j):=by
  let W:=Z ⁻¹' ball x t
  have z0:(0:ℂ)∈ball (0:ℂ) r:=mem_ball_self rp
  have loc(j:Fin k):dist (Z (F.mark j 0)) x<d:=by
    have edge:=F.spatial j 0 z0
    rw [map_zero,add_zero] at edge
    have e:dist (Z (F.mark j 0)) c=|F.height j 0|:=by rw [edge,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,unit,mul_one]
    linarith only [e,dist_triangle (Z (F.mark j 0)) c x,F.short j 0 z0,near]
  refine ⟨loc,?_⟩
  intro i j hit
  by_contra ne
  apply disjoint_left.mp (F.disjoint ne) _ (show F.mark j 0∈F.mark j '' ball (0:ℂ) r from ⟨0,z0,rfl⟩)
  have inW:F.mark i 0∈W:=show dist (Z (F.mark i 0)) x<t from (loc i).trans_le dt
  apply material_parameter_disk_traps_component (F.mark i) room (F.continuous i) (F.openImage i) _ inW ⟨0,z0,rfl⟩ hit
  intro w hw hz
  obtain ⟨pj,pn,nonexp,_⟩:=concentrationPlaneProjection_properties unit
  have base:concentrationPlaneProjection unit (Z (F.mark i w)-c)=w:=by
    rw [F.spatial i w hw,show c+concentrationPlaneInclusion unit w+F.height i w • n-c=concentrationPlaneInclusion unit w+F.height i w • n by abel,
      map_add,map_smul,pj,pn,smul_zero,add_zero]
  have bd:=nonexp (Z (F.mark i w)-c)
  rw [base,←dist_eq_norm] at bd
  change dist (Z (F.mark i w)) x<t at hz
  linarith only [bd,dist_triangle (Z (F.mark i w)) x c,dist_comm x c,hz]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalPlanarDiskFamily.separate_components_at_center
