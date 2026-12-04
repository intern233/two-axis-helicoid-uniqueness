import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Two disjoint actual material graphs crossing a ball give a second true
connected component near its center, for every chosen material point. -/
theorem PhysicalPlanarDiskFamily.nearby_point_in_other_component
    {M:Type*} [TopologicalSpace M] [T2Space M] {Z:M→E3} {c n:E3} {unit:‖n‖=1} {r ε:ℝ} {k:ℕ}
    (F:PhysicalPlanarDiskFamily Z c unit r ε (k+2)) {d t:ℝ} {x:E3}
    (rp:0<r) (near:ε+dist c x<d) (dt:d≤t) (room:t+dist c x<r) (p:M):
    ∃q:M,Z q∈ball x d ∧ q∉connectedComponentIn (Z ⁻¹' ball x t) p:=by
  let W:=Z ⁻¹' ball x t
  let K:=fun j:Fin (k+2)=>F.mark j '' ball (0:ℂ) r
  have z0:(0:ℂ)∈ball (0:ℂ) r:=mem_ball_self rp
  have loc(j:Fin (k+2)):Z (F.mark j 0)∈ball x d:=by
    have edge:=F.spatial j 0 z0
    rw [map_zero,add_zero] at edge
    have e:dist (Z (F.mark j 0)) c=|F.height j 0|:=by rw [edge,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,unit,mul_one]
    apply mem_ball.mpr
    linarith only [e,dist_triangle (Z (F.mark j 0)) c x,F.short j 0 z0,near]
  obtain ⟨pj,pn,nonexp,_⟩:=concentrationPlaneProjection_properties unit
  have cap(j:Fin (k+2)):connectedComponentIn W (F.mark j 0)⊆K j:=by
    have inW:F.mark j 0∈W:=show Z (F.mark j 0)∈ball x t from ball_subset_ball dt (loc j)
    refine material_parameter_disk_traps_component (F.mark j) room (F.continuous j) (F.openImage j) ?_ inW ⟨0,z0,rfl⟩
    intro w hw hit
    have base:concentrationPlaneProjection unit (Z (F.mark j w)-c)=w:=by
      rw [F.spatial j w hw,show c+concentrationPlaneInclusion unit w+F.height j w • n-c=concentrationPlaneInclusion unit w+F.height j w • n by abel,
        map_add,map_smul,pj,pn,smul_zero,add_zero]
    have bd:=nonexp (Z (F.mark j w)-c)
    rw [base,←dist_eq_norm] at bd
    change dist (Z (F.mark j w)) x<t at hit
    linarith only [bd,dist_triangle (Z (F.mark j w)) x c,dist_comm x c,hit]
  let i:Fin (k+2):=⟨0,by omega⟩
  let j:Fin (k+2):=⟨1,by omega⟩
  have ne:i≠j:=by simp [i,j]
  by_cases h:F.mark i 0∈connectedComponentIn W p
  · refine ⟨F.mark j 0,loc j,?_⟩
    intro hh
    have inC:F.mark j 0∈connectedComponentIn W (F.mark i 0):=connectedComponentIn_eq h ▸ hh
    exact disjoint_left.mp (F.disjoint ne) (cap i inC) ⟨0,z0,rfl⟩
  · exact ⟨F.mark i 0,loc i,h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalPlanarDiskFamily.nearby_point_in_other_component
