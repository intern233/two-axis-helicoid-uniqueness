import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace
/-- Cartesian graph disks of the actual embedded surface meet a single prescribed
line in as many distinct material points as there are disks. -/
theorem PhysicalPlanarDiskFamily.fixed_normal_fiber_hits {M:Type*} [TopologicalSpace M]
    {Z:M→E3} (inj:Injective Z) {x c n:E3} {unit:‖n‖=1} {r ε:ℝ} {m:ℕ}
    (F:PhysicalPlanarDiskFamily Z c unit r ε m) (same:inner ℝ x n=inner ℝ c n) (near:dist x c<r)
    (k:ℕ) (km : k ≤ m):
    ∃T:Finset ℝ,T.card=k ∧ ∀t∈T,|t|<ε ∧ x+t • n∈range Z:=by
  classical
  have sub:x-c∈normalReferencePlane n:=(normalReferencePlane_mem n _).mpr (by rw [inner_sub_left,same,sub_self])
  let E:=normalReferencePlaneCoordinates unit
  let v:normalReferencePlane n:=⟨x-c,sub⟩
  let w:=E.symm v
  have head:concentrationPlaneInclusion unit w=x-c:=by change ((E (E.symm v):normalReferencePlane n):E3)=x-c;rw [E.apply_symm_apply]
  have small:w∈ball (0:ℂ) r:=mem_ball_zero_iff.mpr (by change ‖E.symm v‖<r;rw [E.symm.norm_map];exact near)
  let f:Fin k→Fin m:=Fin.castLE km
  let h:=fun i:Fin k=>F.height (f i) w
  have loc(i:Fin k):Z (F.mark (f i) w)=x+h i • n:=by rw [F.spatial _ _ small,head]; abel
  have unique:Injective h:=by
    intro i j eq
    have ij:F.mark (f i) w=F.mark (f j) w:=inj (by rw [loc,loc,eq])
    by_contra miss
    have dis:=F.disjoint (show f i≠f j from fun e=>miss (Fin.ext (congrArg (fun j:Fin m=>j.val) e)))
    exact disjoint_left.mp dis ⟨w,small,ij⟩ ⟨w,small,rfl⟩
  refine ⟨Finset.univ.image h,?_,?_⟩
  · rw [Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_fin]
  · intro t ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht
    exact ⟨F.short _ _ small,⟨_,loc i⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalPlanarDiskFamily.fixed_normal_fiber_hits
