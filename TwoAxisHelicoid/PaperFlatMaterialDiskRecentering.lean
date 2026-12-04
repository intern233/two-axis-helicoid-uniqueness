import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- A change of the disk center within the horizontal plane preserves every
actual sheet and the openness of its smaller physical parameter image. -/
def PhysicalPlanarDiskFamily.recenter
    {M:Type*} [TopologicalSpace M] {Z:M→E3} (cont:Continuous Z) {x c n:E3} {unit:‖n‖=1} {r r' ε:ℝ} {k:ℕ}
    (F:PhysicalPlanarDiskFamily Z c unit r ε k) (same:inner ℝ x n=inner ℝ c n) (room:r'+dist x c<r):
    PhysicalPlanarDiskFamily Z x unit r' ε k:=by
  let E:=normalReferencePlaneCoordinates unit
  have sub:x-c∈normalReferencePlane n:=(normalReferencePlane_mem n _).mpr (by rw [inner_sub_left,same,sub_self])
  let w:=E.symm ⟨x-c,sub⟩
  let J:=concentrationPlaneInclusion unit
  let P:=concentrationPlaneProjection unit
  have head:J w=x-c:=by change ((E (E.symm ⟨x-c,sub⟩):normalReferencePlane n):E3)=x-c;rw [E.apply_symm_apply]
  have wn:‖w‖=dist x c:=E.symm.norm_map _
  have domain:MapsTo (fun z:ℂ=>z+w) (ball 0 r') (ball 0 r):=by
    intro z hz
    exact mem_ball_zero_iff.mpr (by linarith only [norm_add_le z w,wn,room,mem_ball_zero_iff.mp hz])
  obtain ⟨pj,pn,_,_⟩:=concentrationPlaneProjection_properties unit
  have recover(i:Fin k)(v:ℂ)(hv:v∈ball (0:ℂ) r):P (Z (F.mark i v)-c)=v:=by
    rw [F.spatial i v hv,show c+concentrationPlaneInclusion unit v+F.height i v • n-c=concentrationPlaneInclusion unit v+F.height i v • n by abel,
      map_add,map_smul,pj,pn,smul_zero,add_zero]
  have image(i:Fin k):(fun z:ℂ=>F.mark i (z+w)) '' ball (0:ℂ) r'=
      F.mark i '' ball 0 r ∩ (fun t=>P (Z t-c)-w) ⁻¹' ball 0 r':=by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z+w,domain hz,rfl⟩,by change P (Z (F.mark i (z+w))-c)-w∈ball (0:ℂ) r';rwa [recover _ _ (domain hz),add_sub_cancel_right]⟩
    · rintro ⟨⟨q,hq,rfl⟩,back⟩
      change P (Z (F.mark i q)-c)-w∈ball 0 r' at back
      rw [recover _ _ hq] at back
      exact ⟨q-w,back,by simp only [sub_add_cancel]⟩
  refine {
    height:=fun i z=>F.height i (z+w)
    mark:=fun i z=>F.mark i (z+w)
    continuous:=fun i=>(F.continuous i).comp (continuous_id.add_const w).continuousOn domain
    openImage:=fun i=>by rw [image];exact (F.openImage i).inter (isOpen_ball.preimage ((P.continuous.comp (cont.sub continuous_const)).sub continuous_const))
    disjoint:=fun i j ne=>by dsimp only;rw [image,image];exact (F.disjoint ne).mono inter_subset_left inter_subset_left
    short:=fun i z hz=>F.short i _ (domain hz)
    spatial:=?_}
  intro i z hz
  rw [F.spatial i _ (domain hz),map_add,show concentrationPlaneInclusion unit w=x-c from head]
  abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalPlanarDiskFamily.recenter
