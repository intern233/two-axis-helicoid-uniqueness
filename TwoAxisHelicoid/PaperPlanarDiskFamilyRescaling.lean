import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M:Type*} [TopologicalSpace M] {Z:M→E3} {c n:E3} {unit:‖n‖=1} {r ε:ℝ} {k:ℕ}

def PhysicalPlanarDiskFamily.dilate (F:PhysicalPlanarDiskFamily Z c unit r ε k) {b:ℝ} (bp:0<b):
    PhysicalPlanarDiskFamily (fun q=>b • Z q) (b • c) unit (b*r) (b*ε) k:=by
  let back:=fun z:ℂ=>b⁻¹ • z
  have maps:MapsTo back (ball (0:ℂ) (b*r)) (ball 0 r):=by
    intro z hz
    apply mem_ball_zero_iff.mpr
    change ‖b⁻¹ • z‖<r
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),inv_mul_lt_iff₀ bp]
    exact mem_ball_zero_iff.mp hz
  have onto:back '' ball (0:ℂ) (b*r)=ball 0 r:=by
    apply Subset.antisymm (image_subset_iff.mpr maps)
    intro z hz
    refine ⟨b • z,mem_ball_zero_iff.mpr ?_,inv_smul_smul₀ bp.ne' z⟩
    rw [norm_smul,Real.norm_of_nonneg bp.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) bp
  have cb:Continuous back:=continuous_const_smul _
  have ranges(q:Fin k):(F.mark q ∘ back) '' ball (0:ℂ) (b*r)=F.mark q '' ball (0:ℂ) r:=by rw [image_comp,onto]
  refine {
    height:=fun q z=>b*F.height q (back z)
    mark:=fun q=>F.mark q ∘ back
    continuous:=fun q=>(F.continuous q).comp cb.continuousOn maps
    openImage:=fun q=>(ranges q).symm ▸ F.openImage q
    disjoint:=fun q p ne=>by dsimp only;rw [ranges,ranges];exact F.disjoint ne
    short:=fun q z hz=>by rw [abs_mul,abs_of_pos bp];exact mul_lt_mul_of_pos_left (F.short q _ (maps hz)) bp
    spatial:=?_}
  intro q z hz
  change b • Z (F.mark q (back z))=_
  rw [F.spatial q _ (maps hz),smul_add,smul_add,smul_smul]
  change b • c+b • concentrationPlaneInclusion unit (b⁻¹ • z)+(b*F.height q (back z)) • n=_
  rw [map_smul,smul_inv_smul₀ bp.ne']

theorem PhysicalPlanarDiskFamily.large_center_normalization
    (b:ℝ) (bp:0<b) (F:PhysicalPlanarDiskFamily Z c unit (b/4) ε k):
    Nonempty (PhysicalPlanarDiskFamily (fun q=>b⁻¹ • Z q) (b⁻¹ • c) unit (1/4) (b⁻¹*ε) k):=by
  have D:=F.dilate (inv_pos.mpr bp)
  have rad:b⁻¹*(b/4)=1/4:=by field_simp
  exact ⟨rad ▸ D⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalPlanarDiskFamily.large_center_normalization
