import TwoAxisHelicoid.PaperOneNonfillableEndHasACommonCountableExceptionalHeightSetIndependentOfAllTestRadiiIncludingRadiiDependingArbitrarilyOnEachPhysicalHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace
/-- The lateral surface, including both boundary circles of the chosen physical height slab. -/
def projectedCylinderInHeightWindow (m:E3)(r l u:ℝ):Set E3:={p|‖p-inner ℝ p m • m‖=r ∧ inner ℝ p m∈Icc l u}
theorem projectedCylinderInHeightWindow_isCompact (m:E3)(unit:‖m‖=1)(r l u:ℝ):
    IsCompact (projectedCylinderInHeightWindow m r l u):=by
  have ch:Continuous (fun p:E3=>inner ℝ p m):=continuous_id.inner continuous_const
  have cp:Continuous (fun p:E3=>‖p-inner ℝ p m • m‖):=(continuous_id.sub (ch.smul continuous_const)).norm
  have closed:IsClosed (projectedCylinderInHeightWindow m r l u):=(isClosed_eq cp continuous_const).inter (isClosed_Icc.preimage ch)
  apply isCompact_of_isClosed_isBounded closed
  apply (isBounded_closedBall (x:=(0:E3)) (r:=r+|l|+|u|)).subset
  rintro p ⟨rad,lo,hi⟩
  apply mem_closedBall_zero_iff.mpr
  have db:=norm_add_le (p-inner ℝ p m • m) (inner ℝ p m • m)
  rw [sub_add_cancel,rad,norm_smul,Real.norm_eq_abs,unit,mul_one] at db
  have hh:|inner ℝ p m|≤|l|+|u|:=abs_le.mpr ⟨by linarith only [lo,neg_abs_le l,abs_nonneg u],by linarith only [hi,le_abs_self u,abs_nonneg l]⟩
  linarith
theorem lateral_projection_squared_add_height_squared_is_the_actual_spatial_radius_squared (m:E3)(unit:‖m‖=1)(p:E3):
    ‖p-inner ℝ p m • m‖^2+(inner ℝ p m)^2=‖p‖^2:=by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs]
  ring
theorem on_an_actual_fixed_height_plane_all_distinct_physical_sphere_crossings_at_its_pythagorean_radius_are_distinct_crossings_of_the_lateral_projected_cylinder
    {M:Set E3}(m:E3)(unit:‖m‖=1){r l u c:ℝ}(rp:0≤r)(cc:c∈Icc l u)(n:ℕ)
    (hit:c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p m) (M∩sphere 0 (Real.sqrt (r^2+c^2))) n):
    c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p m) (M∩projectedCylinderInHeightWindow m r l u) n:=by
  obtain ⟨p,ip,law⟩:=hit
  refine ⟨p,ip,?_⟩
  intro j
  obtain ⟨⟨orig,hs⟩,lev⟩:=law j
  change inner ℝ (p j) m=c at lev
  have sqr:=lateral_projection_squared_add_height_squared_is_the_actual_spatial_radius_squared m unit (p j)
  rw [lev,mem_sphere_zero_iff_norm.mp hs,Real.sq_sqrt (by positivity)] at sqr
  refine ⟨⟨orig,?_,lev ▸ cc⟩,lev⟩
  change ‖p j-inner ℝ (p j) m • m‖=r
  rw [lev]
  exact (sq_eq_sq₀ (norm_nonneg _) rp).mp (by linarith only [sqr])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_an_actual_fixed_height_plane_all_distinct_physical_sphere_crossings_at_its_pythagorean_radius_are_distinct_crossings_of_the_lateral_projected_cylinder
