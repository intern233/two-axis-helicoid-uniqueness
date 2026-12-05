import TwoAxisHelicoid.PaperTrueMovingProjectionDiskAtDeepMinima
import TwoAxisHelicoid.PaperPhysicalPathCrossesMaterialGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- A true radius-minimizing outer component separates the physical
origin from every point above its graph, inside each fixed rescaled ball. -/
theorem true_deep_minima_separate_outer_caps_from_core
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (R:ℕ→ℝ)(p:ℕ→s.carrier)(rp:∀i,0<R i)(grow:Tendsto R atTop atTop)
    (miss:∀i,p i∉connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 (R i)) core):
    let X:=coordinateToEuclidean ∘ s.position
    let d:=fun i=>‖X (p i)‖
    let Y:=fun i (q:s.carrier)=>(d i)⁻¹ • X q
    let v:=fun i=>Y i (p i)
    Tendsto d atTop atTop→Tendsto (fun i=>d i/R i) atTop (𝓝 0)→
    (∀i (w:ℂ),inner ℝ (X (p i)) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ (p i)).symm) ((chartAt ℂ (p i)) (p i)) w))=0)→
    ∀A:ℝ,0<A→∀δ:ℝ,0<δ→∀ᶠ i:ℕ in atTop,∀q:s.carrier,1+δ≤ inner ℝ (Y i q) (v i)→
      ∀γ:Path core q,¬(∀t,‖Y i (γ t)‖<A):=by
  intro X d Y v high ratio ort A ap δ ep
  let e:=min δ (1/4:ℝ)
  have ee:0<e:=lt_min ep (by norm_num)
  have cards:=actual_deep_ball_minima_carry_projected_graph_disks s core normal R p grow miss high ratio ort (A+2) (by linarith) e ee
  have init:Tendsto (fun i=>Y i core) atTop (𝓝 0):=by simpa only [Y,Function.comp_apply,zero_smul] using (tendsto_inv_atTop_zero.comp high).smul_const (X core)
  have low:Tendsto (fun i=>A*(d i/R i)) atTop (𝓝 0):=by simpa only [mul_zero] using ratio.const_mul A
  filter_upwards [cards,high.eventually_gt_atTop 0,init.norm.eventually (by simpa using (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))),
    low.eventually (gt_mem_nhds zero_lt_one)] with i row dp start small
  obtain ⟨f,_,fc,spec⟩:=row
  have unit:‖v i‖=1:=(original_radial_critical_point_has_radial_normal s normal (p i) dp (ort i)).1
  have cont:Continuous (Y i):=by change Continuous (fun q=>(d i)⁻¹ • X q);exact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul ((d i)⁻¹)
  have inject:Injective (Y i):=(smul_right_injective E3 (inv_pos.mpr dp).ne').comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  intro q level γ stays
  have ux(t):X (γ t)∈ball 0 (R i):=by
    apply mem_ball_zero_iff.mpr
    have raw':‖X (γ t)‖=d i*‖Y i (γ t)‖:=by change _=d i*‖(d i)⁻¹ • _‖;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le),←mul_assoc,mul_inv_cancel₀ dp.ne',one_mul]
    rw [raw']
    have bnd:A*d i<R i:=by
      have h:(A*d i)/R i<1:=by rwa [mul_div_assoc]
      exact (div_lt_one (rp i)).mp h
    exact ((mul_lt_mul_of_pos_left (stays t) dp).trans_eq (mul_comm _ _)).trans bnd
  have pathin(t):γ t∈connectedComponentIn (X ⁻¹' ball 0 (R i)) core:=by
    apply (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩ _ (mem_range_self t)
    rintro _ ⟨t,rfl⟩
    exact ux t
  obtain ⟨t,u,hu,ortU,meet⟩:=physical_path_crosses_projected_material_disk (Y i) cont γ (v i) unit f fc
    (fun u hu tu=>let h:=spec u (mem_ball_zero_iff.mp hu) tu;⟨h.2.1,h.2.2.2⟩)
    (fun t=>by have h:=norm_sub_le (Y i (γ t)) (v i);rw [unit] at h;linarith only [h,stays t])
    (by have h:=real_inner_le_norm (Y i core) (v i);rw [unit,mul_one] at h;linarith only [h,start,min_le_right δ (1/4:ℝ)])
    (by linarith only [level,min_le_left δ (1/4:ℝ)])
  have inV:γ t∈connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i):=inject meet ▸ (spec u (mem_ball_zero_iff.mp hu) ortU).1
  have same:connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)=connectedComponentIn (X ⁻¹' ball 0 (R i)) core:=(connectedComponentIn_eq inV).trans (connectedComponentIn_eq (pathin t)).symm
  exact miss i (same ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,inV⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_deep_minima_separate_outer_caps_from_core
