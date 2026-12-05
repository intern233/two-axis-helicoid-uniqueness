import TwoAxisHelicoid.PaperEveryFirstMergerHasASeparationScaleBlowupOfOneActualExpandingEmbeddedDiskWithTwoDistinctCurvatureSingularitiesAndUnboundedIntrinsicDistanceFromItsOriginToAPositiveUnitPointInOneFixedSpatialBall
import TwoAxisHelicoid.PaperInEverySecondaryZoomNearANonzeroOriginalFirstMergerFlatLevelTheEntireTrueCurvatureSingularSetIsOneProperClosedBilipschitzGraphOverItsTrueNormalHeights
import TwoAxisHelicoid.PaperAnyExpandingTrueEmbeddedDiskThroughAConcentratingCenterContainsEveryOriginalSheetOnEveryBoundedSpatialSetOfTheSecondaryZoomAndHasExactlyTheFullOriginalCurvatureSingularSet
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- One chosen sequence of embedded disks exhausts all material on every
fixed normalized spatial window. Its full true singular set is a closed
height graph containing both the origin and the positively separated
unit accumulation point of the second marks. -/
theorem every_first_merger_has_one_secondary_sequence_of_expanding_embedded_disks_exhausting_all_normalized_material_whose_full_true_curvature_singular_set_is_a_single_proper_closed_height_graph_containing_the_two_marked_points:
    ∃γ>0,∃P>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(lo hi:ℕ→s.carrier)(v:E3)(R:ℕ→ℝ)(V:ℕ→Set s.carrier),
    let t:=fun i=>dist (X i (hi i)) (X i (lo i))
    let o:=fun i=>X i (lo i)
    let Y:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • s.position q-a i • s.position (lo i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let h:=fun x:E3=>inner ℝ x n
    ‖v‖=1 ∧ 0<h v ∧ Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i=>coordinateToEuclidean (Y i (hi i))) (D.l:Filter ℕ) (𝓝 v) ∧
    Tendsto (fun i=>d i (lo i) (hi i)/t i) (D.l:Filter ℕ) atTop ∧
    Tendsto (fun i=>surfaceCurvatureScale (Y i) (lo i)) (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>surfaceCurvatureScale (Y i) (hi i)) (D.l:Filter ℕ) atTop ∧
    Tendsto R (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),lo i∈V i ∧ hi i∈V i ∧ ThinSlabVerticalDisk s.carrier (Y i) (V i) (R i) 2 ∧
      Y i (lo i)=0 ∧ ‖coordinateToEuclidean (Y i (hi i))‖=1 ∧
      ∃β:Path (lo i) (hi i),∀u:unitInterval,β u∈V i ∧ ‖coordinateToEuclidean (Y i (β u))‖<P) ∧
    (∀M:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤M→q∈V i) ∧
    ActualDiskCurvatureConcentrations s Y V (D.l:Filter ℕ)=S ∧ (0:E3)∈S ∧ v∈S ∧ IsClosed S ∧
    (∀x∈S,∀y∈S,γ*dist x y≤ |h x-h y|) ∧ Set.InjOn h S ∧ IsClosedEmbedding (fun x:S=>h x) ∧ IsProperMap (fun x:S=>h x) ∧ IsClosed (h '' S) := by
  classical
  obtain ⟨A,_,γ₀,g₀,P,pp,build⟩:=every_first_merger_has_a_separation_scale_blowup_of_actual_embedded_disks_with_two_distinct_curvature_concentrations_and_unbounded_intrinsic_distance_to_a_positive_unit_point_in_a_fixed_ball
  obtain ⟨γ,gp,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  refine ⟨γ,gp,P,pp,?_⟩
  intro s core a D m plane ν normal X d
  obtain ⟨n,sg,cn,w,ws,wl,wu,_,_,_,all⟩:=build D plane normal
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi,_,e,_,v,vu,vh,vlim,tz,diam,c₀,c₁,ez,_,_,_,_,info⟩:=all (M:=24) (by norm_num) 1 zero_lt_one
  let t:=fun i=>dist (X i (hi i)) (X i (lo i))
  let o:=fun i=>X i (lo i)
  let Y:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • s.position q-a i • s.position (lo i))
  let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
  let pick:=fun (i:ℕ)(Q:ℝ×Set s.carrier)=>1/(10*t i)<Q.1 ∧ lo i∈Q.2 ∧ hi i∈Q.2 ∧ ThinSlabVerticalDisk s.carrier (Y i) Q.2 Q.1 2 ∧
    ∃β:Path (lo i) (hi i),∀u:unitInterval,β u∈Q.2 ∧ ‖coordinateToEuclidean (Y i (β u))‖<P
  have selection:∀ᶠ i in (D.l:Filter ℕ),∃Q,pick i Q:=by
    filter_upwards [info] with i f
    obtain ⟨r,rb,V,pin,qin,disk,path⟩:=f.2.2.2.2.2.2.1.2.2.2
    exact ⟨(r,V),rb,pin,qin,disk,path⟩
  let obj:=fun i=>if he:∃Q,pick i Q then he.choose else (1,univ)
  have chosen:∀ᶠ i in (D.l:Filter ℕ),pick i (obj i):=selection.mono (fun i pos=>by dsimp only [obj];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq pos))
  let R:=fun i=>(obj i).1
  let V:=fun i=>(obj i).2
  have tp:∀ᶠ i in (D.l:Filter ℕ),0<t i:=info.mono (fun _ f=>f.2.2.2.2.2.2.1.1)
  have tg:Tendsto t (D.l:Filter ℕ) (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨tz,tp⟩
  have inv:Tendsto (fun i=>(t i)⁻¹) (D.l:Filter ℕ) atTop:=tendsto_inv_nhdsGT_zero.comp tg
  have Rg:Tendsto R (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ (inv.const_mul_atTop (show 0<(1/10:ℝ) by norm_num))
    filter_upwards [chosen] with i data
    have rb:1/(10*t i)<R i:=data.1
    simpa only [one_div,mul_inv_rev,mul_comm (10:ℝ)⁻¹] using rb.le
  have loc:Tendsto o (D.l:Filter ℕ) (𝓝 w):=by
    have atEnd:Tendsto (fun i=>A*e i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ez.const_mul A
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [info,atEnd.eventually_lt_const ep] with i f ub
    exact (((f.2.2.2.2.2.2.2.2.2 (lo i) (Or.inl rfl)).2.1)).trans_lt ub
  have unitnorm:Tendsto (fun i=>‖o i‖) (D.l:Filter ℕ) (𝓝 1):=by simpa only [wu] using loc.norm
  have allDisks:∀ᶠ i in (D.l:Filter ℕ),lo i∈V i ∧ ThinSlabVerticalDisk s.carrier (Y i) (V i) (R i) 2:=chosen.mono (fun _ f=>⟨f.2.1,f.2.2.2.1⟩)
  obtain ⟨exhaust,eq⟩:=every_expanding_true_embedded_disk_through_a_secondary_concentration_core_captures_all_original_sheets_on_bounded_normalized_sets_and_has_exactly_the_full_secondary_curvature_concentration_set s D.marks.positive (D.marks.shrinks.mono_left D.finer) tp tz Rg unitnorm c₀ allDisks
  change ActualDiskCurvatureConcentrations s Y V (D.l:Filter ℕ)=S at eq
  have sing₀:(0:E3)∈S:=by
    rw [←eq]
    intro ε ep H
    filter_upwards [info,chosen,c₀.eventually_gt_atTop H] with i f member high
    refine ⟨lo i,member.2.1,?_,high⟩
    have zero:Y i (lo i)=0:=f.2.2.2.2.2.2.1.2.1
    rw [zero,map_zero,dist_self];exact ep
  have sing₁:v∈S:=by
    rw [←eq]
    intro ε ep H
    filter_upwards [Metric.tendsto_nhds.mp vlim ε ep,chosen,c₁.eventually_gt_atTop H] with i close member high
    exact ⟨hi i,member.2.2.1,close,high⟩
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  refine ⟨n,sg,cn,w,ws,wl,wu,lo,hi,v,R,V,vu,g₀.trans_le vh,loc,tz,vlim,diam,c₀,c₁,Rg,?_,exhaust,eq,sing₀,sing₁,graph D nz wl cn normal tp tz loc⟩
  filter_upwards [info,chosen] with i f member
  exact ⟨member.2.1,member.2.2.1,member.2.2.2.1,f.2.2.2.2.2.2.1.2.1,f.2.2.2.2.2.2.1.2.2.1,member.2.2.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_secondary_sequence_of_expanding_embedded_disks_exhausting_all_normalized_material_whose_full_true_curvature_singular_set_is_a_single_proper_closed_height_graph_containing_the_two_marked_points
