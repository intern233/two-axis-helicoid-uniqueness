import TwoAxisHelicoid.PaperOneCollapsingOriginalMaterialArcInsideEachOfTheFirstMergerNormalExponentialDisksCrossesAllDivergingIntrinsicRadiiUnderTheSameVanishingCeiling
import TwoAxisHelicoid.PaperOneSpatiallyCollapsingMaterialArcWithDivergentIntrinsicReachProducesASameFilterSequenceOfSmallestBadWeakChordArcScalesWithDivergentNeighborhoodControl
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- The bad radius, its nearby high-curvature witness, and the original
opposite spiral belong to one expanding one-sided embedded exponential
disk. The bad center has its own expanding normal ball as well. -/
theorem every_first_merger_has_actual_bad_weak_chord_scales_with_large_curvature_and_uniformly_good_neighboring_half_scales_inside_its_expanding_one_sided_normal_disks:
    ∃δ>0,δ<1/2 ∧ ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
      {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L A:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤A ∧
      ∃(p y v:ℕ→s.carrier)(S C r:ℕ→ℝ),
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        Tendsto S (D.l:Filter ℕ) atTop ∧ Tendsto C (D.l:Filter ℕ) atTop ∧ Tendsto r (D.l:Filter ℕ) (𝓝 0) ∧
        Tendsto (fun i=>C i*r i) (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>d i (y i) (p i)) (D.l:Filter ℕ) (𝓝 0) ∧
        Tendsto (fun i=>X i (y i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>X i (v i)) (D.l:Filter ℕ) (𝓝 w) ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<S i ∧ 0<r i ∧ 1≤C i ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (A/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (y i) ((S i/2)/a i) ∧
          (∀q:s.carrier,d i (y i) q≤S i/2→q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
          ¬OriginalWeakChordArcAt s (a i) δ (y i) (r i) ∧
          (∀x:s.carrier,d i x (y i)≤C i*r i→∀u>0,u≤r i/2→OriginalWeakChordArcAt s (a i) δ x u) ∧
          HasShortPhysicalPath (X i) (y i) (v i) (2*r i) ∧ d i (y i) (v i)≤2*r i ∧ 2/r i<κ i (v i) := by
  obtain ⟨δ,dp,ds,select⟩:=one_spatially_collapsing_actual_arc_with_growing_intrinsic_reach_has_bad_weak_chord_scales_whose_every_neighboring_half_scale_is_good_on_the_same_filter
  refine ⟨δ,dp,ds,?_⟩
  intro s core a D m flat ν normal X κ d
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x y:s.carrier):riemannianEDistOf g x y=ENNReal.ofReal (dist x y):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scale(i:ℕ)(u v:s.carrier):d i u v=a i*dist u v:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have chord(i:ℕ)(u v:s.carrier):dist (X i u) (X i v)≤d i u v:=by
    have b:=ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) (dist_nonneg (x:=v) (y:=u)) (show riemannianEDistOf g v u≤ENNReal.ofReal (dist v u) from (ed v u).le)
    rw [scale,dist_comm u v]
    change dist (a i • _) (a i • _)≤_
    rw [dist_smul₀,Real.norm_of_nonneg (D.marks.positive i).le]
    apply mul_le_mul_of_nonneg_left _ (D.marks.positive i).le
    simpa only [dist_comm] using b
  obtain ⟨n,sg,cn,w,ws,wl,wu,_,_,_,_,_,U,op,sc,all⟩:=each_first_merger_has_expanding_actual_exponential_disks_with_a_single_arc_collapsing_to_the_same_unit_contact_and_crossing_every_concentric_intrinsic_sphere D flat normal
  refine ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,A,ps,sm,lp,ab,p,S,e,ez,SB,pw,pκ,_,info⟩:=all count slope sp
  have arc:
    ∀ᶠ i in (D.l:Filter ℕ),∃z:s.carrier,∃γ:Path (p i) z,(∀t:unitInterval,X i (γ t)∈ball w (e i)) ∧
      ∀b∈Icc (0:ℝ) (S i/2),∃t:unitInterval,riemannianEDistOf g (p i) (γ t)=ENNReal.ofReal (b/a i):=by
    filter_upwards [info] with i data
    obtain ⟨z,γ,_,inside,cross⟩:=data.2.2.2.2.2
    exact ⟨z,γ,fun t=>(inside t).1,cross⟩
  obtain ⟨C,r,y,v,CB,r0,cr0,yp0,loc⟩:=select s D.marks.positive D.finer p S e w SB ez arc
  have dist0(pts:ℕ→s.carrier)(marks:ℕ→s.carrier)(here:Tendsto (fun i=>X i (marks i)) (D.l:Filter ℕ) (𝓝 w))
      (rel:Tendsto (fun i=>d i (pts i) (marks i)) (D.l:Filter ℕ) (𝓝 0)):Tendsto (fun i=>X i (pts i)) (D.l:Filter ℕ) (𝓝 w):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [rel.eventually_lt_const (half_pos ep),Metric.tendsto_nhds.mp here (ε/2) (half_pos ep)] with i near first
    exact (dist_triangle (X i (pts i)) (X i (marks i)) w).trans_lt (by linarith only [chord i (pts i) (marks i),near,first])
  have yw:=dist0 y p pw yp0
  have rr0:Tendsto (fun i=>2*r i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using r0.const_mul 2
  have vy:Tendsto (fun i=>d i (v i) (y i)) (D.l:Filter ℕ) (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rr0 (Filter.Eventually.of_forall (fun i=>by rw [scale];exact mul_nonneg (D.marks.positive i).le dist_nonneg))
    filter_upwards [loc] with i h
    have le:d i (y i) (v i)≤2*r i:=h.2.2.2.2.2.1
    simpa only [scale,dist_comm (v i)] using le
  refine ⟨σ,L,A,ps,sm,lp,ab,p,y,v,S,C,r,pw,pκ,SB,CB,r0,cr0,yp0,yw,dist0 v y yw vy,?_⟩
  filter_upwards [loc,info,yp0.eventually_lt_const (show (0:ℝ)<1 by norm_num),SB.eventually_ge_atTop 4] with i hl hi short big
  have ap:=D.marks.positive i
  have safe(q:s.carrier)(near:d i (y i) q≤S i/2):q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹:=by
    apply hi.2.2.2.2.1 q
    right
    rw [ed,ENNReal.ofReal_lt_ofReal_iff (div_pos hi.1 ap),lt_div_iff₀ ap]
    change d i (y i) (p i)<1 at short
    rw [scale,dist_comm (y i) (p i)] at short
    rw [scale] at near
    nlinarith only [mul_le_mul_of_nonneg_left (dist_triangle (p i) (y i) q) ap.le,near,short,big]
  have normY: IsNormalIntrinsicBall g (y i) ((S i/2)/a i):=by
    apply an_original_intrinsic_ball_whose_short_paths_remain_in_an_open_region_with_simply_connected_components_is_a_normal_intrinsic_ball s ap (half_pos hi.1) _ op sc
    intro q path
    have bound:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ap path
    rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (half_pos hi.1).le ap.le)] at bound
    apply (safe q ?_).1
    rw [scale,mul_comm (a i),←le_div_iff₀ ap]
    exact bound
  exact ⟨hi.1,hl.1,hl.2.1,hi.2.2.1,hi.2.2.2.1,normY,safe,hl.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_actual_bad_weak_chord_scales_with_large_curvature_and_uniformly_good_neighboring_half_scales_inside_its_expanding_one_sided_normal_disks
