import TwoAxisHelicoid.PaperTheSeparationScaleBlowupOfTwoOrderedOriginalCoresHasTwoDistinctTrueCurvatureConcentrationsIncludingAPositiveUnitPointAndUnboundedIntrinsicDistanceInsideOneFixedSpatialBall
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The same two ordered high-curvature marks on the original expanding
one-sided disk have a separate zoom at their exact mutual chord length.
They are normalized to the origin and the unit sphere, both have
diverging genuine curvature, and are connected in a fixed ambient ball
inside genuine sphere-bounded embedded disks of divergent radius. -/
theorem every_first_merger_has_a_separation_scale_blowup_of_actual_embedded_disks_with_two_distinct_curvature_concentrations_and_unbounded_intrinsic_distance_to_a_positive_unit_point_in_a_fixed_ball:
    ∃A>0,∃γ>0,∃P>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p lo hi:ℕ→s.carrier)(S e K:ℕ→ℝ),
        let t:=fun i=>dist (X i (hi i)) (X i (lo i))
        let Y:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • s.position q-a i • s.position (lo i))
        ∃v:E3,‖v‖=1 ∧ γ≤ inner ℝ v n ∧ Tendsto (fun i=>coordinateToEuclidean (Y i (hi i))) (D.l:Filter ℕ) (𝓝 v) ∧
        Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>d i (lo i) (hi i)/t i) (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>surfaceCurvatureScale (Y i) (lo i)) (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>surfaceCurvatureScale (Y i) (hi i)) (D.l:Filter ℕ) atTop ∧
        Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧
        Tendsto S (D.l:Filter ℕ) atTop ∧ Tendsto K (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<e i ∧ 0<K i ∧ 0<S i ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          (∀q:s.carrier,d i (p i) q<S i→q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
          (0<t i ∧ Y i (lo i)=0 ∧ ‖coordinateToEuclidean (Y i (hi i))‖=1 ∧
           ∃r>1/(10*t i),∃V:Set s.carrier,lo i∈V ∧ hi i∈V ∧ ThinSlabVerticalDisk s.carrier (Y i) V r 2 ∧
             ∃β:Path (lo i) (hi i),∀u:unitInterval,β u∈V ∧ ‖coordinateToEuclidean (Y i (β u))‖<P) ∧
          K i*e i<d i (lo i) (hi i) ∧ γ*t i< inner ℝ (X i (hi i)-X i (lo i)) n ∧
          ∀q:s.carrier,q=lo i ∨ q=hi i→d i (p i) q≤(K i)⁻¹ ∧ dist (X i q) w≤A*e i ∧ K i<e i*κ i q ∧ K i≤t i*κ i q ∧
            γ*K i < inner ℝ (X i (hi i)-X i (lo i)) n*κ i q ∧
            ∀v:s.carrier,HasShortPhysicalPath (X i) q v (K i/κ i q)→κ i v≤2*κ i q := by
  obtain ⟨A,Ap,γ,gp,families⟩:=every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths
  obtain ⟨P,pp,zoom⟩:=the_separation_zoom_of_ordered_original_cores_has_two_genuine_curvature_concentrations_with_a_positive_unit_endpoint_at_unbounded_intrinsic_distance_inside_a_single_bounded_spatial_component
  refine ⟨A,Ap,γ,gp,P,pp,?_⟩
  intro s core a D m flat ν normal X κ d
  obtain ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,all⟩:=families D flat normal
  refine ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,?_⟩
  intro M count slope positive
  obtain ⟨σ,L,C,sp,sm,lp,cb,p,lo,hi,S,e,K,ez,big,grow,pw,pk,info⟩:=all count slope positive
  let t:=fun i=>dist (X i (hi i)) (X i (lo i))
  have event:∀ᶠ i in (D.l:Filter ℕ),0<e i ∧ 0<K i ∧ K i*e i<d i (lo i) (hi i) ∧ dist (X i (lo i)) w≤A*e i ∧ dist (X i (hi i)) w≤A*e i ∧ γ*t i< inner ℝ (X i (hi i)-X i (lo i)) n ∧ K i≤t i*κ i (lo i) ∧ K i≤t i*κ i (hi i):=by
    filter_upwards [info] with i sample
    obtain ⟨ep,kp,_,_,_,_,gap,sep,points⟩:=sample
    have low:=points (lo i) (Or.inl rfl)
    have high:=points (hi i) (Or.inr rfl)
    exact ⟨ep,kp,gap,low.2.1,high.2.1,sep,low.2.2.2.1,high.2.2.2.1⟩
  obtain ⟨v,unit,angle,endpoint,shrink,far,cl,ch,arcs⟩:=zoom s Ap wu D.marks.positive (D.marks.shrinks.mono_left D.finer) ez grow event
  refine ⟨σ,L,C,sp,sm,lp,cb,p,lo,hi,S,e,K,v,unit,angle,endpoint,shrink,far,cl,ch,ez,big,grow,pw,pk,?_⟩
  filter_upwards [info,arcs] with i sample disk
  obtain ⟨ep,kp,sp,graph,normalBall,safe,gap,sep,points⟩:=sample
  exact ⟨ep,kp,sp,graph,normalBall,safe,disk,gap,sep,points⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_a_separation_scale_blowup_of_actual_embedded_disks_with_two_distinct_curvature_concentrations_and_unbounded_intrinsic_distance_to_a_positive_unit_point_in_a_fixed_ball
