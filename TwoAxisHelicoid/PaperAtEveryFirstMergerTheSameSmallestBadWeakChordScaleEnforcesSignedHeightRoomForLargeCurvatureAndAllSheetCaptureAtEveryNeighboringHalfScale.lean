import TwoAxisHelicoid.PaperGoodNeighboringHalfScalesOfASpatiallyShrinkingOriginalWindowGiveSimultaneousSignedHeightRoomAndAllSheetIntrinsicCaptureForEveryCurvatureCenter
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- The original spiral, the true normal disks, the failure radius, and its
curvature witness satisfy the two physical estimates on every neighboring
half-scale simultaneously on the original filter. -/
theorem each_first_merger_has_bad_weak_chord_scales_with_signed_height_room_and_all_sheet_capture_uniform_on_every_neighboring_half_scale:
    ∃δ>0,δ<1/2 ∧ ∃b>0,∃P>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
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
          HasShortPhysicalPath (X i) (y i) (v i) (2*r i) ∧ d i (y i) (v i)≤2*r i ∧ 2/r i<κ i (v i) ∧
          OriginalNeighboringHalfScaleCurvatureControl s (a i) δ b P (S i) (C i) (r i) n (y i) := by
  obtain ⟨δ,dp,small,select⟩:=every_first_merger_has_actual_bad_weak_chord_scales_with_large_curvature_and_uniformly_good_neighboring_half_scales_inside_its_expanding_one_sided_normal_disks
  obtain ⟨b,bp,P,pp,windows⟩:=shrinking_original_windows_with_all_neighboring_half_scales_good_have_uniform_signed_room_and_all_sheet_intrinsic_capture
  refine ⟨δ,dp,small,b,bp,P,pp,?_⟩
  intro s core a D m flat ν normal X κ d
  obtain ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,all⟩:=select D flat normal
  refine ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,A,ps,sm,lp,ab,p,y,v,S,C,r,pw,pκ,SB,CB,r0,cr0,yp0,yw,vw,info⟩:=all count slope sp
  refine ⟨σ,L,A,ps,sm,lp,ab,p,y,v,S,C,r,pw,pκ,SB,CB,r0,cr0,yp0,yw,vw,?_⟩
  have controls:=windows s D.marks.positive (D.marks.shrinks.mono_left D.finer) dp cn.1 wu SB r0 cr0 yw (by
    filter_upwards [info] with i data
    exact ⟨fun q h=>(data.2.2.2.2.2.2.1 q h).2.2,data.2.2.2.2.2.2.2.2.1⟩)
  filter_upwards [info,controls] with i data final
  obtain ⟨sp,rp,cp,graph,n₁,n₂,safe,bad,good,path,vd,high⟩:=data
  exact ⟨sp,rp,cp,graph,n₁,n₂,safe,bad,good,path,vd,high,final⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_first_merger_has_bad_weak_chord_scales_with_signed_height_room_and_all_sheet_capture_uniform_on_every_neighboring_half_scale
