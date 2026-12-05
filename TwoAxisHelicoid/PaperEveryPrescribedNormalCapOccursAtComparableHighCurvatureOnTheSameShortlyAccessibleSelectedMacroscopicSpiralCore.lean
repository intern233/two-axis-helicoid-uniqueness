import TwoAxisHelicoid.PaperEveryGenuinelyLargeCurvatureCoreHasInEachOrientedNormalCapAnActualShortlyReachablePointOfComparableCurvatureOnItsOwnBlowupScale
import TwoAxisHelicoid.PaperOneOriginalCoreSimultaneouslyCarriesAnAnchoredMacroscopicGraphAndAllNearbySheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- In every prescribed oriented cap the selected material point has curvature between a fixed positive multiple of the common core curvature and twice that value. The selected CM graph has one fixed material anchor on its inner
circle. From that anchor, every prescribed oriented normal cap is reached
within a uniform multiple of the same graph center's curvature length.
The core bounds the curvature throughout any prescribed multiple of that
length and connects to every material sample there. -/
theorem one_selected_macroscopic_graph_and_its_fixed_inner_anchor_reach_all_prescribed_normal_caps_at_curvatures_uniformly_comparable_to_the_same_core
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (a:ℕ→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a atTop (𝓝 0))
    (x:E3) (nz:x≠0) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    {m:ℕ} {σ:ℝ} (turns:3 ≤ m) (slope:0<σ) (small:σ≤1/1000) (ε:ℝ) (ep:0<ε):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Y:=fun i (q:s.carrier)=>a i • s.position q
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃L b c D δ:ℝ,0<L ∧ 0<b ∧ 0<c ∧ 0<D ∧ 0<δ ∧ ∀T>0,∃C>0,∀d>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,
      ∀p:s.carrier,X i p∈ball x h → ∃v:s.carrier,∃G:OriginalAnchoredBlowupGraph (X i) (Y i) v (c/κ i v) L m σ b,
        HasShortPhysicalPath (X i) p v d ∧ H<κ i v ∧ 0<κ i v ∧
        (∀w:s.carrier,dist (X i w) (X i v)<T/κ i v → HasShortPhysicalPath (X i) v w (C/κ i v) ∧ κ i w≤2*κ i v) ∧
        ∃θ:ℝ,G.α<θ ∧ θ<G.α+2*Real.pi*m ∧
          let z:ℂ:=(Real.log (c/κ i v):ℂ)+(θ:ℂ)*I
          HasShortPhysicalPath (X i) v (G.Ψ z) (3*(c/κ i v)) ∧
          ∀n:E3,‖n‖=1 → ∃q:s.carrier,HasShortPhysicalPath (X i) v q (D/κ i v) ∧
            HasShortPhysicalPath (X i) (G.Ψ z) q (D/κ i v) ∧ dist (N (coordinateToEuclidean (s.position q))) n<ε ∧ δ*κ i v<κ i q ∧ κ i q≤2*κ i v:=by
  intro X Y κ
  obtain ⟨A,F,δ,_,fp,δp,dir⟩:=every_exterior_large_curvature_seed_realizes_each_prescribed_normal_cap_on_a_short_material_path_at_a_point_of_curvature_comparable_to_the_seed s hs normal hS ε ep
  obtain ⟨L,b,c,lp,bp,cp,graphs⟩:=the_same_materially_selected_core_carries_an_anchored_graph_and_captures_all_sheets s ap shrink x nz blowup turns slope small
  let D:=2*(3*c+F)
  have dpos:0<D:=by dsimp [D];positivity
  refine ⟨L,b,c,D,δ,lp,bp,cp,dpos,δp,?_⟩
  intro T tp
  let T':=max T D+1
  have TT:T<T':=by dsimp only [T'];linarith only [le_max_left T D]
  have DT:D<T':=by dsimp only [T'];linarith only [le_max_right T D]
  obtain ⟨C,sp,use⟩:=graphs T' (tp.trans TT)
  refine ⟨C,sp,?_⟩
  intro d dp H
  let t:=min d (‖x‖/8)
  have tt:0<t:=lt_min dp (by positivity)
  have tx:8*t≤‖x‖:=by linarith only [min_le_right d (‖x‖/8)]
  obtain ⟨h,hp,event⟩:=use t tt (max H (F/t))
  have gone:∀ᶠ i in atTop,a i*A<t:=by
    have l:Tendsto (fun i=>a i*A) atTop (𝓝 0):=by simpa only [zero_mul] using shrink.mul_const A
    exact l.eventually (gt_mem_nhds tt)
  refine ⟨min h t,lt_min hp tt,?_⟩
  filter_upwards [event,gone] with i available tiny
  intro p pn
  obtain ⟨v,pv,big,kp,⟨G⟩,capture⟩:=available p (ball_subset_ball (min_le_left _ _) pn)
  obtain ⟨θ,αθ,θβ,anchor⟩:=G.inner_anchor
  refine ⟨v,G,pv.mono (min_le_left _ _),(le_max_left _ _).trans_lt big,kp,(fun w hw=>capture w (hw.trans_le ((div_le_div_iff_of_pos_right kp).mpr TT.le))),θ,αθ,θβ,anchor,?_⟩
  intro n un
  have vc:dist (X i v) x<2*t:=by
    have near:dist (X i p) x<t:=mem_ball.mp (ball_subset_ball (min_le_right _ _) pn)
    linarith only [dist_triangle (X i v) (X i p) x,pv.dist_le,near]
  have hr:F/κ i v<t:=(div_lt_iff₀ kp).mpr (by have q: F/t<κ i v:=(le_max_right _ _).trans_lt big;have lo: F<κ i v*t:=(div_lt_iff₀ tt).mp q;linarith)
  have tri:=dist_triangle x (X i v) 0
  rw [dist_zero_right,dist_zero_right,dist_comm x] at tri
  have room:a i*A+F/κ i v<‖X i v‖:=by linarith only [tiny,hr,vc,tri,tx,tt]
  obtain ⟨q,vq,angle,large⟩:=dir (a i) (ap i) v kp room n un
  let r:ℝ:=(3*c+F)/κ i v
  have fs:F/κ i v≤r:=(div_le_div_iff_of_pos_right kp).mpr (by linarith)
  have cs:3*(c/κ i v)≤r:=by rw [←mul_div_assoc];exact (div_le_div_iff_of_pos_right kp).mpr (by linarith)
  have eq:2*r=D/κ i v:=by dsimp [r,D];ring
  have smallR:r≤D/κ i v:=by
    rw [←eq]
    have p0:0≤r:=by dsimp [r];positivity
    linarith
  exact ⟨q,vq.mono (fs.trans smallR),eq ▸ ((anchor.reversed.mono cs).trans_double (vq.mono fs)),angle,large,(capture q (vq.dist_le.trans_lt (fs.trans_lt (smallR.trans_lt ((div_lt_div_iff_of_pos_right kp).mpr DT))))).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_selected_macroscopic_graph_and_its_fixed_inner_anchor_reach_all_prescribed_normal_caps_at_curvatures_uniformly_comparable_to_the_same_core
