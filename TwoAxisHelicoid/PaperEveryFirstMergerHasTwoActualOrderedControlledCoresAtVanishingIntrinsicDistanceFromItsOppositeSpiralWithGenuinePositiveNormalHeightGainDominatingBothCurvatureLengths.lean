import TwoAxisHelicoid.PaperInsideEachFirstMergerOneCollapsingTrueMaterialArcHasCurvatureCoresWithDivergentWidthTimesCurvatureInEveryShrinkingIntrinsicRadialIntervalAcrossTheSameExpandingOneSidedNormalDisk
import TwoAxisHelicoid.PaperARefiningRadialFamilyOfHighCurvatureOriginalSamplesProducesTwoIntrinsicallyCloseMaterialCoresWhoseIntrinsicSeparationAndBothCurvatureScaleSpatialSeparationsDivergeInTheSameConfinementWindow
import TwoAxisHelicoid.PaperAtTwoCoresConvergingToTheSameNonzeroTrueFlatLevelWhoseSpatialSeparationDominatesBothCurvatureLengthsTheActualSignedNormalHeightGapDominatesTheirPhysicalSeparation
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The genuine low and high cores are ordered by the normal of the
original one-sided disk. Their intrinsic separation dominates the common
confinement width. Their signed vertical gap is a fixed fraction of
their spatial distance, which dominates both curvature lengths. -/
theorem every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths:
    ∃A>0,∃γ>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p lo hi:ℕ→s.carrier)(S e K:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧
        Tendsto S (D.l:Filter ℕ) atTop ∧ Tendsto K (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<e i ∧ 0<K i ∧ 0<S i ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          (∀q:s.carrier,d i (p i) q<S i→q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
          let t:=dist (X i (hi i)) (X i (lo i))
          K i*e i<d i (lo i) (hi i) ∧ γ*t< inner ℝ (X i (hi i)-X i (lo i)) n ∧
          ∀q:s.carrier,q=lo i ∨ q=hi i→d i (p i) q≤(K i)⁻¹ ∧ dist (X i q) w≤A*e i ∧ K i<e i*κ i q ∧ K i≤t*κ i q ∧
            γ*K i < inner ℝ (X i (hi i)-X i (lo i)) n*κ i q ∧
            ∀v:s.carrier,HasShortPhysicalPath (X i) q v (K i/κ i q)→κ i v≤2*κ i q := by
  classical
  obtain ⟨A,Ap,base⟩:=every_first_merger_has_a_single_collapsing_material_arc_with_divergent_width_times_curvature_in_every_shrinking_radial_interval_of_its_same_one_sided_normal_disk
  obtain ⟨γ,gp,angle⟩:=the_signed_normal_height_gap_between_two_cocentrating_original_cores_dominates_their_spatial_distance_if_that_distance_dominates_both_curvature_lengths
  refine ⟨A+1,by linarith,γ,gp,?_⟩
  intro s core a D m flat ν normal X κ d
  obtain ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,all⟩:=base D flat normal
  refine ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,?_⟩
  intro M count slope positive
  obtain ⟨σ,L,C,sp,sm,lp,cl,p,S,e,W,G,ez,wz,sgrow,gg,pw,pc,info⟩:=all count slope positive
  have rows:∀ᶠ i in (D.l:Filter ℕ),0<e i ∧ ∀b≥0,b+W i≤1→∃q:s.carrier,|d i (p i) q-b|≤W i+A*e i ∧ dist (X i q) w≤A*e i ∧ G i<e i*κ i q:=by
    filter_upwards [info,sgrow.eventually_ge_atTop 2] with i data big
    refine ⟨data.1,?_⟩
    intro b bp left
    obtain ⟨_,path,_,_,get⟩:=data.2.2.2.2.2.2
    obtain ⟨t,q,br,_,err,loc,high,_⟩:=get b bp (by linarith only [big,left])
    change d i (p i) (path t)∈Icc b (b+W i) at br
    change |d i (p i) q-d i (p i) (path t)|≤A*e i at err
    refine ⟨q,abs_le.mpr ⟨?_,?_⟩,loc,high⟩
    · linarith only [br.1,(abs_le.mp err).1,data.2.1]
    · linarith only [br.2,(abs_le.mp err).2]
  obtain ⟨v,z,K,kg,found⟩:=a_refining_material_radial_family_has_two_same_filter_curvature_cores_intrinsically_close_to_its_seed_but_separated_by_arbitrarily_many_widths_and_by_arbitrarily_many_of_both_curvature_lengths s D.finer Ap wu D.marks.positive (D.marks.shrinks.mono_left D.finer) ez wz gg rows
  let Δ:=fun i=>dist (X i (z i)) (X i (v i))
  have lim(y:ℕ→s.carrier)(bd:∀ᶠ i in (D.l:Filter ℕ),dist (X i (y i)) w≤(A+1)*e i):Tendsto (fun i=>X i (y i)) (D.l:Filter ℕ) (𝓝 w):=by
    have lz:Tendsto (fun i=>(A+1)*e i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ez.const_mul (A+1)
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [bd,lz.eventually_lt_const ep] with i upper strict
    exact upper.trans_lt strict
  have vw:=lim v (found.mono (fun _ f=>f.2.2.2.2.2.1))
  have zw:=lim z (found.mono (fun _ f=>f.2.2.2.2.2.2.1))
  have high:Tendsto (fun i=>κ i (v i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ kg
    filter_upwards [found,ez.eventually_lt_const zero_lt_one] with i data small
    obtain ⟨kp,ep,_,_,_,_,_,hu,_,_,_,_,_⟩:=data
    change K i<e i*κ i (v i) at hu
    have vp:0<κ i (v i):=pos_of_mul_pos_right (kp.trans hu) ep.le
    exact hu.le.trans (mul_le_of_le_one_left vp.le small.le)
  have cap(B:ℝ)(_bp:0<B):∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (B/κ i (v i))→κ i q≤2*κ i (v i):=by
    filter_upwards [found,kg.eventually_ge_atTop B,high.eventually_gt_atTop 0] with i data bound vp
    exact fun q path=>data.2.2.2.2.2.2.2.2.2.2.2.1 q (path.mono ((div_le_div_iff_of_pos_right vp).mpr bound))
  have prod₀:Tendsto (fun i=>Δ i*κ i (v i)) (D.l:Filter ℕ) atTop:=tendsto_atTop_mono' _ (found.mono fun _ f=>f.2.2.2.2.2.2.2.2.2.1) kg
  have prod₁:Tendsto (fun i=>Δ i*κ i (z i)) (D.l:Filter ℕ) atTop:=tendsto_atTop_mono' _ (found.mono fun _ f=>f.2.2.2.2.2.2.2.2.2.2.1) kg
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have signed:=angle D cn nz wl normal v z vw zw high cap prod₀ prod₁
  let dis:=fun i=>inner ℝ (X i (z i)-X i (v i)) n
  let lo:=fun i=>if 0≤dis i then v i else z i
  let hi:=fun i=>if 0≤dis i then z i else v i
  refine ⟨σ,L,C,sp,sm,lp,cl,p,lo,hi,S,e,K,ez,sgrow,kg,pw,pc,?_⟩
  filter_upwards [info,found,signed] with i data both ang
  obtain ⟨kp,ep,dv,dz,gap,lv,lz,hv,hz,prv,prz,cv,cz⟩:=both
  have sign:γ*Δ i< |dis i|:=ang
  have symm:d i (v i) (z i)=d i (z i) (v i):=by dsimp only [d];rw [riemannianEDistOf_comm]
  have point(q:s.carrier)(test:q=v i ∨ q=z i): d i (p i) q≤(K i)⁻¹ ∧ dist (X i q) w≤(A+1)*e i ∧ K i<e i*κ i q ∧ K i≤Δ i*κ i q ∧ γ*K i< |dis i| *κ i q ∧ (∀y:s.carrier,HasShortPhysicalPath (X i) q y (K i/κ i q)→κ i y≤2*κ i q):=by
    have combine(q:s.carrier)(big:K i<e i*κ i q)(pr:K i≤Δ i*κ i q):γ*K i< |dis i| *κ i q:=by
      have pos:0<κ i q:=pos_of_mul_pos_right (kp.trans big) ep.le
      nlinarith only [mul_le_mul_of_nonneg_left pr gp.le,mul_lt_mul_of_pos_right sign pos]
    rcases test with rfl|rfl
    · exact ⟨dv,lv,hv,prv,combine _ hv prv,cv⟩
    · exact ⟨dz,lz,hz,prz,combine _ hz prz,cz⟩
  have ordered:dist (X i (hi i)) (X i (lo i))=Δ i ∧ inner ℝ (X i (hi i)-X i (lo i)) n=|dis i| ∧
      d i (lo i) (hi i)=d i (v i) (z i) ∧ ∀q:s.carrier,q=lo i ∨ q=hi i→q=v i ∨ q=z i:=by
    by_cases nonneg:0≤dis i
    · simp only [lo,hi,nonneg,ite_true,Δ,abs_of_nonneg nonneg,dis];exact ⟨True.intro,True.intro,True.intro,fun _ h=>h⟩
    · simp only [lo,hi,nonneg,ite_false,Δ,abs_of_neg (not_le.mp nonneg)]
      refine ⟨dist_comm _ _,?_,symm.symm,fun _ h=>h.symm⟩
      dsimp only [dis];rw [inner_sub_left,inner_sub_left];ring
  refine ⟨ep,kp,data.2.2.1,data.2.2.2.1,data.2.2.2.2.1,data.2.2.2.2.2.1,?_⟩
  dsimp only
  rw [ordered.1,ordered.2.1,ordered.2.2.1]
  exact ⟨gap,sign,fun q h=>point q (ordered.2.2.2 q h)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_two_ordered_actual_cores_intrinsically_close_to_its_same_spiral_whose_positive_physical_height_gap_dominates_both_curvature_lengths
