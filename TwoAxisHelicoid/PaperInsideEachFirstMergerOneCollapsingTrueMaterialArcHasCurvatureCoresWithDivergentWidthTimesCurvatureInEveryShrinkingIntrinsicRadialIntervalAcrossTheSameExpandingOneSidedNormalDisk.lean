import TwoAxisHelicoid.PaperOneCollapsingOriginalMaterialArcInsideEachOfTheFirstMergerNormalExponentialDisksCrossesAllDivergingIntrinsicRadiiUnderTheSameVanishingCeiling
import TwoAxisHelicoid.PaperEveryLongIntrinsicRadialSubintervalAlongOneSpatiallyConfinedMaterialArcContainsACoreWhoseCurvatureIsArbitrarilyLargeRelativeToTheReciprocalAmbientWidth
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- In a single physical window of vanishing radius, curvature blows up
even in units of that window. Every radial interval of a common
vanishing intrinsic length contains such a witness on the same sample.
The witnesses live in the original one-sided normal exponential disks. -/
theorem every_first_merger_has_a_single_collapsing_material_arc_with_divergent_width_times_curvature_in_every_shrinking_radial_interval_of_its_same_one_sided_normal_disk:
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S e W G:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto W (D.l:Filter ℕ) (𝓝 0) ∧
        Tendsto S (D.l:Filter ℕ) atTop ∧ Tendsto G (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧
        Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<e i ∧ 0<W i ∧ 0<S i ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          (∀q:s.carrier,d i (p i) q<S i→q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
          ∃z:s.carrier,∃γ:Path (p i) z,d i (p i) z=S i/2 ∧ (∀t:unitInterval,X i (γ t)∈ball w (e i) ∧ d i (p i) (γ t)≤S i/2) ∧
          ∀b≥0,b+W i≤S i/2→∃(t:unitInterval)(q:s.carrier),d i (p i) (γ t)∈Icc b (b+W i) ∧
            HasShortPhysicalPath (X i) (γ t) q (A*e i) ∧ |d i (p i) q-d i (p i) (γ t)|≤A*e i ∧
            dist (X i q) w≤A*e i ∧ G i<e i*κ i q ∧ q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹ ∧
            (∀v:s.carrier,dist (X i v) (X i q)<(κ i q)⁻¹→HasShortPhysicalPath (X i) q v (A*e i) ∧ κ i v≤2*κ i q) := by
  obtain ⟨A,Ap,all⟩:=each_long_intrinsic_radial_subinterval_of_a_confined_original_arc_has_a_core_with_arbitrarily_large_width_times_curvature
  refine ⟨A,Ap,?_⟩
  intro s core a D m flat ν normal X κ d
  obtain ⟨B,_,family⟩:=all s
  obtain ⟨n,sign,cn,w,ws,wl,wu,_,_,_,_,_,U,op,sc,start⟩:=each_first_merger_has_expanding_actual_exponential_disks_with_a_single_arc_collapsing_to_the_same_unit_contact_and_crossing_every_concentric_intrinsic_sphere D flat normal
  refine ⟨n,sign,cn,w,ws,wl,wu,U,op,sc,?_⟩
  intro M count slope positive
  obtain ⟨σ,L,C,sp,sm,lp,lower,p,S,e,ez,big,pw,pk,_,info⟩:=start count slope positive
  let h:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<h k:=by dsimp only [h];positivity
  choose len lenPos use using fun k=>family (h k) (hp k)
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),len k*e i≤(h k)⁻¹:=by
    have lim:Tendsto (fun i=>len k*e i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ez.const_mul (len k)
    exact (lim.eventually_lt_const (inv_pos.mpr (hp k))).mono (fun _ v=>v.le)
  obtain ⟨k,kg,small⟩:=diverging_diagonal_of_eventually_each D.finer (fun k i=>len k*e i≤(h k)⁻¹) each
  let G:=fun i=>h (k i)
  let W:=fun i=>(G i)⁻¹
  have grow:Tendsto G (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (k i:ℝ)≤G i by dsimp only [G,h];linarith))
    exact tendsto_natCast_atTop_atTop.comp kg
  have alloc:Tendsto (fun i=>a i*B+A*e i) (D.l:Filter ℕ) (𝓝 0):=by
    simpa only [zero_mul,mul_zero,zero_add] using (((D.marks.shrinks.mono_left D.finer).mul_const B).add (ez.const_mul A))
  have spent:Tendsto (fun i=>A*e i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ez.const_mul A
  refine ⟨σ,L,C,sp,sm,lp,lower,p,S,e,W,G,ez,tendsto_inv_atTop_zero.comp grow,big,grow,pw,pk,?_⟩
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scale(i:ℕ)(x q:s.carrier):d i x q=a i*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  filter_upwards [info,small,alloc.eventually_lt_const zero_lt_one,spent.eventually_lt_const zero_lt_one,big.eventually_ge_atTop 4] with i facts window far tiny size
  obtain ⟨Sp,_,graph,disk,safe,z,γ,endpoint,inside,cross⟩:=facts
  have ap:=D.marks.positive i
  have ep:0<e i:=dist_nonneg.trans_lt (mem_ball.mp (inside 0).1)
  have adapt(x:s.carrier){u:ℝ}(positive:0≤u)(eq:riemannianEDistOf g (p i) x=ENNReal.ofReal (u/a i)):d i (p i) x=u:=by
    change a i*(riemannianEDistOf g (p i) x).toReal=u
    rw [eq,ENNReal.toReal_ofReal (div_nonneg positive ap.le)]
    field_simp
  have endEq:=adapt z (half_pos Sp).le endpoint
  have bd(t:unitInterval):d i (p i) (γ t)≤S i/2:=by
    have bb:= (inside t).2.2.2
    change riemannianEDistOf g (p i) (γ t)≤ENNReal.ofReal (S i/2/a i) at bb
    rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (half_pos Sp).le ap.le),le_div_iff₀ ap] at bb
    rw [scale,mul_comm];exact bb
  have insideDisk(q:s.carrier)(near:d i (p i) q<S i):q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹:=by
    apply safe q (Or.inr ?_)
    rw [ed,ENNReal.ofReal_lt_ofReal_iff (div_pos Sp ap),lt_div_iff₀ ap]
    simpa only [scale,mul_comm (a i)] using near
  refine ⟨ep,inv_pos.mpr (hp _),Sp,graph,disk,insideDisk,z,γ,endEq,fun t=>⟨(inside t).1,bd t⟩,?_⟩
  intro b bp fits
  have lo:A*e i≤d i (p i) z:=by linarith only [endEq,tiny,size]
  have room:a i*B+A*e i≤‖w‖:=by rw [wu];exact far.le
  have times(c:ℝ)(ci:c∈Icc 0 (S i/2)):∃t:unitInterval,d i (p i) (γ t)=c:=by
    obtain ⟨t,atc⟩:=cross c ci
    exact ⟨t,adapt _ ci.1 atc⟩
  have edges:b+len (k i)*e i≤S i/2:=by
    change len (k i)*e i≤W i at window
    linarith only [fits,window]
  obtain ⟨t,q,inter,path,err,loc,high,cap⟩:=use (k i) ap ep γ w (fun t=>(inside t).1) lo room times b bp edges
  change d i (p i) (γ t)∈Icc b (b+len (k i)*e i) at inter
  have inCore:=insideDisk q (by linarith only [(abs_le.mp err).2,bd t,tiny,size])
  refine ⟨t,q,⟨inter.1,?_⟩,path,err,loc,high,inCore.1,inCore.2.1,inCore.2.2,cap⟩
  change len (k i)*e i≤W i at window
  linarith only [inter.2,window]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_a_single_collapsing_material_arc_with_divergent_width_times_curvature_in_every_shrinking_radial_interval_of_its_same_one_sided_normal_disk
