import TwoAxisHelicoid.PaperAtEveryActualFirstMergerOneUpperVariationalOriginalSpiralExcludesPositiveSupercriticalMarksOnAllFiniteTrueIntrinsicWindowsOfEveryVanishingSecondaryScale
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A positive point of every secondary zoom has a uniform spatial neighborhood on each pointed intrinsic ball with a quantitative true principal curvature bound. Every growing-curvature realization escapes on that same scale. -/
theorem every_actual_secondary_zoom_at_one_upper_spiral_of_each_first_merger_has_all_its_positive_curvature_singularities_at_infinite_normalized_true_intrinsic_distance {m:ℕ}(count:24≤ m){η:ℝ}(ep:0<η):
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {v:E3},IsFlatBlowdownPlane D.atlas v 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let _h:=fun n:E3=>fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
    ∃n:E3,(n=v ∨ n= -v) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃z:ℕ→s.carrier,
    let c:=fun i=>κ i (z i)
    Tendsto (fun i=>X i (z i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃σ L C:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧
      ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (z i) (C/c i) L m σ)) ∧

    ∀t:ℕ→ℝ,Tendsto t (D.l:Filter ℕ) (𝓝 0)→(∀ᶠ i in (D.l:Filter ℕ),0<t i)→
      let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-X i (z i))
      let S:=ActualSecondaryCurvatureConcentrations s a t (fun i=>X i (z i)) (D.l:Filter ℕ)
      ∀x:E3,0< inner ℝ x n→
        (∀K>0,∀b>0,b< inner ℝ x n→∃r>0,∀δ>0,δ<b→
          ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,d i (z i) q≤K*t i→dist (Z i q) x<r→
          t i*κ i q≤A/(b-δ)) ∧
        (∀q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x)→
          Tendsto (fun i=>t i*κ i (q i)) (D.l:Filter ℕ) atTop→
          Tendsto (fun i=>d i (z i) (q i)/t i) (D.l:Filter ℕ) atTop) ∧
        (x∈S→∃q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧
          Tendsto (fun i=>t i*κ i (q i)) (D.l:Filter ℕ) atTop ∧
          Tendsto (fun i=>d i (z i) (q i)/t i) (D.l:Filter ℕ) atTop ∧
          ∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,HasShortPhysicalPath (X i) (q i) v (K/κ i (q i))→κ i v≤2*κ i (q i)) := by
  obtain ⟨A,Ap,all⟩:=every_first_merger_has_an_upper_variational_spiral_whose_strictly_supercritical_positive_marks_escape_intrinsically_at_every_vanishing_secondary_scale count ep
  refine ⟨A,Ap,?_⟩
  intro s core a D v cv ν normal X h κ d
  obtain ⟨n,sg,cn,w,ws,wh,wu,z,zw,zc,spiral,control⟩:=all D cv normal
  refine ⟨n,sg,cn,w,ws,wh,wu,z,zw,zc,spiral,?_⟩
  intro t tz tp Z S x hx
  let l:Filter ℕ:=D.l
  have height(i:ℕ)(q:s.carrier):inner ℝ (Z i q) n=(h n i q-h n i (z i))/t i:=by
    change inner ℝ ((t i)⁻¹ • (X i q-X i (z i))) n=_
    rw [real_inner_smul_left,inner_sub_left,div_eq_inv_mul]
  obtain ⟨bound,escape⟩:=control t tz tp
  have flee(q:ℕ→s.carrier)(qx:Tendsto (fun i=>Z i (q i)) l (𝓝 x))
      (qk:Tendsto (fun i=>t i*κ i (q i)) l atTop):Tendsto (fun i=>d i (z i) (q i)/t i) l atTop:=by
    let b:=inner ℝ x n/2
    have bp:0<b:=half_pos hx
    let H:=A/b+1
    have Hp:0<H:=by dsimp only [H];positivity
    have overThreshold:A<b*H:=by dsimp only [H];field_simp; nlinarith only [bp, sq_pos_of_pos bp]
    apply escape b H bp Hp overThreshold q
    have qq:Tendsto (fun i=>inner ℝ (Z i (q i)) n) l (𝓝 (inner ℝ x n)):=qx.inner (𝕜:=ℝ) tendsto_const_nhds
    filter_upwards [tp,qq (Ioi_mem_nhds (half_lt_self hx)),qk.eventually_ge_atTop H] with i pos above high
    change b < inner ℝ (Z i (q i)) n at above
    rw [height] at above
    exact ⟨((lt_div_iff₀ pos).mp above).le,high⟩
  refine ⟨?_,flee,?_⟩
  · intro K kp b bp gap
    have ct:Continuous (fun y:E3=>inner ℝ y n):=continuous_id.inner continuous_const
    obtain ⟨r,rp,ballU⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const ct) x gap
    refine ⟨r,rp,?_⟩
    intro δ dp db
    filter_upwards [tp,bound K kp δ dp,zc.eventually_gt_atTop 0] with i pos est cpos q near inc
    have high:=ballU (show Z i q∈Metric.ball x r from inc)
    change b< inner ℝ (Z i q) n at high
    rw [height] at high
    have lower: (b-δ)*t i≤h n i q-h n i (z i)+A/κ i (z i)-δ*t i:=by
      rw [sub_mul]
      linarith only [(lt_div_iff₀ pos).mp high,div_pos Ap cpos]
    have up:= (mul_le_mul_of_nonneg_right lower (surfaceCurvatureScale_nonnegative _ q)).trans (est q near)
    rw [mul_assoc,mul_comm (b-δ)] at up
    exact (le_div_iff₀ (sub_pos.mpr db)).mpr up
  · intro hit
    obtain ⟨q,qx,qk,inside⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive tp hit
    exact ⟨q,qx,qk,flee q qx qk,inside⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_secondary_zoom_at_one_upper_spiral_of_each_first_merger_has_all_its_positive_curvature_singularities_at_infinite_normalized_true_intrinsic_distance
