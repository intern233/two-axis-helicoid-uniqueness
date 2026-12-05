import TwoAxisHelicoid.PaperTwoIntrinsicallySeparatedHighCurvatureSamplesInOneSmallOriginalWindowGiveTwoControlledCoresWhoseMutualSpatialDistanceDominatesBothCurvatureLengths
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Both cores are reachable from the original mark at vanishing intrinsic
distance. Their spatial separation dominates either curvature length
and their intrinsic separation dominates the original confining width. -/
theorem a_refining_material_radial_family_has_two_same_filter_curvature_cores_intrinsically_close_to_its_seed_but_separated_by_arbitrarily_many_widths_and_by_arbitrarily_many_of_both_curvature_lengths
    (s:PaperSurface){a e W G:ℕ→ℝ}{p:ℕ→s.carrier}{l:Filter ℕ}(finer:l≤atTop)
    {A:ℝ}(_Ap:0<A){w:E3}(wu:‖w‖=1)(ap:∀i,0<a i)(az:Tendsto a l (𝓝 0))
    (ez:Tendsto e l (𝓝 0))(wz:Tendsto W l (𝓝 0))(grows:Tendsto G l atTop):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    (∀ᶠ i in l,0<e i ∧ ∀b≥0,b+W i≤1→∃q:s.carrier,|d i (p i) q-b|≤W i+A*e i ∧ dist (X i q) w≤A*e i ∧ G i<e i*κ i q)→
    ∃(v z:ℕ→s.carrier)(K:ℕ→ℝ),Tendsto K l atTop ∧
      ∀ᶠ i in l,0<K i ∧ 0<e i ∧ d i (p i) (v i)≤(K i)⁻¹ ∧ d i (p i) (z i)≤(K i)⁻¹ ∧
        K i*e i<d i (v i) (z i) ∧ dist (X i (v i)) w≤(A+1)*e i ∧ dist (X i (z i)) w≤(A+1)*e i ∧
        K i<e i*κ i (v i) ∧ K i<e i*κ i (z i) ∧
        K i≤dist (X i (z i)) (X i (v i))*κ i (v i) ∧ K i≤dist (X i (z i)) (X i (v i))*κ i (z i) ∧
        (∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (K i/κ i (v i))→κ i q≤2*κ i (v i)) ∧
        (∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K i/κ i (z i))→κ i q≤2*κ i (z i)) := by
  classical
  intro X κ d rows
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scaled(i:ℕ)(x q:s.carrier):d i x q=a i*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have tri(i:ℕ)(x y z:s.carrier):d i x z≤d i x y+d i y z:=by
    simpa only [scaled,mul_add] using mul_le_mul_of_nonneg_left (dist_triangle x y z) (ap i).le
  let h:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<h k:=by dsimp only [h];positivity
  let P:=fun (k i:ℕ)(q:s.carrier×s.carrier)=>
    0<e i ∧ d i (p i) q.1≤(h k)⁻¹ ∧ d i (p i) q.2≤(h k)⁻¹ ∧
    h k*e i<d i q.1 q.2 ∧ dist (X i q.1) w≤(A+1)*e i ∧ dist (X i q.2) w≤(A+1)*e i ∧
    h k<e i*κ i q.1 ∧ h k<e i*κ i q.2 ∧
    h k≤dist (X i q.2) (X i q.1)*κ i q.1 ∧ h k≤dist (X i q.2) (X i q.1)*κ i q.2 ∧
    (∀v:s.carrier,HasShortPhysicalPath (X i) q.1 v (h k/κ i q.1)→κ i v≤2*κ i q.1) ∧
    ∀v:s.carrier,HasShortPhysicalPath (X i) q.2 v (h k/κ i q.2)→κ i v≤2*κ i q.2
  have each(k:ℕ):∀ᶠ i in l,∃q,P k i q:=by
    obtain ⟨H,_,prepare⟩:=two_intrinsically_separated_original_samples_of_large_width_times_curvature_give_two_controlled_cores_separated_in_both_of_their_own_curvature_units (hp k) (hp k)
    obtain ⟨B,_,choosePair⟩:=prepare s
    let b:=(h k)⁻¹/4
    have bp:0<b:=div_pos (inv_pos.mpr (hp k)) (by norm_num)
    have bs:b≤1/4:=by
      have h1:1≤h k:=by dsimp only [h];linarith only [Nat.cast_nonneg (α:=ℝ) k]
      have bb: (h k)⁻¹≤(1:ℝ):=by simpa only [inv_one] using inv_anti₀ zero_lt_one h1
      dsimp only [b];linarith only [bb]
    have e₁:Tendsto (fun i=>W i+A*e i) l (𝓝 0):=by simpa only [mul_zero,zero_add] using wz.add (ez.const_mul A)
    have e₂:Tendsto (fun i=>(h k+4)*e i) l (𝓝 0):=by simpa only [mul_zero] using ez.const_mul (h k+4)
    have e₃:Tendsto (fun i=>a i*B+(A+2)*e i) l (𝓝 0):=by simpa only [zero_mul,mul_zero,zero_add] using (az.mul_const B).add (ez.const_mul (A+2))
    filter_upwards [rows,wz.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),e₁.eventually_lt_const (show 0<b/8 by positivity),e₂.eventually_lt_const (show 0<b/8 by positivity),e₃.eventually_lt_const zero_lt_one,grows.eventually_ge_atTop (max H (h k))] with i row ws err width far large
    obtain ⟨ep,mark⟩:=row
    obtain ⟨x₀,e₀,l₀,c₀⟩:=mark 0 le_rfl (by linarith only [ws])
    obtain ⟨x₁,e₁,l₁,c₁⟩:=mark b bp.le (by linarith only [ws,bs])
    rw [sub_zero] at e₀
    have gap:b-2*(W i+A*e i)≤d i x₀ x₁:=by linarith only [(abs_le.mp e₀).2,(abs_le.mp e₁).1,tri i (p i) x₀ x₁]
    have w0:0<h k*e i:=mul_pos (hp k) ep
    have remote:3*e i<d i x₀ x₁:=by nlinarith only [gap,width,err,w0,ep]
    have located(x:s.carrier)(near:dist (X i x) w≤A*e i):a i*B+2*e i≤‖X i x‖:=by
      have rw₀:=dist_triangle w (X i x) 0
      rw [dist_zero_right,dist_zero_right,dist_comm w,wu] at rw₀
      nlinarith only [rw₀,near,far]
    obtain ⟨u,v,o₀,o₁,separated,prod₀,prod₁⟩:=choosePair (ap i) ep x₀ x₁ remote ((le_max_left _ _).trans_lt (large.trans_lt c₀)) ((le_max_left _ _).trans_lt (large.trans_lt c₁)) (located _ l₀) (located _ l₁)
    have move{x q:s.carrier}(path:HasShortPhysicalPath (X i) x q (e i)):d i x q≤e i:=by
      have near:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (ap i) path
      change riemannianEDistOf g x q≤ENNReal.ofReal (e i/a i) at near
      rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg ep.le (ap i).le),le_div_iff₀ (ap i)] at near
      rw [scaled,mul_comm];exact near
    have loc{x q:s.carrier}(path:HasShortPhysicalPath (X i) x q (e i))(atx:dist (X i x) w≤A*e i):dist (X i q) w≤(A+1)*e i:=by
      nlinarith only [path.dist_le,atx,dist_triangle (X i q) (X i x) w]
    have bound:(h k)⁻¹=4*b:=by dsimp only [b];ring
    refine ⟨(u,v),ep,?_,?_,?_,loc o₀.1 l₀,loc o₁.1 l₁,?_,?_,prod₀,prod₁,o₀.2.2,o₁.2.2⟩
    · nlinarith only [bound,err,width,tri i (p i) x₀ u,(abs_le.mp e₀).2,move o₀.1,bp,w0]
    · nlinarith only [bound,err,width,tri i (p i) x₁ v,(abs_le.mp e₁).2,move o₁.1,bp,w0]
    · change d i x₀ x₁-2*e i≤d i u v at separated
      change h k*e i<d i u v
      nlinarith only [gap,err,width,separated,ep,bp]
    · exact ((le_max_right _ _).trans_lt (large.trans_lt c₀)).trans_le (mul_le_mul_of_nonneg_left o₀.2.1 ep.le)
    · exact ((le_max_right _ _).trans_lt (large.trans_lt c₁)).trans_le (mul_le_mul_of_nonneg_left o₁.2.1 ep.le)
  obtain ⟨k,kg,ok⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃q,P k i q) each
  let F:=fun i=>if yes:∃q,P (k i) i q then yes.choose else (p i,p i)
  have out:∀ᶠ i in l,P (k i) i (F i):=ok.mono (fun i pos=>by dsimp only [F];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq pos))
  have grow:Tendsto (fun i=>h (k i)) l atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (k i:ℝ)≤h (k i) by dsimp only [h];linarith))
    exact tendsto_natCast_atTop_atTop.comp kg
  exact ⟨fun i=>(F i).1,fun i=>(F i).2,fun i=>h (k i),grow,out.mono (fun i info=>⟨hp _,info⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_refining_material_radial_family_has_two_same_filter_curvature_cores_intrinsically_close_to_its_seed_but_separated_by_arbitrarily_many_widths_and_by_arbitrarily_many_of_both_curvature_lengths
