import TwoAxisHelicoid.PaperFromAnyOriginalPointOfLargeWidthTimesCurvatureOneMayMoveLessThanTheWidthToAControlledCoreWhoseWholeSpatialWindowHasTrueIntrinsicRadiusLessThanTheSameWidth
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The number of marks is arbitrary. All their curvature windows grow on
the original filter and every distinct pair separates both intrinsically
in width units and extrinsically in the first mark's curvature units. -/
theorem a_refining_family_of_material_rows_in_one_collapsing_spatial_ball_has_any_finite_number_of_mutually_separated_controlled_curvature_cores_intrinsically_close_to_its_original_seed
    (s:PaperSurface){a e W G:ℕ→ℝ}{p:ℕ→s.carrier}{l:Filter ℕ}(finer:l≤atTop)
    {A:ℝ}{w:E3}(wu:‖w‖=1)(ap:∀i,0<a i)(az:Tendsto a l (𝓝 0))
    (ez:Tendsto e l (𝓝 0))(wz:Tendsto W l (𝓝 0))(grows:Tendsto G l atTop):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    (∀ᶠ i in l,0<e i ∧ ∀b≥0,b+W i≤1→∃q:s.carrier,|d i (p i) q-b|≤W i+A*e i ∧ dist (X i q) w≤A*e i ∧ G i<e i*κ i q)→
    ∀N:ℕ,∃(F:ℕ→Fin N→s.carrier)(K:ℕ→ℝ),Tendsto K l atTop ∧ ∀ᶠ i in l,0<K i ∧ 0<e i ∧
      (∀j:Fin N,d i (p i) (F i j)≤(K i)⁻¹ ∧ dist (X i (F i j)) w≤(A+1)*e i ∧
        K i<e i*κ i (F i j) ∧ ∀v:s.carrier,HasShortPhysicalPath (X i) (F i j) v (K i/κ i (F i j))→κ i v≤2*κ i (F i j)) ∧
      ∀j k:Fin N,j≠k→K i*e i<d i (F i j) (F i k) ∧ K i≤dist (X i (F i k)) (X i (F i j))*κ i (F i j) := by
  classical
  intro X κ d rows N
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scaled(i:ℕ)(x q:s.carrier):d i x q=a i*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have tri(i:ℕ)(x y z:s.carrier):d i x z≤d i x y+d i y z:=by simpa only [scaled,mul_add] using mul_le_mul_of_nonneg_left (dist_triangle x y z) (ap i).le
  have symm(i:ℕ)(x y:s.carrier):d i x y=d i y x:=by rw [scaled,scaled,dist_comm]
  let h:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<h k:=by dsimp only [h];positivity
  let P:=fun (k i:ℕ)(F:Fin N→s.carrier)=>0<e i ∧
    (∀j:Fin N,d i (p i) (F j)≤(h k)⁻¹ ∧ dist (X i (F j)) w≤(A+1)*e i ∧ h k<e i*κ i (F j) ∧ ∀v:s.carrier,HasShortPhysicalPath (X i) (F j) v (h k/κ i (F j))→κ i v≤2*κ i (F j)) ∧
    ∀j v:Fin N,j≠v→h k*e i<d i (F j) (F v) ∧ h k≤dist (X i (F v)) (X i (F j))*κ i (F j)
  have each(k:ℕ):∀ᶠ i in l,∃F,P k i F:=by
    obtain ⟨H,_,prep⟩:=one_short_move_from_a_remote_sample_of_large_width_times_curvature_supplies_growing_internal_control_and_captures_all_sheets_in_a_prescribed_multiple_of_its_curvature_length (hp k) (hp k)
    obtain ⟨B,_,select⟩:=prep s
    let b:=(h k)⁻¹/(4*((N:ℝ)+1))
    have pp:0<4*((N:ℝ)+1):=by positivity
    have bp:0<b:=div_pos (inv_pos.mpr (hp k)) pp
    have eq:(4*((N:ℝ)+1))*b=(h k)⁻¹:=by dsimp only [b];field_simp
    have h1:1≤h k:=by dsimp only [h];linarith only [Nat.cast_nonneg (α:=ℝ) k]
    have binv:(h k)⁻¹≤(1:ℝ):=by simpa only [inv_one] using inv_anti₀ zero_lt_one h1
    have index(j:Fin N):0≤(j.val:ℝ)*b ∧ (j.val:ℝ)*b≤(h k)⁻¹/4:=by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) bp.le,?_⟩
      have low:(j.val:ℝ)≤N:=by exact_mod_cast j.isLt.le
      nlinarith only [eq,mul_le_mul_of_nonneg_right low bp.le,bp]
    have e₁:Tendsto (fun i=>W i+A*e i) l (𝓝 0):=by simpa only [mul_zero,zero_add] using wz.add (ez.const_mul A)
    have e₂:Tendsto (fun i=>(h k+4)*e i) l (𝓝 0):=by simpa only [mul_zero] using ez.const_mul (h k+4)
    have e₃:Tendsto (fun i=>a i*B+(A+2)*e i) l (𝓝 0):=by simpa only [zero_mul,mul_zero,zero_add] using (az.mul_const B).add (ez.const_mul (A+2))
    filter_upwards [rows,wz.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),e₁.eventually_lt_const (show 0<b/8 by positivity),e₂.eventually_lt_const (show 0<b/8 by positivity),e₃.eventually_lt_const zero_lt_one,grows.eventually_ge_atTop (max H (h k))] with i row ws err width far large
    obtain ⟨ep,mark⟩:=row
    have seeds(j:Fin N):=mark ((j.val:ℝ)*b) (index j).1 (by linarith only [(index j).2,binv,ws])
    choose Z loc ambient high using seeds
    have outside(j:Fin N):a i*B+2*e i≤‖X i (Z j)‖:=by
      have tri₀:=dist_triangle w (X i (Z j)) 0
      rw [dist_zero_right,dist_zero_right,dist_comm w,wu] at tri₀
      nlinarith only [tri₀,ambient j,far]
    have cores(j:Fin N):=select (ap i) ep (Z j) ((le_max_left _ _).trans_lt (large.trans_lt (high j))) (outside j)
    choose F pick pos cap using cores
    have move(j:Fin N):d i (Z j) (F j)≤e i:=by
      have near:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (ap i) (pick j).1
      change riemannianEDistOf g (Z j) (F j)≤ENNReal.ofReal (e i/a i) at near
      rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg ep.le (ap i).le),le_div_iff₀ (ap i)] at near
      rw [scaled,mul_comm];exact near
    have localErr(j:Fin N):|d i (p i) (F j)-(j.val:ℝ)*b|≤W i+A*e i+e i:=by
      have tri₀:=tri i (p i) (Z j) (F j)
      have tri₁:=tri i (p i) (F j) (Z j)
      rw [symm i (F j) (Z j)] at tri₁
      exact abs_le.mpr ⟨by linarith only [tri₁,move j,(abs_le.mp (loc j)).1],by linarith only [tri₀,move j,(abs_le.mp (loc j)).2]⟩
    have hpos:0<h k*e i:=mul_pos (hp k) ep
    have inside(j:Fin N):d i (p i) (F j)≤(h k)⁻¹:=by
      have kk:b≤(h k)⁻¹:=by nlinarith only [eq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) bp.le,bp]
      nlinarith only [(abs_le.mp (localErr j)).2,err,width,(index j).2,kk,bp,hpos]
    refine ⟨F,ep,?_,?_⟩
    · intro j
      refine ⟨inside j,?_,?_,(pick j).2.2⟩
      · nlinarith only [dist_triangle (X i (F j)) (X i (Z j)) w,(pick j).1.dist_le,ambient j]
      · exact ((le_max_right _ _).trans_lt (large.trans_lt (high j))).trans_le (mul_le_mul_of_nonneg_left (pick j).2.1 ep.le)
    · intro j v ne
      have gap(x y:Fin N)(lt:x<y):h k*e i<d i (F x) (F y):=by
        have jump:(x.val:ℝ)+1≤(y.val:ℝ):=by exact_mod_cast (show x.val+1≤y.val from lt)
        nlinarith only [mul_le_mul_of_nonneg_right jump bp.le,(abs_le.mp (localErr x)).2,(abs_le.mp (localErr y)).1,tri i (p i) (F x) (F y),err,width,ep,bp]
      have sep:h k*e i<d i (F j) (F v):=by
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact gap j v lt
        · rw [symm];exact gap v j gt
      refine ⟨sep,(div_le_iff₀ (pos j)).mp (le_of_not_gt ?_)⟩
      intro close
      have near:=cap j (F v) close
      have lower:e i≤h k*e i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 ep.le
      exact (lower.trans_lt sep).not_ge near
  obtain ⟨k,kg,ok⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃F,P k i F) each
  let F:=fun i=>if yes:∃F,P (k i) i F then yes.choose else (fun _=>p i)
  have out:∀ᶠ i in l,P (k i) i (F i):=ok.mono (fun i pos=>by dsimp only [F];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq pos))
  have grow:Tendsto (fun i=>h (k i)) l atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (k i:ℝ)≤h (k i) by dsimp only [h];linarith))
    exact tendsto_natCast_atTop_atTop.comp kg
  exact ⟨F,fun i=>h (k i),grow,out.mono (fun i info=>⟨hp _,info⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_refining_family_of_material_rows_in_one_collapsing_spatial_ball_has_any_finite_number_of_mutually_separated_controlled_curvature_cores_intrinsically_close_to_its_original_seed
