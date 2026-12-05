import TwoAxisHelicoid.PaperAnIntrinsiclyEscapingSheetInOneBoundedSpatialWindowOfARemoteCurvatureCoreForcesATrueSecondaryCurvatureSingularityWithinAFixedLargerBallAtTheActualCoreCurvatureScale
set_option maxHeartbeats 600000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A single distance-curvature threshold on all bounded normalized
positive windows excludes every concentration at strictly positive
height, regardless of its horizontal distance from the origin. -/
theorem a_uniform_positive_side_distance_curvature_test_at_the_material_origin_excludes_all_genuine_strictly_positive_secondary_concentrations
    (s:PaperSurface)(l:Ultrafilter ℕ)(a c:ℕ→ℝ)(o:ℕ→E3)(n:E3){C:ℝ}
    (grow:Tendsto c (l:Filter ℕ) atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let d:=fun i (u:s.carrier)=>dist (X i u) (o i)
    (∀K>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,0≤ inner ℝ (X i u-o i) n→d i u*c i≤K→d i u*κ i u≤C)→
    ∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ),inner ℝ x n≤0 := by
  intro X κ d test x hit
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  by_contra! pos
  have xp:0<‖x‖:=norm_pos_iff.mpr (by intro eq;rw [eq,inner_zero_left] at pos;exact pos.false)
  have op:IsOpen {y:E3|0< inner ℝ y n}:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have edge:IsOpen {y:E3|‖x‖/2<‖y‖}:=isOpen_lt continuous_const continuous_norm
  have hood: {y:E3|0< inner ℝ y n}∩{y:E3|‖x‖/2<‖y‖}∩ball x 1∈𝓝 x:=inter_mem (inter_mem (op.mem_nhds pos) (edge.mem_nhds (half_lt_self xp))) (ball_mem_nhds x zero_lt_one)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp hood
  let K:=‖x‖+1
  have kp:0<K:=by dsimp only [K];positivity
  let H:=(|C|+1)/(‖x‖/2)
  have hp:0<H:=div_pos (by positivity) (half_pos xp)
  have ev:=hit r rp H
  have no:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [ev,test K kp,grow.eventually_gt_atTop 0] with i ⟨u,near,high⟩ cap ci
    simp only [inv_inv] at near
    obtain ⟨⟨above,away⟩,ball⟩:=sub (show Z i u∈Metric.ball x r from near)
    change 0< inner ℝ (c i • (X i u-o i)) n at above
    rw [real_inner_smul_left] at above
    have height:0≤ inner ℝ (X i u-o i) n:=((mul_pos_iff_of_pos_left ci).mp above).le
    have length:‖Z i u‖=d i u*c i:=by rw [mul_comm];dsimp only [Z,d];rw [norm_smul,Real.norm_of_nonneg ci.le,dist_eq_norm]
    have upper:‖Z i u‖≤K:=by
      have b:=norm_le_norm_add_norm_sub x (Z i u)
      rw [←dist_eq_norm,dist_comm] at b
      change dist (Z i u) x<1 at ball
      dsimp only [K];linarith only [b,ball]
    have limited:=cap u height (length ▸ upper)
    have h:‖x‖/2*H=|C|+1:=by dsimp only [H];field_simp [(half_pos xp).ne']
    have prod:=mul_lt_mul_of_pos_right (show ‖x‖/2<‖Z i u‖ from away) hp
    have prod':=mul_lt_mul_of_pos_left high (lt_trans (half_pos xp) (show ‖x‖/2<‖Z i u‖ from away))
    rw [h] at prod
    have eq:‖Z i u‖*((c i)⁻¹*κ i u)=d i u*κ i u:=by rw [length];field_simp [ci.ne']
    rw [eq] at prod'
    linarith only [prod,prod',limited,le_abs_self C]
  exact no.exists.elim (fun _ f=>f)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_uniform_positive_side_distance_curvature_test_at_the_material_origin_excludes_all_genuine_strictly_positive_secondary_concentrations
