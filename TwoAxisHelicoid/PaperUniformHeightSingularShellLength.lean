import TwoAxisHelicoid.PaperHausdorffLengthOfHeightPatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology MeasureTheory RealInnerProductSpace NNReal ENNReal BigOperators

/-- A single short-secant cone based at all nonzero points controls the
actual one-dimensional Hausdorff measure in every concentric dyadic annulus,
with a common linear bound at all scales. No connectedness is needed. -/
theorem uniform_height_cone_implies_linear_annular_hausdorff_length
    {S:Set E3} {n:E3} (un:‖n‖=1) {δ B:ℝ} (dp:0<δ) (bp:0<B)
    (cone:∀ o∈S, o≠0 → ∀ y∈S,dist y o<δ*‖o‖ → dist y o≤B*|inner ℝ n (y-o)|) :
    ∃ C:ℝ,0<C ∧ ∀ R:ℝ,0<R →
      μH[1] {x:E3 | x∈S ∧ R≤‖x‖ ∧ ‖x‖≤2*R} ≤ ENNReal.ofReal (C*R) := by
  classical
  obtain ⟨centers,_,fc,cover⟩ := (isCompact_closedBall (0:E3) 2).finite_cover_balls (show 0<δ/4 by positivity)
  let F:=fc.toFinset
  let C:ℝ:=(F.card:ℝ)*(B*4)+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro R rp
  let h:=innerSL ℝ n
  let D:Set E3:={x | x∈S ∧ R≤‖x‖ ∧ ‖x‖≤2*R}
  let U (q:E3):Set E3:={x | x∈D ∧ R⁻¹ • x ∈ball q (δ/4)}
  have unionCover:D⊆⋃q∈F,U q:=by
    intro x hx
    have bounded:R⁻¹ • x∈closedBall (0:E3) 2:=by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_eq_div]
      exact (div_le_iff₀ rp).mpr hx.2.2
    obtain ⟨q,qc,near⟩:=mem_iUnion₂.mp (cover bounded)
    exact mem_iUnion₂.mpr ⟨q,fc.mem_toFinset.mpr qc,hx,near⟩
  have each (q:E3):μH[1] (U q)≤ENNReal.ofReal (B*(4*R)) := by
    have len:=hausdorff_length_bound_from_height (U:=U q) h ⟨B,bp.le⟩ (-2*R) (2*R) (by
      intro x hx
      have b:=abs_real_inner_le_norm n x
      rw [un,one_mul] at b
      change -(2:ℝ)*R ≤ inner ℝ n x ∧ inner ℝ n x≤2*R
      exact ⟨by linarith only [(abs_le.mp (b.trans hx.1.2.2)).1],(abs_le.mp (b.trans hx.1.2.2)).2⟩) (by
      intro x hx y hy
      have near:dist (R⁻¹ • y) (R⁻¹ • x)<δ/2:=by
        have a:=dist_triangle (R⁻¹ • y) q (R⁻¹ • x)
        rw [dist_comm q (R⁻¹ • x)] at a
        have dx:dist (R⁻¹ • x) q<δ/4:=hx.2
        have dy:dist (R⁻¹ • y) q<δ/4:=hy.2
        linarith only [a,dx,dy]
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_eq_div] at near
      have distbd:dist y x<δ*‖x‖:=by
        have k:δ*R≤δ*‖x‖:=mul_le_mul_of_nonneg_left hx.1.2.1 dp.le
        have z:0<δ*R:=mul_pos dp rp
        nlinarith only [k,z,(div_lt_iff₀ rp).mp near]
      have bound:=cone x hx.1.1 (norm_pos_iff.mp (rp.trans_le hx.1.2.1)) y hy.1.1 distbd
      rw [dist_comm x y,Real.dist_eq,abs_sub_comm]
      change dist y x ≤ B * |inner ℝ n y-inner ℝ n x|
      rwa [inner_sub_right] at bound)
    have same : 2*R- -2*R=4*R:=by ring
    rw [same] at len
    rw [ENNReal.ofReal_mul bp.le,ENNReal.ofReal_eq_coe_nnreal bp.le]
    exact len
  calc
    μH[1] D ≤ μH[1] (⋃q∈F,U q) := measure_mono unionCover
    _ ≤ ∑ q∈F, μH[1] (U q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q∈F, ENNReal.ofReal (B*(4*R)) := Finset.sum_le_sum (fun q _ => each q)
    _ = ENNReal.ofReal ((F.card:ℝ)*(B*(4*R))) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (p:=(F.card:ℝ)) (by positivity),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C*R) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_height_cone_implies_linear_annular_hausdorff_length
