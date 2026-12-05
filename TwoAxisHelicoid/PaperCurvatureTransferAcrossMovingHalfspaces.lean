import TwoAxisHelicoid.PaperConvergingRadialTangentPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem physical_curvature_locally_vanishes_above_limit_plane
    {M:Type*} (Y:ℕ→M→E3) (K:ℕ→M→ℝ) (v:ℕ→E3) {n:E3} (un:‖n‖=1)
    (cv:Tendsto v atTop (𝓝 n))
    (cap:∀A δ η:ℝ,0<A→0<δ→0<η→∀ᶠ i:ℕ in atTop,∀q:M,‖Y i q‖<A→1+δ≤ inner ℝ (Y i q) (v i)→K i q<η):
    ∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:M,dist (Y i q) x<r→K i q<η:=by
  intro x above
  let δ:ℝ:=(inner ℝ x n-1)/4
  have dp:0<δ:=by dsimp [δ];linarith only [above]
  let A:=‖x‖+1
  have ap:0<A:=by dsimp [A];positivity
  refine ⟨min δ 1,lt_min dp zero_lt_one,?_⟩
  intro η ep
  filter_upwards [(Metric.tendsto_nhds.mp cv) (δ/A) (div_pos dp ap),cap A δ η ap dp ep] with i align all
  intro q near
  have ab:‖Y i q‖<A:=by
    have h:=dist_triangle (Y i q) x 0
    rw [dist_zero_right,dist_zero_right] at h
    dsimp [A];linarith only [h,near.trans_le (min_le_right _ _)]
  apply all q ab
  have dif:|inner ℝ (Y i q-x) n|<δ:=(abs_real_inner_le_norm _ _).trans_lt (by rw [un,mul_one,←dist_eq_norm];exact near.trans_le (min_le_left _ _))
  have angle:|inner ℝ (Y i q) (v i-n)|<δ:=(abs_real_inner_le_norm _ _).trans_lt (by
    rw [←dist_eq_norm]
    exact (mul_le_mul_of_nonneg_right ab.le dist_nonneg).trans_lt (by simpa only [mul_comm A] using (lt_div_iff₀ ap).mp align))
  rw [inner_sub_left] at dif
  rw [inner_sub_right] at angle
  have d:4*δ=inner ℝ x n-1:=by dsimp [δ];ring
  linarith only [(abs_lt.mp dif).1,(abs_lt.mp angle).1,d,dp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_curvature_locally_vanishes_above_limit_plane
