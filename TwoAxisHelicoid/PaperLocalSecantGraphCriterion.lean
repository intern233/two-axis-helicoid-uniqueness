import TwoAxisHelicoid.PaperTransverseRegularNormalProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology

/-- If all limits of normalized secants between moving points near a
center are transverse to a fixed kernel, projection to its normal
coordinate has a Lipschitz inverse on the whole local set. -/
theorem local_secant_graph_of_transverse_limits {S:Set E3} (o:E3) (f:E3→L[ℝ]ℝ)
    (test:∀ (p y:ℕ→E3), (∀ n,p n∈S) → (∀ n,y n∈S) → Tendsto p atTop (𝓝 o) →
      Tendsto y atTop (𝓝 o) → (∀ n,y n≠p n) → ∀ v:E3,‖v‖=1 →
      Tendsto (fun n=>‖y n-p n‖⁻¹ • (y n-p n)) atTop (𝓝 v) → f v≠0) :
    ∃ r C:ℝ,0<r ∧ 0<C ∧ ∀ x∈S∩ball o r,∀ y∈S∩ball o r,
      ‖y-x‖≤C*|f (y-x)| := by
  by_contra fail
  push Not at fail
  let e (n:ℕ):ℝ:=1/((n:ℝ)+1)
  have ep n : 0<e n := by dsimp [e]; positivity
  have cp (n:ℕ) : 0<(n:ℝ)+1 := by positivity
  choose p pi y yi bad using fun n=>fail (e n) (n+1) (ep n) (cp n)
  have pl : Tendsto p atTop (𝓝 o) := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (fun _=>dist_nonneg) (fun n=>(mem_ball.mp (pi n).2).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have yl : Tendsto y atTop (𝓝 o) := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (fun _=>dist_nonneg) (fun n=>(mem_ball.mp (yi n).2).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let t n:=‖y n-p n‖
  let u n: E3:=(t n)⁻¹ • (y n-p n)
  have tp n : 0<t n := lt_of_le_of_lt (mul_nonneg (cp n).le (abs_nonneg _)) (bad n)
  have unit n : ‖u n‖=1 := by
    rw [show u n=(t n)⁻¹ • (y n-p n) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (tp n))]
    exact inv_mul_cancel₀ (tp n).ne'
  have value n : ‖f (u n)‖≤e n := by
    rw [show u n=(t n)⁻¹ • (y n-p n) from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (tp n))]
    change (t n)⁻¹*|f (y n-p n)|≤1/((n:ℝ)+1)
    rw [inv_mul_eq_div,div_le_div_iff₀ (tp n) (cp n),one_mul,mul_comm]
    exact (bad n).le
  have van:Tendsto (fun n=>f (u n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _=>norm_nonneg _) value tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨v,vs,σ,seq,vl⟩ := (isCompact_sphere (0:E3) 1).tendsto_subseq' (x:=u)
    ((Eventually.of_forall fun n=>show u n∈sphere (0:E3) 1 by simpa only [mem_sphere,dist_zero_right] using unit n).frequently)
  have vu : ‖v‖=1 := by simpa only [mem_sphere,dist_zero_right] using vs
  have ne (n) : y n≠p n := sub_ne_zero.mp (norm_pos_iff.mp (tp n))
  have nz := test (p ∘ σ) (y ∘ σ) (fun n=>(pi _).1) (fun n=>(yi _).1)
    (pl.comp seq.tendsto_atTop) (yl.comp seq.tendsto_atTop) (fun n=>ne (σ n)) v vu vl
  exact nz (tendsto_nhds_unique ((f.continuous.tendsto v).comp vl) (van.comp seq.tendsto_atTop))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_secant_graph_of_transverse_limits
