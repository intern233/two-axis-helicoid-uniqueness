import TwoAxisHelicoid.PaperCenteredGraphTaylor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology
open scoped Topology ContDiff

/-- Simultaneously magnifying heights and horizontal scales by an
arbitrary diverging factor recovers the actual limiting tangent on
every fixed parameter vector, uniformly across the sequence of disks. -/
theorem raw_centered_graph_rescaled_values
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} {S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L} {d:ℝ} (dp:0<d)
    {p:ℕ→E3} {r:ℕ→ℝ} (dr:∀ n,d≤r n) (P:∀ n,RawSingularCenteredGraph A (p n) (r n))
    {B:ℂ→L[ℝ](Fin 3→ℝ)}
    (linear:Tendsto (fun n=>fderiv ℝ (P n).position 0) atTop (𝓝 B))
    {t:ℕ→ℝ} (tp:∀ n,0<t n) (lim:Tendsto t atTop (𝓝 0)) (b:ℂ) :
    Tendsto (fun n=>(t n)⁻¹ • ((P n).position (t n • b)-(P n).position 0)) atTop (𝓝 (B b)) := by
  obtain ⟨H,_,taylor⟩ := raw_centered_graph_uniform_taylor (A:=A) dp
  let X n:=(t n)⁻¹ • ((P n).position (t n • b)-(P n).position 0)
  let D n:=fderiv ℝ (P n).position 0
  have arg : Tendsto (fun n=>t n • b) atTop (𝓝 (0:ℂ)) := by simpa using lim.smul_const b
  have event := arg.eventually (ball_mem_nhds (0:ℂ) (show 0<d/4 by positivity))
  have hzero : Tendsto (fun n=>X n-D n b) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) (g:=fun n=>t n*(H*‖b‖^2)) _ (by simpa using lim.mul_const (H*‖b‖^2))
    filter_upwards [event] with n hn
    have ne := (tp n).ne'
    have eq : X n-D n b = (t n)⁻¹ • ((P n).position (t n • b)-(P n).position 0-D n (t n • b)) := by
      simp only [X,smul_sub,map_smul,smul_smul,inv_mul_cancel₀ ne,one_smul]
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (tp n))]
    apply (mul_le_mul_of_nonneg_left (taylor (dr n) (P n) _ hn) (inv_pos.mpr (tp n)).le).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (tp n)]
    apply le_of_eq
    field_simp
  have eval : Continuous (fun C:ℂ→L[ℝ](Fin 3→ℝ)=>C b) := continuous_id.clm_apply continuous_const
  have value : Tendsto (fun n=>D n b) atTop (𝓝 (B b)) := (eval.tendsto B).comp linear
  simpa only [sub_add_cancel,zero_add] using hzero.add value
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_centered_graph_rescaled_values
