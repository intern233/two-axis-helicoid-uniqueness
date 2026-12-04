import TwoAxisHelicoid.PaperStatements
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Compact subsets of a strict Euclidean halfspace fit into a ball
centered on its normal ray whose closure misses the boundary origin. -/
theorem compact_strict_halfspace_subset_ball_on_normal_ray
    {K:Set E3} (kc:IsCompact K) (kn:K.Nonempty) {m:E3} (unit:‖m‖=1)
    (positive:∀ v∈K,0 < inner ℝ v m) :
    ∃ T r:ℝ,0<T ∧ 0<r ∧ r<T ∧ K⊆ball (T • m) r := by
  have ch:Continuous (fun v:E3=>inner ℝ v m):=continuous_id.inner continuous_const
  obtain ⟨u,uk,least⟩:=kc.exists_isMinOn kn ch.continuousOn
  obtain ⟨v,_,most⟩:=kc.exists_isMaxOn kn ((continuous_norm (E:=E3)).pow 2).continuousOn
  let δ := inner ℝ u m
  have dp:0<δ:=positive u uk
  let T:=(‖v‖^2+1)/(2*δ)
  have Tpos:0<T:=by dsimp [T];positivity
  have eq:T*(2*δ)=‖v‖^2+1:=div_mul_cancel₀ _ (mul_pos (by norm_num) dp).ne'
  have all (z:E3)(hz:z∈K):dist z (T • m)<T:=by
    have low:δ ≤ inner ℝ z m :=least hz
    have high:‖z‖^2≤‖v‖^2:=most hz
    have more : T*δ≤T*(inner ℝ z m):=mul_le_mul_of_nonneg_left low Tpos.le
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) Tpos.le).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos Tpos,unit,mul_one]
    nlinarith only [eq,high,more]
  obtain ⟨w,wk,far⟩:=kc.exists_isMaxOn kn (continuous_id.dist (continuous_const (y:=T • m))).continuousOn
  let r:=(dist w (T • m)+T)/2
  have upper:=all w wk
  have between:dist w (T • m)<r:=by dsimp [r];linarith
  refine ⟨T,r,Tpos,(dist_nonneg.trans_lt between),by dsimp [r];linarith,?_⟩
  exact fun y hy=> (show dist y (T • m)≤dist w (T • m) from far hy).trans_lt between
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_strict_halfspace_subset_ball_on_normal_ray
