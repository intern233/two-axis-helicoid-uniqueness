import TwoAxisHelicoid.PaperRawRescaledTangentGraph
import TwoAxisHelicoid.PaperRawUniformForbiddenGraphBalls
import TwoAxisHelicoid.PaperSingularGraphTangentLimits

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology Filter Function
open scoped Topology ContDiff

/-- A nonzero rescaled limit of secants between singular points whose
base points move towards the same central leaf cannot lie in the
tangent plane of that leaf. -/
theorem raw_moving_singular_secants_cannot_limit_to_leaf_tangent
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {p y:ℕ→E3} {o v:E3} (conv:Tendsto p atTop (𝓝 o)) (sy:∀ n,y n∈S)
    {R d α:ℝ} (Rp:0<R) (dp:0<d) (ap:0<α) (Q:RawSingularCenteredGraph A o R)
    {r:ℕ→ℝ} (dr:∀ n,d≤r n) (P:∀ n,RawSingularCenteredGraph A (p n) (r n))
    (voids:∀ n z,z∈ball (0:ℂ) (r n) \ {0} →
      Disjoint (ball (coordinateToEuclidean ((P n).position z)) (α*‖z‖)) S)
    {t:ℕ→ℝ} (tp:∀ n,0<t n) (lim:Tendsto t atTop (𝓝 0)) (vn:v≠0)
    (sec:Tendsto (fun n=>(t n)⁻¹ • (y n-p n)) atTop (𝓝 v)) :
    surfaceCartesianEquiv v∉(fderiv ℝ Q.position 0).range := by
  intro tangent
  obtain ⟨σ,B,seq,_,der,equal⟩ := raw_centered_graph_subsequence_has_central_tangent finer A regular conv dp Rp dr P Q
  rw [←equal] at tangent
  obtain ⟨b,bt⟩ := tangent
  have bn : b≠0 := by
    intro e
    apply vn
    apply surfaceCartesianEquiv.injective
    simpa only [e,map_zero] using bt.symm
  let τ n:=t (σ n)
  have tl : Tendsto τ atTop (𝓝 0) := lim.comp seq.tendsto_atTop
  have pos n : 0<τ n := tp _
  have posrad := mul_pos ap (norm_pos_iff.mpr bn)
  have atb := raw_centered_graph_rescaled_values dp (fun n=>dr (σ n)) (fun n=>P (σ n)) der pos tl b
  let Z n:=coordinateToEuclidean ((P (σ n)).position (τ n • b))
  have phy : Tendsto (fun n=>(τ n)⁻¹ • (Z n-p (σ n))) atTop (𝓝 v) := by
    have h := (coordinateToEuclidean.continuous.tendsto (B b)).comp atb
    have id (x:E3) : coordinateToEuclidean (WithLp.ofLp x)=x := rfl
    change B b=surfaceCartesianEquiv v at bt
    change Tendsto (fun n=>coordinateToEuclidean ((τ n)⁻¹ • ((P (σ n)).position (τ n • b)-(P (σ n)).position 0))) atTop (𝓝 (coordinateToEuclidean (B b))) at h
    rw [bt,surfaceEuclidean_toCartesian] at h
    simp only [RawSingularCenteredGraph.position_zero,id] at h
    exact h
  have delta : Tendsto (fun n=>(τ n)⁻¹ • (y (σ n)-Z n)) atTop (𝓝 0) := by
    have h := (sec.comp seq.tendsto_atTop).sub phy
    change Tendsto (fun n=>(τ n)⁻¹ • (y (σ n)-p (σ n)) - (τ n)⁻¹ • (Z n-p (σ n))) atTop (𝓝 (v-v)) at h
    simpa only [←smul_sub,sub_sub_sub_cancel_right,sub_self] using h
  have zlim : Tendsto (fun n=>τ n • b) atTop (𝓝 (0:ℂ)) := by simpa using tl.smul_const b
  obtain ⟨n,close,small⟩ := ((delta.eventually (ball_mem_nhds (0:E3) posrad)).and
    (zlim.eventually (ball_mem_nhds (0:ℂ) dp))).exists
  have refined : (τ n)⁻¹*‖y (σ n)-Z n‖<α*‖b‖ := by
    have near := mem_ball_zero_iff.mp close
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos n))] at near
  have inside : y (σ n)∈ball (Z n) (α*‖τ n • b‖) := by
    rw [mem_ball,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (pos n)]
    calc
      _ = τ n*((τ n)⁻¹*‖y (σ n)-Z n‖) := by rw [←mul_assoc,mul_inv_cancel₀ (pos n).ne',one_mul]
      _ < τ n*(α*‖b‖) := mul_lt_mul_of_pos_left refined (pos n)
      _ = _ := by ring
  exact Set.disjoint_left.mp (voids (σ n) (τ n • b) ⟨ball_subset_ball (dr _) small,
    smul_ne_zero (pos n).ne' bn⟩) inside (sy _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_moving_singular_secants_cannot_limit_to_leaf_tangent
