import TwoAxisHelicoid.PaperRawUniformForbiddenGraphBalls
import TwoAxisHelicoid.PaperSingularGraphTangentLimits
import TwoAxisHelicoid.PaperCenteredGraphTaylor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- A normal covector to a central physical disk evaluates arbitrarily
small on all the nearby centered disk chords, relative to their parameter
length, uniformly in the chosen actual plaques. -/
theorem raw_nearby_plaque_chords_have_small_normal_component
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R d:ℝ} (rp:0<R) (dp:0<d) (Q:RawSingularCenteredGraph A o R)
    (f:E3→L[ℝ]ℝ) (normal:∀ v∈(fderiv ℝ Q.position 0).range,f (coordinateToEuclidean v)=0)
    {ε:ℝ} (ep:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ b in 𝓝 o,∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A b r,
      ∀ z∈ball (0:ℂ) δ,|f (coordinateToEuclidean (P.position z)-b)|≤ε*‖z‖ := by
  let F:=f.comp coordinateToEuclidean
  let η:=ε/2
  have hp:0<η:=half_pos ep
  have nearby:∀ᶠ b in 𝓝 o,∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A b r,
        ‖F.comp (fderiv ℝ P.position 0)‖≤η:=by
    by_contra fail
    let bad:Set E3:={b|¬∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A b r,‖F.comp (fderiv ℝ P.position 0)‖≤η}
    obtain ⟨b,viol,bt⟩:=mem_closure_iff_seq_limit.mp ((mem_closure_iff_frequently (s:=bad)).mpr (not_eventually.mp fail))
    have get(n:ℕ):∃ (r:ℝ) (_:d≤r) (P:RawSingularCenteredGraph A (b n) r),η<‖F.comp (fderiv ℝ P.position 0)‖:=by
      have h:=viol n
      simpa only [bad,mem_ofPred_eq,not_forall,not_le,exists_prop] using h
    choose r lo P large using get
    obtain ⟨σ,B,_,_,cv,rangeEq⟩:=raw_centered_graph_subsequence_has_central_tangent finer A regular bt dp rp lo P Q
    have zero:F.comp B=0:=by
      ext z
      exact normal _ (rangeEq ▸ (show B z∈B.range from ⟨z,rfl⟩))
    have cv':Tendsto (fun n=>F.comp (fderiv ℝ (P (σ n)).position 0)) atTop (𝓝 (F.comp B)):=
      (continuous_const.clm_comp continuous_id |>.tendsto B).comp cv
    obtain ⟨n,hn⟩:=(cv'.norm.eventually (isOpen_Iio.mem_nhds (show ‖F.comp B‖<η by simpa only [zero,norm_zero] using hp))).exists
    exact (large (σ n)).not_ge hn.le
  obtain ⟨H,Hpos,taylor⟩:=raw_centered_graph_uniform_taylor (A:=A) dp
  let K:=‖F‖*H+1
  have kp:0<K:=by dsimp [K];positivity
  let δ:=min (d/4) (η/K)
  have dd:0<δ:=lt_min (by positivity) (div_pos hp kp)
  refine ⟨δ,dd,nearby.mono ?_⟩
  intro b near r lo P z hz
  let D:=fderiv ℝ P.position 0
  let u:=P.position z-P.position 0
  have line:‖F (D z)‖≤η*‖z‖:=((F.comp D).le_opNorm z).trans (mul_le_mul_of_nonneg_right (near _ lo P) (norm_nonneg _))
  have small:K*‖z‖≤η:=by
    have h:‖z‖≤η/K:=(mem_ball_zero_iff.mp hz).le.trans (min_le_right _ _)
    linarith only [(le_div_iff₀ kp).mp h]
  have err:‖F (u-D z)‖≤η*‖z‖:=calc
    _ ≤ ‖F‖*(H*‖z‖^2):=(F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (taylor lo P z (ball_subset_ball (min_le_left _ _) hz)) (norm_nonneg _))
    _ ≤ (K*‖z‖)*‖z‖:=by dsimp [K];nlinarith only [sq_nonneg ‖z‖]
    _ ≤ _:=mul_le_mul_of_nonneg_right small (norm_nonneg _)
  have eu:coordinateToEuclidean (P.position 0)=b:=congrArg coordinateToEuclidean P.position_zero
  have rel:F u=f (coordinateToEuclidean (P.position z)-b):=by simp only [F,u,ContinuousLinearMap.comp_apply,map_sub,eu]
  have tri:‖F u‖≤‖F (u-D z)‖+‖F (D z)‖:=by
    simpa only [map_sub,sub_add_cancel] using norm_add_le (F u-F (D z)) (F (D z))
  rw [←rel,←Real.norm_eq_abs]
  exact (tri.trans (add_le_add err line)).trans_eq (by dsimp [η];ring)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nearby_plaque_chords_have_small_normal_component
