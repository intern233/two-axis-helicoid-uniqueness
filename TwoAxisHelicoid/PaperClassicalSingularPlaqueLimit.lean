import TwoAxisHelicoid.PaperOrthogonalPlaqueFrameLimit
import TwoAxisHelicoid.PaperMinimalGraphLimitsAreClassical
import TwoAxisHelicoid.PaperCenteredGraphSideFunction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

/-- On a disk of common radius the heights, their first derivatives and the
frames admit a simultaneous limit. The limiting equation is the classical
minimal graph equation throughout the smaller open disk. -/
theorem classical_singular_plaque_subsequence {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} {A:BlowdownRegularAtlas s a l S L} {b:ℕ→E3} {r:ℕ→ℝ} {d:ℝ}
    (dp:0<d) (lo:∀ n,d≤r n) (P:∀n,RawSingularCenteredGraph A (b n) (r n)) :
    ∃ (σ:ℕ→ℕ) (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ),StrictMono σ ∧
      (∀ x y,T x ⬝ᵥ T y=x ⬝ᵥ y) ∧ v 0=0 ∧
      Tendsto (fun n=>(P (σ n)).frame.toContinuousLinearMap) atTop (𝓝 T.toContinuousLinearMap) ∧
      Tendsto (fun n=>(P (σ n)).frame.symm.toContinuousLinearMap) atTop (𝓝 T.symm.toContinuousLinearMap) ∧
      TendstoUniformlyOn (fun n=>(P (σ n)).height) v atTop (ball 0 (d/8)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (P (σ n)).height) (fderiv ℝ v) atTop (ball 0 (d/8)) ∧
      ∀ z∈ball (0:ℂ) (d/8),ContDiffAt ℝ ∞ v z ∧ MinimalGraphEquation v z := by
  obtain ⟨φ,T,mφ,orth,ft,fi⟩:=physical_orthogonal_frames_convergent_subsequence (fun n=>(P n).frame) (fun n=>(P n).orthogonal)
  have sub n:=ball_subset_ball (x:=(0:ℂ)) (lo n)
  obtain ⟨ψ,v,D,mψ,v0,cv,_,vu,vd,jet⟩:=filled_graph_height_c1_subsequence dp (fun n=>(P (φ n)).height)
    (fun n=>(P (φ n)).zero_height) (fun n z hz=>(P (φ n)).graphData z (sub (φ n) hz))
    (fun n z hz=>(P (φ n)).slope z (sub (φ n) hz))
  let σ:=φ ∘ ψ
  let U:=ball (0:ℂ) (d/8)
  have smaller:U⊆ball 0 d:=ball_subset_ball (by linarith)
  have hu:TendstoUniformlyOn (fun n=>(P (σ n)).height) v atTop U:=vu.mono ball_subset_closedBall
  have hd:TendstoUniformlyOn (fun n=>fderiv ℝ (P (σ n)).height) (fderiv ℝ v) atTop U:=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp vd ε ep] with n hn
    intro z hz
    rw [(jet z hz).1.fderiv]
    exact hn z (ball_subset_closedBall hz)
  refine ⟨σ,T,v,mφ.comp mψ,orth,v0,ft.comp mψ.tendsto_atTop,fi.comp mψ.tendsto_atTop,hu,hd,?_⟩
  intro z hz
  obtain ⟨δ,δp,inside⟩:=Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  let k:Ultrafilter ℕ:=Ultrafilter.of atTop
  have huv:TendstoUniformlyOn (fun n=>(P (σ n)).height) v (k:Filter ℕ) (ball z δ):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    exact Ultrafilter.of_le atTop (Metric.tendstoUniformlyOn_iff.mp (hu.mono inside) ε ep)
  exact minimal_graph_uniform_limit_is_classical k _ v δp
    (fun n w hw=>(P (σ n)).graphData w (sub _ (smaller (inside hw)))) huv
    (cv.mono (inside.trans ball_subset_closedBall)) (jet z hz).1.differentiableAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.classical_singular_plaque_subsequence
