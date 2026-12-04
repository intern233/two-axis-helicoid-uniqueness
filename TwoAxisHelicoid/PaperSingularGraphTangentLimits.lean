import TwoAxisHelicoid.PaperRawSingularCenteredGraphs
import TwoAxisHelicoid.PaperTiltedGraphSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology ContDiff

/-- If actual singular leaf graphs have converging centers and a common
positive radius, some subsequence of their actual Cartesian derivatives
converges to a parametrization of the tangent plane of the central leaf.
No convergence of the leaves, frames, or independently chosen normals
is an input. -/
theorem raw_centered_graph_subsequence_has_central_tangent
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {p:ℕ→E3} {o:E3} (conv:Tendsto p atTop (𝓝 o)) {radii:ℕ→ℝ} {d R:ℝ} (dp:0<d) (Rp:0<R)
    (lower : ∀ n,d≤radii n) (P : ∀ n,RawSingularCenteredGraph A (p n) (radii n))
    (Q : RawSingularCenteredGraph A o R) :
    ∃ (σ:ℕ→ℕ) (B:ℂ→L[ℝ](Fin 3→ℝ)), StrictMono σ ∧ Injective B ∧
      Tendsto (fun n=>fderiv ℝ (P (σ n)).position 0) atTop (𝓝 B) ∧ B.range=(fderiv ℝ Q.position 0).range := by
  have all n := ball_subset_ball (x:=(0:ℂ)) (lower n)
  obtain ⟨σ,f,D,seq,f0,_,_,_,ud,regularF⟩ := tilted_filled_graphs_spatial_c1_subsequence dp
    (fun n=>(P n).frame) (fun n=>(P n).height) (fun n=>(P n).orthogonal) (fun n=>(P n).zero_height)
    (fun n z hz=>(P n).graphData z (all n hz)) (fun n z hz=>(P n).slope z (all n hz))
  let U:=ball (0:ℂ) (d/8)
  have interior (n) : d/8≤radii n := (show d/8≤d by linarith).trans (lower n)
  let patches n := (P (σ n)).patch (interior (σ n))
  let G := fun z => f z+WithLp.ofLp o
  have zeroU : (0:ℂ)∈U := mem_ball_self (by positivity)
  have zeroV : (0:ℂ)∈ball (0:ℂ) R := mem_ball_self Rp
  have deriv z (hz:z∈U) : fderiv ℝ G z=D z := ((regularF z hz).1.add_const (WithLp.ofLp o)).fderiv
  have smooth z (hz:z∈U) : ContDiffAt ℝ 1 G z := (regularF z hz).2.1.add contDiffAt_const
  have unif : TendstoUniformlyOn (fun n=>fderiv ℝ (patches n).toFun) (fderiv ℝ G) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ud ε ep] with n hn
    intro z hz
    change dist (fderiv ℝ G z) (fderiv ℝ (P (σ n)).position z)<ε
    rw [deriv z hz,(P (σ n)).position_derivative (ball_subset_ball (interior (σ n)) hz)]
    exact hn z (ball_subset_closedBall hz)
  have center : Tendsto (fun n=>(patches n).toFun 0) atTop (𝓝 (G 0)) := by
    have lim := (surfaceCartesianEquiv.continuous.tendsto o).comp (conv.comp seq.tendsto_atTop)
    have cart (x:E3) : surfaceCartesianEquiv x = WithLp.ofLp x := rfl
    simpa only [cart,patches,RawSingularCenteredGraph.patch,RawSingularCenteredGraph.position_zero,
      G,f0,zero_add,Function.comp_def] using lim
  let H:=Q.patch (le_refl R)
  have uq : TendstoLocallyUniformlyOn (fun _:ℕ=>fderiv ℝ H.toFun) (fderiv ℝ H.toFun) atTop (ball (0:ℂ) R) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε ep
    exact Eventually.of_forall fun _ z _=>by simpa only [dist_self] using ep
  have eq : G 0=H.toFun 0 := by
    change f 0+WithLp.ofLp o = Q.position 0
    rw [f0,zero_add,Q.position_zero]
  have inj : Injective (fderiv ℝ G 0) := (deriv 0 zeroU).symm ▸ (regularF 0 zeroU).2.2
  have contact := raw_patch_limits_have_equal_tangents_at_contact finer regular patches (fun _:ℕ=>H)
    isOpen_ball isOpen_ball smooth (fun z hz=>(H.smoothAt z hz).of_le (by norm_num)) unif.tendstoLocallyUniformlyOn uq
    zeroU zeroV center tendsto_const_nhds eq inj (H.immersive 0 zeroV)
  refine ⟨σ,D 0,seq,(regularF 0 zeroU).2.2,?_,?_⟩
  · rw [←deriv 0 zeroU]
    exact unif.tendsto_at zeroU
  · rw [←deriv 0 zeroU]
    exact contact
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_centered_graph_subsequence_has_central_tangent
