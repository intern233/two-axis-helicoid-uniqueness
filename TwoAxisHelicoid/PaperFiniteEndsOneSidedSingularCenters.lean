import TwoAxisHelicoid.PaperAccumulatingPlaquesSeparateSide
import TwoAxisHelicoid.PaperFilledCauchyPlaqueBarriers
import TwoAxisHelicoid.PaperRawUniformForbiddenGraphBalls
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- At a nonzero spatial limit of an intrinsically nonconvergent Cauchy
sequence, the raw singular set has a local empty side. The missing
side is precisely the side occupied by the sequence in the filled leaf. -/
theorem BlowdownRegularAtlas.filled_missing_end_exposes_one_side_of_singular_set
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) {o:E3} (so:o∈S) {R:ℝ} (rp:0<R) (Q:RawSingularCenteredGraph A o R)
    {d:ℝ} (dp:0<d) (cover:∀ᶠ b in 𝓝 o,b∈S → ∃ r:ℝ,d≤r ∧ Nonempty (RawSingularCenteredGraph A b r)) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    letI:=A.removableLeaf_hausdorff finer regular reg
    letI:=(A.removableLeaf_connected_countable finer regular reg).1
    letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
    ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → (¬∃ q,Tendsto u atTop (𝓝 q)) →
      Tendsto (fun n=>(u n).position) atTop (𝓝 o) →
      ∃ σ:ℝ,(σ=1 ∨ σ= -1) ∧ (∀ᶠ j in atTop,0<σ*Q.heightGap (u j).position) ∧
        ∀ᶠ b in 𝓝 o,b∈S → σ*Q.heightGap b≤0 := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let _:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
  intro u cu no cv
  obtain ⟨σ,sg,side⟩:=A.filled_cauchy_end_stays_on_one_side_of_singular_graph finer regular reg so rp Q u cu no cv
  obtain ⟨δ,δp,tube⟩:=side univ univ_mem
  have us:∀ᶠ j in atTop,0<σ*Q.heightGap (u j).position:=tube.mono (fun j h=>(h (u j) (by simpa using δp)).2)
  refine ⟨σ,sg,us,?_⟩
  by_contra missing
  have freq:∃ᶠ b in 𝓝 o,b∈S ∧ 0<σ*Q.heightGap b:=by
    simpa only [Filter.Frequently,not_and,not_lt,not_forall] using missing
  have choices:∃ᶠ b in 𝓝 o,0<σ*Q.heightGap b ∧ ∃ r:ℝ,d≤r ∧ Nonempty (RawSingularCenteredGraph A b r):=
    (freq.and_eventually cover).mono (fun b h=>⟨h.1.2,h.2 h.1.1⟩)
  let E: Set E3:={b|0<σ*Q.heightGap b ∧ ∃ r:ℝ,d≤r ∧ Nonempty (RawSingularCenteredGraph A b r)}
  have cl:o∈closure E:=mem_closure_iff_frequently.mpr choices
  obtain ⟨b,bin,bt⟩:=mem_closure_iff_seq_limit.mp cl
  choose r dr data using fun n=>(bin n).2
  let P n:=Classical.choice (data n)
  obtain ⟨ρ,pr,bad⟩:=raw_accumulating_side_plaques_separate_tail finer A regular rp dp Q sg bt
    (fun n=>(bin n).1) dr P cv us
  have same:=A.filled_cauchy_tail_no_separating_plaque finer regular reg u cu o cv ρ pr
  obtain ⟨j,⟨n,sp,neg⟩,ok⟩:=(bad.and same).exists
  exact (ok (b n) (r n) (P n) sp).not_gt neg

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_missing_end_exposes_one_side_of_singular_set
