import TwoAxisHelicoid.PaperIntrinsicLeafHeightOscillation
import TwoAxisHelicoid.PaperActualRegularPatchCrossingHeightInterval
import Mathlib.Analysis.Convex.PathConnected

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace Convex

/-- In an arbitrarily small neighborhood of a point of a genuine nonconstant-height leaf
there is a crossing arc. Its continuous approximants lie on the original scaled surfaces
and converge uniformly on the whole arc along the very same blowdown filter. -/
theorem BlowdownRegularAtlas.nonconstant_height_gives_actual_crossing_arcs {s:PaperSurface} {a:ℕ→ℝ}
    {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (H:E3→L[ℝ]ℝ) (varies:∃p q:IntrinsicBlowdownLeaf A x,H p.position≠H q.position)
    (q:IntrinsicBlowdownLeaf A x) {V:Set E3} (near:V∈𝓝 q.position):
    ∃ (γ:C(unitInterval,E3)) (G:ℕ→C(unitInterval,E3)), range γ⊆V ∧ H (γ 0)<H q.position ∧
      H q.position<H (γ 1) ∧ (∀j t,∃p:s.carrier,G j t=a j • coordinateToEuclidean (s.position p)) ∧
      TendstoUniformly (fun j t=>G j t) γ (l:Filter ℕ):=by
  let Q:=A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)
  let P:=coordinateToEuclidean ∘ Q.position
  let U:=ball (0:ℂ) (1/4096)
  have zero:(0:ℂ)∈U:=mem_ball_self (by norm_num)
  have pc:ContinuousAt P 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 zero).continuousAt
  have ctr:P 0=q.position:=Q.center
  have inside:P ⁻¹' V∈𝓝 0:=pc (by simpa only [ctr] using near)
  obtain ⟨r,rp,room⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem inside (isOpen_ball.mem_nhds zero))
  obtain ⟨noMax,noMin⟩:=A.actual_patch_height_oscillates reg H varies q
  have lo:∃u∈ball (0:ℂ) r,H (P u)<H (P 0):=by
    by_contra! z
    apply noMin
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with w hw using z w hw
  have hi:∃v∈ball (0:ℂ) r,H (P 0)<H (P v):=by
    by_contra! z
    apply noMax
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with w hw using z w hw
  obtain ⟨u,ur,low⟩:=lo
  obtain ⟨v,vr,high⟩:=hi
  let σ:=Path.segment u v
  have inDisk (t:unitInterval):σ t∈closedBall (0:ℂ) r:=by
    apply (convex_closedBall (0:ℂ) r).segment_subset (ball_subset_closedBall ur) (ball_subset_closedBall vr)
    rw [←Path.range_segment]; exact mem_range_self t
  have subsetU:closedBall (0:ℂ) r⊆U:=fun w m=>(room m).2
  have cp:ContinuousOn P U:=fun w m=>(coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic w m).continuousAt).continuousWithinAt
  let X:=fun j:ℕ=>fun z:ℂ=>coordinateToEuclidean (a j • s.position (Q.parameter j z))
  have cx(j):ContinuousOn (X j) U:=fun w m=>(coordinateToEuclidean.continuous.continuousAt.comp (Q.differentiable j w m).continuousAt).continuousWithinAt
  let γ:C(unitInterval,E3):=⟨P ∘ σ,cp.comp_continuous σ.continuous (fun t=>subsetU (inDisk t))⟩
  let G:=fun j:ℕ=>(⟨X j ∘ σ,(cx j).comp_continuous σ.continuous (fun t=>subsetU (inDisk t))⟩:C(unitInterval,E3))
  have values:TendstoUniformlyOn X P (l:Filter ℕ) (closedBall 0 r):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) r)).mp
      ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono subsetU)
  refine ⟨γ,G,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩;exact (room (inDisk t)).1
  · change H (P (σ 0))<_
    rw [σ.source,←ctr];exact low
  · change _<H (P (σ 1))
    rw [σ.target,←ctr];exact high
  · intro j t
    exact ⟨Q.parameter j (σ t),map_smul coordinateToEuclidean (a j) (s.position (Q.parameter j (σ t)))⟩
  · rw [←tendstoUniformlyOn_univ]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp values ε ep] with j hj
    exact fun t _=>hj _ (inDisk t)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nonconstant_height_gives_actual_crossing_arcs

