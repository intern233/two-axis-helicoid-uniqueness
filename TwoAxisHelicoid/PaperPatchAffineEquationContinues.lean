import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperNonflatHalfstableLeafAccumulation
import TwoAxisHelicoid.HeightLevelMaximum
import TwoAxisHelicoid.HarmonicChartWeingartenFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix Manifold InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A fixed affine equation on one neighborhood in the intrinsic leaf holds on the entire connected leaf. This only uses the analytic physical harmonic parametrizations on each overlapping chart. -/
theorem BlowdownRegularAtlas.leaf_affine_equation_of_germ
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S) (n:Fin 3→ℝ) (b:ℝ) (p:IntrinsicBlowdownLeaf A x) :
    letI:=A.intrinsicLeafTopology reg
    (∀ᶠ q in 𝓝 p,n ⬝ᵥ WithLp.ofLp q.position=b) → ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=b := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_pathConnected reg
  intro seed
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let h:=fun q:IntrinsicBlowdownLeaf A x=>n ⬝ᵥ Y q-b
  have near:h=ᶠ[𝓝 p] 0:=seed.mono fun q val=>sub_eq_zero.mpr val
  have all:∀ q,h q=0:=by
    apply analytic_equation_continues_in_local_charts _ near
    intro q
    let c:=chartAt ℂ q
    have cs:q∈c.source:=mem_chart_source ℂ q
    have geo:=(A.intrinsicLeaf_chart_geometry reg c (chart_mem_atlas ℂ q)).2
    have ay:AnalyticAt ℝ (Y ∘ c.symm) (c q):=analyticAt_pi_iff.mpr fun j=>
      _root_.HarmonicAt.analyticAt ((geo (c q) (c.map_source cs)).1 j)
    exact ⟨c,cs,(((spatialDotBilinear.analyticAt_bilinear _).comp₂ (analyticAt_const (v:=n)) ay).sub analyticAt_const)⟩
  exact fun y hy=>sub_eq_zero.mp (all ⟨y,hy⟩)

/-- The centered parameter is the atlas's actual physical patch at p. A single open disk in this patch contained in a fixed affine plane forces exactly the same affine equation on every point of the original leaf. -/
theorem BlowdownRegularAtlas.leaf_affine_equation_of_actual_patch_disk
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (n:Fin 3→ℝ) (b:ℝ)
    {r:ℝ} (rp:0<r)
    (eq:∀ w∈ball (0:ℂ) r,n ⬝ᵥ (A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)).position w=b):
    ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=b := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let e:=chartAt ℂ p
  let P:=A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
  obtain ⟨d,dp,_,src,center,_,coord⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg p)
  change p∈e.source at src
  change e p=0 at center
  change ∀ w∈ball (0:ℂ) d,(e.symm w).position=coordinateToEuclidean (P.position w) at coord
  apply A.leaf_affine_equation_of_germ reg n b p
  have c:ContinuousAt e p:=e.continuousAt src
  have nb:∀ᶠ q in 𝓝 p,e q∈ball (0:ℂ) (min d r):=c.preimage_mem_nhds (center ▸ ball_mem_nhds _ (lt_min dp rp))
  filter_upwards [e.open_source.mem_nhds src,nb] with q qs hq
  have mark:=coord (e q) (ball_subset_ball (min_le_left _ _) hq)
  rw [e.left_inv qs] at mark
  have same:WithLp.ofLp q.position=P.position (e q):=congrArg WithLp.ofLp mark
  rw [same]
  exact eq (e q) (ball_subset_ball (min_le_right _ _) hq)

end TwoAxisHelicoid.Paper
