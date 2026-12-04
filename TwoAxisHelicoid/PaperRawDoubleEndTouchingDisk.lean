import TwoAxisHelicoid.PaperRawDoubleFiniteEndProjectionTube
import TwoAxisHelicoid.PaperPhysicalMaximalProjectionDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- At a genuine nonzero missing end the maximal physical inverse disk touches
the actual singular plaque at its central projection, on a strict common side. -/
theorem raw_filled_double_end_has_actual_one_sided_touching_disk
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) {h:ℝ} (hp:0<h) (Q:RawSingularCenteredGraph A o h) :
∀ (x:E3) (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
      HasDoubleNormalSheets s N a l S L p.position →
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).2.1
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let P:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → (¬∃ y,Tendsto u atTop (𝓝 y)) →
      Tendsto (P ∘ u) atTop (𝓝 o) →
      ∃ (C : ℝ≥0) (σ : ℝ), (σ=1 ∨ σ= -1) ∧ ∀ O ∈ 𝓝 o, ∀ τ : ℝ, 0 < τ →
        ∀ᶠ j in atTop, let c := Q.basePoint (P (u j))
          ∃ r : ℝ, 0 < r ∧ r < τ ∧ (0:ℂ) ∈ sphere c r ∧
          ∃ H : ℂ → RemovableLeafPoint (A.leaf x) S, H c = u j ∧
            LipschitzOnWith C H (ball c r) ∧
            (∀ z ∈ ball c r, Q.basePoint (P (H z)) = z ∧ P (H z) ∈ O ∧ 0 < σ*Q.heightGap (P (H z)) ∧
              ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z) ∧
            let w := H ∘ diskRadialApproach c 0
            CauchySeq w ∧ (¬∃ q,Tendsto w atTop (𝓝 q)) ∧ Tendsto (P ∘ w) atTop (𝓝 o) := by
  have proj := raw_filled_double_missing_end_has_uniform_horizontal_inverse_charts hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz hp Q
  obtain ⟨ρ,rp,finite⟩ := raw_filled_local_component_complete_except_two_points s a shrinks finer A blowup regular hits outside so oz
  intro x reg p dbl
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).2.1
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let P:=@RemovableLeafPoint.position (A.leaf x) S
  let M := RemovableLeafPoint (A.leaf x) S
  have lip:=A.filled_leaf_position_nonexpanding finer regular reg
  have pc(q:M) (r:ℝ) (rp':0<r):IsPreconnected (ball q r):=by
    have h:IsPathConnected (ball q r):=⟨q,mem_ball_self rp',fun t ht=>(intrinsicSurfaceMetric_short_paths g) q t r ht⟩
    exact h.isConnected.isPreconnected
  have lp : LipschitzWith ‖Q.horizontalProjection‖₊ Q.basePoint := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Q.horizontalProjection_basePoint,Q.horizontalProjection_basePoint]
    simpa only [dist_sub_right] using Q.horizontalProjection.lipschitzWith.dist_le_mul (y-o) (z-o)
  try dsimp only
  intro u cu missing cv
  obtain ⟨C,d,cp,dp,chart⟩ := proj x reg p dbl u cu missing cv
  obtain ⟨σ,sg,side⟩ := A.filled_cauchy_end_stays_on_one_side_of_singular_graph finer regular reg so hp Q u cu missing cv
  obtain ⟨e,ep,unique⟩ := missing_end_tube_has_only_one_spatial_limit P lip pc cu cv rp (by
    intro t
    obtain ⟨v,w,att⟩ := finite x reg t
    refine ⟨{v,w},((Set.finite_singleton w).insert v),?_⟩
    intro seq all cs z hz no limit
    obtain ⟨q,_,_,con⟩ := att seq all cs z hz (fun eq => no (Or.inl eq)) (fun eq => no (Or.inr eq)) limit
    exact ⟨q,con⟩)
  let B : ℝ≥0 := ⟨C,cp.le⟩
  refine ⟨B,σ,sg,?_⟩
  intro O ho τ tp
  obtain ⟨v,vp,barr⟩ := side O ho
  let δ := min (min d e) v
  have δp : 0<δ := lt_min (lt_min dp ep) vp
  have δd : δ ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have δe : δ ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have δv : δ ≤ v := min_le_right _ _
  let R := min τ (δ/(2*(C+1)))
  have Rp : 0 < R := lt_min tp (by positivity)
  have margin : C*R < δ := by
    have h := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp (show R ≤ δ/(2*(C+1)) from min_le_right _ _)
    nlinarith [mul_pos cp Rp]
  have raw := physical_missing_end_has_touching_projection_disk g P Q.basePoint Q.basePoint_continuous
    u o _ B δp Rp margin (lp.comp lip) pc cu missing (by
      filter_upwards [chart] with j cj
      intro q hq
      obtain ⟨loc,bound⟩ := cj q (by rw [dist_comm];exact (show dist q (u j)<δ from hq).trans_le δd)
      refine ⟨loc,?_⟩
      intro w
      have inner : g.inner q w w=‖mvfderiv 𝓘(ℝ,ℂ) P q w‖^2 := by rw [← real_inner_self_eq_norm_sq];rfl
      rw [inner,Real.sqrt_sq (norm_nonneg _)]
      exact bound w) (by
      filter_upwards [unique] with j hj
      exact fun seq all => hj seq (fun n => closedBall_subset_closedBall δe (all n)))
  filter_upwards [raw,barr] with j hj bj
  dsimp only at hj ⊢
  rw [Q.basePoint_center] at hj
  obtain ⟨r,pr,rR,edge,H,center,lH,atH,rad⟩ := hj
  refine ⟨r,pr,rR.trans_le (min_le_left _ _),edge,H,center,lH,?_,rad⟩
  intro z hz
  obtain ⟨eq,inU,sm⟩ := atH z hz
  obtain ⟨inO,sign⟩ := bj (H z) ((show dist (H z) (u j)<δ from inU).trans_le δv)
  exact ⟨eq,inO,sign,sm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_end_has_actual_one_sided_touching_disk
