import TwoAxisHelicoid.PaperRawFilledDoubleTangentCrossing
import TwoAxisHelicoid.PaperFilledCauchySingularGraphSide
import TwoAxisHelicoid.PaperCauchyTailInSpatialComponent
import TwoAxisHelicoid.PaperSingularPlaqueTangentEquation
import TwoAxisHelicoid.PaperOneSidedTangentCrossingObstruction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- At every nonzero missing finite-distance end of a double leaf, all
physical unit tangent directions approach the tangent plane of each actual
singular minimal plaque through the limit. Its defining covector is nonzero
and annihilates precisely the tangent plane. -/
theorem raw_filled_double_finite_end_tangents_approach_singular_plaque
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
      let D:=fderiv ℝ Q.heightGap o
      D≠0 ∧ (∀ w:ℂ,D (coordinateToEuclidean (fderiv ℝ Q.position 0 w))=0) ∧
      ∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,∀ v:TangentSpace 𝓘(ℝ,ℂ) (u n),
        let w:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) P (u n) v
        ‖w‖=1 → |D w|<ε := by
  obtain ⟨ρ,rp,cross⟩:=raw_filled_double_tilt_produces_a_point_across_the_plane hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside so oz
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
  let lip:=A.filled_leaf_position_nonexpanding finer regular reg
  have lips (q y:RemovableLeafPoint (A.leaf x) S):dist (P q) (P y)≤dist q y:=by simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul q y
  have pc(q:RemovableLeafPoint (A.leaf x) S) (r:ℝ) (rh:0<r):IsPreconnected (ball q r):=by
    have hh:IsPathConnected (ball q r):=⟨q,mem_ball_self rh,fun t ht=>(intrinsicSurfaceMetric_short_paths g) q t r ht⟩
    exact hh.isConnected.isPreconnected
  try dsimp only
  intro u cu missing cv
  let D:=fderiv ℝ Q.heightGap o
  obtain ⟨zero,diff,nonzero⟩:=Q.center_gap_is_regular hp
  refine ⟨nonzero,Q.center_gap_annihilates_tangent hp,?_⟩
  let V (n:ℕ):Set E3:={w|‖w‖=1 ∧ ∃ v:TangentSpace 𝓘(ℝ,ℂ) (u n),mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) P (u n) v=w}
  have symm(n) (w) (hw:w∈V n): -w∈V n:=by
    obtain ⟨nw,v,ev⟩:=hw
    refine ⟨(norm_neg _).trans nw,-v,?_⟩
    exact (map_neg _ _).trans (congrArg (fun y:E3=>-y) ev)
  obtain ⟨σ,sg,side⟩:=A.filled_cauchy_end_stays_on_one_side_of_singular_graph finer regular reg so hp Q u cu missing cv
  obtain ⟨d,dp,ss⟩:=side univ univ_mem
  let G:=fun y=>σ • Q.heightGap y
  have dG:HasFDerivAt G (σ • D) o:=diff.hasFDerivAt.const_smul σ
  have G0:G o=0:=by simp [G,zero]
  have sided:∃ l:ℝ,0<l ∧ ∀ᶠ n in atTop,∀ y,dist (u n) y<l → 0<G (P y):=by
    refine ⟨d,dp,?_⟩
    filter_upwards [ss] with n hh
    intro y hy
    exact (hh y (by simpa only [dist_comm y (u n)] using hy)).2
  obtain ⟨c,tail⟩:=cauchy_tail_in_spatial_ball_component P lips pc cu cv rp
  have rpos:∀ᶠ n in atTop,0<dist (P (u n)) o:=by
    filter_upwards [ss] with n hh
    apply dist_pos.mpr
    intro hz
    have bad:0<G (P (u n)) :=(hh (u n) (by simpa using dp)).2
    rw [hz,G0] at bad
    exact lt_irrefl _ bad
  have crossing (t:ℝ) (tp:0<t):∃ R:ℝ,0<R ∧ ∀ᶠ n in atTop,
      ∀ f:E3→L[ℝ]ℝ,‖f‖≤1 → (∃ v∈V n,f v≤ -t) →
      ∃ y,dist (u n) y≤R*dist (P (u n)) o ∧ f (P y-o)≤ -dist (P (u n)) o:=by
    obtain ⟨R,δ,large,small,attain⟩:=cross x reg p dbl c o (mem_ball_self rp) t tp
    refine ⟨R,large,?_⟩
    filter_upwards [tail,rpos,cv.eventually (ball_mem_nhds _ small)] with n inK rn near
    intro f fn ht
    obtain ⟨w,⟨nw,v,ev⟩,tilt⟩:=ht
    apply attain (u n) inK rn near f fn
    refine ⟨v,?_⟩
    exact ⟨(congrArg (fun y:E3=>‖y‖) ev).trans nw,(congrArg f ev).trans_le tilt⟩
  have tangent:=one_sided_barrier_tangent_components_vanish P lip u V symm o cv G (σ • D) G0 dG sided crossing
  intro ε ep
  filter_upwards [tangent ε ep] with n all
  intro v nv
  let w:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) P (u n) v
  have h:=all w ⟨nv,v,rfl⟩
  change |D w|<ε
  rcases sg with rfl|rfl <;> simpa using h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_finite_end_tangents_approach_singular_plaque
