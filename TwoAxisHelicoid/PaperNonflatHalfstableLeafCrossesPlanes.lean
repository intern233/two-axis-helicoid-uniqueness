import TwoAxisHelicoid.PaperNonflatHalfstableLeafAccumulation
import TwoAxisHelicoid.PaperActualHalfstableClosedHalfspace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A nonflat half-stable leaf in an isolated-origin blowdown approaches
the puncture and crosses every linear plane through it. Both sides occur
strictly; tangential contact is covered by the strong minimum principle. -/
theorem BlowdownRegularAtlas.nonflat_isolated_halfstable_leaf_crosses_every_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (atOrigin:(0:E3)∈S) (iso:S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (nf:¬∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    {c:ℝ} (half:1/2≤c) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    (∀ u:IntrinsicBlowdownLeaf A x→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>c*(-2*surfaceGaussianCurvature g p)) u) →
      (0:E3)∈closure (A.leaf x) ∧ ∀ n:E3,‖n‖=1 →
        (∃ y∈A.leaf x,⟪n,y⟫_ℝ<0) ∧ ∃ z∈A.leaf x,0<⟪n,z⟫_ℝ := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  dsimp only
  intro stable
  obtain ⟨y,cl,ys⟩:=A.nonflat_halfstable_leaf_accumulates_at_singularity finer reg bounded hits outside nf half stable
  have at0:y=0:=iso ys
  have side (n:E3) (un:‖n‖=1):∃ y∈A.leaf x,⟪n,y⟫_ℝ<0:=by
    by_contra none
    push Not at none
    let T:=innerSL ℝ n
    have bound:‖T‖≤1:=by simp [T,innerSL_apply_norm,un]
    obtain ⟨b,_,pl⟩:=A.isolated_halfstable_closed_halfspace_leaf_planar finer reg atOrigin iso bounded hits outside T bound
      (fun q=>none q.position q.mem_leaf) half stable
    have tp:=A.leaf_tangent_of_constant_height reg T pl
    exact nf ⟨n,un,fun z hz w hw=>(real_inner_comm _ _).trans (tp z hz w hw)⟩
  refine ⟨at0 ▸ cl,fun n un=>⟨side n un,?_⟩⟩
  obtain ⟨z,hz,neg⟩:=side (-n) (by simpa using un)
  exact ⟨z,hz,by simpa using neg⟩

end TwoAxisHelicoid.Paper
