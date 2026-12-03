import TwoAxisHelicoid.PaperActualLeafClosureCompleteness
import TwoAxisHelicoid.PaperCompleteHalfstableLeafPlanar
import TwoAxisHelicoid.PaperPlanarLeafTangent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace Manifold Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A spatial affine equation supplies the actual unit normal to every
geometric tangent plane of the leaf in the blowdown atlas. -/
theorem BlowdownRegularAtlas.common_tangent_normal_of_affine_leaf
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S) (N:Fin 3→ℝ) {b:ℝ}
    (un:N ⬝ᵥ N=1) (plane:∀ y∈A.leaf x,N ⬝ᵥ WithLp.ofLp y=b) :
    ∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0 := by
  let n:=coordinateToEuclidean N
  have dot (y:E3):⟪n,y⟫_ℝ=N ⬝ᵥ WithLp.ofLp y:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    rfl
  have sq:‖n‖^2=1:=by rw [←real_inner_self_eq_norm_sq,dot];exact un
  have unit:‖n‖=1:=by nlinarith [norm_nonneg n]
  let T:=innerSL ℝ n
  have const:A.leaf x⊆{y:E3|T y=b}:=fun y hy=>(dot y).trans (plane y hy)
  have ortho:=A.leaf_tangent_of_constant_height reg T const
  exact ⟨n,unit,fun z hz v hv=>(real_inner_comm _ _).trans (ortho z hz v hv)⟩

/-- A genuinely nonflat half-stable regular leaf accumulates at the
singular set. In the isolated-origin case the origin itself is in the
Euclidean closure. No properness of the limiting leaf is assumed. -/
theorem BlowdownRegularAtlas.nonflat_halfstable_leaf_accumulates_at_singularity
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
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
      (closure (A.leaf x)∩S).Nonempty := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  dsimp only
  intro st
  by_contra missed
  have dis:Disjoint (closure (A.leaf x)) S:=Set.disjoint_left.mpr fun z h hS=>missed ⟨z,h,hS⟩
  obtain ⟨N,b,un,pl⟩:=A.complete_halfstable_intrinsicLeaf_planar reg half
    (A.intrinsicLeaf_complete_of_closure_disjoint reg finer bounded hits outside dis) st
  exact nf (A.common_tangent_normal_of_affine_leaf reg N un pl)

end TwoAxisHelicoid.Paper
