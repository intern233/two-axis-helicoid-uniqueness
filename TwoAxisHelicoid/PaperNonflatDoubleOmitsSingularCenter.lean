import TwoAxisHelicoid.PaperGeometricDoubleLeafCurvatureConsequences
import TwoAxisHelicoid.PaperNonflatLeafCurvatureDense

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A truly nonflat double leaf with a single possible singular limit point
must actually approach that point at finite intrinsic distance, so it omits
the center of its radial metric. -/
theorem BlowdownRegularAtlas.nonflat_actual_double_omits_unique_singular_limit
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (o:E3) (only:closure (A.leaf x) ∩ S⊆{o})
    (nf:¬∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫=0):
    o∈closure (A.leaf x) ∩ S ∧ o∉A.leaf x := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let g:=A.intrinsicLeafInducedMetric reg
  let _:=intrinsicSurfaceMetric g
  obtain ⟨q,curved⟩:=(A.nonflat_regular_leaf_curved_in_every_neighborhood reg nf p).exists
  let κ:=surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q
  obtain ⟨R,rb⟩:=exists_gt (max 0 (12*universalStableCurvatureConstant/κ))
  have rp:0<R:=(le_max_left _ _).trans_lt rb
  have upper:12*universalStableCurvatureConstant<R*κ:=(div_lt_iff₀ curved).mp ((le_max_right _ _).trans_lt rb)
  obtain ⟨z,sz,u,_,_,tz,_⟩:=A.physical_double_has_finite_intrinsic_singular_end hN_cont hN_unit hN_perp hfiner regular hits outside reg p double q R rp upper
  have cl:z∈closure (A.leaf x):=mem_closure_of_tendsto tz (.of_forall (fun n=>(u n).mem_leaf))
  have eql:z=o:=only ⟨cl,sz⟩
  subst o
  exact ⟨⟨cl,sz⟩,fun zmem=>(A.leaf_subset_regular reg zmem).2 sz⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nonflat_actual_double_omits_unique_singular_limit
