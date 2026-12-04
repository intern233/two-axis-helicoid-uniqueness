import TwoAxisHelicoid.PaperActualNonflatDoubleFiniteCollarObstruction
import TwoAxisHelicoid.PaperNonflatDoubleOmitsSingularCenter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Existence of pointed finite isothermal collars for the genuine leaf,
combined with the two-sheet geometry of the source surfaces, forces an
affine plane when at most one singular point lies in this leaf's closure. -/
theorem BlowdownRegularAtlas.single_singular_limit_actual_double_leaf_planar_of_finite_covers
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
    (collars:
      letI:=A.intrinsicLeafTopology reg
      letI:=A.intrinsicLeafChartedSpace reg
      letI:=A.intrinsicLeaf_isManifold reg
      letI:=A.intrinsicLeaf_hausdorff reg
      letI:=(A.intrinsicLeaf_countability reg).1
      ∀ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ u v w,k.inner u v w=(‖u.position-o‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner u v w) →
      DifferentialGeometry.RiemannianMetricComplete k →
      ∀ q:IntrinsicBlowdownLeaf A x,∀ R>0,∃ (U:Set (IntrinsicBlowdownLeaf A x)) (F:RiemannUnitDisk→IntrinsicBlowdownLeaf A x)
        (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U),
        IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)) ∧
        F ⟨0,mem_ball_self zero_lt_one⟩=q ∧
        ({w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R)}⊆U) ∧
        ∃ Z:ℂ→E3,(∀ z:RiemannUnitDisk,(F z).position-o=Z z) ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
        (∀ z∈unitDiskOpen,HarmonicAt Z z) ∧
        (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z))) :
    ∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫=0 := by
  by_contra nf
  have absent:=(A.nonflat_actual_double_omits_unique_singular_limit hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o only nf).2
  obtain ⟨k,scaled,complete,q,R,rp,exclude⟩:=A.nonflat_actual_double_excludes_one_finite_disk_cover hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o absent only nf
  obtain ⟨U,F,loc,inside,cover,center,room,Z,eq,sz,harm,iso,regZ⟩:=collars k scaled complete q R rp
  exact exclude U F loc inside cover center room Z eq sz harm iso regZ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_singular_limit_actual_double_leaf_planar_of_finite_covers
