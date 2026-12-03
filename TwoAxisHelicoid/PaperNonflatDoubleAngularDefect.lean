import TwoAxisHelicoid.PaperSingleAccumulationDoublePlaneCover
import TwoAxisHelicoid.PaperActualRadialWeightGaussianBound
import TwoAxisHelicoid.PaperActualRadialWeightGaussianIdentity
import TwoAxisHelicoid.PaperExponentialRadialCompleteMetric
import TwoAxisHelicoid.PaperNonflatHalfstableLeafAccumulation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Matrix Filter Metric Topology InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- At every radius around the only possible missing point of a nonplanar genuinely double leaf, the physical normal support function violates any fixed quadratic bound after also accounting for its actual principal curvature. -/
theorem BlowdownRegularAtlas.nonplanar_double_leaf_near_center_normal_defect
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
    (o:E3) (absent:o∉A.leaf x) (only:closure (A.leaf x) ∩ S⊆{o})
    (nonflat:¬∃ m:E3,‖m‖=1 ∧ ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,m⟫=0):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
    ∀ R>0,∀ K:ℝ,∃ q:IntrinsicBlowdownLeaf A x,
      let n:=harmonicChartNormal (A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)).position 0
      ‖q.position-o‖<R ∧ ((surfaceCurvatureScale Y q)^2+K^2)*‖q.position-o‖^4<2*(n ⬝ᵥ WithLp.ofLp (q.position-o))^2 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let X:=fun q:IntrinsicBlowdownLeaf A x=>q.position-o
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  dsimp only
  intro R rp K
  by_contra! nowhere
  let b:ℝ:=(K^2+2/R^2)/4
  have bn:0≤b:=by dsimp [b]; positivity
  obtain ⟨rad,form,complete⟩:=A.single_point_accumulation_radial_complete hfiner reg o absent only regular hits outside
  have away (q:IntrinsicBlowdownLeaf A x):X q≠0:=fun h=>absent ((sub_eq_zero.mp h) ▸ q.mem_leaf)
  obtain ⟨sm,_⟩:=A.translated_position_induces_leaf_metric reg o
  obtain ⟨k,ck,fk⟩:=complete_exponential_radial_metric X sm away (A.intrinsicLeafInducedMetric reg) rad complete form bn
  obtain ⟨m,d,mu,flat⟩:=A.single_accumulation_double_leaf_planar_of_auxiliary_metric hN_cont hN_unit hN_perp hfiner regular hits outside reg
    p double o absent only k ck (by
      intro q
      let v:=q.position-o
      let n:=harmonicChartNormal (A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)).position 0
      have vp:0<‖v‖:=norm_pos_iff.mpr (away q)
      apply nonpos_of_mul_nonpos_left _ (Real.exp_pos (2*(b*‖v‖^2-Real.log ‖v‖)))
      by_cases few:‖v‖<R
      · have eq:=A.intrinsicLeaf_weighted_radius_gaussian_identity reg o absent b k fk q
        have ne:=nowhere q few
        change 2*(n ⬝ᵥ WithLp.ofLp v)^2≤((surfaceCurvatureScale Y q)^2+K^2)*‖v‖^4 at ne
        have bd:= (div_le_iff₀ (pow_pos vp 4)).mpr ne
        rw [eq]
        have c:K^2≤4*b:=by dsimp [b]; linarith [div_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg R)]
        linarith only [c,bd]
      · have kg:=A.intrinsicLeaf_weighted_radius_gaussian_bound reg o absent b k fk q
        have rle:R^2≤‖v‖^2:=sq_le_sq' (by linarith only [vp,rp]) (le_of_not_gt few)
        have db:2/‖v‖^2≤2/R^2:=div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos rp) rle
        have cb:2/R^2≤4*b:=by dsimp [b];linarith only [sq_nonneg K]
        exact kg.trans (by linarith only [db,cb,sq_nonneg (surfaceCurvatureScale Y q)]))
  exact nonflat (A.common_tangent_normal_of_affine_leaf reg m mu flat)

end TwoAxisHelicoid.Paper
