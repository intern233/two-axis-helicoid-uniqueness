import TwoAxisHelicoid.PaperDoubleHalfspaceAreaComparison
import TwoAxisHelicoid.PaperLeafRadialCompletenessAtSingleAccumulation
import TwoAxisHelicoid.PaperActualHalfstableClosedHalfspace
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- An actual double leaf in a closed halfspace is planar when the origin is its only possible singular accumulation. Stability on the base leaf is never presumed. -/
theorem BlowdownRegularAtlas.isolated_double_leaf_in_closed_halfspace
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
    (comparison:ExactOrderedAreaJacobiComparison)
    (origin:(0:E3)∈S) (isolated:closure (A.leaf x) ∩ S⊆{0})
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (nonneg:∀ q:IntrinsicBlowdownLeaf A x,0≤T q.position) :
    ∃ c:ℝ,0≤c ∧ A.leaf x⊆{y|T y=c} := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  rcases A.intrinsicLeaf_height_strong_minimum reg T nonneg with positive|zero
  · obtain ⟨g,form,comp⟩:=A.single_accumulation_intrinsicLeaf_radial_complete hfiner reg origin isolated regular hits outside
    obtain ⟨c,hc,flat⟩:=A.double_radial_complete_open_halfspace_planar_of_area_comparison hN_cont hN_unit hN_perp
      hfiner regular hits outside reg comparison T unit positive p double g form comp
    exact ⟨c,hc.le,flat⟩
  · exact ⟨0,le_rfl,fun z hz=>zero ⟨z,hz⟩⟩

/-- In the presence of one flat leaf through the only possible singular accumulation point of the double leaf, every physically double leaf is flat. This conclusion uses the original sheets even if the intrinsic leaf has nontrivial fundamental group. -/
theorem BlowdownRegularAtlas.isolated_double_leaf_planar_if_origin_plane_exists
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
    (comparison:ExactOrderedAreaJacobiComparison)
    (origin:(0:E3)∈S) (isolated:closure (A.leaf x) ∩ S⊆{0})
    {q n:E3} (regularQ:q∈L \ S) (unit:‖n‖=1) (through:⟪q,n⟫_ℝ=0)
    (slice:(S ∩ {y:E3|⟪y,n⟫_ℝ=⟪q,n⟫_ℝ}).Countable)
    (orth:∀ y∈A.leaf q,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,n⟫_ℝ=0) :
    ∃ m:E3,‖m‖=1 ∧ ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,m⟫_ℝ=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_pathConnected reg
  by_contra nf
  have side (m:E3) (hm:‖m‖=1):∃ y∈A.leaf x,⟪m,y⟫_ℝ<0:=by
    by_contra none
    push Not at none
    let T:=innerSL ℝ m
    have norm:‖T‖≤1:=by simp [T,innerSL_apply_norm,hm]
    obtain ⟨c,_,pl⟩:=A.isolated_double_leaf_in_closed_halfspace hN_cont hN_unit hN_perp hfiner regular hits outside
      reg p double comparison origin isolated T norm (fun y=>none y.position y.mem_leaf)
    have tp:=A.leaf_tangent_of_constant_height reg T pl
    exact nf ⟨m,hm,fun z hz w hw=>(real_inner_comm _ _).trans (tp z hz w hw)⟩
  obtain ⟨y,hy,neg⟩:=side n unit
  obtain ⟨z,hz,opposite⟩:=side (-n) (by simpa using unit)
  have pos:0<⟪n,z⟫_ℝ:=by simpa using opposite
  let h:=fun w:IntrinsicBlowdownLeaf A x=>⟪n,w.position⟫_ℝ
  have ch:Continuous h:=(innerSL ℝ n).continuous.comp (A.intrinsicLeaf_position_continuous reg)
  obtain ⟨w,zero⟩:=intermediate_value_univ₂ (a:=(⟨y,hy⟩:IntrinsicBlowdownLeaf A x)) (b:=⟨z,hz⟩) ch
    (continuous_const (y:=(0:ℝ))) neg.le pos.le
  have whole:=raw_one_flat_leaf_fills_its_plane hfiner A regular hits outside regularQ unit orth slice
  have shared:w.position∈A.leaf q:=by
    rw [whole]
    refine ⟨?_,(A.leaf_subset_regular reg w.mem_leaf).2⟩
    change ⟪w.position,n⟫_ℝ=⟪q,n⟫_ℝ
    exact (real_inner_comm _ _).trans (zero.trans through.symm)
  rcases A.leaf_eq_or_disjoint x q with same|disj
  · exact nf ⟨n,unit,fun y hy=>orth y (same ▸ hy)⟩
  · exact Set.disjoint_left.mp disj w.mem_leaf shared

end TwoAxisHelicoid.Paper
