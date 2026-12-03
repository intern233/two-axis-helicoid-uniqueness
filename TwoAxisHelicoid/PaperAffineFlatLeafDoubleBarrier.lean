import TwoAxisHelicoid.PaperAffineHalfspaceDoubleLeafPlane
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- A real flat leaf gives a planar barrier through the possible singular accumulation point of any other physically double leaf. The full slice outside the singular set is obtained from the local physical plaques; the double leaf may itself be incomplete. -/
theorem BlowdownRegularAtlas.physical_double_leaf_planar_if_flat_leaf_through_singular_center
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
    {q n:E3} (regularQ:q∈L \ S) (unit:‖n‖=1) (through:⟪q,n⟫_ℝ=⟪o,n⟫_ℝ)
    (slice:(S ∩ {y:E3|⟪y,n⟫_ℝ=⟪q,n⟫_ℝ}).Countable)
    (orth:∀ y∈A.leaf q,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,n⟫_ℝ=0) :
    ∃ m:E3,‖m‖=1 ∧ ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,⟪coordinateToEuclidean v,m⟫_ℝ=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_pathConnected reg
  by_contra nf
  have side (m:E3) (hm:‖m‖=1):∃ y∈A.leaf x,⟪m,y-o⟫_ℝ<0:=by
    by_contra none
    push Not at none
    let T:=innerSL ℝ m
    have norm:‖T‖≤1:=by simp [T,innerSL_apply_norm,hm]
    obtain ⟨c,_,pl⟩:=A.double_leaf_single_accumulation_affine_halfspace_planar hN_cont hN_unit hN_perp hfiner regular hits outside
      reg p double o absent only T norm (fun y=>none y.position y.mem_leaf)
    have affine:A.leaf x⊆{y:E3|T y=c+T o}:=by
      intro y hy
      have eq:T (y-o)=c:=pl hy
      rw [map_sub] at eq
      exact sub_eq_iff_eq_add.mp eq
    have tp:=A.leaf_tangent_of_constant_height reg T affine
    exact nf ⟨m,hm,fun z hz w hw=>(real_inner_comm _ _).trans (tp z hz w hw)⟩
  obtain ⟨y,hy,neg⟩:=side n unit
  obtain ⟨z,hz,opposite⟩:=side (-n) (by simpa using unit)
  have pos:0<⟪n,z-o⟫_ℝ:=by simpa using opposite
  let h:=fun w:IntrinsicBlowdownLeaf A x=>⟪n,w.position-o⟫_ℝ
  have ch:Continuous h:=(innerSL ℝ n).continuous.comp ((A.intrinsicLeaf_position_continuous reg).sub continuous_const)
  obtain ⟨w,zero⟩:=intermediate_value_univ₂ (a:=(⟨y,hy⟩:IntrinsicBlowdownLeaf A x)) (b:=⟨z,hz⟩) ch
    (continuous_const (y:=(0:ℝ))) neg.le pos.le
  have whole:=raw_one_flat_leaf_fills_its_plane hfiner A regular hits outside regularQ unit orth slice
  have shared:w.position∈A.leaf q:=by
    rw [whole]
    refine ⟨?_,(A.leaf_subset_regular reg w.mem_leaf).2⟩
    change ⟪w.position,n⟫_ℝ=⟪q,n⟫_ℝ
    have hzero:⟪n,w.position-o⟫_ℝ=0:=zero
    rw [inner_sub_right] at hzero
    exact (real_inner_comm _ _).trans ((sub_eq_zero.mp hzero).trans ((real_inner_comm _ _).trans through.symm))
  rcases A.leaf_eq_or_disjoint x q with same|disj
  · exact nf ⟨n,unit,fun y hy=>orth y (same ▸ hy)⟩
  · exact Set.disjoint_left.mp disj w.mem_leaf shared

end TwoAxisHelicoid.Paper
