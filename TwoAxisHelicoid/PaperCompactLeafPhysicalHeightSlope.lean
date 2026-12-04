import TwoAxisHelicoid.PaperUniformLeafPhysicalHeightSlope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Around a compact subset of the regular ambient region there is a
single constant controlling the logarithmic derivative of height on
all nearby one-sided leaves, including arbitrarily low leaves. -/
theorem BlowdownRegularAtlas.compact_uniform_one_sided_leaf_height_slope
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {K:Set E3} (kc:IsCompact K) (ks:Disjoint K S)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ U:Set E3,IsOpen U ∧ K⊆U ∧ ∃ C:ℝ,0<C ∧ ∀ y∈(L \ S)∩U,∀ m:E3,
      (∀ q∈A.leaf y,0 < inner ℝ q m) → ∀ u∈A.tangentPlane y,
      |inner ℝ (coordinateToEuclidean u) m|≤C*(inner ℝ y m)*‖coordinateToEuclidean u‖ := by
  classical
  have ns(x:K):(x:E3)∉S:=Set.disjoint_left.mp ks x.property
  choose r c rp cp estimate using fun x:K=>
    A.uniform_one_sided_leaf_height_slope finer (ns x) (regular x (ns x)) hits outside
  let O (x:K):=ball (x:E3) (r x)
  obtain ⟨I,cover⟩:=kc.elim_finite_subcover O (fun _=>isOpen_ball) (fun x hx=>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp ⟨x,hx⟩)⟩)
  let U:=⋃ i∈I,O i
  let C:ℝ:=1+∑ i∈I,c i
  have Cp:0<C:=by dsimp [C];exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>(cp i).le))
  refine ⟨U,isOpen_biUnion (fun _ _=>isOpen_ball),cover,C,Cp,?_⟩
  intro y hy m pos v pv
  obtain ⟨x,xi,yx⟩:=mem_iUnion₂.mp hy.2
  have bound:c x≤C:=by
    have small:=Finset.single_le_sum (fun i (_:i∈I)=>(cp i).le) xi
    change c x≤1+∑ i∈I,c i
    linarith
  have hh:= (pos y (A.mem_leaf_self y)).le
  exact (estimate x y hy.1 yx m pos v pv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound hh) (norm_nonneg _))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_uniform_one_sided_leaf_height_slope
