import TwoAxisHelicoid.PaperLowLeafUniformPlanarSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Low sheets have a common positive graph radius and a common height
threshold near an arbitrary nonempty compact set avoiding the singular locus. -/
theorem BlowdownRegularAtlas.compact_low_one_sided_leaf_uniform_planar_sections
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {K:Set E3} (kc:IsCompact K) (kn:K.Nonempty) (ks:Disjoint K S)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ U:Set E3,IsOpen U ∧ K⊆U ∧ ∃ ρ δ:ℝ,0<ρ ∧ 0<δ ∧ ∀ y∈(L \ S)∩U,
      ∀ (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ), (∀ q:E3,‖q‖≤‖P q‖+|T q|) →
      (∀ q∈A.leaf y,0<T q) → T y<δ →
      ∃ f:ball (P y) ρ→E3,Continuous f ∧
        (∀ b:ball (P y) ρ,(b:ℂ)=P y → f b=y) ∧
        ∀ b:ball (P y) ρ,f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
  classical
  have ns(x:K):(x:E3)∉S:=Set.disjoint_left.mp ks x.property
  choose r ρ δ rp ρp δp estimates using fun x:K=>
    A.low_one_sided_leaf_uniform_planar_sections finer (ns x) (regular x (ns x)) hits outside
  let O (x:K):=ball (x:E3) (r x)
  obtain ⟨I,cover⟩:=kc.elim_finite_subcover O (fun _=>isOpen_ball) (fun x hx=>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp ⟨x,hx⟩)⟩)
  obtain ⟨x,xi,_⟩:=mem_iUnion₂.mp (cover kn.choose_spec)
  obtain ⟨i,_,rhoMin⟩:=I.exists_min_image ρ ⟨x,xi⟩
  obtain ⟨j,_,deltaMin⟩:=I.exists_min_image δ ⟨x,xi⟩
  refine ⟨⋃ k∈I,O k,isOpen_biUnion (fun _ _=>isOpen_ball),cover,ρ i,δ j,ρp i,δp j,?_⟩
  intro y hy P T split pos low
  obtain ⟨k,ki,close⟩:=mem_iUnion₂.mp hy.2
  obtain ⟨F,cf,base,graph⟩:=estimates k y hy.1 close P T split pos (low.trans_le (deltaMin k ki))
  let e:ball (P y) (ρ i)→ball (P y) (ρ k):=Set.inclusion (ball_subset_ball (rhoMin k ki))
  exact ⟨F ∘ e,cf.comp (continuous_inclusion _),(fun b eq=>base (e b) eq),(fun b=>graph (e b))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_low_one_sided_leaf_uniform_planar_sections
