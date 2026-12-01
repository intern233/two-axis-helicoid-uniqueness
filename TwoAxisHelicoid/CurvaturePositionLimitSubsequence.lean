import TwoAxisHelicoid.CurvatureSingularSetSubsequence

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology TopologicalSpace

/-- The same subsequence has both a closed spatial limit and the
curvature singular-set dichotomy. Singular points lie in the actual
spatial limit. This makes the domains of regular limiting sheets
geometric, rather than an independently postulated ambient set. -/
theorem curvature_position_limit_subsequence {E M : Type*}
    [TopologicalSpace E] [SecondCountableTopology E]
    (X : ℕ → M → E) (κ : ℕ → M → ℝ) :
    ∃ (φ : ℕ → ℕ) (S L : Set E), StrictMono φ ∧ IsClosed S ∧ IsClosed L ∧ S⊆L ∧
      (∀ x∈S, ∀ V∈𝓝 x, ∀ K : ℝ,
        ∀ᶠ n in atTop, ∃ p : M, X (φ n) p∈V ∧ K<κ (φ n) p) ∧
      (∀ x∉S, ∃ V∈𝓝 x, ∃ K : ℝ,
        ∀ᶠ n in atTop, ∀ p : M, X (φ n) p∈V → κ (φ n) p≤K) ∧
      (∀ x∈L, ∀ V∈𝓝 x, ∀ᶠ n in atTop, ∃ p : M, X (φ n) p∈V) ∧
      ∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in atTop, ∀ p : M, X (φ n) p∉V := by
  obtain ⟨ψ,S,increasing,closedS,blowup,regular⟩ := curvature_singular_set_subsequence X κ
  obtain ⟨θ,L,mono,closedL,hits,outside⟩ := subsequence_with_closed_local_set_limit
    (fun n => range (X (ψ n)))
  let φ := ψ ∘ θ
  have blows (x : E) (hx : x∈S) (V : Set E) (near : V∈𝓝 x) (K : ℝ) :
      ∀ᶠ n in atTop, ∃ p : M, X (φ n) p∈V ∧ K<κ (φ n) p :=
    mono.tendsto_atTop.eventually (blowup x hx V near K)
  have misses (x : E) (hx : x∉L) :
      ∃ V∈𝓝 x, ∀ᶠ n in atTop, ∀ p : M, X (φ n) p∉V := by
    obtain ⟨V,near,miss⟩ := outside x hx
    refine ⟨V,near,?_⟩
    filter_upwards [miss] with n hn
    intro p hp
    exact disjoint_left.mp hn (mem_range_self p) hp
  refine ⟨φ,S,L,increasing.comp mono,closedS,closedL,?_,blows,?_,?_,misses⟩
  · intro x hx
    by_contra absent
    obtain ⟨V,near,miss⟩ := misses x absent
    obtain ⟨n,⟨p,inside,_⟩,avoid⟩ := ((blows x hx V near 0).and miss).exists
    exact avoid p inside
  · intro x hx
    obtain ⟨V,near,K,bound⟩ := regular x hx
    exact ⟨V,near,K,mono.tendsto_atTop.eventually bound⟩
  · intro x hx V near
    filter_upwards [hits x hx V near] with n hn
    obtain ⟨_,⟨p,rfl⟩,inside⟩ := hn
    exact ⟨p,inside⟩

/-- A persistent point of the actual images remains in the spatial
limit. -/
theorem persistent_point_mem_spatial_limit {E M J : Type*} [TopologicalSpace E]
    {l : Filter J} [NeBot l] {X : J → M → E} {L : Set E} {x : E}
    (outside : ∀ y∉L, ∃ V∈𝓝 y, ∀ᶠ n in l, ∀ p : M, X n p∉V)
    (present : ∀ᶠ n in l, x∈range (X n)) : x∈L := by
  by_contra absent
  obtain ⟨V,near,miss⟩ := outside x absent
  obtain ⟨n,⟨p,hp⟩,avoid⟩ := (present.and miss).exists
  exact avoid p (hp.symm ▸ mem_of_mem_nhds near)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.curvature_position_limit_subsequence
#print axioms TwoAxisHelicoid.persistent_point_mem_spatial_limit
