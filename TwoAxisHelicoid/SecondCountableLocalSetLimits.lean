module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order

public section
namespace TwoAxisHelicoid
open Set Filter Topology TopologicalSpace

/-- Any sequence of subsets of a second-countable space has a closed local
set limit along a subsequence. The same subsequence works in every
neighborhood, including when some or all of the sets escape to infinity. -/
theorem subsequence_with_closed_local_set_limit {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] (S : ℕ → Set E) :
    ∃ (φ : ℕ → ℕ) (L : Set E), StrictMono φ ∧ IsClosed L ∧
      (∀ x∈L, ∀ V∈𝓝 x, ∀ᶠ n in atTop, ∃ y∈S (φ n), y∈V) ∧
      ∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in atTop, Disjoint (S (φ n)) V := by
  classical
  let test (n : ℕ) (U : countableBasis E) : Bool := decide (U.1 ∩ S n).Nonempty
  obtain ⟨g,φ,mono,cv⟩ := CompactSpace.tendsto_subseq test
  have stable (U : countableBasis E) : ∀ᶠ n in atTop, test (φ n) U=g U :=
    (tendsto_pi_nhds.mp cv U) ((isOpen_discrete ({g U} : Set Bool)).mem_nhds (by simp))
  let L := {x : E | ∀ U : countableBasis E, x∈U.val → g U=true}
  have missing (x : E) (hx : x∉L) : ∃ U : countableBasis E, x∈U.val ∧ g U≠true := by
    by_contra no
    exact hx (fun U contains => by by_contra h; exact no ⟨U,contains,h⟩)
  have closed : IsClosed L := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U,contains,bad⟩ := missing x hx
    exact mem_of_superset (((isBasis_countableBasis E).isOpen U.2).mem_nhds contains)
      (fun _ hy inL => bad (inL U hy))
  refine ⟨φ,L,mono,closed,?_,?_⟩
  · intro x hx V near
    obtain ⟨B,hB,contains,sub⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp near
    let U : countableBasis E := ⟨B,hB⟩
    filter_upwards [stable U] with n eqn
    have hit : (B ∩ S (φ n)).Nonempty := of_decide_eq_true (eqn.trans (hx U contains))
    obtain ⟨y,inB,inS⟩ := hit
    exact ⟨y,inS,sub inB⟩
  · intro x hx
    obtain ⟨U,contains,bad⟩ := missing x hx
    refine ⟨U.val,((isBasis_countableBasis E).isOpen U.2).mem_nhds contains,?_⟩
    filter_upwards [stable U] with n eqn
    refine disjoint_left.mpr fun y inS inU => ?_
    have hit : (U.val ∩ S (φ n)).Nonempty := ⟨y,inU,inS⟩
    exact bad (eqn.symm.trans (by simp [test,hit]))

/-- A compact set meeting every member of a sequence still meets every
local set limit. This can retain a whole family of fixed spatial points
whose unit normals vary with the sequence. -/
theorem compact_intersects_local_set_limit {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {S : ℕ → Set E} {L K : Set E} (compact : IsCompact K)
    (meets : ∀ n, (K ∩ S n).Nonempty)
    (outside : ∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in atTop, Disjoint (S n) V) : (K ∩ L).Nonempty := by
  classical
  let p (n : ℕ) : E := (meets n).choose
  have pm (n : ℕ) : p n∈K ∩ S n := (meets n).choose_spec
  obtain ⟨x,xk,ψ,mono,limit⟩ := compact.tendsto_subseq (fun n => (pm n).1)
  by_contra no
  obtain ⟨V,near,miss⟩ := outside x (fun xl => no ⟨x,xk,xl⟩)
  have visits : ∀ᶠ i : ℕ in atTop, p (ψ i)∈V := limit near
  have avoids : ∀ᶠ i : ℕ in atTop, Disjoint (S (ψ i)) V := mono.tendsto_atTop.eventually miss
  obtain ⟨i,visit,avoid⟩ := (visits.and avoids).exists
  exact disjoint_left.mp avoid (pm (ψ i)).2 visit

theorem local_set_limit_subset_closed {E : Type*} [TopologicalSpace E]
    {S : ℕ → Set E} {L F : Set E} (closed : IsClosed F) (inside : ∀ n, S n ⊆ F)
    (hits : ∀ x∈L, ∀ V∈𝓝 x, ∀ᶠ n in atTop, ∃ y∈S n, y∈V) : L⊆F := by
  intro x xl
  by_contra outside
  obtain ⟨i,y,ys,yout⟩ := (hits x xl Fᶜ (closed.isOpen_compl.mem_nhds outside)).exists
  exact yout (inside i ys)

/-- A common continuous symmetry sends every point of a local set limit
back into that limit. -/
theorem local_set_limit_invariant {E : Type*} [TopologicalSpace E]
    {S : ℕ → Set E} {L : Set E} {f : E → E} (cont : Continuous f)
    (preserves : ∀ n, MapsTo f (S n) (S n))
    (hits : ∀ x∈L, ∀ V∈𝓝 x, ∀ᶠ n in atTop, ∃ y∈S n, y∈V)
    (outside : ∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in atTop, Disjoint (S n) V) : MapsTo f L L := by
  intro x hx
  by_contra miss
  obtain ⟨V,near,absent⟩ := outside (f x) miss
  obtain ⟨i,⟨y,ys,fy⟩,avoid⟩ := ((hits x hx (f ⁻¹' V) (cont.continuousAt near)).and absent).exists
  exact disjoint_left.mp avoid (preserves i ys) fy

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.subsequence_with_closed_local_set_limit
#print axioms TwoAxisHelicoid.compact_intersects_local_set_limit
#print axioms TwoAxisHelicoid.local_set_limit_subset_closed
#print axioms TwoAxisHelicoid.local_set_limit_invariant
