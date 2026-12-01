import TwoAxisHelicoid.SecondCountableLocalSetLimits
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology TopologicalSpace Metric

/-- For an actual sequence of positioned points with a real-valued size,
a single subsequence has a closed singular set. Every neighborhood of a
singular point contains points of arbitrarily large size eventually along
that subsequence; away from the singular set, a neighborhood has one
uniform eventual bound. This is the elementary compactness step in a
curvature-lamination argument, not a claim that the limiting leaves are
planes or that the singular set is a line. -/
theorem curvature_singular_set_subsequence {E M : Type*}
    [TopologicalSpace E] [SecondCountableTopology E]
    (X : ℕ → M → E) (κ : ℕ → M → ℝ) :
    ∃ (φ : ℕ → ℕ) (S : Set E), StrictMono φ ∧ IsClosed S ∧
      (∀ x∈S, ∀ V∈𝓝 x, ∀ K : ℝ,
        ∀ᶠ n in atTop, ∃ p : M, X (φ n) p∈V ∧ K<κ (φ n) p) ∧
      ∀ x∉S, ∃ V∈𝓝 x, ∃ K : ℝ,
        ∀ᶠ n in atTop, ∀ p : M, X (φ n) p∈V → κ (φ n) p≤K := by
  classical
  let test (n : ℕ) (i : countableBasis E × ℕ) : Bool :=
    decide (∃ p : M, X n p∈i.1.val ∧ (i.2:ℝ)<κ n p)
  obtain ⟨g,φ,mono,cv⟩ := CompactSpace.tendsto_subseq test
  have stable (i : countableBasis E × ℕ) : ∀ᶠ n in atTop, test (φ n) i=g i :=
    (tendsto_pi_nhds.mp cv i) ((isOpen_discrete ({g i} : Set Bool)).mem_nhds (by simp))
  let S := {x : E | ∀ U : countableBasis E, x∈U.val → ∀ k : ℕ, g (U,k)=true}
  have missing (x : E) (hx : x∉S) :
      ∃ U : countableBasis E, x∈U.val ∧ ∃ k : ℕ, g (U,k)≠true := by
    by_contra no
    apply hx
    intro U contains k
    by_contra bad
    exact no ⟨U,contains,k,bad⟩
  have closed : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U,contains,k,bad⟩ := missing x hx
    exact mem_of_superset (((isBasis_countableBasis E).isOpen U.2).mem_nhds contains)
      (fun _ hy inS => bad (inS U hy k))
  refine ⟨φ,S,mono,closed,?_,?_⟩
  · intro x hx V near K
    obtain ⟨B,hB,contains,sub⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp near
    let U : countableBasis E := ⟨B,hB⟩
    obtain ⟨k,hk⟩ := exists_nat_gt K
    filter_upwards [stable (U,k)] with n same
    have hit : ∃ p : M, X (φ n) p∈B ∧ (k:ℝ)<κ (φ n) p :=
      of_decide_eq_true (same.trans (hx U contains k))
    obtain ⟨p,inside,large⟩ := hit
    exact ⟨p,sub inside,hk.trans large⟩
  · intro x hx
    obtain ⟨U,contains,k,bad⟩ := missing x hx
    refine ⟨U.val,((isBasis_countableBasis E).isOpen U.2).mem_nhds contains,k,?_⟩
    filter_upwards [stable (U,k)] with n same
    intro p inside
    apply le_of_not_gt
    intro large
    have hit : ∃ q : M, X (φ n) q∈U.val ∧ (k:ℝ)<κ (φ n) q := ⟨p,inside,large⟩
    exact bad (same.symm.trans (by simp [test,hit]))

/-- Compact subsets of the regular region admit a common spatial
neighborhood and one curvature bound for the whole tail. Thus the local
bounds above are genuinely uniform on compact regions. -/
theorem curvature_regular_compact_bound {E M J : Type*} [TopologicalSpace E]
    {l : Filter J} {X : J → M → E} {κ : J → M → ℝ} {S K : Set E}
    (regular : ∀ x∉S, ∃ V∈𝓝 x, ∃ B : ℝ,
      ∀ᶠ n in l, ∀ p : M, X n p∈V → κ n p≤B)
    (compact : IsCompact K) (apart : Disjoint K S) :
    ∃ V : Set E, IsOpen V ∧ K⊆V ∧ ∃ B : ℝ,
      ∀ᶠ n in l, ∀ p : M, X n p∈V → κ n p≤B := by
  classical
  have away (x : K) : x.val∉S := fun h => disjoint_left.mp apart x.2 h
  choose V near B bound using fun x : K => regular x.val (away x)
  choose U sub openU center using fun x : K => mem_nhds_iff.mp (near x)
  obtain ⟨T,cover⟩ := compact.elim_nhds_subcover'
    (fun x hx => U ⟨x,hx⟩) (fun x hx => (openU ⟨x,hx⟩).mem_nhds (center ⟨x,hx⟩))
  let W := ⋃ x∈T, U x
  have upper : ∃ C : ℝ, ∀ x∈T, B x≤C := by
    obtain ⟨C,hC⟩ := (T.finite_toSet.image B).bddAbove
    exact ⟨C,fun x hx => hC (mem_image_of_mem B hx)⟩
  obtain ⟨C,hC⟩ := upper
  refine ⟨W,isOpen_iUnion (fun x => isOpen_iUnion (fun _ => openU x)),cover,C,?_⟩
  have together : ∀ᶠ n in l, ∀ x∈T, ∀ p : M, X n p∈V x → κ n p≤B x :=
    (eventually_all_finset T).mpr (fun x _ => bound x)
  filter_upwards [together] with n hn
  intro p hp
  obtain ⟨x,hx,inside⟩ := mem_iUnion₂.mp hp
  exact (hn x hx p (sub x inside)).trans (hC x hx)

/-- A convergent actual curvature blow-up seed belongs to the singular
set. This retains nonemptiness under every further subsequence. -/
theorem curvature_blowup_seed_mem_singular {E M J : Type*} [TopologicalSpace E]
    {l : Filter J} [NeBot l] {X : J → M → E} {κ : J → M → ℝ} {S : Set E}
    (regular : ∀ x∉S, ∃ V∈𝓝 x, ∃ B : ℝ,
      ∀ᶠ n in l, ∀ p : M, X n p∈V → κ n p≤B)
    (p : J → M) {x : E} (converges : Tendsto (fun n => X n (p n)) l (𝓝 x))
    (blowup : Tendsto (fun n => κ n (p n)) l atTop) : x∈S := by
  by_contra absent
  obtain ⟨V,near,B,bound⟩ := regular x absent
  have large : ∀ᶠ n in l, B<κ n (p n) := (tendsto_atTop.mp blowup) (B+1) |>.mono (fun _ h => by linarith)
  have visits : ∀ᶠ n in l, X n (p n)∈V := converges near
  obtain ⟨n,inside,small,big⟩ := (visits.and (bound.and large)).exists
  exact (not_lt_of_ge (small (p n) inside)) big

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.curvature_singular_set_subsequence
#print axioms TwoAxisHelicoid.curvature_regular_compact_bound
#print axioms TwoAxisHelicoid.curvature_blowup_seed_mem_singular
