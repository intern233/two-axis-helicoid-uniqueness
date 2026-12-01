import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Maximum principles from local rigidity (CM II Lemma 1.10, Radó step)

The comparison argument in the proof of CM II Lemma 1.10 ("translate the graph above and
slide it down to the first point of contact") is reduced here to point-set topology:

* `lemma110_rado_constant_of_local`: on an open preconnected set, a continuous function that is
  locally constant near every point where it takes the value `c` is identically `c` once it takes
  this value somewhere.
* `lemma110_rado_max_on_frontier`: weak maximum principle. On a bounded nonempty open
  preconnected set `Ω ⊆ ℂ`, a function continuous on `closure Ω` and locally constant near every
  interior maximum attains its maximum over `closure Ω` at a frontier point.
* `lemma110_rado_zero_of_frontier`: if moreover the same holds at interior minima and the
  function vanishes on the frontier, it vanishes on `Ω`.
* `lemma110_rado_continuousWithinAt_of_injOn`: a map into a compact set, whose composition with a
  map that is continuous and injective on that set is continuous, is continuous (unique cluster
  points); used for the inverse of the one-valued level circle and for the Morrey graph.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric

/-- A continuous function on an open preconnected set which is locally constant near every point
where it takes the value `c`, and takes it somewhere, is identically `c`. -/
theorem lemma110_rado_constant_of_local {Ω : Set ℂ} {H : ℂ → ℝ} {c : ℝ} (openΩ : IsOpen Ω)
    (connected : IsPreconnected Ω) (continuous : ContinuousOn H Ω) (start : ∃ z ∈ Ω, H z = c)
    (locally : ∀ z ∈ Ω, H z = c → ∀ᶠ w in 𝓝 z, H w = c) :
    ∀ z ∈ Ω, H z = c := by
  let A : Set ℂ := {z | ∀ᶠ w in 𝓝 z, H w = c}
  have openA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact eventually_eventually_nhds.mpr hz
  have openB : IsOpen (Ω ∩ H ⁻¹' {c}ᶜ) :=
    continuous.isOpen_inter_preimage openΩ isOpen_compl_singleton
  have disjoint : Disjoint A (Ω ∩ H ⁻¹' {c}ᶜ) := by
    rw [Set.disjoint_left]
    intro z hA hB
    exact hB.2 hA.self_of_nhds
  have cover : Ω ⊆ A ∪ (Ω ∩ H ⁻¹' {c}ᶜ) := by
    intro z hz
    by_cases h : H z = c
    · exact Or.inl (locally z hz h)
    · exact Or.inr ⟨hz, h⟩
  obtain ⟨z₀, hz₀, hc⟩ := start
  have sub := connected.subset_left_of_subset_union openA openB disjoint cover
    ⟨z₀, hz₀, locally z₀ hz₀ hc⟩
  intro z hz
  exact (sub hz).self_of_nhds

/-- A bounded nonempty subset of `ℂ` has nonempty frontier. -/
theorem lemma110_rado_frontier_nonempty {Ω : Set ℂ} (bounded : Bornology.IsBounded Ω)
    (nonempty : Ω.Nonempty) : (frontier Ω).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨nonempty, fun h => ?_⟩
  rw [h] at bounded
  exact NormedSpace.unbounded_univ ℝ ℂ bounded

/-- **Weak maximum principle from local rigidity.** On a bounded nonempty open preconnected set,
a function continuous on the closure and locally constant near every interior maximum attains its
maximum over the closure at a frontier point. -/
theorem lemma110_rado_max_on_frontier {Ω : Set ℂ} {H : ℂ → ℝ} (openΩ : IsOpen Ω)
    (connected : IsPreconnected Ω) (bounded : Bornology.IsBounded Ω) (nonempty : Ω.Nonempty)
    (continuous : ContinuousOn H (closure Ω))
    (locally : ∀ z ∈ Ω, (∀ w ∈ Ω, H w ≤ H z) → ∀ᶠ w in 𝓝 z, H w = H z) :
    ∃ y ∈ frontier Ω, ∀ z ∈ closure Ω, H z ≤ H y := by
  have compact : IsCompact (closure Ω) := bounded.isCompact_closure
  obtain ⟨x, hx, hmax⟩ := compact.exists_isMaxOn (nonempty.mono subset_closure) continuous
  rw [isMaxOn_iff] at hmax
  have hx' := hx
  rw [closure_eq_self_union_frontier] at hx'
  rcases hx' with hxΩ | hxF
  · have const : ∀ z ∈ Ω, H z = H x := by
      apply lemma110_rado_constant_of_local openΩ connected (continuous.mono subset_closure)
        ⟨x, hxΩ, rfl⟩
      intro z hz hzx
      have maxz : ∀ w ∈ Ω, H w ≤ H z := fun w hw => hzx ▸ hmax w (subset_closure hw)
      exact (locally z hz maxz).mono fun w hw => hw.trans hzx
    have closureConst : EqOn H (fun _ => H x) (closure Ω) :=
      Set.EqOn.of_subset_closure (fun z hz => const z hz) continuous continuousOn_const
        subset_closure Subset.rfl
    obtain ⟨y, hy⟩ := lemma110_rado_frontier_nonempty bounded nonempty
    refine ⟨y, hy, fun z hz => ?_⟩
    rw [closureConst (frontier_subset_closure hy)]
    exact hmax z hz
  · exact ⟨x, hxF, hmax⟩

/-- **Strong maximum principle packaging.** A function continuous on the closure of a bounded
nonempty open preconnected set, vanishing on the frontier and locally constant near every
interior maximum and every interior minimum, vanishes identically on the set. -/
theorem lemma110_rado_zero_of_frontier {Ω : Set ℂ} {H : ℂ → ℝ} (openΩ : IsOpen Ω)
    (connected : IsPreconnected Ω) (bounded : Bornology.IsBounded Ω) (nonempty : Ω.Nonempty)
    (continuous : ContinuousOn H (closure Ω)) (boundary : ∀ z ∈ frontier Ω, H z = 0)
    (localMax : ∀ z ∈ Ω, (∀ w ∈ Ω, H w ≤ H z) → ∀ᶠ w in 𝓝 z, H w = H z)
    (localMin : ∀ z ∈ Ω, (∀ w ∈ Ω, H z ≤ H w) → ∀ᶠ w in 𝓝 z, H w = H z) :
    ∀ z ∈ Ω, H z = 0 := by
  obtain ⟨y, hy, upper⟩ := lemma110_rado_max_on_frontier openΩ connected bounded nonempty
    continuous localMax
  obtain ⟨y', hy', lower⟩ := lemma110_rado_max_on_frontier (H := fun z => -H z) openΩ connected
    bounded nonempty continuous.neg (by
      intro z hz hmin
      have hmin' : ∀ w ∈ Ω, H z ≤ H w := fun w hw => neg_le_neg_iff.mp (hmin w hw)
      exact (localMin z hz hmin').mono fun w hw => by simp only [hw])
  intro z hz
  have a := upper z (subset_closure hz)
  have b := lower z (subset_closure hz)
  rw [boundary y hy] at a
  rw [boundary y' hy', neg_zero, neg_nonpos] at b
  linarith

/-- **Continuity by unique cluster points.** Let `π` be continuous at, and injective on, a compact
set `K`. A map `φ` into `K` along `S`, whose composition with `π` is continuous within `S` at `w`,
is itself continuous within `S` at `w`. -/
theorem lemma110_rado_continuousWithinAt_of_injOn {Z X Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K : Set X} (compact : IsCompact K)
    {π : X → Y} (cont : ∀ x ∈ K, ContinuousAt π x) (inj : InjOn π K) {φ : Z → X} {S : Set Z}
    {w : Z} (hw : w ∈ S) (maps : ∀ z ∈ S, φ z ∈ K)
    (comp : ContinuousWithinAt (fun z => π (φ z)) S w) :
    ContinuousWithinAt φ S w := by
  apply compact.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall maps)
  intro x hx cluster
  have c1 : ClusterPt (π x) (map (fun z => π (φ z)) (𝓝[S] w)) :=
    cluster.continuousAt_comp (cont x hx)
  have c2 : ClusterPt (π x) (𝓝 (π (φ w))) := c1.mono comp
  exact inj hx (maps w hw) (eq_of_nhds_neBot c2.neBot)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_constant_of_local
#print axioms TwoAxisHelicoid.lemma110_rado_max_on_frontier
#print axioms TwoAxisHelicoid.lemma110_rado_zero_of_frontier
#print axioms TwoAxisHelicoid.lemma110_rado_continuousWithinAt_of_injOn
