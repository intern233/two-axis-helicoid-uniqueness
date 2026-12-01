import TwoAxisHelicoid.TubeFoldRounding

/-!
# The F6 Morrey disk is globally Lipschitz; the Osserman closing step without `huLip`

`barrier_small_scale_rounding_contradiction` (TwoAxisHelicoid/TubeOssermanClosing.lean) and its composition
check `fold_rounding_barrier_contradiction` (TwoAxisHelicoid/TubeFoldRounding.lean) take a hypothesis `huLip`:
the Morrey disk `q` is globally Lipschitz in the conformal domain metric. `IsMorreyDisk` has no
such field. Its minimality `minimizesLipschitz` compares only with *globally* Lipschitz maps of the
closed disk. So a bound on a compact interior ball cannot replace `huLip`: the pasted competitor
(`exists_disk_area_replacement_of_eqOn_sphere`) is `q` outside the surgery ball.

The F6 disk has more than `IsMorreyDisk`. `IsTubeRegionBarrier.stable_disk` (TwoAxisHelicoid/TubeStableDisk.lean)
returns a smooth extension `SmoothDiskExtension q Q` past the boundary circle. The vendored
`SmoothDiskExtension.lipschitz` then gives a global Lipschitz bound in every Riemannian metric.

* `tube_morrey_lip_of_extension`: `huLip` from `SmoothDiskExtension q Q`.
* `tube_morrey_lip_restrict_le`: restricted Euclidean distance ≤ conformal distance (`δ ≤ 1`).
* `tube_morrey_lip_diskExtension`: the inputs `huL` (conformal metric) and `huA` (restricted
  Euclidean metric) of the exchange step (study §4.16 (a)) for `u = diskExtension q`, on all of `ℂ`.
* `tube_morrey_lip_core`: `δ ∘ diskExtension q ≡ 1` on all of `ℂ`, from the stable disk's
  `δ ∘ Q = 1` on the closed disk; this is the closing step's `core` on every surgery ball.
* `tube_morrey_lip_rounding_contradiction`: the closing step with `hQ` in place of `huLip`, and
  without the area bound `A` (it takes `A` to be the area itself).
* `tube_morrey_lip_fold_contradiction`: `fold_rounding_barrier_contradiction` with `hQ` in place of
  `huLip`.
* `tube_morrey_lip_stable_disk`: `IsTubeRegionBarrier.stable_disk`, returning in addition `huLip`
  and the core condition on all of `ℂ`.

Reused: `SmoothDiskExtension.lipschitz` (Vendor/Plateau/…/SmoothExtension),
`diskExtension_riemannian_lipschitz` (Vendor/Plateau/…/ManifoldLipschitz), `edistOf_mono`
(Vendor/Plateau/…/DistanceScaling), `canonicalPositiveDomainMetric_inner`,
`IsTubeRegionBarrier.stable_disk`, `barrier_small_scale_rounding_contradiction`,
`fold_rounding_barrier_contradiction`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Real Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **The F6 Morrey disk is globally Lipschitz in the conformal domain metric.** A map of the
closed disk with a smooth extension past the boundary circle is Lipschitz in any Riemannian metric
(`SmoothDiskExtension.lipschitz`). This is the hypothesis `huLip` of
`barrier_small_scale_rounding_contradiction`. -/
theorem tube_morrey_lip_of_extension {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {q : C(closedDisk, h.positive)} {Q : ℂ → h.positive}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) :
    ∃ K : ℝ≥0, ∀ z z', riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
      h.smooth h.positive h.mem_positive) (q z) (q z') ≤ (K : ℝ≥0∞) * edist z z' :=
  hQ.lipschitz _

/-- The restricted Euclidean distance is at most the conformal domain distance, since `δ ≤ 1`. -/
theorem tube_morrey_lip_restrict_le {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) (u u' : h.positive) :
    riemannianEDistOf ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) u u' ≤
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) u u' := by
  apply DifferentialGeometry.edistOf_mono
  intro x w
  rw [canonicalPositiveDomainMetric_inner]
  have hδ : 0 < δ (x : 𝔼) := (h.mem_positive _).mp x.2
  have hδ1 : δ (x : 𝔼) ≤ 1 := h.atMostOne _
  have hinv : 1 ≤ (δ (x : 𝔼))⁻¹ ^ 2 := by
    have h1 : 1 ≤ (δ (x : 𝔼))⁻¹ := by
      rw [le_inv_comm₀ one_pos hδ, inv_one]
      exact hδ1
    nlinarith
  have hnn : 0 ≤ ((euclideanMetric (E := 𝔼)).restrictOpen h.positive).inner x w w := by
    change 0 ≤ @inner ℝ 𝔼 _ w w
    exact real_inner_self_nonneg
  nlinarith

/-- **The Lipschitz inputs of the exchange step for `u = diskExtension q`.** These are `huL`
(conformal domain metric) and `huA` (restricted Euclidean metric) of study §4.16 (a), on all of
`ℂ`, with one constant. -/
theorem tube_morrey_lip_diskExtension {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {q : C(closedDisk, h.positive)} {Q : ℂ → h.positive}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) :
    ∃ K : ℝ≥0,
      (∀ z z' : ℂ, riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
        h.smooth h.positive h.mem_positive) (diskExtension q z) (diskExtension q z') ≤
          (K : ℝ≥0∞) * edist z z') ∧
      ∀ z z' : ℂ, riemannianEDistOf ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
        (diskExtension q z) (diskExtension q z') ≤ (K : ℝ≥0∞) * edist z z' := by
  obtain ⟨K, hK⟩ := tube_morrey_lip_of_extension h hQ
  exact ⟨K, fun z z' => diskExtension_riemannian_lipschitz _ hK z z',
    fun z z' => (tube_morrey_lip_restrict_le h _ _).trans
      (diskExtension_riemannian_lipschitz _ hK z z')⟩

/-- **The core condition on the whole plane.** The stable disk satisfies `δ ∘ Q = 1` on the closed
disk, so `δ ∘ diskExtension q = 1` everywhere: the closing step's `core` holds on every surgery
ball. -/
theorem tube_morrey_lip_core {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {q : C(closedDisk, h.positive)} {Q : ℂ → h.positive}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) (coreQ : ∀ z ∈ closedBall (0:ℂ) 1, δ (Q z) = 1)
    (z : ℂ) : δ ((diskExtension q z : h.positive) : 𝔼) = 1 := by
  change δ ((q (diskRetraction z) : h.positive) : 𝔼) = 1
  rw [← hQ.1 (diskRetraction z)]
  exact coreQ _ (diskRetraction z).2

/-- **The closing step of route (O) for a Morrey disk with a smooth extension.** This is
`barrier_small_scale_rounding_contradiction` with `huLip` discharged by
`tube_morrey_lip_of_extension`, and with the area bound taken to be the area itself. -/
theorem tube_morrey_lip_rounding_contradiction {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ}
    {δ : 𝔼 → ℝ} (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk, h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q) {Q : ℂ → h.positive}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {b : ℂ} {r : ℝ} (hbr : ‖b‖ + r < 1)
    (core : ∀ z ∈ closedBall b r, δ ((diskExtension q z : h.positive) : 𝔼) = 1)
    {c₀ ρ₁ : ℝ} (positiveC : 0 < c₀) (positiveρ₁ : 0 < ρ₁)
    (rounding : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ (v : ℂ → h.positive) (L : ℝ≥0),
      (∀ z ∈ closedBall b r, ∀ z' ∈ closedBall b r,
        riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
          h.positive h.mem_positive) (v z) (v z') ≤ (L : ℝ≥0∞) * edist z z') ∧
      (∀ z ∈ sphere b r, v z = diskExtension q z) ∧
      (∀ z ∈ closedBall b r, ∃ x, δ x = 1 ∧ ‖(v z : 𝔼) - x‖ ≤ ρ) ∧
      IntegrableOn (riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v)
        (closedBall b r) ∧
      riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v (closedBall b r) ≤
        riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
          (closedBall b r) - c₀ * ρ ^ 2) :
    False := by
  obtain ⟨K, huLip⟩ := tube_morrey_lip_of_extension h hQ
  exact barrier_small_scale_rounding_contradiction h hq huLip hbr core positiveC positiveρ₁ le_rfl
    rounding

/-- **Fold rounding contradicts Morrey minimality for a Morrey disk with a smooth extension.**
This is `fold_rounding_barrier_contradiction` with `huLip` discharged by
`tube_morrey_lip_of_extension`. -/
theorem tube_morrey_lip_fold_contradiction {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk, h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q) {Q : ℂ → h.positive}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {b : ℂ} {r : ℝ} (hbr : ‖b‖ + r < 1)
    (core : ∀ z ∈ closedBall b r, δ ((diskExtension q z : h.positive) : 𝔼) = 1)
    {v : ℂ → h.positive} {L₀ : ℝ≥0}
    (hvL : ∀ z ∈ closedBall b r, ∀ z' ∈ closedBall b r,
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) (v z) (v z') ≤ (L₀ : ℝ≥0∞) * edist z z')
    (heq : ∀ z ∈ sphere b r, v z = diskExtension q z)
    (image : ∀ z ∈ closedBall b r, ∃ w ∈ closedBall b r, v z = diskExtension q w)
    (sameArea : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v
      (closedBall b r) = riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
        (diskExtension q) (closedBall b r))
    {p : ℂ} {ρ₀ : ℝ} (inside : closedBall p ρ₀ ⊆ ball b r) {ψ φ : ℂ → ℂ} {Kψ : ℝ≥0}
    (chart : LipschitzWith Kψ ψ ∧ LipschitzWith Kψ φ ∧ ψ p = 0 ∧
      (∀ z ∈ closedBall p ρ₀, φ (ψ z) = z) ∧ ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψ '' ball p ρ₀)
    {Spos Sneg : ℂ → 𝔼} {θ₀ Λ : ℝ}
    (model : FoldModel Spos Sneg (ρ₀ / Kψ) θ₀ Λ)
    (fold : ∀ z ∈ closedBall p ρ₀, (v z : 𝔼) = foldMap Spos Sneg (ψ z)) : False := by
  obtain ⟨K, huLip⟩ := tube_morrey_lip_of_extension h hQ
  exact fold_rounding_barrier_contradiction h hq huLip hbr core hvL heq image sameArea inside chart
    model fold

/-- **The F6 stable Morrey disk with its Lipschitz bound and core condition.** This is
`IsTubeRegionBarrier.stable_disk`, returning in addition `huLip` (conformal domain metric, all of
the closed disk) and `δ ∘ diskExtension q ≡ 1` on all of `ℂ`. -/
theorem tube_morrey_lip_stable_disk {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    (γU : freeLoop h.positive) (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    (onCore : ∀ θ, δ (γU θ) = 1) {v : C(closedDisk, h.positive)} {V : ℂ → h.positive}
    (extension : SmoothDiskExtension (E := 𝔼) v V) (trace : diskTrace v = γU) :
    ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive) (K : ℝ≥0),
      IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
        h.mem_positive) γU q ∧ SmoothDiskExtension (E := 𝔼) q Q ∧
      (∀ z z', riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
        h.smooth h.positive h.mem_positive) (q z) (q z') ≤ (K : ℝ≥0∞) * edist z z') ∧
      (∀ z : ℂ, δ ((diskExtension q z : h.positive) : 𝔼) = 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R := by
  obtain ⟨q, Q, hq, hQ, coreQ, harmonic, inside⟩ := h.stable_disk γU hγ onCore extension trace
  obtain ⟨K, huLip⟩ := tube_morrey_lip_of_extension h hQ
  exact ⟨q, Q, K, hq, hQ, huLip, tube_morrey_lip_core h hQ coreQ, harmonic, inside⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_morrey_lip_of_extension
#print axioms TwoAxisHelicoid.tube_morrey_lip_restrict_le
#print axioms TwoAxisHelicoid.tube_morrey_lip_diskExtension
#print axioms TwoAxisHelicoid.tube_morrey_lip_core
#print axioms TwoAxisHelicoid.tube_morrey_lip_rounding_contradiction
#print axioms TwoAxisHelicoid.tube_morrey_lip_fold_contradiction
#print axioms TwoAxisHelicoid.tube_morrey_lip_stable_disk
