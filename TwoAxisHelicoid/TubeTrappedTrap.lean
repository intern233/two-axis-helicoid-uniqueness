import TwoAxisHelicoid.TubeTrappedSweep

/-!
# The trap condition for walls inside an open disk that the surface avoids

R1 (`f6_walls_pinch_free`) needs the trap condition: the closure of the trapped
part of the surface `Y : M → R³` meets the region over `U` only inside the open
trapped region. Here it is derived from the geometric situation of CM I Part II.

* Both walls are graphs inside a set `G`; for F6 walls, `G` is the image of the
  open unit disk under the Cartesian form `F` of the F6 Morrey disk, i.e. `Γ°`.
* The surface avoids `G`, i.e. `Γ° ∩ Σ = ∅`.

A point of the closure of the trapped part over `U` lies between the walls by
continuity; on a wall it would lie in `G`.

The boundary `∂Σ` does not enter the trap condition, because `M` is the open
surface. It enters only through properness (`TrappedScale.proper`):
`trappedScale_proper_of_proper` derives that field when `Y` is proper over an open
set `O`, for example the open working ball when `∂Σ` lies on its boundary sphere.
`TrappedWalls.of_disk_walls` assembles the standing hypotheses of R1 from these
data.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- The point of the graph of `u` over `z`. -/
def wallGraphPoint (u : ℂ → ℝ) (z : ℂ) : Fin 3 → ℝ :=
  ![z.re, z.im, u z]

theorem eq_wallGraphPoint_of_height {u : ℂ → ℝ} {P : Fin 3 → ℝ}
    (height : P 2 = u (spatialGraphProjection 0 1 P)) :
    P = wallGraphPoint u (spatialGraphProjection 0 1 P) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact height

/-- **Trap condition from walls inside an avoided set.** -/
theorem trappedRegion_trap_of_walls {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) {U : Set ℂ} (openU : IsOpen U) {u₁ u₃ : ℂ → ℝ}
    (continuous₁ : ContinuousOn u₁ U) (continuous₃ : ContinuousOn u₃ U) {G : Set (Fin 3 → ℝ)}
    (lower : ∀ z ∈ U, wallGraphPoint u₁ z ∈ G) (upper : ∀ z ∈ U, wallGraphPoint u₃ z ∈ G)
    (avoid : ∀ q, Y q ∉ G) :
    closure (Y ⁻¹' trappedRegion U u₁ u₃) ∩ Y ⁻¹' (spatialGraphProjection 0 1 ⁻¹' U) ⊆
      Y ⁻¹' trappedRegion U u₁ u₃ := by
  rintro q ⟨closeQ, inU⟩
  have member : Y q ∈ closure (trappedRegion U u₁ u₃) :=
    continuousY.closure_preimage_subset _ closeQ
  have inU' : spatialGraphProjection 0 1 (Y q) ∈ U := inU
  have projection : ContinuousAt (spatialGraphProjection 0 1) (Y q) :=
    (spatialGraphProjection 0 1).continuous.continuousAt
  have wall₁ : ContinuousAt (fun P => u₁ (spatialGraphProjection 0 1 P)) (Y q) :=
    ContinuousAt.comp (f := spatialGraphProjection 0 1) (x := Y q)
      (continuous₁.continuousAt (openU.mem_nhds inU')) projection
  have wall₃ : ContinuousAt (fun P => u₃ (spatialGraphProjection 0 1 P)) (Y q) :=
    ContinuousAt.comp (f := spatialGraphProjection 0 1) (x := Y q)
      (continuous₃.continuousAt (openU.mem_nhds inU')) projection
  have height : ContinuousAt (fun P : Fin 3 → ℝ => P 2) (Y q) :=
    (continuous_apply 2).continuousAt
  have above : u₁ (spatialGraphProjection 0 1 (Y q)) ≤ Y q 2 := by
    by_contra below
    push Not at below
    have near : ∀ᶠ P in 𝓝 (Y q), P 2 < u₁ (spatialGraphProjection 0 1 P) :=
      height.eventually_lt wall₁ below
    obtain ⟨P, hP, inside⟩ := mem_closure_iff_nhds.mp member _ near
    obtain ⟨-, low, -⟩ := inside
    exact lt_asymm low hP
  have beneath : Y q 2 ≤ u₃ (spatialGraphProjection 0 1 (Y q)) := by
    by_contra exceed
    push Not at exceed
    have near : ∀ᶠ P in 𝓝 (Y q), u₃ (spatialGraphProjection 0 1 P) < P 2 :=
      wall₃.eventually_lt height exceed
    obtain ⟨P, hP, inside⟩ := mem_closure_iff_nhds.mp member _ near
    obtain ⟨-, -, high⟩ := inside
    exact lt_asymm high hP
  refine ⟨inU', lt_of_le_of_ne above ?_, lt_of_le_of_ne beneath ?_⟩
  · intro equal
    apply avoid q
    rw [eq_wallGraphPoint_of_height (u := u₁) equal.symm]
    exact lower _ inU'
  · intro equal
    apply avoid q
    rw [eq_wallGraphPoint_of_height (u := u₃) equal]
    exact upper _ inU'

/-- **Trap condition for F6 walls**: both walls are graphs inside the image `F '' D`
of the open unit disk (`Γ°`), and the surface never meets that image (`Γ° ∩ Σ = ∅`). -/
theorem trappedRegion_trap_of_disk_walls {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y) {U : Set ℂ} (openU : IsOpen U)
    {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ U) (continuous₃ : ContinuousOn u₃ U)
    {F : ℂ → Fin 3 → ℝ}
    (lower : ∀ z ∈ U, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ U, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₃ z)
    (avoid : ∀ q, ∀ a ∈ ball (0 : ℂ) 1, F a ≠ Y q) :
    closure (Y ⁻¹' trappedRegion U u₁ u₃) ∩ Y ⁻¹' (spatialGraphProjection 0 1 ⁻¹' U) ⊆
      Y ⁻¹' trappedRegion U u₁ u₃ :=
  trappedRegion_trap_of_walls continuousY openU continuous₁ continuous₃ (G := F '' ball 0 1)
    (fun z hz => lower z hz) (fun z hz => upper z hz)
    (fun q member => by
      obtain ⟨a, ha, equal⟩ := member
      exact avoid q a ha equal)

/-- The standing hypotheses of R1 for walls inside the open F6 disk. -/
theorem TrappedWalls.of_disk_walls {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set ℂ} (openU : IsOpen U) {u₁ u₃ : ℂ → ℝ}
    (continuous₁ : ContinuousOn u₁ U) (continuous₃ : ContinuousOn u₃ U) {δ : ℝ}
    (small : δ ≤ 1 / 1600)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ U → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δ * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ * ‖z - x‖)
    {F : ℂ → Fin 3 → ℝ}
    (lower : ∀ z ∈ U, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ U, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₃ z)
    (avoid : ∀ q, ∀ a ∈ ball (0 : ℂ) 1, F a ≠ Y q) :
    TrappedWalls Y U u₁ u₃ δ :=
  ⟨continuousY, regular, minimal, openU, continuous₁, continuous₃,
    trappedRegion_trap_of_disk_walls continuousY openU continuous₁ continuous₃ lower upper avoid,
    small, lipschitz⟩

/-- Closed Euclidean balls in Cartesian coordinates are compact. -/
theorem euclidean_closedBall_isCompact (c : Fin 3 → ℝ) (ρ : ℝ) :
    IsCompact {P : Fin 3 → ℝ | ‖coordinateToEuclidean (P - c)‖ ≤ ρ} := by
  have embedding : IsClosedEmbedding
      (coordinateToEuclidean : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding
  have equal : {P : Fin 3 → ℝ | ‖coordinateToEuclidean (P - c)‖ ≤ ρ} =
      coordinateToEuclidean ⁻¹' closedBall (coordinateToEuclidean c) ρ := by
    ext P
    change ‖coordinateToEuclidean (P - c)‖ ≤ ρ ↔
      coordinateToEuclidean P ∈ closedBall (coordinateToEuclidean c) ρ
    rw [mem_closedBall, dist_eq_norm, map_sub]
  rw [equal]
  exact embedding.isCompact_preimage (isCompact_closedBall _ _)

/-- The properness field of `TrappedScale`, for a surface proper over an open set
containing the relevant balls (e.g. the open working ball when `∂Σ` lies on its
boundary sphere). -/
theorem trappedScale_proper_of_proper {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {O : Set (Fin 3 → ℝ)}
    (proper : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K)) {u₁ u₃ : ℂ → ℝ}
    {V : Set ℂ} {r : ℂ → ℝ}
    (balls : ∀ x ∈ V,
      {P | ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ x)‖ ≤ 8 * r x} ⊆ O) :
    ∀ x ∈ V,
      IsCompact (Y ⁻¹' {P | ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ x)‖ ≤ 8 * r x}) :=
  fun x hx => proper _ (euclidean_closedBall_isCompact _ _) (balls x hx)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.trappedRegion_trap_of_walls
#print axioms TwoAxisHelicoid.trappedRegion_trap_of_disk_walls
#print axioms TwoAxisHelicoid.TrappedWalls.of_disk_walls
#print axioms TwoAxisHelicoid.euclidean_closedBall_isCompact
#print axioms TwoAxisHelicoid.trappedScale_proper_of_proper
