import TwoAxisHelicoid.PaperWeightedTiltControlsLevelEscape
import TwoAxisHelicoid.PaperWeightedTiltEscapeFromCompactSets
import TwoAxisHelicoid.PaperActualHeightPairNonzeroPhysicalTilt
import TwoAxisHelicoid.PaperPropernessFromLogarithmicConjugateBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- At the ends of an actual proper regular height component, either the
true conjugate coordinate takes all real values properly, or at arbitrarily
large spatial radii the sine of the physical normal angle is arbitrarily
small even after multiplication by one plus the radius. -/
theorem BlowdownRegularAtlas.proper_level_conjugate_surjects_or_weighted_tilt_vanishes_at_infinity
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates,
      let heights := fun q => (m ⬝ᵥ RemovableLeafPoint.cartesian q,m ⬝ᵥ h.primitive q)
      ∀ (T : Type) [TopologicalSpace T] [Nonempty T] (j : T → RemovableLeafPoint (A.leaf x) S) (c : ℝ),
        Continuous j → (∀ q, (heights (j q)).1 = c) → (∀ q, IsLocalHomeomorphOn heights {j q}) →
        let v := fun q => (heights (j q)).2
        IsOpenEmbedding v → Convex ℝ (range v) → IsProperMap (RemovableLeafPoint.position ∘ j) →
          (IsProperMap v ∧ Surjective v) ∨ ∀ R ε : ℝ, 0 < ε → ∃ q : T, R < ‖(j q).position‖ ∧
            (1+‖(j q).position‖) * ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (j q)) ⨯₃ m)‖ < ε := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m heights T _ _ j c cj level reg v ve convex proper
  let Z := RemovableLeafPoint.position ∘ j
  let n := fun q => surfaceCartesianEquiv (h.normal (j q))
  let θ := fun q => ‖coordinateToEuclidean (n q ⨯₃ m)‖
  let g := fun q => (1+‖Z q‖) * θ q
  by_cases lower : ∃ ε : ℝ, 0 < ε ∧ ∀ q, ε ≤ g q
  · obtain ⟨ε,ep,bound⟩ := lower
    have growth := A.radial_growth_controlled_by_genuine_conjugate_on_a_level finer regular xr h m T j c cj level reg
      ve convex ε ep bound
    exact Or.inl (proper_conjugate_of_log_radial_bound Z proper v ve (div_nonneg (by norm_num) ep.le) growth)
  · right
    have cn : Continuous n := surfaceCartesianEquiv.continuous.comp (h.continuous_normal.comp cj)
    have cθ : Continuous θ := (coordinateToEuclidean.continuous.comp ((rawCrossContinuous.continuous.comp cn).clm_apply continuous_const)).norm
    have cg : Continuous g := (continuous_const.add proper.continuous.norm).mul cθ
    have pg (q : T) : 0 < g q := mul_pos (by positivity)
      (A.physical_tilt_positive_at_actual_two_height_coordinate finer regular xr h m (j q) (reg q))
    exact small_positive_quantity_escapes_on_proper_trace Z proper g cg pg lower
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.proper_level_conjugate_surjects_or_weighted_tilt_vanishes_at_infinity
