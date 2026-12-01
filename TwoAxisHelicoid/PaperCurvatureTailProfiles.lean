import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.PaperTubeProjection
import Mathlib.Basic.ENNReal.Real

/-! The literal extended supremum of the distance to the unit helicoid
on the actual spatial tail. The supremum of an empty tail is zero. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

def paperCurvatureSup (X : M → Fin 3 → ℝ) : ℝ :=
  sSup (insert 0 (range (surfaceCurvatureScale X)))

def paperTailDistance (X : M → Fin 3 → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ⨆ q : M,⨆ (_ : R ≤ ‖coordinateToEuclidean (X q)‖),
    ENNReal.ofReal (infDist (coordinateToEuclidean (X q)) (helicoidSurface 1))

theorem paperCurvatureSup_nonneg (X : M → Fin 3 → ℝ)
    (bounded : BddAbove (range (surfaceCurvatureScale X))) : 0 ≤ paperCurvatureSup X :=
  le_csSup (bounded.insert 0) (mem_insert 0 _)

theorem paperCurvatureSup_bound (X : M → Fin 3 → ℝ)
    (bounded : BddAbove (range (surfaceCurvatureScale X))) (q : M) :
    surfaceCurvatureScale X q ≤ paperCurvatureSup X :=
  le_csSup (bounded.insert 0) (mem_insert_of_mem 0 (mem_range_self q))

theorem paperCurvatureSup_eq_sup (X : M → Fin 3 → ℝ)
    (bounded : BddAbove (range (surfaceCurvatureScale X))) (q : M) :
    paperCurvatureSup X=sSup (range (surfaceCurvatureScale X)) := by
  apply le_antisymm
  · apply csSup_le (by simp : (insert 0 (range (surfaceCurvatureScale X))).Nonempty)
    intro x hx
    rcases hx with eq|inside
    · subst x
      exact (surfaceCurvatureScale_nonnegative X q).trans (le_csSup bounded (mem_range_self q))
    · exact le_csSup bounded inside
  · apply csSup_le ⟨surfaceCurvatureScale X q,mem_range_self q⟩
    intro x hx
    exact le_csSup (bounded.insert 0) (mem_insert_of_mem 0 hx)

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem paperTailDistance_eq_image_sup (X : M → Fin 3 → ℝ) (R : ℝ) :
    paperTailDistance X R=
      ⨆ x∈range (coordinateToEuclidean ∘ X),⨆ (_ : R ≤ ‖x‖),
        ENNReal.ofReal (infDist x (helicoidSurface 1)) := by
  apply le_antisymm
  · apply iSup_le
    intro q
    apply iSup_le
    intro far
    exact le_iSup_of_le (coordinateToEuclidean (X q))
      (le_iSup_of_le (mem_range_self q) (le_iSup_of_le far le_rfl))
  · apply iSup_le
    intro x
    apply iSup_le
    rintro ⟨q,rfl⟩
    apply iSup_le
    intro far
    exact le_iSup_of_le q (le_iSup_of_le far le_rfl)

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem paperTailDistance_antitone (X : M → Fin 3 → ℝ) : Antitone (paperTailDistance X) := by
  intro R S h
  apply iSup_le
  intro q
  apply iSup_le
  intro hs
  exact le_iSup_of_le q (le_iSup_of_le (h.trans hs) le_rfl)

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem paperTailDistance_point_bound (X : M → Fin 3 → ℝ) {R : ℝ}
    (finite : paperTailDistance X R≠⊤) (q : M)
    (tail : R ≤ ‖coordinateToEuclidean (X q)‖) :
    infDist (coordinateToEuclidean (X q)) (helicoidSurface 1) ≤ (paperTailDistance X R).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal finite).mp
  exact le_iSup_of_le q (le_iSup_of_le tail le_rfl)

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem paperTailDistance_small {X : M → Fin 3 → ℝ} {R₀ R : ℝ}
    (small : paperTailDistance X R₀ ≤ ENNReal.ofReal (1/4:ℝ)) (far : R₀ ≤ R) :
    paperTailDistance X R≠⊤ ∧ (paperTailDistance X R).toReal ≤ 1/4 := by
  have h:= (paperTailDistance_antitone X far).trans small
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,?_⟩
  have bound:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4)] using bound

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem paperTailDistance_signed {X : M → Fin 3 → ℝ} {R₀ : ℝ}
    (small : paperTailDistance X R₀ ≤ ENNReal.ofReal (1/4:ℝ))
    (q : M) (far : R₀ ≤ ‖coordinateToEuclidean (X q)‖) :
    coordinateToEuclidean (X q)∈paperDistanceTube ∧
    |paperSignedDistance (coordinateToEuclidean (X q))|=
      infDist (coordinateToEuclidean (X q)) (helicoidSurface 1) ∧
    infDist (coordinateToEuclidean (X q)) (helicoidSurface 1) ≤
      (paperTailDistance X ‖coordinateToEuclidean (X q)‖).toReal := by
  have h:=paperTailDistance_small small far
  have bound:=paperTailDistance_point_bound X h.1 q le_rfl
  have inside : coordinateToEuclidean (X q)∈paperDistanceTube:=
    lt_of_le_of_lt (bound.trans h.2) (by norm_num)
  exact ⟨inside,paperSignedDistance_abs inside,bound⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperTailDistance_antitone
#print axioms TwoAxisHelicoid.Paper.paperTailDistance_signed
