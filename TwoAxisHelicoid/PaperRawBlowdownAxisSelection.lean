import TwoAxisHelicoid.PaperUniqueBlowdownAxis
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.CurvatureScaleDilation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology Manifold ContDiff

def blowdownAxisVector (i : Fin 3) : E3 := coordinateToEuclidean (fun j => if j=i then 1 else 0)

def blowdownCoordinateLine (i : Fin 3) : Set E3 :=
  range (fun t : ℝ => coordinateToEuclidean (fun j => if j=i then t else 0))

theorem blowdown_mark_on_line (i : Fin 3) : blowdownAxisVector i∈blowdownCoordinateLine i :=
  ⟨1,rfl⟩

theorem blowdown_mark_ball_avoids_other_line {i j : Fin 3} (h : j≠i) {x : E3}
    (inside : x∈closedBall (blowdownAxisVector j) (1/4 : ℝ)) : x∉blowdownCoordinateLine i := by
  rintro ⟨t,rfl⟩
  have c := PiLp.dist_apply_le (coordinateToEuclidean (fun l : Fin 3 => if l=i then t else 0))
    (blowdownAxisVector j) j
  have d := c.trans (mem_closedBall.mp inside)
  change dist (if j=i then t else 0) (if j=j then (1:ℝ) else 0) ≤ 1/4 at d
  norm_num [h] at d

theorem blowdown_coordinate_line_names :
    blowdownCoordinateLine 0=x1Axis ∧ blowdownCoordinateLine 1=x2Axis ∧ blowdownCoordinateLine 2=x3Axis := by
  constructor
  · apply congrArg range
    funext t
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  constructor <;> apply congrArg range <;> funext t <;> apply PiLp.ext <;> intro i <;> fin_cases i <;> rfl

theorem surface_curvature_under_raw_dilation (s : PaperSurface) {a : ℝ} (hp : 0<a) (p : s.carrier) :
    surfaceCurvatureScale (fun x => a • s.position x) p = surfaceCurvatureScale s.position p / a := by
  unfold surfaceCurvatureScale
  simpa only [sub_zero] using minimal_chart_curvature_scale_positive_dilation
    (s.regular_charts p) ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (s.minimal p) hp 0

/-- Exactly the compactness theorem's pointwise singularity and local
curvature regularity, measured by derivatives of the actual dilation. -/
def HasCoordinateBlowdownCurvature (s : PaperSurface) (a : ℕ → ℝ) (i : Fin 3) : Prop :=
  (∀ x∈blowdownCoordinateLine i, ∀ V∈𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
    ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
      B < surfaceCurvatureScale (fun q => a n • s.position q) p) ∧
  ∀ x∉blowdownCoordinateLine i, ∃ V∈𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop,
    ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q => a n • s.position q) p ≤ B

theorem raw_blowdown_detects_coordinate (s : PaperSurface) {a : ℕ → ℝ}
    (pos : ∀ n,0<a n) {i : Fin 3} (h : HasCoordinateBlowdownCurvature s a i) :
    DetectsCurvatureDirection blowdownAxisVector (1/4) (coordinateToEuclidean ∘ s.position)
      (surfaceCurvatureScale s.position) a i := by
  constructor
  · intro V hv B
    simpa only [Function.comp_apply,surface_curvature_under_raw_dilation s (pos _)] using
      h.1 _ (blowdown_mark_on_line i) V hv B
  · intro j ne x hx
    obtain ⟨V,hv,B,bound⟩ := h.2 x (blowdown_mark_ball_avoids_other_line ne hx)
    exact ⟨V,hv,B,by simpa only [Function.comp_apply,surface_curvature_under_raw_dilation s (pos _)] using bound⟩

/-- A fixed original surface has one axis for all of its coordinate-axis
blowdowns if every null sequence admits a coordinate-axis sublimit. -/
theorem raw_blowdown_coordinate_axis_is_unique (s : PaperSurface)
    (extract : ∀ a : ℕ → ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
      ∃ (φ : ℕ→ℕ) (i : Fin 3), StrictMono φ ∧ HasCoordinateBlowdownCurvature s (a ∘ φ) i) :
    ∃ i : Fin 3, (∀ a : ℕ → ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
        ∀ j, HasCoordinateBlowdownCurvature s a j → j=i) ∧
      ∀ a : ℕ → ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
        ∃ φ : ℕ→ℕ, StrictMono φ ∧ HasCoordinateBlowdownCurvature s (a ∘ φ) i := by
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : Nonempty s.carrier := ⟨s.topologicalType.symm (Classical.choice inferInstance)⟩
  have proper := (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have ct := surfaceCurvatureScale_continuous s.regular_charts s.minimal
  obtain ⟨i,only,_⟩ := one_axis_for_all_blowdown_subsequences blowdownAxisVector
    (coordinateToEuclidean ∘ s.position) proper ct (by norm_num : 0<(1/4:ℝ)) (by
      intro a pos shrink
      obtain ⟨φ,j,mono,det⟩ := extract a pos shrink
      exact ⟨φ,j,mono,raw_blowdown_detects_coordinate s (fun n => pos (φ n)) det⟩)
  have unique (a : ℕ→ℝ) (pos : ∀ n,0<a n) (shrink : Tendsto a atTop (𝓝 0)) (j : Fin 3)
      (det : HasCoordinateBlowdownCurvature s a j) : j=i :=
    only a pos shrink j (raw_blowdown_detects_coordinate s pos det)
  refine ⟨i,unique,?_⟩
  intro a pos shrink
  obtain ⟨φ,j,mono,det⟩ := extract a pos shrink
  exact ⟨φ,mono,unique _ (fun n => pos (φ n)) (shrink.comp mono.tendsto_atTop) j det ▸ det⟩

end TwoAxisHelicoid.Paper
