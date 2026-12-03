import TwoAxisHelicoid.HorizontalLevelArcOrientation
import TwoAxisHelicoid.NullGaussLogSymmetry

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped InnerProductSpace Topology ContDiff

/-- Cartesian projection to the horizontal plane in the end frame. -/
noncomputable def levelHorizontalProjection : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (0:Fin 3)).prod (ContinuousLinearMap.proj (1:Fin 3)))

private theorem levelHorizontalProjection_eq (v : Fin 3 → ℝ) :
    levelHorizontalProjection v=(v 0:ℂ)+I*(v 1:ℂ) := by
  apply Complex.ext <;> simp [levelHorizontalProjection]

theorem level_direction_continuousAt {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 Y z) (immersion : Function.Injective (fderiv ℝ Y z)) :
    ContinuousAt (horizontalLevelDirection Y) z := by
  have eq : horizontalLevelDirection Y=fun t =>
      I*levelHorizontalProjection (surfaceCartesianEquiv (euclideanUnitChartNormal Y t)) := by
    funext t
    rw [euclidean_chart_normal_eq_unitCross,surfaceCartesian_toEuclidean,levelHorizontalProjection_eq]
    rfl
  rw [eq]
  exact continuousAt_const.mul (levelHorizontalProjection.continuous.continuousAt.comp
    (surfaceCartesianEquiv.continuous.continuousAt.comp (euclideanUnitChartNormal_contDiffAt smooth immersion).continuousAt))

theorem level_direction_ne_zero_of_height {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ Y z) (null : ComplexNull (immersionComplexCoefficient Y z))
    (height : immersionComplexCoefficient Y z 2≠0) : horizontalLevelDirection Y z≠0 := by
  rw [measured_gauss_horizontal_level_direction diff null height]
  exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg _)).ne')))
    (nullGauss_ne_zero_of_height null height)

/-- In a regular chart, an immersed constant-height curve projects to an
immersed planar curve. Its measured planar velocity is parallel to the
quarter-rotated spatial normal. Only the germ of the height is used. -/
theorem physical_height_section_velocity {Y : ℂ → Fin 3 → ℝ} {a : ℝ → ℂ} {s h : ℝ}
    (dy : DifferentiableAt ℝ Y (a s)) (inj : Function.Injective (fderiv ℝ Y (a s)))
    (da : DifferentiableAt ℝ a s) (speed : deriv a s≠0)
    (level : (fun t => Y (a t) 2)=ᶠ[𝓝 s] fun _ => h) :
    let γ := levelHorizontalProjection ∘ Y ∘ a
    deriv γ s≠0 ∧ (horizontalLevelDirection Y (a s)/deriv γ s).im=0 := by
  intro γ
  let D := fderiv ℝ Y (a s)
  let u := deriv a s
  have d := dy.hasFDerivAt.comp_hasDerivAt s da.hasDerivAt
  have planar : HasDerivAt γ (levelHorizontalProjection (D u)) s :=
    levelHorizontalProjection.hasFDerivAt.comp_hasDerivAt s d
  have hz : D u 2=0 := by
    have dz := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) (2:Fin 3)).hasFDerivAt.comp_hasDerivAt s d
    exact (dz.congr_of_eventuallyEq level.symm).unique (hasDerivAt_const s h)
  rw [planar.deriv]
  constructor
  · intro zero
    have all : D u=0 := by
      funext j
      fin_cases j
      · exact congrArg Complex.re zero
      · exact congrArg Complex.im zero
      · exact hz
    exact speed (inj (all.trans D.map_zero.symm))
  · rw [levelHorizontalProjection_eq]
    exact horizontal_level_velocity_parallel D u hz

/-- Embeddedness of the spatial parametrization and constancy of the
height give planar embeddedness of the whole cap arc. -/
theorem physical_height_section_projection_injective {Y : ℂ → Fin 3 → ℝ} {a : ℝ → ℂ}
    {K : Set ℝ} {h : ℝ} (emb : InjOn Y (a '' K)) (arc : InjOn a K)
    (level : ∀ t∈K, Y (a t) 2=h) : InjOn (levelHorizontalProjection ∘ Y ∘ a) K := by
  intro s hs t ht eq
  apply arc hs ht
  apply emb (mem_image_of_mem _ hs) (mem_image_of_mem _ ht)
  funext j
  fin_cases j
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq
  · exact (level s hs).trans (level t ht).symm

end TwoAxisHelicoid
