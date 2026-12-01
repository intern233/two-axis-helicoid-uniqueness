import TwoAxisHelicoid.LemmaOneTenTopologyPlane
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# CM II Lemma 1.10, topology: the level circle in any planar coordinates of `e⊥`

`GaussPolarImmersion.lemma110_top_level_disk` describes the level circle `Γ₀ = range Γ` through
the coordinates `lemma110TopProjection unit F = Π_e (F - F 0)` of `normalReferencePlaneCoordinates`.
The Radó step works in other coordinates (a rotated frame, `spatialGraphProjection 0 1 ∘ T`). Any
continuous linear `Q : ℝ³ → ℂ` with `‖Q x‖ = ‖Π_e x‖` is such a coordinate, and
`lemma110_top_level_circle_coordinates` shows that `z ↦ Q (F z - F 0)` is injective on `Γ₀` and
maps `Γ₀` onto the circle of radius `2s`: `F(Γ₀)` is a one-valued graph over `∂D_{2s}` in every
such frame.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Metric
open scoped RealInnerProductSpace

/-- Isometric planar coordinates of `e⊥` see exactly the projection to `e⊥`. -/
theorem lemma110_top_coordinate_eq_iff {e : SurfaceEuclideanSpace}
    {Q : SurfaceEuclideanSpace →L[ℝ] ℂ} (isometric : ∀ x, ‖Q x‖ = ‖fixedNormalProjection e x‖)
    (x y : SurfaceEuclideanSpace) :
    Q x = Q y ↔ fixedNormalProjection e x = fixedNormalProjection e y := by
  have key : ‖Q x - Q y‖ = ‖fixedNormalProjection e x - fixedNormalProjection e y‖ := by
    rw [← map_sub, ← map_sub, isometric]
  constructor
  · intro h
    rw [h, sub_self, norm_zero] at key
    exact sub_eq_zero.mp (norm_eq_zero.mp key.symm)
  · intro h
    rw [h, sub_self, norm_zero] at key
    exact sub_eq_zero.mp (norm_eq_zero.mp key)

/-- Isometric planar coordinates of `e⊥` are onto. -/
theorem lemma110_top_coordinate_surjective {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    {Q : SurfaceEuclideanSpace →L[ℝ] ℂ} (isometric : ∀ x, ‖Q x‖ = ‖fixedNormalProjection e x‖) :
    Surjective Q := by
  let K := normalReferencePlane e
  let Q' : K →ₗ[ℝ] ℂ := Q.toLinearMap.comp K.subtype
  have fixed : ∀ v : K, fixedNormalProjection e (v : SurfaceEuclideanSpace) = v := by
    intro v
    have hv : ⟪(v : SurfaceEuclideanSpace), e⟫ = 0 := (normalReferencePlane_mem e v).mp v.2
    rw [fixedNormalProjection_apply, projectedTangentVelocity, hv, zero_smul, sub_zero]
  have injective : Injective Q' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hn : ‖Q (v : SurfaceEuclideanSpace)‖ = 0 := by
      have h0 : Q (v : SurfaceEuclideanSpace) = 0 := hv
      rw [h0, norm_zero]
    rw [isometric, fixed] at hn
    exact Subtype.ext (by simpa using hn)
  have dimension : Module.finrank ℝ K = Module.finrank ℝ ℂ :=
    (normalReferencePlane_finrank unit).trans Complex.finrank_real_complex.symm
  have onto : Surjective Q' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp injective
  intro w
  obtain ⟨v, hv⟩ := onto w
  exact ⟨v, hv⟩

/-- **The level circle in any planar coordinates.** If `f (Γ t) = 2s e^{it}` for a
`2π`-periodic `Γ`, then for every continuous linear `Q` with `‖Q x‖ = ‖Π_e x‖`, the map
`z ↦ Q (F z - F 0)` is injective on `range Γ` and maps it onto the circle of radius `2s`. -/
theorem lemma110_top_level_circle_coordinates {F : ℂ → Fin 3 → ℝ} {Γ : ℝ → ℂ} {s : ℝ}
    {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) (hs : 0 < s) (continuousΓ : Continuous Γ)
    (periodic : Periodic Γ (2 * Real.pi))
    (lift : ∀ t, lemma110TopProjection unit F (Γ t) = circleMap 0 (2*s) t)
    {Q : SurfaceEuclideanSpace →L[ℝ] ℂ} (isometric : ∀ x, ‖Q x‖ = ‖fixedNormalProjection e x‖) :
    IsCompact (range Γ) ∧
      (∀ z ∈ range Γ, ‖Q (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ = 2*s) ∧
      InjOn (fun z => Q (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))) (range Γ) ∧
      ∀ w : ℂ, ‖w‖ = 2*s → ∃ z ∈ range Γ,
        Q (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0)) = w := by
  -- the coordinates `lemma110TopPlane unit` are isometric too
  have plane : ∀ x y, lemma110TopPlane unit x = lemma110TopPlane unit y ↔
      fixedNormalProjection e x = fixedNormalProjection e y :=
    lemma110_top_coordinate_eq_iff (lemma110_top_plane_norm unit)
  have two : (2*s : ℝ) ≠ 0 := by positivity
  refine ⟨periodic.compact_of_continuous Real.two_pi_pos.ne' continuousΓ, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [isometric, ← lemma110_top_projection_norm unit, lift, norm_circleMap_zero,
      abs_of_pos (by positivity)]
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ h
    have hproj := (lemma110_top_coordinate_eq_iff isometric _ _).mp h
    have h' : circleMap 0 (2*s) t₁ = circleMap 0 (2*s) t₂ := by
      rw [← lift, ← lift]
      exact (plane _ _).mpr hproj
    obtain ⟨n, hn⟩ := (circleMap_eq_circleMap_iff 0 two).mp h'
    have real : t₁ = t₂ + n * (2 * Real.pi) := by
      have hI : ((t₁ : ℝ) : ℂ) * I = ((t₂ + n * (2 * Real.pi) : ℝ) : ℂ) * I := by
        rw [hn]
        push_cast
        ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero hI
    rw [real]
    exact (periodic.int_mul n) t₂
  · intro w hw
    obtain ⟨v, hv⟩ := lemma110_top_coordinate_surjective unit isometric w
    have normP : ‖lemma110TopPlane unit v‖ = 2*s := by
      rw [lemma110_top_plane_norm, ← isometric, hv, hw]
    have polar := norm_mul_exp_arg_mul_I (lemma110TopPlane unit v)
    rw [normP] at polar
    refine ⟨Γ (arg (lemma110TopPlane unit v)), ⟨_, rfl⟩, ?_⟩
    have hφ : lemma110TopPlane unit
        (coordinateToEuclidean (F (Γ (arg (lemma110TopPlane unit v)))) -
          coordinateToEuclidean (F 0)) = lemma110TopPlane unit v := by
      have l := lift (arg (lemma110TopPlane unit v))
      rw [circleMap_zero] at l
      exact l.trans polar
    rw [← hv]
    exact (lemma110_top_coordinate_eq_iff isometric _ _).mpr ((plane _ _).mp hφ)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_coordinate_surjective
#print axioms TwoAxisHelicoid.lemma110_top_level_circle_coordinates
