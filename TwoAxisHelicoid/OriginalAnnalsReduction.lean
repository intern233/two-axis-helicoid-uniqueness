import TwoAxisHelicoid.ThinSlabPropIII22
import TwoAxisHelicoid.ThinSlabContactSpin
import TwoAxisHelicoid.CM1ThmIII24OfPropIII11
import TwoAxisHelicoid.CM4ThmII22

/-!
# Original Annals Master Reduction (`OriginalAnnalsReduction`)

Assembles the complete closed original Annals theorem bundle:
* `ThinSlabEmbeddedMinimalDiskEstimate`
* `∀ s : OriginalPositionallyAsymptoticHelicoid, HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid`
* `OriginalPositionalTheoremOneOne`
* `PlacedPositionalJointTheoremOneOne`

directly from the three remaining frontier inputs:
1. `CM1PropIII11` (discharging BOTH `CM1TheoremIII24Statement` via `CM1ThmIII24OfPropIII11` AND
   Input 1 `ThinSlabThmII22Data` via `CM4ThmII22`),
2. `CM1TheoremIII24Statement → ThinSlabPropII13Data` (Input 2, CM IV Prop II.1.3),
3. `ThinSlabPStarData` (Input 3, CM IV Prop I.1.1 / P*-surface).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Master Annals Reduction** from `(CM1PropIII11, CM1TheoremIII24Statement → ThinSlabPropII13Data,
ThinSlabPStarData)` to the full closed original Annals theorem bundle. -/
theorem original_annals_theorems_of_remaining_inputs
    (hPropIII11 : ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
      ∃ (δ c_in : ℝ), 0 < δ ∧ 0 < c_in ∧
        ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
          [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ},
          IsClosedEmbedding Y →
          (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ {U : Set M} {pstar : M} {R : ℝ},
            IsOpen U → 0 < R → pstar ∈ U → Y pstar = 0 →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R) →
            (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R) →
            (∀ q ∈ U, |Y q 2| ≤ δ * R) →
            ¬ Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm)
                  ((chartAt ℂ pstar) pstar)) →
            ∃ (r_in r_out : ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ (1 / 10 : ℝ) * R ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep))) ∧
              (∃ w₀ ∈ almostFlatLogRegion r_in (2 * r_in) (-Real.pi) N,
                JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) pstar (Ψ_g w₀)))
    (hII13_of_III24 : CM1TheoremIII24Statement → ThinSlabPropII13Data)
    (hPStar : ThinSlabPStarData) :
    ThinSlabEmbeddedMinimalDiskEstimate ∧
    (∀ s : OriginalPositionallyAsymptoticHelicoid,
      HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid) ∧
    OriginalPositionalTheoremOneOne ∧
    PlacedPositionalJointTheoremOneOne := by
  have hIII24 : CM1TheoremIII24Statement := cm1_theorem_III_2_4_of_propIII11 hPropIII11
  have hII22 : ThinSlabThmII22Data := thin_slab_thm_II_2_2_data_of_propIII11 hPropIII11
  have hII13 : ThinSlabPropII13Data := hII13_of_III24 hIII24
  have hTS : ThinSlabEmbeddedMinimalDiskEstimate :=
    thin_slab_estimate_of_part3_inputs hII22 hII13 hPStar
  have hSpin := positional_contact_spin_from_thin_slab_estimate hTS
  exact ⟨hTS, positional_end_curvature_from_thin_slab_estimate hTS, hSpin.1, hSpin.2⟩

/-- **Master Annals Reduction** directly from `(CM1PropIII11, ThinSlabPropII13Data, ThinSlabPStarData)`. -/
theorem original_annals_theorems_of_propIII11_II13_pstar
    (hPropIII11 : ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
      ∃ (δ c_in : ℝ), 0 < δ ∧ 0 < c_in ∧
        ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
          [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ},
          IsClosedEmbedding Y →
          (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ {U : Set M} {pstar : M} {R : ℝ},
            IsOpen U → 0 < R → pstar ∈ U → Y pstar = 0 →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R) →
            (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R) →
            (∀ q ∈ U, |Y q 2| ≤ δ * R) →
            ¬ Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm)
                  ((chartAt ℂ pstar) pstar)) →
            ∃ (r_in r_out : ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ (1 / 10 : ℝ) * R ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep))) ∧
              (∃ w₀ ∈ almostFlatLogRegion r_in (2 * r_in) (-Real.pi) N,
                JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) pstar (Ψ_g w₀)))
    (hII13 : ThinSlabPropII13Data)
    (hPStar : ThinSlabPStarData) :
    ThinSlabEmbeddedMinimalDiskEstimate ∧
    (∀ s : OriginalPositionallyAsymptoticHelicoid,
      HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid) ∧
    OriginalPositionalTheoremOneOne ∧
    PlacedPositionalJointTheoremOneOne :=
  original_annals_theorems_of_remaining_inputs hPropIII11 (fun _ => hII13) hPStar

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_annals_theorems_of_remaining_inputs
#print axioms TwoAxisHelicoid.original_annals_theorems_of_propIII11_II13_pstar
