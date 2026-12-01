import TwoAxisHelicoid.CM1Thm03
import TwoAxisHelicoid.CM1ThmIII24
import TwoAxisHelicoid.CM1PropI016Slab

/-!
# CM IV Theorem II.2.2 Assembly (`CM4ThmII22`)

Wires `TwoAxisHelicoid.CM1Thm03` + `TwoAxisHelicoid.CM4ThmII22Reduction` + `TwoAxisHelicoid.CM1ThmIII24` + `TwoAxisHelicoid.CM1PropI016Slab`
to close CM I Theorem 0.3 (`CM1Theorem03Statement`) and Input 1 (`ThinSlabThmII22Data`) directly from:
1. `CM1TheoremIII24Statement` + `hPropIII11` (`thin_slab_thm_II_2_2_data_of_III24_and_propIII11`),
2. `hPropIII11` + `hSlab_exist` (`thin_slab_thm_II_2_2_data_of_inputs`),
3. **`hPropIII11` alone** (`cm1_theorem_0_3_of_propIII11` and `thin_slab_thm_II_2_2_data_of_propIII11`),
   discharging `hSlab_exist` unconditionally via `TwoAxisHelicoid.CM1PropI016Slab.cm1_prop_I016_slab_of_propIII11`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **CM IV Theorem II.2.2 (`ThinSlabThmII22Data`) from `CM1TheoremIII24Statement` and `hPropIII11`.** -/
theorem thin_slab_thm_II_2_2_data_of_III24_and_propIII11
    (hIII24 : CM1TheoremIII24Statement)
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
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep)))) :
    ThinSlabThmII22Data :=
  cm4_thm_II_2_2_of_cm1_thm03 (cm1_theorem_0_3_of_inputs hIII24 hPropIII11)

/-- **CM IV Theorem II.2.2 (`ThinSlabThmII22Data`) directly from `hPropIII11` and `hSlab_exist`**
(assembling `CM1TheoremIII24Statement` via `TwoAxisHelicoid.cm1_theorem_III_2_4_of_inputs`). -/
theorem thin_slab_thm_II_2_2_data_of_inputs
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
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep))))
    (hSlab_exist :
      ∃ (d₁_s d₂_s β_s : ℝ), 8 ≤ d₁_s ∧ 0 < d₂_s ∧ d₂_s ≤ 1 ∧ 0 < β_s ∧
        ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
          [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
          IsClosedEmbedding Y' →
          (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
            IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            (∀ q ∈ frontier U, d₁_s * r₀ ≤ dist (coordinateToEuclidean (Y' q)) (0 : 𝔼)) →
            (∀ q ∈ U, |Y' q 2| ≤ β_s * r₀) →
            ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
              ContinuousOn σ₁ (ball y₀ (3 * r₀)) →
              ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
              (∀ w ∈ ball y₀ (3 * r₀),
                Y' (σ₁ w) = euclideanGraph v₁ w ∧
                Y' (σ₂ w) = euclideanGraph v₂ w ∧
                v₁ w < v₂ w ∧
                ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
                ‖fderiv ℝ v₁ w‖ ≤ d₂_s ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂_s) →
              (∃ w₁ ∈ ball y₀ (3 * r₀),
                dist (coordinateToEuclidean (Y' (σ₁ w₁)))
                  (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
              (∃ w₂ ∈ ball y₀ (3 * r₀),
                dist (coordinateToEuclidean (Y' (σ₂ w₂)))
                  (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
              (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
                JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
              ∀ q ∈ U,
                dist (coordinateToEuclidean (Y' q))
                  (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
                v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
                Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
                let K := connectedComponentIn
                  (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                    ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
                InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
                ∀ p ∈ K, Function.Injective
                  (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm)
                    ((chartAt ℂ p) p))) :
    ThinSlabThmII22Data :=
  thin_slab_thm_II_2_2_data_of_III24_and_propIII11
    (cm1_theorem_III_2_4_of_inputs hPropIII11 hSlab_exist) hPropIII11

/-- **CM I Theorem 0.3 (`CM1Theorem03Statement`) from `CM1PropIII11` alone** (discharging
`hSlab_exist` via `cm1_prop_I016_slab_of_propIII11` and `CM1TheoremIII24Statement` via
`cm1_theorem_III_2_4_of_inputs`). -/
theorem cm1_theorem_0_3_of_propIII11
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
                JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) pstar (Ψ_g w₀))) :
    CM1Theorem03Statement := by
  have hP_base : ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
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
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep))) := by
    intro N hN ω_r ε hω hε
    obtain ⟨δ, c_in, hδ, hc_in, hP⟩ := hPropIII11 N hN ω_r ε hω hε
    refine ⟨δ, c_in, hδ, hc_in, ?_⟩
    intro M _ _ _ _ Y emb reg min U pstar R hU hR hp hYp hD hmaps hfr hslab hvert
    obtain ⟨r_in, r_out, Ψ_g, u_g, h1, h2, _, h4, h5, h6, h7, h8, _⟩ :=
      hP emb reg min hU hR hp hYp hD hmaps hfr hslab hvert
    exact ⟨r_in, r_out, Ψ_g, u_g, h1, h2, h4, h5, h6, h7, h8⟩
  exact cm1_theorem_0_3_of_inputs
    (cm1_theorem_III_2_4_of_inputs hP_base (cm1_prop_I016_slab_of_propIII11 hPropIII11))
    hP_base

/-- **Input 1 (`ThinSlabThmII22Data`, CM IV Theorem II.2.2) from `CM1PropIII11` alone!** -/
theorem thin_slab_thm_II_2_2_data_of_propIII11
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
                JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) pstar (Ψ_g w₀))) :
    ThinSlabThmII22Data :=
  cm4_thm_II_2_2_of_cm1_thm03 (cm1_theorem_0_3_of_propIII11 hPropIII11)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_thm_II_2_2_data_of_III24_and_propIII11
#print axioms TwoAxisHelicoid.thin_slab_thm_II_2_2_data_of_inputs
#print axioms TwoAxisHelicoid.cm1_theorem_0_3_of_propIII11
#print axioms TwoAxisHelicoid.thin_slab_thm_II_2_2_data_of_propIII11
