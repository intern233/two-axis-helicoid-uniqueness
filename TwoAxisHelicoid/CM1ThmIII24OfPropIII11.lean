import TwoAxisHelicoid.CM1ThmIII24
import TwoAxisHelicoid.CM1PropI016Slab

/-!
# Node H2 Single-Input Closure: `CM1PropIII11 → CM1TheoremIII24Statement`

Wires `TwoAxisHelicoid.CM1PropI016Slab.cm1_prop_I016_slab_of_propIII11` directly into
`TwoAxisHelicoid.CM1ThmIII24.cm1_theorem_III_2_4_of_inputs`, discharging `hSlab_exist` and reducing the
entire CM I Theorem III.2.4 (`CM1TheoremIII24Statement`) cleanly to the single non-circular
input `CM1PropIII11`!
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Node H2 (`CM1TheoremIII24Statement`) from `CM1PropIII11` alone** (discharging `hSlab_exist`
via `cm1_prop_I016_slab_of_propIII11` and Radó's theorem). -/
theorem cm1_theorem_III_2_4_of_propIII11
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
    CM1TheoremIII24Statement := by
  refine cm1_theorem_III_2_4_of_inputs ?_ (cm1_prop_I016_slab_of_propIII11 hPropIII11)
  intro N hN ω_r ε hω hε
  obtain ⟨δ, c_in, hδ, hc_in, hP⟩ := hPropIII11 N hN ω_r ε hω hε
  refine ⟨δ, c_in, hδ, hc_in, ?_⟩
  intro M _ _ _ _ Y emb reg min U pstar R hU hR hp hYp hD hmaps hfr hslab hvert
  obtain ⟨r_in, r_out, Ψ_g, u_g, h1, h2, _, h4, h5, h6, h7, h8, _⟩ :=
    hP emb reg min hU hR hp hYp hD hmaps hfr hslab hvert
  exact ⟨r_in, r_out, Ψ_g, u_g, h1, h2, h4, h5, h6, h7, h8⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_theorem_III_2_4_of_propIII11
