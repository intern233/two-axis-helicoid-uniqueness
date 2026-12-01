import TwoAxisHelicoid.CM1PropI016SlabRado
import TwoAxisHelicoid.CM1PropI016SlabLift
import TwoAxisHelicoid.CM1Thm03P7LoopBase

/-!
# Thin-Slab CM I Proposition I.0.16 (`CM1PropI016Slab`)

Proves `cm1_prop_I016_slab_of_propIII11`, discharging the `hSlab_exist` input of Node H2
(`TwoAxisHelicoid.CM1ThmIII24.cm1_theorem_III_2_4_of_inputs`) cleanly from `CM1PropIII11` (with its
connectedness export) and our unconditional Radó separating-graph theorem
(`TwoAxisHelicoid.CM1PropI016SlabRado.cm1_prop_I016_rado_separating_graph`), with ZERO circularity:

* Given a hypothetical vertical point `p* ∈ K_cyl`, translate `Y'` by `Y' p*`, extract a generic
  transverse disk `U_big ⊆ U` of radius `R_big ∈ (491 r₀, 492 r₀)` (`thin_slab_transverse_subball_closed_disk_generic`),
  and invoke `hPropIII11` (`N = 6, ω_r = 10000, ε = 1/10`) to obtain a strictly decreasing
  6-valued `AlmostFlatMultigraph` `(Ψ_g, u_g)` over `(r_in, r_out)` (`r_in < 0.009 r₀`,
  `r_out > 49 r₀`) connected to `p*` inside `U_big ∩ B_{4 r_in}(p*)`.
* On `ball w_c R_open` (`w_c = z₀ + 16 r₀ · u_in`, `R_d = 15.9 r₀`, `R_open = 15.95 r₀`), extract
  two consecutive smooth minimal graphs `S₂ < S₁` of `Σ_g` via `cm1SectorLog θ_c (w - z₀)`.
* Apply `cm1_prop_I016_rado_separating_graph` to produce a smooth minimal graph `v_Q` on
  `ball w_c R_d` avoiding ALL of `Y' '' M'` with `S₂ < v_Q < S₁` on `ball w_c R_d`.
* Connect `p* → Ψ_g w₀ → Ψ_g (Lᵢ z_start)` over `ball y₀ (3 r₀)` (`cm1_slab_between_of_joined`)
  to get `v₁(z_start) < S₂(z_start) < v_Q(z_start) < S₁(z_start) < v₂(z_start)`.
* Three 1D IVTs along `[z_start, w₁_conn]`, `[z_start, w₂_conn]`, and the connecting path
  `γ_conn ⊂ B_{3 r₀}(0)` force `Y' (γ_conn t*) = euclideanGraph v_Q (π (Y' (γ_conn t*)))`,
  contradicting global avoidance of `v_Q`!
* Combining pointwise non-verticality on `K_cyl` with `cm1_slab_nonvertical_implies_inj` yields both
  `InjOn (π ∘ Y') K` and pointwise non-verticality on `K`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. 1D IVT contradiction from a global-avoid separating graph `v_Q` -/

private lemma cm1_slab_ivt_contradiction
    {M' : Type*} [TopologicalSpace M']
    {Y' : M' → Fin 3 → ℝ} (hY'_cont : Continuous Y')
    {r₀ : ℝ} (_hr₀ : 0 < r₀) {y₀ w_c : ℂ} {R_d : ℝ}
    {σ₁ σ₂ : ℂ → M'} {v₁ v₂ v_Q : ℂ → ℝ}
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
      ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w)
    (hvQ_cont : ContinuousOn v_Q (ball w_c R_d))
    (hvQ_avoid : ∀ w ∈ ball w_c R_d, ∀ m : M', Y' m ≠ euclideanGraph v_Q w)
    (hball3_sub : closedBall (0 : ℂ) (3 * r₀) ⊆ ball w_c R_d)
    {z_start : ℂ} (hzs_y₀ : z_start ∈ ball y₀ (3 * r₀)) (hzs_wc : z_start ∈ ball w_c R_d)
    (hzs_lo : v₁ z_start < v_Q z_start) (hzs_hi : v_Q z_start < v₂ z_start)
    {p₁ p₂ : M'} (hp₁ : p₁ ∈ σ₁ '' ball y₀ (3 * r₀)) (hp₂ : p₂ ∈ σ₂ '' ball y₀ (3 * r₀))
    (hjoin : JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) :
    False := by
  obtain ⟨w₁, hw₁_b, rfl⟩ := hp₁
  obtain ⟨w₂, hw₂_b, rfl⟩ := hp₂
  obtain ⟨γ, hγ_mem⟩ := hjoin
  have hπ_in_ball3 : ∀ t : unitInterval, spatialGraphProjection 0 1 (Y' (γ t)) ∈ ball w_c R_d := fun t => by
    have hnorm : ‖coordinateToEuclidean (Y' (γ t))‖ < 3 * r₀ := by
      simpa [mem_ball_zero_iff] using hγ_mem t
    have hle := horizontal_complex_projection_norm_le (Y' (γ t))
    exact hball3_sub (by rw [mem_closedBall_zero_iff]; linarith only [hle, hnorm])
  have hπ_σ₁ : ∀ w ∈ ball y₀ (3 * r₀), spatialGraphProjection 0 1 (Y' (σ₁ w)) = w := fun w hw => by
    rw [(hσ_spec w hw).1]; apply Complex.ext <;>
      simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
  have hπ_σ₂ : ∀ w ∈ ball y₀ (3 * r₀), spatialGraphProjection 0 1 (Y' (σ₂ w)) = w := fun w hw => by
    rw [(hσ_spec w hw).2.1]; apply Complex.ext <;>
      simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
  have hw₁_wc : w₁ ∈ ball w_c R_d := by
    have := hπ_in_ball3 0; rw [γ.source, hπ_σ₁ w₁ hw₁_b] at this; exact this
  have hw₂_wc : w₂ ∈ ball w_c R_d := by
    have := hπ_in_ball3 1; rw [γ.target, hπ_σ₂ w₂ hw₂_b] at this; exact this
  -- 1. Along segment `[z_start, w₁]`: `v₁ w₁ < v_Q w₁`
  have hv₁_lt_w₁ : v₁ w₁ < v_Q w₁ := by
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z_start + (s : ℂ) * w₁
    have hseg_cont : Continuous seg :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hseg_y₀ : MapsTo seg (Icc 0 1) (ball y₀ (3 * r₀)) := fun s hs => by
      have heq : seg s = (1 - s) • z_start + s • w₁ := by simp [seg, Complex.real_smul]
      rw [heq]; exact (convex_ball y₀ (3 * r₀)) hzs_y₀ hw₁_b (by linarith only [hs.2]) hs.1 (by ring)
    have hseg_wc : MapsTo seg (Icc 0 1) (ball w_c R_d) := fun s hs => by
      have heq : seg s = (1 - s) • z_start + s • w₁ := by simp [seg, Complex.real_smul]
      rw [heq]; exact (convex_ball w_c R_d) hzs_wc hw₁_wc (by linarith only [hs.2]) hs.1 (by ring)
    have hv₁_cont : ContinuousOn v₁ (ball y₀ (3 * r₀)) :=
      fun w hw => (hσ_spec w hw).2.2.1.continuousAt.continuousWithinAt
    have hf_cont : ContinuousOn (fun s => v_Q (seg s) - v₁ (seg s)) (Icc 0 1) :=
      (hvQ_cont.comp hseg_cont.continuousOn hseg_wc).sub (hv₁_cont.comp hseg_cont.continuousOn hseg_y₀)
    by_contra hle; push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc ((fun s => v_Q (seg s) - v₁ (seg s)) 1)
        ((fun s => v_Q (seg s) - v₁ (seg s)) 0) := by
      dsimp only
      have hseg0 : seg 0 = z_start := by simp [seg]
      have hseg1 : seg 1 = w₁ := by simp [seg]
      rw [hseg0, hseg1]; exact ⟨by linarith only [hle], by linarith only [hzs_lo]⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hf_cont h0_mem
    have hveq : v₁ (seg s) = v_Q (seg s) := by linarith only [hs0]
    apply hvQ_avoid (seg s) (hseg_wc hs) (σ₁ (seg s))
    rw [(hσ_spec (seg s) (hseg_y₀ hs)).1]
    ext i; fin_cases i <;> simp [euclideanGraph, hveq]
  -- 2. Along segment `[z_start, w₂]`: `v_Q w₂ < v₂ w₂`
  have hvQ_lt_w₂ : v_Q w₂ < v₂ w₂ := by
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z_start + (s : ℂ) * w₂
    have hseg_cont : Continuous seg :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hseg_y₀ : MapsTo seg (Icc 0 1) (ball y₀ (3 * r₀)) := fun s hs => by
      have heq : seg s = (1 - s) • z_start + s • w₂ := by simp [seg, Complex.real_smul]
      rw [heq]; exact (convex_ball y₀ (3 * r₀)) hzs_y₀ hw₂_b (by linarith only [hs.2]) hs.1 (by ring)
    have hseg_wc : MapsTo seg (Icc 0 1) (ball w_c R_d) := fun s hs => by
      have heq : seg s = (1 - s) • z_start + s • w₂ := by simp [seg, Complex.real_smul]
      rw [heq]; exact (convex_ball w_c R_d) hzs_wc hw₂_wc (by linarith only [hs.2]) hs.1 (by ring)
    have hv₂_cont : ContinuousOn v₂ (ball y₀ (3 * r₀)) :=
      fun w hw => (hσ_spec w hw).2.2.2.continuousAt.continuousWithinAt
    have hf_cont : ContinuousOn (fun s => v₂ (seg s) - v_Q (seg s)) (Icc 0 1) :=
      (hv₂_cont.comp hseg_cont.continuousOn hseg_y₀).sub (hvQ_cont.comp hseg_cont.continuousOn hseg_wc)
    by_contra hle; push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc ((fun s => v₂ (seg s) - v_Q (seg s)) 1)
        ((fun s => v₂ (seg s) - v_Q (seg s)) 0) := by
      dsimp only
      have hseg0 : seg 0 = z_start := by simp [seg]
      have hseg1 : seg 1 = w₂ := by simp [seg]
      rw [hseg0, hseg1]; exact ⟨by linarith only [hle], by linarith only [hzs_hi]⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hf_cont h0_mem
    have hveq : v₂ (seg s) = v_Q (seg s) := by linarith only [hs0]
    apply hvQ_avoid (seg s) (hseg_wc hs) (σ₂ (seg s))
    rw [(hσ_spec (seg s) (hseg_y₀ hs)).2.1]
    ext i; fin_cases i <;> simp [euclideanGraph, hveq]
  -- 3. Along `γ : Path (σ₁ w₁) (σ₂ w₂)` inside `B_{3 r₀}(0)`: IVT hits `euclideanGraph v_Q`!
  let f : ℝ → ℝ := fun t =>
    Y' (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)) 2 -
      v_Q (spatialGraphProjection 0 1 (Y' (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t))))
  have hγ_proj_cont : Continuous (fun t : ℝ => γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
    γ.continuous.comp continuous_projIcc
  have hπ_proj_cont : Continuous (fun t : ℝ => spatialGraphProjection 0 1 (Y' (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)))) :=
    (spatialGraphProjection 0 1).continuous.comp (hY'_cont.comp hγ_proj_cont)
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    ((continuous_apply 2).comp (hY'_cont.comp hγ_proj_cont)).continuousOn.sub
      (hvQ_cont.comp hπ_proj_cont.continuousOn fun t _ => hπ_in_ball3 (Set.projIcc (0 : ℝ) 1 zero_le_one t))
  have hf0 : f 0 < 0 := by
    have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by
      ext; simp [Set.projIcc_left]
    have h2 : Y' (σ₁ w₁) 2 = v₁ w₁ := by rw [(hσ_spec w₁ hw₁_b).1]; rfl
    dsimp only [f]; rw [hproj0, γ.source, hπ_σ₁ w₁ hw₁_b, h2]; linarith only [hv₁_lt_w₁]
  have hf1 : 0 < f 1 := by
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by
      ext; simp [Set.projIcc_right]
    have h2 : Y' (σ₂ w₂) 2 = v₂ w₂ := by rw [(hσ_spec w₂ hw₂_b).2.1]; rfl
    dsimp only [f]; rw [hproj1, γ.target, hπ_σ₂ w₂ hw₂_b, h2]; linarith only [hvQ_lt_w₂]
  obtain ⟨t, _, ht0⟩ := intermediate_value_Icc zero_le_one hf_cont ⟨hf0.le, hf1.le⟩
  let u_t : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
  apply hvQ_avoid (spatialGraphProjection 0 1 (Y' (γ u_t))) (hπ_in_ball3 u_t) (γ u_t)
  have h2eq : Y' (γ u_t) 2 = v_Q (spatialGraphProjection 0 1 (Y' (γ u_t))) := by
    have : f t = 0 := ht0; dsimp only [f] at this; linarith only [this]
  ext i; fin_cases i
  · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
  · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
  · exact h2eq

/-! ## 2. Master thin-slab Proposition I.0.16 from `CM1PropIII11` + Radó -/

/-- **Thin-slab CM I Proposition I.0.16 (`hSlab_exist` for `CM1ThmIII24`):**
discharges the exact `hSlab_exist` hypothesis of `TwoAxisHelicoid.CM1ThmIII24.cm1_theorem_III_2_4_of_inputs`
from `CM1PropIII11` (including its locked connectedness export) via our unconditional Radó
separating-graph theorem (`CM1PropI016SlabRado`), with zero circularity. -/
theorem cm1_prop_I016_slab_of_propIII11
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
    ∃ (d₁_s d₂_s β_s : ℝ), 8 ≤ d₁_s ∧ 0 < d₂_s ∧ d₂_s ≤ 1 ∧ 0 < β_s ∧
      ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
        [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
        IsClosedEmbedding Y' →
        (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
          IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
          (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
          (∀ q ∈ frontier U, d₁_s * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
          (∀ q ∈ U, |Y' q 2| ≤ β_s * r₀) →
          ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
            ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
            (∀ w ∈ ball y₀ (3 * r₀),
              Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
              v₁ w < v₂ w ∧
              ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
              ‖fderiv ℝ v₁ w‖ ≤ d₂_s ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂_s) →
            (∃ w₁ ∈ ball y₀ (3 * r₀),
              dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
            (∃ w₂ ∈ ball y₀ (3 * r₀),
              dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
            (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
              JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
            ∀ q ∈ U,
              dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
              v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
              Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
              let K := connectedComponentIn
                (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                  ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
              InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
              ∀ p ∈ K, Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) := by
  obtain ⟨δ_P, c_in, hδ_P_pos, hc_in_pos, hP11⟩ :=
    hPropIII11 6 (by norm_num) 10000 (1 / 10) (by norm_num) (by norm_num)
  let β_s : ℝ := min (1 / 100 : ℝ) (200 * δ_P)
  have hβ_pos : 0 < β_s := lt_min (by norm_num) (by positivity)
  have hβ_le_100 : β_s ≤ 1 / 100 := min_le_left _ _
  have hβ_le_δ : β_s ≤ 200 * δ_P := min_le_right _ _
  refine ⟨500, 1 / 100, β_s, by norm_num, by norm_num, by norm_num, hβ_pos, ?_⟩
  intro M' _ _ _ _ Y' embedded regular minimal U r₀ y₀ hU_open hr₀ hy₀ hU_disk hU_fr hU_slab
    σ₁ σ₂ v₁ v₂ hσ₁_cont hσ₂_cont hσ_spec _ _ hjoin_conn q hqU hq_ball hq_lo hq_hi
  obtain ⟨p₁, hp₁, p₂, hp₂, hjoin⟩ := hjoin_conn
  have : SecondCountableTopology M' := embedded.isEmbedding.secondCountableTopology
  obtain ⟨D_U, hD_U⟩ := hU_disk
  have hU_comp : IsCompact (closure U) := by
    have himg : range (Subtype.val ∘ D_U) = closure U := by
      ext m; constructor
      · rintro ⟨z, rfl⟩; exact (D_U z).2
      · intro hm; exact ⟨D_U.symm ⟨m, hm⟩, by simp⟩
    rw [← himg]
    exact isCompact_range (continuous_subtype_val.comp D_U.continuous)
  let S_cyl : Set M' := {p ∈ U | ‖spatialGraphProjection 0 1 (Y' p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
    v₁ (spatialGraphProjection 0 1 (Y' p)) < Y' p 2 ∧
    Y' p 2 < v₂ (spatialGraphProjection 0 1 (Y' p))}
  -- Step 1: Every point `pstar ∈ connectedComponentIn S_cyl q` is non-vertical!
  have hnonvert : ∀ pstar ∈ connectedComponentIn S_cyl q,
      Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)) := by
    intro pstar hp_Kcyl
    by_contra hvert
    have hpS : pstar ∈ S_cyl := connectedComponentIn_subset S_cyl q hp_Kcyl
    have hpU : pstar ∈ U := hpS.1
    set z₀ : ℂ := spatialGraphProjection 0 1 (Y' pstar)
    have hz₀_near : ‖z₀ - y₀‖ < (3 / 2 : ℝ) * r₀ := hpS.2.1
    have hp_lo : v₁ z₀ < Y' pstar 2 := hpS.2.2.1
    have hp_hi : Y' pstar 2 < v₂ z₀ := hpS.2.2.2
    have hz₀_lo : (7 / 2 : ℝ) * r₀ < ‖z₀‖ := by
      have htri := norm_add_le (z₀ - y₀) (-z₀)
      have heq : z₀ - y₀ + -z₀ = -y₀ := by ring
      rw [heq, norm_neg, norm_neg, hy₀] at htri; linarith only [htri, hz₀_near]
    have hz₀_hi : ‖z₀‖ < (13 / 2 : ℝ) * r₀ := by
      have htri := norm_add_le (z₀ - y₀) y₀; rw [sub_add_cancel, hy₀] at htri
      linarith only [htri, hz₀_near]
    have hz₀_pos : 0 < ‖z₀‖ := lt_trans (by positivity) hz₀_lo
    have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
    have hp_ht : |Y' pstar 2| ≤ (1 / 100 : ℝ) * r₀ :=
      (hU_slab pstar hpU).trans (mul_le_mul_of_nonneg_right hβ_le_100 hr₀.le)
    have hp_norm_lt7 : ‖coordinateToEuclidean (Y' pstar)‖ < 7 * r₀ := by
      have h1 := physical_norm_le_radius_add_height (Y' pstar)
      have hrad : catenoidSpatialRadius (Y' pstar) = ‖z₀‖ := rfl
      rw [hrad] at h1; linarith only [h1, hz₀_hi, hp_ht, hr₀]
    -- Translate `Y'` to `Y_sh m = Y' m - Y' pstar`
    let Y_sh : M' → Fin 3 → ℝ := fun m => Y' m - Y' pstar
    have hYsh_dil : Y_sh = fun m => (1 : ℝ) • (Y' m - Y' pstar) := by funext m; simp [Y_sh]
    have hYsh_emb : IsClosedEmbedding Y_sh := (Homeomorph.subRight (Y' pstar)).isClosedEmbedding.comp embedded
    have hYsh_reg : ∀ m, RegularImmersionChart Y_sh (chartAt ℂ m) := fun m => by
      rw [hYsh_dil]; exact regular_chart_positive_dilation (regular m) zero_lt_one (Y' pstar)
    have hYsh_min : ∀ m, coordinateMeanCurvature (Y_sh ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m) = 0 := fun m => by
      have hcomp : Y_sh ∘ (chartAt ℂ m).symm = fun w => (1 : ℝ) • ((Y' ∘ (chartAt ℂ m).symm) w - Y' pstar) := by
        funext w; simp [Y_sh]
      rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero (Y' pstar) (minimal m)
    have hYsh_p0 : Y_sh pstar = 0 := sub_self _
    have hvert_sh : ¬ Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y_sh) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)) := by
      have hfun : (spatialGraphProjection 0 1 ∘ Y_sh) ∘ (chartAt ℂ pstar).symm =
          fun w => ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ pstar).symm) w - z₀ := by
        funext w; change spatialGraphProjection 0 1 (Y' ((chartAt ℂ pstar).symm w) - Y' pstar) = _
        rw [map_sub]; rfl
      rwa [hfun, fderiv_sub_const]
    -- Extract generic transverse sub-disk `U_big ⊆ U` of radius `R_big ∈ (491 r₀, 492 r₀)`
    have hfr_away : ∀ m ∈ frontier U, 492 * r₀ < dist (coordinateToEuclidean (Y_sh m)) 0 := fun m hm => by
      have hfar := hU_fr m hm
      have hdist_eq : dist (coordinateToEuclidean (Y_sh m)) 0 =
          dist (coordinateToEuclidean (Y' m)) (coordinateToEuclidean (Y' pstar)) := by
        rw [dist_zero_right, dist_eq_norm, ← map_sub]
      rw [hdist_eq]
      have htri := dist_triangle (coordinateToEuclidean (Y' m)) (coordinateToEuclidean (Y' pstar)) 0
      rw [dist_zero_right (coordinateToEuclidean (Y' pstar))] at htri
      linarith only [hfar, htri, hp_norm_lt7, hr₀]
    obtain ⟨R_big, hRbig_Ioo, _, hsub_disk⟩ :=
      thin_slab_transverse_subball_closed_disk_generic hYsh_emb.continuous hYsh_reg hYsh_min
        hU_open D_U hD_U (0 : 𝔼) (by positivity : (0 : ℝ) < 491 * r₀) (by linarith only [hr₀]) hfr_away
    have hRbig_pos : 0 < R_big := lt_trans (by positivity) hRbig_Ioo.1
    have hp_in_Rbig : coordinateToEuclidean (Y_sh pstar) ∈ ball (0 : 𝔼) R_big := by
      rw [hYsh_p0, map_zero]; exact mem_ball_self hRbig_pos
    obtain ⟨hUbig_open, hp_Ubig, hUbig_cl_sub, _, hUbig_maps, hUbig_fr, hUbig_disk⟩ :=
      hsub_disk pstar hpU hp_in_Rbig
    let U_big : Set M' := connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y_sh) ⁻¹' ball (0 : 𝔼) R_big) pstar
    have hUbig_sub_U : U_big ⊆ U := fun m hm => (connectedComponentIn_subset _ _ hm).1
    have hUbig_slab : ∀ m ∈ U_big, |Y_sh m 2| ≤ δ_P * R_big := fun m hm => by
      have h1 : |Y' m 2| ≤ β_s * r₀ := hU_slab m (hUbig_sub_U hm)
      have h2 : |Y' pstar 2| ≤ β_s * r₀ := hU_slab pstar hpU
      have htri : |Y' m 2 - Y' pstar 2| ≤ |Y' m 2| + |Y' pstar 2| := abs_sub _ _
      have h3 : 2 * β_s * r₀ ≤ 400 * δ_P * r₀ := by nlinarith only [hβ_le_δ, hr₀]
      have h4 : 400 * δ_P * r₀ ≤ δ_P * R_big := by nlinarith only [hRbig_Ioo.1, hδ_P_pos, hr₀]
      change |Y' m 2 - Y' pstar 2| ≤ δ_P * R_big
      linarith only [htri, h1, h2, h3, h4]
    -- Invoke `hPropIII11` on `(U_big, pstar, R_big)`
    obtain ⟨r_in, r_out, Ψ_g, u_g, hrin_lo, hratio, hrout_lo, hrout_hi, hmg, hΨ_in, _, hmono, w₀, hw₀_mem, hjoin_w0⟩ :=
      hP11 hYsh_emb hYsh_reg hYsh_min hUbig_open hRbig_pos hp_Ubig hYsh_p0 hUbig_disk hUbig_maps
        hUbig_fr hUbig_slab hvert_sh
    have hrin_pos : 0 < r_in := lt_of_lt_of_le (mul_pos hc_in_pos hRbig_pos) hrin_lo
    have hrout_gt40 : 40 * r₀ < r_out := by nlinarith only [hRbig_Ioo.1, hrout_lo, hr₀]
    have hrout_lt89 : r_out < 89 * r₀ := by nlinarith only [hRbig_Ioo.2, hrout_hi, hr₀]
    have hrin_lt : r_in < (1 / 100 : ℝ) * r₀ := by linarith only [hratio, hrout_lt89, hr₀]
    -- Build the inward disk `ball w_c R_open` and two consecutive smooth minimal graphs `S₂ < S₁`
    let u_in : ℂ := -(z₀ / (‖z₀‖ : ℂ))
    have huin_norm : ‖u_in‖ = 1 := by
      dsimp only [u_in]; rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le,
        div_self hz₀_pos.ne']
    let θ_c : ℝ := Complex.arg u_in + 2 * Real.pi
    have hθc_exp : Complex.exp ((θ_c : ℂ) * I) = u_in := by
      have h1 : Complex.exp ((θ_c : ℂ) * I) = Complex.exp ((Complex.arg u_in : ℂ) * I) := by
        dsimp only [θ_c]
        rw [show ((Complex.arg u_in + 2 * Real.pi : ℝ) : ℂ) * I =
            (Complex.arg u_in : ℂ) * I + (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h2 := Complex.norm_mul_exp_arg_mul_I u_in
      rw [huin_norm, Complex.ofReal_one, one_mul] at h2
      exact h1.trans h2
    have huin_mul_eneg : u_in * Complex.exp (-((θ_c : ℂ) * I)) = 1 := by
      rw [← hθc_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hθc_lo : Real.pi < θ_c := by
      have := Complex.neg_pi_lt_arg u_in; dsimp only [θ_c]; linarith only [this, Real.pi_pos]
    have hθc_hi : θ_c ≤ 3 * Real.pi := by
      have := Complex.arg_le_pi u_in; dsimp only [θ_c]; linarith only [this, Real.pi_pos]
    let w_c : ℂ := z₀ + ((16 * r₀ : ℝ) : ℂ) * u_in
    let R_d : ℝ := (159 / 10 : ℝ) * r₀
    let R_open : ℝ := (1595 / 100 : ℝ) * r₀
    have hRd_pos : 0 < R_d := by dsimp [R_d]; positivity
    have hRd_lt : R_d < R_open := by dsimp [R_d, R_open]; linarith only [hr₀]
    have hball_re : ∀ w ∈ ball w_c R_open,
        (5 / 100 : ℝ) * r₀ < ((w - z₀) * Complex.exp (-((θ_c : ℂ) * I))).re := fun w hw => by
      have hsub : (w - z₀) * Complex.exp (-((θ_c : ℂ) * I)) =
          ((16 * r₀ : ℝ) : ℂ) + (w - w_c) * Complex.exp (-((θ_c : ℂ) * I)) := by
        have h1 : w - z₀ = ((16 * r₀ : ℝ) : ℂ) * u_in + (w - w_c) := by dsimp only [w_c]; ring
        rw [h1, add_mul, mul_assoc, huin_mul_eneg, mul_one]
      rw [hsub, add_re, Complex.ofReal_re]
      have hle : |((w - w_c) * Complex.exp (-((θ_c : ℂ) * I))).re| ≤ ‖w - w_c‖ := by
        calc |((w - w_c) * Complex.exp (-((θ_c : ℂ) * I))).re|
            ≤ ‖(w - w_c) * Complex.exp (-((θ_c : ℂ) * I))‖ := Complex.abs_re_le_norm _
          _ = ‖w - w_c‖ := cm1_norm_rot θ_c (w - w_c)
      have hwc : ‖w - w_c‖ < R_open := by simpa [mem_ball, dist_eq_norm] using hw
      dsimp only [R_open] at hwc
      linarith only [(abs_le.mp hle).1, hwc, hr₀]
    have hball_log₁ : ∀ w ∈ ball w_c R_open,
        cm1SectorLog θ_c (w - z₀) ∈ almostFlatLogRegion r_in r_out (-Real.pi) 6 := fun w hw => by
      have hre := hball_re w hw
      have hnorm_lo : (5 / 100 : ℝ) * r₀ < ‖w - z₀‖ := by
        have h1 := Complex.re_le_norm ((w - z₀) * Complex.exp (-((θ_c : ℂ) * I)))
        rw [cm1_norm_rot θ_c (w - z₀)] at h1; linarith only [hre, h1]
      have hnorm_hi : ‖w - z₀‖ < 32 * r₀ := by
        have h1 : w - z₀ = ((16 * r₀ : ℝ) : ℂ) * u_in + (w - w_c) := by dsimp only [w_c]; ring
        have htri := norm_add_le (((16 * r₀ : ℝ) : ℂ) * u_in) (w - w_c)
        rw [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), huin_norm, mul_one] at htri
        have hwc : ‖w - w_c‖ < R_open := by simpa [mem_ball, dist_eq_norm] using hw
        dsimp only [R_open] at hwc; linarith only [htri, hwc, hr₀]
      have harg := cm1_p7_abs_arg_lt_pi_div_two (lt_trans (by positivity) hre)
      refine ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hrin_pos (by linarith only [hrin_lt, hnorm_lo, hr₀]),
        by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hnorm_lo) (by linarith only [hnorm_hi, hrout_gt40, hr₀]),
        by rw [cm1_sectorLog_im]; linarith only [(abs_lt.mp harg).1, hθc_lo, Real.pi_pos],
        by rw [cm1_sectorLog_im]; push_cast; linarith only [(abs_lt.mp harg).2, hθc_hi, Real.pi_pos]⟩
    have hball_log₂ : ∀ w ∈ ball w_c R_open,
        cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) 6 := fun w hw => by
      have h1 := hball_log₁ w hw
      have harg := cm1_p7_abs_arg_lt_pi_div_two (lt_trans (by positivity) (hball_re w hw))
      refine ⟨by simpa [logarithmicGraphStep] using h1.1,
        by simpa [logarithmicGraphStep] using h1.2.1,
        by simp [logarithmicGraphStep, cm1_sectorLog_im]; linarith only [(abs_lt.mp harg).1, hθc_lo, Real.pi_pos],
        by simp [logarithmicGraphStep, cm1_sectorLog_im]; linarith only [(abs_lt.mp harg).2, hθc_hi, Real.pi_pos]⟩
    let S₁ : ℂ → ℝ := fun w => u_g (cm1SectorLog θ_c (w - z₀)) + Y' pstar 2
    let S₂ : ℂ → ℝ := fun w => u_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) + Y' pstar 2
    have hS₁_sm : ContDiffOn ℝ ∞ S₁ (ball w_c R_open) := fun w hw => by
      have hL : ContDiffAt ℝ ∞ (fun z => cm1SectorLog θ_c (z - z₀)) w :=
        (cm1_sectorLog_contDiffAt (lt_trans (by positivity) (hball_re w hw))).comp w
          (contDiffAt_id.sub contDiffAt_const)
      exact ((hmg.smooth _ (hball_log₁ w hw)).comp w hL).add contDiffAt_const |>.contDiffWithinAt
    have hS₂_sm : ContDiffOn ℝ ∞ S₂ (ball w_c R_open) := fun w hw => by
      have hL : ContDiffAt ℝ ∞ (fun z => cm1SectorLog θ_c (z - z₀) + logarithmicGraphStep) w :=
        ((cm1_sectorLog_contDiffAt (lt_trans (by positivity) (hball_re w hw))).comp w
          (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
      exact ((hmg.smooth _ (hball_log₂ w hw)).comp w hL).add contDiffAt_const |>.contDiffWithinAt
    have hS_min_core : ∀ (shift : ℂ) (hsh_exp : Complex.exp shift = 1)
        (hmem : ∀ w ∈ ball w_c R_open, cm1SectorLog θ_c (w - z₀) + shift ∈ almostFlatLogRegion r_in r_out (-Real.pi) 6),
        ∀ w ∈ ball w_c R_open,
          MinimalGraphEquation (fun z => u_g (cm1SectorLog θ_c (z - z₀) + shift) + Y' pstar 2) w := by
      intro shift hsh_exp hmem w hw
      let f_L : ℂ → ℂ := fun z => cm1SectorLog θ_c (z - z₀) + shift
      have hL_sm : ContDiffAt ℝ ∞ f_L w :=
        ((cm1_sectorLog_contDiffAt (lt_trans (by positivity) (hball_re w hw))).comp w
          (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
      have hS_at : ContDiffAt ℝ ∞ (fun z => u_g (f_L z) + Y' pstar 2) w :=
        ((hmg.smooth _ (hmem w hw)).comp w hL_sm).add contDiffAt_const
      have hgerm : euclideanGraph (fun z => u_g (f_L z) + Y' pstar 2) =ᶠ[𝓝 w]
          (fun ζ => (1 : ℝ) • (logarithmicGraph u_g ζ - (-Y' pstar))) ∘ f_L := by
        filter_upwards [isOpen_ball.mem_nhds hw] with z hz
        have hexp : Complex.exp (f_L z) = z - z₀ := by
          dsimp only [f_L]
          rw [Complex.exp_add, hsh_exp, mul_one, cm1_sectorLog_exp (lt_trans (by positivity) (hball_re z hz))]
        ext j; fin_cases j
        · change euclideanGraph (fun z => u_g (f_L z) + Y' pstar 2) z 0 =
            ((1 : ℝ) • (logarithmicGraph u_g (f_L z) - (-Y' pstar))) 0
          simp only [Pi.smul_apply, one_smul, sub_neg_eq_add, Pi.add_apply,
            euclideanGraph, logarithmicGraph, Matrix.cons_val_zero, hexp, sub_re]
          have hre : z₀.re = Y' pstar 0 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          linarith only [hre]
        · change euclideanGraph (fun z => u_g (f_L z) + Y' pstar 2) z 1 =
            ((1 : ℝ) • (logarithmicGraph u_g (f_L z) - (-Y' pstar))) 1
          simp only [Pi.smul_apply, one_smul, sub_neg_eq_add, Pi.add_apply,
            euclideanGraph, logarithmicGraph, Matrix.cons_val_one, Matrix.cons_val_zero, hexp, sub_im]
          have him : z₀.im = Y' pstar 1 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          linarith only [him]
        · change euclideanGraph (fun z => u_g (f_L z) + Y' pstar 2) z 2 =
            ((1 : ℝ) • (logarithmicGraph u_g (f_L z) - (-Y' pstar))) 2
          simp only [Pi.smul_apply, one_smul, sub_neg_eq_add, Pi.add_apply,
            euclideanGraph, logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hlog_min : coordinateMeanCurvature (fun ζ => (1 : ℝ) • (logarithmicGraph u_g ζ - (-Y' pstar))) (f_L w) = 0 :=
        coordinate_minimal_dilation_translation one_ne_zero (-Y' pstar) (hmg.minimal _ (hmem w hw))
      have hlog_sm : ContDiffAt ℝ 2 (fun ζ => (1 : ℝ) • (logarithmicGraph u_g ζ - (-Y' pstar))) (f_L w) :=
        (((logarithmicGraph_contDiffAt (hmg.smooth _ (hmem w hw))).sub contDiffAt_const).const_smul (1 : ℝ)).of_le (by norm_num)
      have hre := minimal_surface_reparametrization hlog_sm (hL_sm.of_le (by norm_num)) hlog_min
      exact (euclideanGraph_zero_mean_curvature_iff (hS_at.of_le (by norm_num))).mp
        (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
    have hS₁_min : ∀ w ∈ ball w_c R_open, MinimalGraphEquation S₁ w := fun w hw => by
      simpa only [add_zero] using hS_min_core 0 Complex.exp_zero (fun z hz => by simpa using hball_log₁ z hz) w hw
    have hS₂_min : ∀ w ∈ ball w_c R_open, MinimalGraphEquation S₂ w :=
      hS_min_core logarithmicGraphStep (by simp [logarithmicGraphStep]) hball_log₂
    have hS₁_on : ∀ w ∈ ball w_c R_open, ∃ m : M', Y' m = euclideanGraph S₁ w := fun w hw => by
      refine ⟨Ψ_g (cm1SectorLog θ_c (w - z₀)), ?_⟩
      have hgr := hmg.graph _ (hball_log₁ w hw)
      have hexp : Complex.exp (cm1SectorLog θ_c (w - z₀)) = w - z₀ :=
        cm1_sectorLog_exp (lt_trans (by positivity) (hball_re w hw))
      have hYeq : Y' (Ψ_g (cm1SectorLog θ_c (w - z₀))) =
          logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀)) + Y' pstar := by
        have h1 : Y' (Ψ_g (cm1SectorLog θ_c (w - z₀))) - Y' pstar =
            logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀)) := hgr
        ext j; have := congrFun h1 j; simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith only [this]
      rw [hYeq]; ext j; fin_cases j
      · change (logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀)) + Y' pstar) 0 =
          euclideanGraph S₁ w 0
        simp only [Pi.add_apply, euclideanGraph, logarithmicGraph, Matrix.cons_val_zero, hexp, sub_re]
        have hre : z₀.re = Y' pstar 0 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        linarith only [hre]
      · change (logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀)) + Y' pstar) 1 =
          euclideanGraph S₁ w 1
        simp only [Pi.add_apply, euclideanGraph, logarithmicGraph, Matrix.cons_val_one,
          Matrix.cons_val_zero, hexp, sub_im]
        have him : z₀.im = Y' pstar 1 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        linarith only [him]
      · change (logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀)) + Y' pstar) 2 =
          euclideanGraph S₁ w 2
        simp only [Pi.add_apply, euclideanGraph, logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, S₁]
    have hS₂_on : ∀ w ∈ ball w_c R_open, ∃ m : M', Y' m = euclideanGraph S₂ w := fun w hw => by
      refine ⟨Ψ_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep), ?_⟩
      have hgr := hmg.graph _ (hball_log₂ w hw)
      have hexp : Complex.exp (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) = w - z₀ := by
        rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep],
          mul_one, cm1_sectorLog_exp (lt_trans (by positivity) (hball_re w hw))]
      have hYeq : Y' (Ψ_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep)) =
          logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) + Y' pstar := by
        have h1 : Y' (Ψ_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep)) - Y' pstar =
            logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) := hgr
        ext j; have := congrFun h1 j; simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith only [this]
      rw [hYeq]; ext j; fin_cases j
      · change (logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) + Y' pstar) 0 =
          euclideanGraph S₂ w 0
        simp only [Pi.add_apply, euclideanGraph, logarithmicGraph, Matrix.cons_val_zero, hexp, sub_re]
        have hre : z₀.re = Y' pstar 0 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        linarith only [hre]
      · change (logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) + Y' pstar) 1 =
          euclideanGraph S₂ w 1
        simp only [Pi.add_apply, euclideanGraph, logarithmicGraph, Matrix.cons_val_one,
          Matrix.cons_val_zero, hexp, sub_im]
        have him : z₀.im = Y' pstar 1 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        linarith only [him]
      · change (logarithmicGraph u_g (cm1SectorLog θ_c (w - z₀) + logarithmicGraphStep) + Y' pstar) 2 =
          euclideanGraph S₂ w 2
        simp only [Pi.add_apply, euclideanGraph, logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, S₂]
    -- Apply Radó separating minimal graph (handling both chiralities `S₂ < S₁` and `S₁ < S₂`)!
    obtain ⟨v_Q, hvQ_cont_cb, hvQ_btw, hvQ_avoid⟩ :
        ∃ v_Q : ℂ → ℝ,
          ContinuousOn v_Q (closedBall w_c R_d) ∧
          (∀ w ∈ ball w_c R_d, min (S₁ w) (S₂ w) < v_Q w ∧ v_Q w < max (S₁ w) (S₂ w)) ∧
          (∀ w ∈ ball w_c R_d, ∀ m : M', Y' m ≠ euclideanGraph v_Q w) := by
      rcases hmono with hdec | hinc
      · have hS_lt : ∀ w ∈ closedBall w_c R_d, S₂ w < S₁ w := fun w hw => by
          have hw_op : w ∈ ball w_c R_open := closedBall_subset_ball hRd_lt hw
          have hlt := hdec _ (hball_log₁ w hw_op) (hball_log₂ w hw_op)
          dsimp only [S₁, S₂]; linarith only [hlt]
        obtain ⟨v_Q, hc, _, hbtw, hav⟩ := cm1_prop_I016_rado_separating_graph embedded regular minimal w_c
          hRd_pos hRd_lt hS₂_sm hS₁_sm hS₂_min hS₁_min hS_lt hS₂_on
        refine ⟨v_Q, hc, fun w hw => ?_, hav⟩
        have hb := hbtw w hw
        exact ⟨(min_le_right _ _).trans_lt hb.1, hb.2.trans_le (le_max_left _ _)⟩
      · have hS_lt : ∀ w ∈ closedBall w_c R_d, S₁ w < S₂ w := fun w hw => by
          have hw_op : w ∈ ball w_c R_open := closedBall_subset_ball hRd_lt hw
          have hlt := hinc _ (hball_log₁ w hw_op) (hball_log₂ w hw_op)
          dsimp only [S₁, S₂]; linarith only [hlt]
        obtain ⟨v_Q, hc, _, hbtw, hav⟩ := cm1_prop_I016_rado_separating_graph embedded regular minimal w_c
          hRd_pos hRd_lt hS₁_sm hS₂_sm hS₁_min hS₂_min hS_lt hS₁_on
        refine ⟨v_Q, hc, fun w hw => ?_, hav⟩
        have hb := hbtw w hw
        exact ⟨(min_le_left _ _).trans_lt hb.1, hb.2.trans_le (le_max_right _ _)⟩
    -- Check `z_start` and `closedBall 0 (3 * r₀) ⊆ ball w_c R_d`
    let z_start : ℂ := z₀ + ((2 / 10 : ℝ) * r₀ : ℝ) • u_in
    have hzs_wc : z_start ∈ ball w_c R_d := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : z_start - w_c = (((2 / 10 : ℝ) * r₀ - 16 * r₀ : ℝ) : ℂ) * u_in := by
        dsimp only [z_start, w_c]; rw [Complex.real_smul]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, huin_norm, mul_one,
        Real.norm_of_nonpos (by linarith only [hr₀])]
      dsimp only [R_d]; linarith only [hr₀]
    have hzs_y₀ : z_start ∈ ball y₀ (3 * r₀) := by
      rw [mem_ball, dist_eq_norm]
      have htri := norm_add_le (z_start - z₀) (z₀ - y₀)
      rw [sub_add_sub_cancel] at htri
      have h1 : ‖z_start - z₀‖ = (2 / 10 : ℝ) * r₀ := by
        dsimp only [z_start]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), huin_norm, mul_one]
      linarith only [htri, h1, hz₀_near, hr₀]
    have hball3_sub : closedBall (0 : ℂ) (3 * r₀) ⊆ ball w_c R_d := fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball, dist_eq_norm]
      have hwc_norm : ‖w_c‖ < (25 / 2 : ℝ) * r₀ := by
        have hwc_eq : w_c = (((‖z₀‖ - 16 * r₀) / ‖z₀‖ : ℝ) : ℂ) * z₀ := by
          dsimp only [w_c, u_in]
          have hne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
          push_cast; field_simp [hne]; ring
        rw [hwc_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz₀_pos,
          abs_of_neg (by linarith only [hz₀_hi, hr₀]), div_mul_cancel₀ _ hz₀_pos.ne']
        linarith only [hz₀_lo, hr₀]
      have htri := norm_sub_le w w_c
      dsimp only [R_d]; linarith only [htri, hw, hwc_norm, hr₀]
    -- Connect `pstar → Ψ_g w₀ → Ψ_g (Lᵢ z_start)` inside `{m | π (Y' m) ∈ ball y₀ (3 * r₀)}`
    have hjoin_to_sheet : ∀ (ζ_end : ℂ),
        ζ_end ∈ almostFlatLogRegion r_in r_out (-Real.pi) 6 →
        ζ_end.re = Real.log ((2 / 10 : ℝ) * r₀) →
        v₁ (spatialGraphProjection 0 1 (Y' (Ψ_g ζ_end))) < Y' (Ψ_g ζ_end) 2 ∧
        Y' (Ψ_g ζ_end) 2 < v₂ (spatialGraphProjection 0 1 (Y' (Ψ_g ζ_end))) := by
      intro ζ_end hζ_mem hζ_re
      have hjoin1 : JoinedIn {m : M' | spatialGraphProjection 0 1 (Y' m) ∈ ball y₀ (3 * r₀)} pstar (Ψ_g w₀) :=
        hjoin_w0.mono fun m hm => by
          have hball : ‖coordinateToEuclidean (Y_sh m)‖ < 4 * r_in := by
            simpa [mem_ball_zero_iff] using hm.2
          have hproj : ‖spatialGraphProjection 0 1 (Y' m) - z₀‖ < 4 * r_in := by
            have hle := horizontal_complex_projection_norm_le (Y_sh m)
            have heq : spatialGraphProjection 0 1 (Y_sh m) = spatialGraphProjection 0 1 (Y' m) - z₀ := by
              change spatialGraphProjection 0 1 (Y' m - Y' pstar) = _; rw [map_sub]
            rw [heq] at hle; linarith only [hle, hball]
          show spatialGraphProjection 0 1 (Y' m) ∈ ball y₀ (3 * r₀)
          rw [mem_ball, dist_eq_norm]
          have htri := norm_add_le (spatialGraphProjection 0 1 (Y' m) - z₀) (z₀ - y₀)
          rw [sub_add_sub_cancel] at htri
          linarith only [htri, hproj, hrin_lt, hz₀_near, hr₀]
      -- Straight-line segment in `almostFlatLogRegion r_in r_out (-π) 6` from `w₀` to `ζ_end`
      let seg : unitInterval → ℂ := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * w₀ + ((t : ℝ) : ℂ) * ζ_end
      have hw₀_in_full : w₀ ∈ almostFlatLogRegion r_in r_out (-Real.pi) 6 :=
        ⟨hw₀_mem.1, hw₀_mem.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hrin_lt, hrout_gt40, hr₀])),
          hw₀_mem.2.2.1, hw₀_mem.2.2.2⟩
      have hseg_in : ∀ t : unitInterval, seg t ∈ almostFlatLogRegion r_in r_out (-Real.pi) 6 := fun t => by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hre : (seg t).re = (1 - (t : ℝ)) * w₀.re + (t : ℝ) * ζ_end.re := by simp [seg]
        have him : (seg t).im = (1 - (t : ℝ)) * w₀.im + (t : ℝ) * ζ_end.im := by simp [seg]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hre]
          have hm := lt_min hw₀_in_full.1 hζ_mem.1
          nlinarith only [hm, min_le_left w₀.re ζ_end.re, min_le_right w₀.re ζ_end.re, ht0, ht1]
        · rw [hre]
          have hm := max_lt hw₀_in_full.2.1 hζ_mem.2.1
          nlinarith only [hm, le_max_left w₀.re ζ_end.re, le_max_right w₀.re ζ_end.re, ht0, ht1]
        · rw [him]
          have hm := lt_min hw₀_in_full.2.2.1 hζ_mem.2.2.1
          nlinarith only [hm, min_le_left w₀.im ζ_end.im, min_le_right w₀.im ζ_end.im, ht0, ht1]
        · rw [him]
          have hm := max_lt hw₀_in_full.2.2.2 hζ_mem.2.2.2
          nlinarith only [hm, le_max_left w₀.im ζ_end.im, le_max_right w₀.im ζ_end.im, ht0, ht1]
      have hseg_cont : Continuous seg :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      let γ₂ : Path (Ψ_g w₀) (Ψ_g ζ_end) :=
        { toFun := fun t => Ψ_g (seg t)
          continuous_toFun := hmg.continuous.comp_continuous hseg_cont hseg_in
          source' := by simp [seg]
          target' := by simp [seg] }
      have hjoin2 : JoinedIn {m : M' | spatialGraphProjection 0 1 (Y' m) ∈ ball y₀ (3 * r₀)} (Ψ_g w₀) (Ψ_g ζ_end) := by
        refine ⟨γ₂, fun t => ?_⟩
        have hgr := hmg.graph _ (hseg_in t)
        have hπ_eq : spatialGraphProjection 0 1 (Y' (Ψ_g (seg t))) - z₀ = Complex.exp (seg t) := by
          have h1 : Y' (Ψ_g (seg t)) - Y' pstar = logarithmicGraph u_g (seg t) := hgr
          apply Complex.ext
          · have hc := congrFun h1 0
            simp only [Pi.sub_apply, logarithmicGraph, Matrix.cons_val_zero] at hc
            simpa [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using hc
          · have hc := congrFun h1 1
            simp only [Pi.sub_apply, logarithmicGraph, Matrix.cons_val_one] at hc
            simpa [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using hc
        have hre_le : (seg t).re ≤ Real.log ((2 / 10 : ℝ) * r₀) := by
          have hw0_le : w₀.re < Real.log ((2 / 10 : ℝ) * r₀) :=
            hw₀_mem.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hrin_lt, hr₀]))
          have hre : (seg t).re = (1 - (t : ℝ)) * w₀.re + (t : ℝ) * ζ_end.re := by simp [seg]
          rw [hre, hζ_re]; nlinarith only [hw0_le, t.2.1, t.2.2]
        have hexp_le : ‖Complex.exp (seg t)‖ ≤ (2 / 10 : ℝ) * r₀ := by
          rw [Complex.norm_exp, ← Real.exp_log (by positivity : (0 : ℝ) < (2 / 10 : ℝ) * r₀)]
          exact Real.exp_le_exp.mpr hre_le
        change spatialGraphProjection 0 1 (Y' (Ψ_g (seg t))) ∈ ball y₀ (3 * r₀)
        rw [mem_ball, dist_eq_norm]
        have htri := norm_add_le (spatialGraphProjection 0 1 (Y' (Ψ_g (seg t))) - z₀) (z₀ - y₀)
        rw [sub_add_sub_cancel, hπ_eq] at htri
        linarith only [htri, hexp_le, hz₀_near, hr₀]
      exact cm1_slab_between_of_joined embedded regular hσ₁_cont hσ₂_cont
        (fun w hw => let h := hσ_spec w hw; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (hjoin1.trans hjoin2) hp_lo hp_hi
    -- Evaluate at `L₁(z_start)` and `L₂(z_start)`
    have hzs_op : z_start ∈ ball w_c R_open := ball_subset_ball hRd_lt.le hzs_wc
    have hzs_norm : ‖z_start - z₀‖ = (2 / 10 : ℝ) * r₀ := by
      dsimp only [z_start]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), huin_norm, mul_one]
    have hbet₁ := hjoin_to_sheet (cm1SectorLog θ_c (z_start - z₀)) (hball_log₁ z_start hzs_op)
      (by rw [cm1_sectorLog_re, hzs_norm])
    have hbet₂ := hjoin_to_sheet (cm1SectorLog θ_c (z_start - z₀) + logarithmicGraphStep) (hball_log₂ z_start hzs_op)
      (by rw [add_re, cm1_sectorLog_re, hzs_norm]; simp [logarithmicGraphStep])
    have hY_S₁ : spatialGraphProjection 0 1 (Y' (Ψ_g (cm1SectorLog θ_c (z_start - z₀)))) = z_start ∧
        Y' (Ψ_g (cm1SectorLog θ_c (z_start - z₀))) 2 = S₁ z_start := by
      have hgr := hmg.graph _ (hball_log₁ z_start hzs_op)
      have hexp := cm1_sectorLog_exp (lt_trans (by positivity) (hball_re z_start hzs_op))
      constructor
      · apply Complex.ext
        · have hc := congrFun hgr 0
          simp only [ContinuousLinearEquiv.refl_apply, Y_sh, Pi.sub_apply, logarithmicGraph,
            Matrix.cons_val_zero, hexp, sub_re] at hc
          have hre : z₀.re = Y' pstar 0 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
            Complex.equivRealProdCLM_symm_apply, add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero]
          linarith only [hc, hre]
        · have hc := congrFun hgr 1
          simp only [ContinuousLinearEquiv.refl_apply, Y_sh, Pi.sub_apply, logarithmicGraph,
            Matrix.cons_val_one, Matrix.cons_val_zero, hexp, sub_im] at hc
          have him : z₀.im = Y' pstar 1 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
            Complex.equivRealProdCLM_symm_apply, add_im, ofReal_im, mul_im, ofReal_re, I_im,
            mul_one, I_re, mul_zero, add_zero, zero_add]
          linarith only [hc, him]
      · have hc := congrFun hgr 2
        simp only [ContinuousLinearEquiv.refl_apply, Y_sh, Pi.sub_apply, logarithmicGraph,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
        dsimp only [S₁]; linarith only [hc]
    have hY_S₂ : spatialGraphProjection 0 1 (Y' (Ψ_g (cm1SectorLog θ_c (z_start - z₀) + logarithmicGraphStep))) = z_start ∧
        Y' (Ψ_g (cm1SectorLog θ_c (z_start - z₀) + logarithmicGraphStep)) 2 = S₂ z_start := by
      have hgr := hmg.graph _ (hball_log₂ z_start hzs_op)
      have hexp : Complex.exp (cm1SectorLog θ_c (z_start - z₀) + logarithmicGraphStep) = z_start - z₀ := by
        rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep],
          mul_one, cm1_sectorLog_exp (lt_trans (by positivity) (hball_re z_start hzs_op))]
      constructor
      · apply Complex.ext
        · have hc := congrFun hgr 0
          simp only [ContinuousLinearEquiv.refl_apply, Y_sh, Pi.sub_apply, logarithmicGraph,
            Matrix.cons_val_zero, hexp, sub_re] at hc
          have hre : z₀.re = Y' pstar 0 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
            Complex.equivRealProdCLM_symm_apply, add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero]
          linarith only [hc, hre]
        · have hc := congrFun hgr 1
          simp only [ContinuousLinearEquiv.refl_apply, Y_sh, Pi.sub_apply, logarithmicGraph,
            Matrix.cons_val_one, Matrix.cons_val_zero, hexp, sub_im] at hc
          have him : z₀.im = Y' pstar 1 := by simp [z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
            Complex.equivRealProdCLM_symm_apply, add_im, ofReal_im, mul_im, ofReal_re, I_im,
            mul_one, I_re, mul_zero, add_zero, zero_add]
          linarith only [hc, him]
      · have hc := congrFun hgr 2
        simp only [ContinuousLinearEquiv.refl_apply, Y_sh, Pi.sub_apply, logarithmicGraph,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
        dsimp only [S₂]; linarith only [hc]
    rw [hY_S₁.1, hY_S₁.2] at hbet₁
    rw [hY_S₂.1, hY_S₂.2] at hbet₂
    have hzs_btw := hvQ_btw z_start hzs_wc
    exact cm1_slab_ivt_contradiction embedded.continuous hr₀
      (fun w hw => let h := hσ_spec w hw; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      (hvQ_cont_cb.mono ball_subset_closedBall) hvQ_avoid hball3_sub hzs_y₀ hzs_wc
      ((lt_min hbet₁.1 hbet₂.1).trans hzs_btw.1) (hzs_btw.2.trans (max_lt hbet₁.2 hbet₂.2)) hp₁ hp₂ hjoin
  -- Step 2: Combine `hnonvert` with `cm1_slab_nonvertical_implies_inj`
  obtain ⟨hK_sub, hKcyl_inj⟩ := cm1_slab_nonvertical_implies_inj embedded regular hU_open hU_comp
    (by norm_num : (8 : ℝ) ≤ 500) (hβ_le_100.trans (by norm_num)) hr₀ hy₀ hU_fr hU_slab
    hσ₁_cont hσ₂_cont (fun w hw => let h := hσ_spec w hw; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    hqU hq_ball hq_lo hq_hi hnonvert
  exact ⟨hKcyl_inj.mono hK_sub, fun p hp => hnonvert p (hK_sub hp)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_prop_I016_slab_of_propIII11
