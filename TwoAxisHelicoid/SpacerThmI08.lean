import TwoAxisHelicoid.TubeTIUnconditional
import TwoAxisHelicoid.ParameterDiskMinPrincipleStrip
import TwoAxisHelicoid.SpacerWindingEta
import TwoAxisHelicoid.SpacerCeiling
import TwoAxisHelicoid.SpacerThmII021

/-!
# Nodes H2 & H1: Theorem I.0.8 & Theorem III.2.4 Spacer-Route Assembly

Wires unconditional `T_I` (`TubeTIUnconditional.tube_pushoff_stable_disk_immersed`), the `(P_side)`
winding and `JoinedIn` escape path `η` (`SpacerWindingEta.spacer_pushed_loop_escape_path`), the
parameter-disk maximum-principle strip consumer (`ParameterDiskMinPrincipleStrip`), and Theorem
II.0.21-R1 (`SpacerThmII021`) into the Theorem I.0.8 / III.2.4 assembly (`cst` §2.7–§2.8, §5 &
`cfix` §2.5, §3 slips 4 & 7):
* `spacer_thmI08_TI_pushoff_with_escape_path`: applies `tube_pushoff_stable_disk_immersed` to a
  smooth embedded push-off loop on a closed embedded minimal surface `Σ`, producing for every
  sufficiently small `0 < ℓ < ℓ₀` an immersed F6 barrier disk `Q` with
  `(barrierRegularLocus Q : Set ℂ) = ball 0 1` AND, under `(P_side)`, an interior point
  `c ∈ ball 0 1` with `g(Q c) = 0 = h(Q c)`, a genuine `JoinedIn` escape path `η` inside
  `{z ∈ closedBall 0 1 | Q z ∈ Rplus}` to `complexCircleTraversal t₁`, AND `param_disk_recov_escape`.
* `spacer_thmI08_escape_feeds_strip_minp`: feeds the `JoinedIn` path `η` from
  `spacer_pushed_loop_escape_path` directly into `param_disk_minp_strip_escape_side_inside`
  and `param_disk_minp_strip_no_witness_above`.
* `spacer_thmI08_inner_radius_and_III23_bounds` (`cst` §2.7 item 6 & `cfix` §3 slip 4): verifies
  the Part II unit-radius/inner-radius ratio `> Ω₁`, Heinz ball fit `1.25 / 2.9 < 1/2`, corner-smoothed
  near radius `a_N = 3 c₅ r₀ + 4ℓ < r₀^{II}`, and `(III.2.3′)` inner margin `> c₃ r₀ / (5 Ω₁)`.
* `spacer_thmI08_tau_one_specialization`: specializes Theorem II.0.21-R1 to `τ = 1`, verifying
  `2 τ₀ = 10⁻⁶` and that `c₁ = 16 Ω₁` with `R_F ≥ 0.999 c₁ r₀ - 4ℓ` achieves `R_F / Ω₁ > 15 r₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## Unconditional `T_I` push-off disk + `(P_side)` escape path `η` -/

/-- **Unconditional `T_I` push-off disk paired with `(P_side)` escape path `η` (Node H2 core).**
Applies `tube_pushoff_stable_disk_immersed` to produce `ℓ₀ > 0` and for every `0 < ℓ < ℓ₀` an
immersed F6 barrier disk `Q` with `(barrierRegularLocus Q : Set ℂ) = ball 0 1`, and for any
`(P_side)` box configuration `(g, h, Rplus, t₀, t₁)` on that disk immediately supplies:
1. an interior crossing point `c ∈ ball 0 1` with `g(F c) = 0 = h(F c)`;
2. a genuine `JoinedIn {z ∈ closedBall 0 1 | F z ∈ Rplus} c (complexCircleTraversal t₁)` path `η`;
3. the `param_disk_recov_escape F Near r₀_II c` continuum. -/
theorem spacer_thmI08_TI_pushoff_with_escape_path
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ p : M,
      q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ ball x₀ R \ range (coordinateToEuclidean ∘ Y))
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0 : ℂ) 1))
    (immersed : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6 * ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0 : ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0 : ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1 ∧
              let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
              ∀ {g hf : (Fin 3 → ℝ) → ℝ}, Continuous g → Continuous hf →
                ∀ {Rplus : Set (Fin 3 → ℝ)}, IsOpen Rplus → (∀ x, g x ≤ 0 → x ∈ Rplus) →
                ∀ {t₀ t₁ : ℝ}, t₀ < t₁ → t₁ < t₀ + 1 →
                (∀ t ∈ Icc t₀ t₁, g (F (complexCircleTraversal t)) ≤ 0) →
                (∀ t ∈ Icc t₀ t₁, g (F (complexCircleTraversal t)) = 0 →
                  hf (F (complexCircleTraversal t)) ≠ 0) →
                (∀ t ∈ Icc t₁ (t₀ + 1), g (F (complexCircleTraversal t)) ≤ 0 →
                  hf (F (complexCircleTraversal t)) ≠ 0) →
                0 < hf (F (complexCircleTraversal t₁)) →
                hf (F (complexCircleTraversal t₀)) < 0 →
                ∀ {Near : Set ℂ} {r₀_II : ℝ},
                (∀ x ∈ Rplus, ‖spatialGraphProjection 0 1 x‖ ≤ r₀_II) →
                (∀ z ∈ sphere (0 : ℂ) 1, F z ∈ Rplus → z ∈ Near) →
                ∃ c ∈ ball (0 : ℂ) 1, g (F c) = 0 ∧ hf (F c) = 0 ∧
                  JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ F z ∈ Rplus} c
                    (complexCircleTraversal t₁) ∧
                  param_disk_recov_escape F Near r₀_II c := by
  obtain ⟨ℓ₀, hℓ₀, hmain⟩ := tube_pushoff_stable_disk_immersed embedded regular minimal hR
    transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  refine ⟨ℓ₀, hℓ₀, fun ℓ hℓ hℓlt => ?_⟩
  obtain ⟨h, γU, hγ, hform, -, -, -, -, -, q, Q, hq, hQ, hcore, hharm, hinΩ, -, -, hReg⟩ :=
    hmain ℓ hℓ hℓlt
  have hcontF : ContinuousOn (fun z => surfaceCartesianEquiv (Q z : 𝔼)) (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    have hcontQ : ContinuousOn (fun z => (Q z : 𝔼)) (closedBall (0 : ℂ) 1) :=
      ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    exact surfaceCartesianEquiv.continuous.comp_continuousOn hcontQ
  refine ⟨h, γU, hγ, hform, q, Q, hq, hQ, hcore, hharm, hinΩ, hReg, ?_⟩
  intro F g hf cg chf Rplus openR boxSub t₀ t₁ h01 h10 inL edgeL sideM up down Near r₀_II radR nearR
  exact spacer_pushed_loop_escape_path hcontF cg chf openR boxSub h01 h10 inL edgeL sideM
    up down radR nearR

/-- **Direct wiring of `(P_side)` escape path `η` into `ParameterDiskMinPrincipleStrip`.**
When the interior crossing point `c = φ x₀` produced by `spacer_pushed_loop_escape_path` lies on
the inner side of a strip crossing a Jordan curve `C` disjoint from `{z ∈ closedBall 0 1 | F z ∈ Rplus}`,
`param_disk_minp_strip_escape_side_inside` immediately places the outer half-box inside `C`! -/
theorem spacer_thmI08_escape_feeds_strip_minp
    {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (strip : param_disk_minp_strip F φ r₁ r₂ θ₁ θ₂)
    {Rplus : Set (Fin 3 → ℝ)} {C : Set ℂ}
    (curve : param_disk_minp_jordan C) (subC : C ⊆ closedBall (0 : ℂ) 1)
    (offBox : Disjoint {z | z ∈ closedBall (0 : ℂ) 1 ∧ F z ∈ Rplus} C)
    {ρ θ ε : ℝ} (box : Icc (ρ - ε) (ρ + ε) ×ˢ Icc (θ - ε) (θ + ε) ⊆ Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)
    (crossing : ∀ x ∈ Ioo (ρ - ε) (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε), φ x ∈ C ↔ x.1 = ρ)
    {x₀ : ℝ × ℝ} (inner : x₀ ∈ Ioo (ρ - ε) ρ ×ˢ Ioo (θ - ε) (θ + ε))
    {t₁ : ℝ}
    (escape : JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ F z ∈ Rplus} (φ x₀)
      (complexCircleTraversal t₁)) :
    φ '' (Ioo ρ (ρ + ε) ×ˢ Ioo (θ - ε) (θ + ε)) ⊆ param_disk_minp_inside C :=
  param_disk_minp_strip_escape_side_inside strip curve subC box crossing inner offBox
    (complexCircleTraversal t₁).2 escape

/-! ## Theorem I.0.8 & III.2.4 exact scale, corner-smoothing & `(III.2.3′)` bounds -/

/-- **Theorem I.0.8 / III.2.4 scale inequalities (`cst` §2.7 item 6 & `cfix` §3 slip 4).**
With `r₀^{II} = 1.001 · c₃ r₀ / (3 Ω₁)`, unit radius `R_unit = c₃ r₀ / 2.9`, `c₅ ≤ c₃ / (30 Ω₁)`,
and `ℓ < c₅ r₀ / 10`:
1. `Ω₁ · r₀^{II} < R_unit` (so Part II's radius ratio exceeds `Ω₁`);
2. `(5 / 4) R_unit < c₃ r₀ / 2` (Heinz balls fit inside `Γ_g`'s outer radius);
3. corner-smoothed near radius `a_N = 3 c₅ r₀ + 4 ℓ < 0.1134 c₃ r₀ / Ω₁ < r₀^{II}`;
4. `(III.2.3′)` inner margin: `c₃ r₀ / (3 Ω₁) - (3 c₅ r₀ + 4 ℓ) ≥ 0.22 c₃ r₀ / Ω₁ > c₃ r₀ / (5 Ω₁)`. -/
theorem spacer_thmI08_inner_radius_and_III23_bounds {c₃ c₅ r₀ Ω₁ ℓ : ℝ}
    (hc₃ : 0 < c₃) (hr₀ : 0 < r₀) (hΩ₁ : 0 < Ω₁)
    (hc₅ : c₅ ≤ c₃ / (30 * Ω₁)) (hℓ : ℓ < c₅ * r₀ / 10) :
    let r₀_II := (1001 / 1000 : ℝ) * (c₃ * r₀ / (3 * Ω₁))
    let R_unit := c₃ * r₀ / (29 / 10 : ℝ)
    let a_N := 3 * c₅ * r₀ + 4 * ℓ
    Ω₁ * r₀_II < R_unit ∧
    (5 / 4 : ℝ) * R_unit < c₃ * r₀ / 2 ∧
    a_N < (1134 / 10000 : ℝ) * (c₃ * r₀ / Ω₁) ∧
    a_N < r₀_II ∧
    c₃ * r₀ / (5 * Ω₁) < c₃ * r₀ / (3 * Ω₁) - a_N := by
  intro r₀_II R_unit a_N
  have hcr : 0 < c₃ * r₀ := mul_pos hc₃ hr₀
  have hq : 0 < c₃ * r₀ / Ω₁ := div_pos hcr hΩ₁
  have hc5r : c₅ * r₀ ≤ (1 / 30 : ℝ) * (c₃ * r₀ / Ω₁) := by
    have h1 := mul_le_mul_of_nonneg_right hc₅ hr₀.le
    calc c₅ * r₀ ≤ c₃ / (30 * Ω₁) * r₀ := h1
      _ = (1 / 30 : ℝ) * (c₃ * r₀ / Ω₁) := by field_simp [hΩ₁.ne']
  have hΩr : Ω₁ * r₀_II = (1001 / 3000 : ℝ) * (c₃ * r₀) := by
    dsimp only [r₀_II]
    field_simp [hΩ₁.ne']
    ring
  have hRu : R_unit = (10 / 29 : ℝ) * (c₃ * r₀) := by
    dsimp only [R_unit]
    ring
  have haN : a_N < (34 / 300 : ℝ) * (c₃ * r₀ / Ω₁) := by
    dsimp only [a_N]
    linarith only [hℓ, hc5r]
  have hr₀II_eq : r₀_II = (1001 / 3000 : ℝ) * (c₃ * r₀ / Ω₁) := by
    dsimp only [r₀_II]; ring
  have hdiv3 : c₃ * r₀ / (3 * Ω₁) = (1 / 3 : ℝ) * (c₃ * r₀ / Ω₁) := by
    field_simp [hΩ₁.ne']
  have hdiv5 : c₃ * r₀ / (5 * Ω₁) = (1 / 5 : ℝ) * (c₃ * r₀ / Ω₁) := by
    field_simp [hΩ₁.ne']
  refine ⟨by rw [hΩr, hRu]; linarith only [hcr],
    by rw [hRu]; linarith only [hcr],
    by linarith only [haN, hq],
    by rw [hr₀II_eq]; linarith only [haN, hq],
    by rw [hdiv3, hdiv5]; linarith only [haN, hq]⟩

/-- **Theorem I.0.8 `τ = 1` specialization & far-radius target (`cst` §2.8).**
With `τ = 1`, `spacerThmII021Tau0 1 = 5 × 10⁻⁷` (so `2 τ₀ = 10⁻⁶`), and with `c₁ = 16 Ω₁` and
`R_F ≥ 0.999 c₁ r₀ - 4ℓ` (`ℓ ≤ c₁ r₀ / 1000`), the outer graphical radius `R_F / Ω₁` exceeds
`15 r₀`. -/
theorem spacer_thmI08_tau_one_and_far_radius {Ω₁ r₀ R_F ℓ : ℝ}
    (hΩ₁ : 0 < Ω₁) (hr₀ : 0 < r₀)
    (hℓ : ℓ ≤ 16 * Ω₁ * r₀ / 1000)
    (hRF : (999 / 1000 : ℝ) * (16 * Ω₁ * r₀) - 4 * ℓ ≤ R_F) :
    spacerThmII021Tau0 1 = 5 / 10 ^ 7 ∧
    2 * spacerThmII021Tau0 1 = 1 / 10 ^ 6 ∧
    15 * r₀ < R_F / Ω₁ := by
  have htau : spacerThmII021Tau0 1 = 5 / 10 ^ 7 := by
    norm_num [spacerThmII021Tau0, spacerTauK]
  refine ⟨htau, by rw [htau]; norm_num, ?_⟩
  rw [lt_div_iff₀ hΩ₁]
  have hprod : 0 < Ω₁ * r₀ := mul_pos hΩ₁ hr₀
  linarith only [hℓ, hRF, hprod]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacer_thmI08_TI_pushoff_with_escape_path
#print axioms TwoAxisHelicoid.spacer_thmI08_escape_feeds_strip_minp
#print axioms TwoAxisHelicoid.spacer_thmI08_inner_radius_and_III23_bounds
#print axioms TwoAxisHelicoid.spacer_thmI08_tau_one_and_far_radius
