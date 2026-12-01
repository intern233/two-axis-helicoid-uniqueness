import TwoAxisHelicoid.TubeSheetRecovery
import TwoAxisHelicoid.SpacerSwept
import TwoAxisHelicoid.SpacerCeiling
import TwoAxisHelicoid.SpacerLemmaII38Wedge

/-!
# Node H7 (Part 2): Unconditional one-sided wedge recovery & finite-chain gluing (Lemma II.3.8-R1)

Combines `TubeSheetRecovery` (`f6_sheet_recovery`), `SpacerSwept` (unconditional `swept` discharge
from `T_I` for BOTH odd and even `N ≥ 1`, including `N = 4`), `SpacerCeiling` (scale-invariant
`ceiling` discharge and master constants), and `SpacerLemmaII38Wedge` (convex polar recovery wedges)
to prove:
* `spacer_recovery_wedge_of_TI`: unconditional single-wedge recovery with ZERO `swept` and ZERO
  `ceiling` hypotheses;
* `spacer_recovered_lift_minimal_graph`: interior smoothness, `MinimalGraphEquation`, and
  `spacerS1` slope bound for any recovered lift;
* `spacer_recovery_wedge_chain_gluing`: finite chain gluing of `p` overlapping wedges across
  their convex intersections via `lift_eqOn_of_isPreconnected`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section Recovery

variable {δ : 𝔼 → ℝ}
  (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
  (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)

/-- **Unconditional single-wedge recovery (Node H7 core).**
Discharges BOTH `swept` (via `T_I` + `spacer_swept_of_recovery_distance`, working for ALL odd and
even `N ≥ 1` including `N = 4`) and `ceiling` (via `spacer_recovery_ceiling_scale_invariant` with
scale-invariant factor `spacerCeilingFactor 2`), and invokes `f6_sheet_recovery` at scale
`R = s / 16` with the master constants of `SpacerCeiling`. -/
theorem spacer_recovery_wedge_of_TI
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
      ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) ≠ Y y)
    {Ω : Set ℂ} {u₁ : ℂ → ℝ}
    (smooth₁ : ∀ z ∈ Ω, ContDiffAt ℝ ∞ u₁ z)
    (minimal₁ : ∀ z ∈ Ω, MinimalGraphEquation u₁ z)
    {δw : ℝ} (nonnegativeδ : 0 ≤ δw) (smallδ : δw ≤ spacerDeltaW)
    (slope₁ : ∀ z ∈ Ω, ∀ d : ℂ, |fderiv ℝ u₁ z d| ≤ δw * ‖d‖)
    (lipschitz₁ : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) = wallGraphPoint u₁ z)
    {s θ₀ : ℝ} (hs : 0 < s)
    (marginK : thickening (spacerRS (s / 16)) (spacerRecoveryWedge s θ₀) ⊆ Ω)
    (room : ∀ z ∈ Ω, ∀ P,
      ‖coordinateToEuclidean (P - wallGraphPoint u₁ z)‖ ≤ 9 * spacerR1 (s / 16) → P ∈ O)
    {φstrip : ℝ × ℝ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (strip : param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φstrip s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (hθRange : -((N : ℝ) * Real.pi) + 1 / 8 ≤ θ₀ ∧ θ₀ ≤ (N : ℝ) * Real.pi - 1 / 8)
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a Rf Mh : ℝ}
    (nearSlab : ∀ z ∈ Near, |surfaceCartesianEquiv (Q z : 𝔼) 0| ≤ a)
    (farBig : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → Rf ≤ ‖(Q z : 𝔼)‖)
    (haBound : a < 11 * s / 8)
    (heightBound : ∀ u ∈ spacerRecoveryWedge s θ₀, |u₁ u| ≤ Mh)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (eta : param_disk_recov_escape (fun z => surfaceCartesianEquiv (Q z : 𝔼)) Near s
      (φstrip (s, θη)))
    {winit w₀ : ℝ} (hwCeil : spacerCeilingFactor 2 * winit ≤ w₀)
    (hwStar : w₀ ≤ spacerW0Star (s / 16))
    (hRfBound : 3 * s + Mh + w₀ + s / 8 < Rf)
    (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀
      (spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4)))
    (initial : ∀ u ∈ spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4),
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧
        regularLocusCartesian Q (φ₀ u) 2 - u₁ u ≤ winit) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ₀ u))
    (initStrip : ∀ u ∈ spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4),
      ‖u‖ ≤ 2 * s → (φ₀ u : ℂ) = φstrip (‖u‖, spacerRecoveryAngle θ₀ u))
    (present : ∃ y, Y y ∈ trappedRegion
      (spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4)) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2)) :
    ∃ φ : ℂ → barrierRegularLocus Q,
      ContinuousOn φ (spacerRecoveryWedge s θ₀) ∧
      EqOn φ φ₀ (spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4)) ∧
      (∀ u ∈ spacerRecoveryWedge s θ₀,
        spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧
        regularLocusCartesian Q (φ u) 2 - u₁ u ≤ w₀ ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ u)) ∧
      (∀ x, closedBall x (spacerR1 (s / 16)) ⊆ spacerRecoveryWedge s θ₀ →
        TrappedPresence Y (spacerRecoveryWedge s θ₀) u₁
          (fun z => regularLocusCartesian Q (φ z) 2) x (spacerR1 (s / 16))) := by
  have hR : 0 < s / 16 := div_pos hs (by norm_num)
  set K := spacerRecoveryWedge s θ₀
  set k₀ := spacerRecoveryCenter s θ₀
  have convK : Convex ℝ K := spacerRecoveryWedge_convex s θ₀
  have bddK : Bornology.IsBounded K := spacerRecoveryWedge_isBounded s θ₀
  have hk₀ : k₀ ∈ K := spacerRecoveryCenter_mem_wedge hs θ₀
  have hρ₀ : (0 : ℝ) ≤ s / 4 := div_nonneg hs.le (by norm_num)
  have hwInitLe : winit ≤ w₀ := by
    have h1 := spacerCeilingFactor_ge_one 2
    have hwinNonneg : 0 ≤ winit := by
      have hkA₀ : k₀ ∈ K ∩ closedBall k₀ (s / 4) := ⟨hk₀, mem_closedBall_self hρ₀⟩
      have ha1 := (initial k₀ hkA₀).2.1.1
      have ha2 := (initial k₀ hkA₀).2.1.2
      linarith only [ha1, ha2]
    nlinarith only [h1, hwinNonneg, hwCeil]
  have hcont₁ : ContinuousOn u₁ Ω := fun z hz => (smooth₁ z hz).continuousAt.continuousWithinAt
  have hgrad₁ : ∀ z ∈ Ω, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4 := fun z hz =>
    spacer_gradSq_le_quarter_of_slope
      (smallδ.trans (by norm_num [spacerDeltaW] : spacerDeltaW ≤ 1 / 4)) (slope₁ z hz)
  have hceiling := spacer_recovery_ceiling_scale_invariant
    (fun z hz => (smooth₁ z hz).of_le (by simp)) minimal₁ hgrad₁ hs marginK hk₀ hρ₀
    (spacerRecoveryWedge_diam hs) hwCeil
  obtain ⟨hpolarEq, hangleBound, _⟩ := spacerRecoveryWedge_polar_angle (s := s) (θ₀ := θ₀) hs
  have hswept : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ (s / 4) ⊆ S → ContinuousOn ψ S →
      EqOn ψ φ₀ (K ∩ closedBall k₀ (s / 4)) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian Q (ψ u) 2 ∧ regularLocusCartesian Q (ψ u) 2 - u₁ u ≤ w₀) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (ψ u) x ≤
        ENNReal.ofReal (2 * (s / 16))} := by
    intro S ψ convS subSK initSubS contψ eqψ betψ u huS
    have huK : u ∈ K := subSK huS
    have huNorm := spacerRecoveryWedge_norm_bounds hs huK
    let θu : ℝ := spacerRecoveryAngle θ₀ u
    have hθuMem : θu ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
      obtain ⟨h1, h2⟩ := abs_le.mp (hangleBound u huK)
      exact ⟨by linarith only [h1, hθRange.1], by linarith only [h2, hθRange.2]⟩
    have hQnorm : ‖(Q (ψ u : ℂ) : 𝔼)‖ ≤ 3 * s + Mh + w₀ := by
      have hcoord : coordinateToEuclidean (regularLocusCartesian Q (ψ u)) = (Q (ψ u : ℂ) : 𝔼) :=
        surfaceEuclidean_toCartesian _
      have hle := physical_norm_le_radius_add_height (regularLocusCartesian Q (ψ u))
      rw [hcoord] at hle
      have hrad : catenoidSpatialRadius (regularLocusCartesian Q (ψ u)) = ‖u‖ := by
        change ‖spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ u))‖ = ‖u‖
        rw [(betψ u huS).1]
      have hht : |regularLocusCartesian Q (ψ u) 2| ≤ Mh + w₀ := by
        have h1 := abs_le.mp (heightBound u huK)
        have h2 := (betψ u huS).2.1
        have h3 := (betψ u huS).2.2
        rw [abs_le]
        exact ⟨by linarith only [h1.1, h2, h3], by linarith only [h1.2, h2, h3]⟩
      rw [hrad] at hle
      linarith only [hle, hht, huNorm.2.1]
    have hdistBound : 2 * (s / 16) <
        min (min (‖u‖ - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a)))
          (Rf - ‖(Q (ψ u : ℂ) : 𝔼)‖) := by
      refine lt_min (lt_min ?_ (lt_min ?_ ?_)) ?_
      · linarith only [hs, huNorm.1]
      · linarith only [hs, haBound]
      · linarith only [hs, haBound]
      · linarith only [hQnorm, hRfBound]
    rcases le_or_gt ‖u‖ (2 * s) with hle2 | hgt2
    · have huInit : u ∈ K ∩ closedBall k₀ (s / 4) :=
        ⟨huK, spacerRecoveryWedge_inner_mem_init hs huK hle2⟩
      have hEqStrip : (ψ u : ℂ) = φstrip (‖u‖, θu) := by
        have h1 : ψ u = φ₀ u := eqψ huInit
        rw [h1]
        exact initStrip u huInit hle2
      exact spacer_swept_of_recovery_distance hQ hReg harmonic hN strip nearSphere connNear
        nearSlab farBig hθη eta (A := ∅) (φc := fun _ => 0) (empty_subset _)
        (fun _ h => h.elim) (continuousOn_empty _) (mapsTo_empty _ _)
        (fun _ h => h.elim) (fun _ h => h.elim) (x := (‖u‖, θu)) (ψ u)
        (Or.inr ⟨⟨⟨huNorm.1, hle2⟩, hθuMem⟩, hEqStrip⟩) hR.le hdistBound
    · set A : Set (ℝ × ℝ) := Icc (2 * s) ‖u‖ ×ˢ {θu} with hAdef
      let φc : ℝ × ℝ → ℂ := fun y => (ψ (param_disk_minp_polar y) : ℂ)
      have hvInit : ((2 * s / ‖u‖ : ℝ) • u) ∈ K ∩ closedBall k₀ (s / 4) :=
        spacerRecoveryWedge_radial_proj_mem_init hs huK hgt2.le
      have hvS : ((2 * s / ‖u‖ : ℝ) • u) ∈ S := initSubS hvInit
      have huPos : 0 < ‖u‖ := by linarith only [hs, hgt2]
      have hden : 0 < ‖u‖ - 2 * s := by linarith only [hgt2]
      have hpolarScale : ∀ r : ℝ, param_disk_minp_polar (r, θu) = (r / ‖u‖ : ℝ) • u := by
        intro r
        have h1 : ((‖u‖ : ℝ) : ℂ) * Complex.exp ((θu : ℂ) * I) = u := hpolarEq u huK
        calc param_disk_minp_polar (r, θu)
            = ((r : ℝ) : ℂ) * Complex.exp ((θu : ℂ) * I) := rfl
          _ = (((r / ‖u‖) * ‖u‖ : ℝ) : ℂ) * Complex.exp ((θu : ℂ) * I) := by
              rw [div_mul_cancel₀ _ huPos.ne']
          _ = ((r / ‖u‖ : ℝ) : ℂ) * (((‖u‖ : ℝ) : ℂ) * Complex.exp ((θu : ℂ) * I)) := by
              rw [ofReal_mul, mul_assoc]
          _ = (r / ‖u‖ : ℝ) • u := by rw [h1, Complex.real_smul]
      have hsegS : ∀ y ∈ A, param_disk_minp_polar y ∈ S := by
        rintro ⟨r, θ⟩ ⟨hr, hθEq⟩
        have hθe : θ = θu := mem_singleton_iff.mp hθEq
        subst hθe
        rw [hpolarScale r]
        let α : ℝ := (‖u‖ - r) / (‖u‖ - 2 * s)
        let β : ℝ := (r - 2 * s) / (‖u‖ - 2 * s)
        have hα : 0 ≤ α := div_nonneg (by linarith only [hr.2]) hden.le
        have hβ : 0 ≤ β := div_nonneg (by linarith only [hr.1]) hden.le
        have hαβ : α + β = 1 := by
          dsimp only [α, β]
          rw [← add_div, show ‖u‖ - r + (r - 2 * s) = ‖u‖ - 2 * s by ring, div_self hden.ne']
        have hcomb : (r / ‖u‖ : ℝ) • u = α • ((2 * s / ‖u‖ : ℝ) • u) + β • u := by
          rw [smul_smul, ← add_smul]
          congr 1
          dsimp only [α, β]
          field_simp [huPos.ne', hden.ne']
          ring
        rw [hcomb]
        exact convS hvS huS hα hβ hαβ
      have hpolarCont : Continuous param_disk_minp_polar :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hcontA : ContinuousOn φc A :=
        (continuous_subtype_val.comp_continuousOn contψ).comp hpolarCont.continuousOn hsegS
      have hdiskA : MapsTo φc A (ball (0 : ℂ) 1) := fun y _ =>
        barrierRegularLocus_inside Q (ψ (param_disk_minp_polar y)).2
      have hglueA : ∀ y ∈ A, y.1 = 2 * s → φc y = φstrip y := by
        rintro ⟨r, θ⟩ ⟨_, hθEq⟩ hrEq
        have hθe : θ = θu := mem_singleton_iff.mp hθEq
        dsimp only at hrEq
        subst hrEq; subst hθe
        dsimp only [φc]
        rw [hpolarScale (2 * s), eqψ hvInit]
        have hcpos : 0 < 2 * s / ‖u‖ := div_pos (by linarith only [hs]) huPos
        have hvNorm : ‖(2 * s / ‖u‖ : ℝ) • u‖ = 2 * s := by
          rw [norm_smul, Real.norm_of_nonneg hcpos.le, div_mul_cancel₀ _ huPos.ne']
        have h1 := initStrip _ hvInit hvNorm.le
        rw [hvNorm, spacerRecoveryAngle_smul hcpos] at h1
        exact h1
      have hpolarA : ∀ y ∈ A,
          spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (φc y) : 𝔼)) =
            param_disk_minp_polar y := fun y hy => (betψ _ (hsegS y hy)).1
      have hsubA : A ⊆ Icc (2 * s) (3 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
        rintro ⟨r, θ⟩ ⟨hr, hθEq⟩
        have hθe : θ = θu := mem_singleton_iff.mp hθEq
        subst hθe
        exact ⟨⟨hr.1, hr.2.trans huNorm.2.1⟩, hθuMem⟩
      have hradA : ∀ y ∈ A, ∀ r ∈ Icc (2 * s) y.1, (r, y.2) ∈ A := by
        rintro ⟨r', θ⟩ ⟨hr', hθEq⟩ r hr
        exact ⟨⟨hr.1, hr.2.trans hr'.2⟩, hθEq⟩
      exact spacer_swept_of_recovery_distance hQ hReg harmonic hN strip nearSphere connNear
        nearSlab farBig hθη eta hsubA hradA hcontA hdiskA hglueA hpolarA
        (x := (‖u‖, θu)) (ψ u)
        (Or.inl ⟨⟨⟨hgt2.le, le_rfl⟩, mem_singleton θu⟩, by dsimp only [φc]; rw [hpolarEq u huK]⟩)
        hR.le hdistBound
  exact f6_sheet_recovery hδ U hU flat hγ hq hQ core harmonic continuousY regularY minimalY
    properY avoid hcont₁ nonnegativeδ lipschitz₁ lower room convK bddK hR spacerRho_pos
    spacer_master_insideRho spacerKappa_nonneg spacer_master_smallS1 marginK
    (spacerSex_pos hR) (spacerT_pos hR) (spacerRhoH_pos hR) (spacerR1_pos hR) (spacerM_pos hR)
    (spacer_master_fit_recovery hR) (smallδ.trans spacer_master_small)
    (spacer_master_thin hR hwStar smallδ) (spacer_master_slope hR hwStar smallδ)
    hk₀ hρ₀ φ₀ continuous₀ initial hwInitLe present hswept hceiling

/-- On any open subset `W` of a recovered lift `φ : W → barrierRegularLocus Q` whose intrinsic
`2R`-balls are compact and `ChartTilt ≤ spacerKappa`, the recovered height function
`v(z) = regularLocusCartesian Q (φ z) 2` is smooth, solves `MinimalGraphEquation`, and has slope
`≤ spacerS1` (and `|∇v|² ≤ 1/4`). -/
theorem spacer_recovered_lift_minimal_graph
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
      ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {W : Set ℂ} (openW : IsOpen W) {R : ℝ} (hR : 0 < R)
    {φ : ℂ → barrierRegularLocus Q} (contφ : ContinuousOn φ W)
    (projφ : ∀ u ∈ W, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u)
    (tiltφ : ∀ u ∈ W, ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ u))
    (compactφ : ∀ u ∈ W, IsCompact {y |
      riemannianEDistOf (barrierRegularMetric hQ) (φ u) y ≤ ENNReal.ofReal (2 * R)}) :
    ∀ u ∈ W,
      ContDiffAt ℝ ∞ (fun z => regularLocusCartesian Q (φ z) 2) u ∧
      MinimalGraphEquation (fun z => regularLocusCartesian Q (φ z) 2) u ∧
      (∀ d : ℂ, |fderiv ℝ (fun z => regularLocusCartesian Q (φ z) 2) u d| ≤ spacerS1 * ‖d‖) ∧
      fderiv ℝ (fun z => regularLocusCartesian Q (φ z) 2) u 1 ^ 2 +
        fderiv ℝ (fun z => regularLocusCartesian Q (φ z) 2) u Complex.I ^ 2 ≤ 1 / 4 := by
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have hS1 := spacer_master_smallS1
  have htiltS1 : spacerKappa * (1 + 6 ^ 2) +
      2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * spacerRho)) ≤ 1 / 2 := by
    unfold spacerS1 at hS1; linarith only [hS1]
  have htrans : spacerS1 < 1 := by linarith only [hS1]
  have hlocal : ∀ u ∈ W, ContinuousAt φ u ∧
      ContDiffAt ℝ ∞ (fun z => regularLocusCartesian Q (φ z)) u ∧
      ∀ d : ℂ, |fderiv ℝ (fun z => regularLocusCartesian Q (φ z) 2) u d| ≤ spacerS1 * ‖d‖ := by
    intro u hu
    obtain ⟨f, hfc, hfball⟩ := barrier_regular_locus_horizontal_tilted_sheet hδ U hU flat hγ hq hQ
      core harmonic (φ u) hR (compactφ u hu) spacerKappa_nonneg (tiltφ u hu) spacerRho_pos
      spacer_master_insideRho htiltS1 htrans
    rw [projφ u hu] at hfc hfball
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp openW u hu
    set r₀ : ℝ := min ε (spacerRS R)
    have hr₀pos : 0 < r₀ := lt_min hεpos (spacerRS_pos hR)
    have hballW : ball u r₀ ⊆ W := (ball_subset_ball (min_le_left _ _)).trans hεsub
    have hballR : ball u r₀ ⊆ ball u (spacerRS R) := ball_subset_ball (min_le_right _ _)
    have hEqBall : EqOn φ f (ball u r₀) := by
      have hsymm := @lift_eqOn_of_isPreconnected (barrierRegularLocus Q) ℂ _ _ _
        (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y)) (ball u r₀)
        (convex_ball u r₀).isPreconnected f φ
        (fun z hz => (hfball z (hballR hz)).2.2.1.continuousWithinAt)
        (contφ.mono hballW)
        (fun z hz => (hfball z (hballR hz)).2.1.trans (projφ z (hballW hz)).symm)
        (fun z hz => (hfball z (hballR hz)).2.2.2.2.2.2)
        u (mem_ball_self hr₀pos) hfc
      exact hsymm.symm
    have hgerm : φ =ᶠ[𝓝 u] f := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀pos)] with z hz
      exact hEqBall hz
    have hmem : u ∈ ball u (spacerRS R) := mem_ball_self (spacerRS_pos hR)
    refine ⟨contφ.continuousAt (openW.mem_nhds hu),
      (hfball u hmem).2.2.2.1.congr_of_eventuallyEq (hgerm.fun_comp (regularLocusCartesian Q)), ?_⟩
    intro d
    have hfEq : fderiv ℝ (fun z => regularLocusCartesian Q (φ z) 2) u =
        fderiv ℝ (fun z => regularLocusCartesian Q (f z) 2) u :=
      (hgerm.fun_comp (fun y => regularLocusCartesian Q y 2)).fderiv_eq
    rw [hfEq]
    exact (hfball u hmem).2.2.2.2.1 d
  have hgraphs := section_height_minimal_graph regX minimalX openW
    (fun u hu => (hlocal u hu).1) (fun u hu => (hlocal u hu).2.1) projφ
  intro u hu
  refine ⟨(hgraphs u hu).2.1, (hgraphs u hu).2.2, (hlocal u hu).2.2, ?_⟩
  exact spacer_gradSq_le_quarter_of_slope (hS1.trans (by norm_num)) (hlocal u hu).2.2

/-- **Gluing a finite chain of `p` overlapping recovery wedges** via `lift_eqOn_of_isPreconnected`. -/
theorem spacer_recovery_wedge_chain_gluing
    {Q : ℂ → U}
    (regX : ∀ x : barrierRegularLocus Q,
      RegularImmersionChart (regularLocusCartesian Q) (chartAt ℂ x))
    {s : ℝ} {p : ℕ} (θ : Fin p → ℝ)
    (Φ : Fin p → ℂ → barrierRegularLocus Q)
    (contΦ : ∀ j, ContinuousOn (Φ j) (spacerRecoveryWedge s (θ j)))
    (projΦ : ∀ j, ∀ u ∈ spacerRecoveryWedge s (θ j),
      spatialGraphProjection 0 1 (regularLocusCartesian Q (Φ j u)) = u)
    (tiltΦ : ∀ j, ∀ u ∈ spacerRecoveryWedge s (θ j),
      ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (Φ j u))
    (overlap : ∀ j : Fin p, (h : j.1 + 1 < p) →
      ∃ q ∈ spacerRecoveryWedge s (θ j) ∩ spacerRecoveryWedge s (θ ⟨j.1 + 1, h⟩),
        Φ j q = Φ ⟨j.1 + 1, h⟩ q) :
    ∀ j : Fin p, ∀ (h : j.1 + 1 < p),
      EqOn (Φ j) (Φ ⟨j.1 + 1, h⟩)
        (spacerRecoveryWedge s (θ j) ∩ spacerRecoveryWedge s (θ ⟨j.1 + 1, h⟩)) := by
  intro j h
  obtain ⟨q, hq, heq⟩ := overlap j h
  have hκlt : spacerKappa < 1 := by norm_num [spacerKappa]
  exact @lift_eqOn_of_isPreconnected (barrierRegularLocus Q) ℂ _ _ _
    (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y))
    (spacerRecoveryWedge s (θ j) ∩ spacerRecoveryWedge s (θ ⟨j.1 + 1, h⟩))
    ((spacerRecoveryWedge_convex s (θ j)).inter
      (spacerRecoveryWedge_convex s (θ ⟨j.1 + 1, h⟩))).isPreconnected
    (Φ j) (Φ ⟨j.1 + 1, h⟩)
    ((contΦ j).mono inter_subset_left)
    ((contΦ ⟨j.1 + 1, h⟩).mono inter_subset_right)
    (fun u hu => (projΦ j u hu.1).trans (projΦ ⟨j.1 + 1, h⟩ u hu.2).symm)
    (fun u hu => horizontal_locally_injective_of_chart_tilt regX hκlt (tiltΦ j u hu.1))
    q hq heq

end Recovery

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacer_recovery_wedge_of_TI
#print axioms TwoAxisHelicoid.spacer_recovered_lift_minimal_graph
#print axioms TwoAxisHelicoid.spacer_recovery_wedge_chain_gluing
