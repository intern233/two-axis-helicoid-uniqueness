import TwoAxisHelicoid.TubeTIUnconditional
import TwoAxisHelicoid.TubeRegularTiltGraph
import TwoAxisHelicoid.StablePositiveHeightGradient
import TwoAxisHelicoid.SmoothImmersedGraphComponent
import TwoAxisHelicoid.ImmersionLengthDistance
import TwoAxisHelicoid.LoopLinkingFoot

/-!
# Intrinsic-ball thin-slab graphs and unconditionally immersed foot-linking (X23 + X24)

This module provides the intrinsic-ball wrappers on an unconditionally immersed F6 Morrey disk
`(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1` (produced by `tube_pushoff_stable_disk_immersed`):

* **Distance comparison and intrinsic-ball compactness:**
  `barrier_regular_edist_le_riemannianEDist`,
  `barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds`,
  `barrier_regular_intrinsic_ball_isCompact_of_extrinsic_dist`,
  `barrier_regular_intrinsic_ball_isCompact_of_curve_length`.
* **Localized intrinsic-ball small-slope graphs (X24) and tilted-slab re-graphing (X23):**
  `barrier_regular_local_slab_chartTilt`,
  `chartTilt_of_unit_perturb`,
  `barrier_regular_intrinsic_tilted_graph_component`,
  `barrier_regular_intrinsic_small_slope_graph`,
  `barrier_regular_intrinsic_tilted_slab_horizontal_graph`,
  `otherHalf_slab_vertical_gap_le`.
* **Unconditionally immersed foot-linking:**
  `tube_pushoff_immersed_disk_meets_foot_segment`, combining `tube_pushoff_stable_disk_immersed`
  with `loop_linking_pushoff_single_crossing` and `loop_linking_traced_disk_meets_segment`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance otherHalfThinGraphLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace

local instance otherHalfThinGraphSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

/-! ### 1. Distance comparison and intrinsic-ball compactness on `barrierRegularLocus Q` -/

/-- Ambient Euclidean distance is bounded above by the induced intrinsic distance on the regular
locus of a smooth disk extension. -/
theorem barrier_regular_edist_le_riemannianEDist
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) (p x : barrierRegularLocus Q) :
    edist (Q p : 𝔼) (Q x : 𝔼) ≤ riemannianEDistOf (barrierRegularMetric hQ) p x := by
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let X : N → 𝔼 := fun z => (Q z : 𝔼)
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : N → Type _) := ⟨g.toRiemannianMetric⟩
  have hXsmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) ∞ X :=
    euclidean_chart_restriction_smooth N _
      (canonical_domain_extension_smoothOn hQ N (barrierRegularLocus_inside Q))
  have hX1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) 1 X := hXsmooth.of_le (by simp)
  have hD : ∀ (z : N) (v : TangentSpace 𝓘(ℝ, ℂ) z), ‖mvfderiv 𝓘(ℝ, ℂ) X z v‖ ≤ ‖v‖ := by
    intro z v
    have hnorm_v : ‖v‖ = Real.sqrt (g.inner z v v) := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have hinner : g.inner z v v =
        inner ℝ (mvfderiv 𝓘(ℝ, ℂ) X z v) (mvfderiv 𝓘(ℝ, ℂ) X z v) := by
      change inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) X z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) X z v) = _
      rfl
    rw [hnorm_v, hinner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact edist_le_riemannianEDist_of_differential_bound hX1 hD p x

/-- Real-valued Euclidean distance bound from the intrinsic distance on `barrierRegularLocus Q`. -/
theorem barrier_regular_dist_le_riemannianEDist
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) {p x : barrierRegularLocus Q} {R : ℝ} (hR : 0 ≤ R)
    (hle : riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R) :
    dist (Q p : 𝔼) (Q x : 𝔼) ≤ R := by
  have hed : edist (Q p : 𝔼) (Q x : 𝔼) ≤ ENNReal.ofReal R :=
    (barrier_regular_edist_le_riemannianEDist hQ p x).trans hle
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp hed

/-- When `(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1` (unconditional `T_I`), any closed
intrinsic ball whose image avoids an open neighborhood of the boundary loop `γU` is compact. -/
theorem barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds
    {U : TopologicalSpace.Opens 𝔼} {gM : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) U}
    {γU : freeLoop U} {q : C(closedDisk, U)} (hq : IsMorreyDisk gM γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    (p : barrierRegularLocus Q) {R : ℝ} (hR : 0 ≤ R)
    {W : Set 𝔼} (hWopen : IsOpen W) (hWloop : ∀ θ : loopCircle, (γU θ : 𝔼) ∈ W)
    (hAvoid : ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R → (Q x : 𝔼) ∉ W) :
    IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R} := by
  let N := barrierRegularLocus Q
  have hNpre : PreconnectedSpace N :=
    isPreconnected_iff_preconnectedSpace.mp
      (by
        change IsPreconnected (barrierRegularLocus Q : Set ℂ)
        rw [hReg]
        exact (convex_ball (0:ℂ) 1).isPreconnected)
  let B : Set N := {x : N | riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R}
  have hBclosed : IsClosed B :=
    intrinsic_surface_closed_ball_isClosed (barrierRegularMetric hQ) p hR
  let S : Set ℂ := Subtype.val '' B
  have hSsub : S ⊆ closedBall (0:ℂ) 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact ball_subset_closedBall (barrierRegularLocus_inside Q x.property)
  have hcl_sub_cl : closure S ⊆ closedBall (0:ℂ) 1 :=
    closure_minimal hSsub isClosed_closedBall
  have hQcont : ContinuousOn (fun w => (Q w : 𝔼)) (closedBall (0:ℂ) 1) :=
    canonical_domain_extension_continuousOn hQ
  have hcl_sub_N : closure S ⊆ (N : Set ℂ) := by
    intro w hw
    have hwcl : w ∈ closedBall (0:ℂ) 1 := hcl_sub_cl hw
    rw [show (N : Set ℂ) = ball (0:ℂ) 1 from hReg]
    by_contra hnotball
    have hwsph : w ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hwcl
      rw [mem_ball_zero_iff] at hnotball
      linarith
    obtain ⟨θ, hθ⟩ := morrey_extension_boundary_mem_range hq hQ hwsph
    have hQwW : (Q w : 𝔼) ∈ W := by
      have hEq : (Q w : 𝔼) = (γU θ : 𝔼) := congrArg Subtype.val hθ.symm
      rw [hEq]
      exact hWloop θ
    have hnhds : (fun z => (Q z : 𝔼)) ⁻¹' W ∈ 𝓝[closedBall (0:ℂ) 1] w :=
      (hQcont w hwcl).preimage_mem_nhdsWithin (hWopen.mem_nhds hQwW)
    rw [mem_nhdsWithin] at hnhds
    obtain ⟨V, hVopen, hwV, hVW⟩ := hnhds
    obtain ⟨z, hzV, hzS⟩ := mem_closure_iff.mp hw V hVopen hwV
    obtain ⟨x, hxB, rfl⟩ := hzS
    have hQxW : (Q x : 𝔼) ∈ W := hVW ⟨hzV, hSsub ⟨x, hxB, rfl⟩⟩
    exact hAvoid x hxB hQxW
  have hSclosed : IsClosed S := by
    have hpre : B = Subtype.val ⁻¹' closure S := by
      ext x
      constructor
      · intro hx
        exact subset_closure ⟨x, hx, rfl⟩
      · intro hx
        have hmem : x ∈ closure B := by
          rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
          exact hx
        rwa [hBclosed.closure_eq] at hmem
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun z hz => ?_) subset_closure
    have hzN : z ∈ (N : Set ℂ) := hcl_sub_N hz
    refine ⟨⟨z, hzN⟩, ?_, rfl⟩
    rw [hpre]
    exact hz
  have hScomp : IsCompact S := (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset hSclosed hSsub
  have hBpre : B = Subtype.val ⁻¹' S := by
    ext x
    simp [S]
  change IsCompact B
  rw [hBpre]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage_iff
    (by rw [Subtype.range_coe]; exact hSclosed.closure_eq ▸ hcl_sub_N) |>.mpr hScomp

/-- Extrinsic-distance criterion for intrinsic-ball compactness on an unconditionally immersed
F6 Morrey disk. -/
theorem barrier_regular_intrinsic_ball_isCompact_of_extrinsic_dist
    {U : TopologicalSpace.Opens 𝔼} {gM : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) U}
    {γU : freeLoop U} {q : C(closedDisk, U)} (hq : IsMorreyDisk gM γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    (p : barrierRegularLocus Q) {R : ℝ} (hR : 0 ≤ R)
    (hFar : ∀ θ : loopCircle, R < dist (Q p : 𝔼) (γU θ : 𝔼)) :
    IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R} := by
  refine barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds hq hQ hReg p hR
    (W := {y : 𝔼 | R < dist (Q p : 𝔼) y})
    (isOpen_lt continuous_const (continuous_const.dist continuous_id)) hFar ?_
  intro x hx hlt
  have hle := barrier_regular_dist_le_riemannianEDist hQ hR hx
  exact not_lt_of_ge hle hlt

/-- Curve-length criterion for intrinsic-ball compactness on an unconditionally immersed
F6 Morrey disk (used in Lemma B Step 2, where the E-trap lower bound is intrinsic rather than
extrinsic). -/
theorem barrier_regular_intrinsic_ball_isCompact_of_curve_length
    {U : TopologicalSpace.Opens 𝔼} {gM : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) U}
    {γU : freeLoop U} {q : C(closedDisk, U)} (hq : IsMorreyDisk gM γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    (p : barrierRegularLocus Q) {R L : ℝ} (hR : 0 ≤ R) (hRL : R < L)
    {W : Set 𝔼} (hWopen : IsOpen W) (hWloop : ∀ θ : loopCircle, (γU θ : 𝔼) ∈ W)
    (hLen : ∀ x : barrierRegularLocus Q, (Q x : 𝔼) ∈ W →
      ∀ (γ : Path p x), ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℂ) 1 γ →
        ENNReal.ofReal L ≤
          ∫⁻ t, ENNReal.ofReal (Real.sqrt
            ((barrierRegularMetric hQ).inner (γ t)
              (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1)))) :
    IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R} := by
  refine barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds hq hQ hReg p hR hWopen hWloop ?_
  intro x hx hQxW
  have hge : ENNReal.ofReal L ≤ riemannianEDistOf (barrierRegularMetric hQ) p x := by
    rw [edistOf_iInf (I := 𝓘(ℝ, ℂ))]
    refine le_iInf fun γ => le_iInf fun hγ => hLen x hQxW γ hγ
  have hLR : ENNReal.ofReal L ≤ ENNReal.ofReal R := hge.trans hx
  have hle : L ≤ R := (ENNReal.ofReal_le_ofReal_iff hR).mp hLR
  linarith

/-- On `barrierRegularLocus Q`, the Riemannian speed integrand of a `C¹` path equals the Euclidean
speed of `t ↦ (Q (γ t) : 𝔼)`. -/
theorem barrier_regular_path_speed_eq
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) {p x : barrierRegularLocus Q}
    (γ : Path p x) (hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℂ) 1 γ) (t : unitInterval) :
    Real.sqrt ((barrierRegularMetric hQ).inner (γ t)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1)) =
      ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, 𝔼) (fun s => (Q (γ s) : 𝔼)) t 1‖ := by
  let N := barrierRegularLocus Q
  let X : N → 𝔼 := fun z => (Q z : 𝔼)
  have hXsmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) ∞ X :=
    euclidean_chart_restriction_smooth N _
      (canonical_domain_extension_smoothOn hQ N (barrierRegularLocus_inside Q))
  have hcomp : mfderiv (𝓡∂ 1) 𝓘(ℝ, 𝔼) (X ∘ γ) t 1 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) X (γ t) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1) :=
    mfderiv_comp_apply t (hXsmooth.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable one_ne_zero t) 1
  change Real.sqrt (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) X (γ t) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1))
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) X (γ t) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) γ t 1))) = _
  rw [← hcomp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-! ### 2. Curvature, localized slab tilt, and small-slope graphs (X23 + X24) -/

/-- Perturbing the reference normal changes `ChartTilt` by at most `‖V₂ - V₁‖` (X23). -/
theorem chartTilt_of_unit_perturb {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {V₁ V₂ : SurfaceEuclideanSpace} {κ : ℝ} {x : M}
    (hTilt : ChartTilt Y V₁ κ x) :
    ChartTilt Y V₂ (κ + ‖V₂ - V₁‖) x := by
  intro w
  set T : SurfaceEuclideanSpace :=
    coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) w)
  have hsplit : ⟪T, V₂⟫ = ⟪T, V₁⟫ + ⟪T, V₂ - V₁⟫ := by
    rw [inner_sub_right]
    ring
  have hcs : |⟪T, V₂ - V₁⟫| ≤ ‖T‖ * ‖V₂ - V₁‖ := abs_real_inner_le_norm T (V₂ - V₁)
  calc |⟪T, V₂⟫| ≤ |⟪T, V₁⟫| + |⟪T, V₂ - V₁⟫| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ κ * ‖T‖ + ‖T‖ * ‖V₂ - V₁‖ := add_le_add (hTilt w) hcs
    _ = (κ + ‖V₂ - V₁‖) * ‖T‖ := by ring

/-- Two points with the same horizontal projection lying in a slightly tilted slab
`{|⟪V_s, y - c⟫| ≤ H}` with `‖V_s‖ = 1` and `‖V_s - verticalUnit‖ ≤ 1/2` have vertical
separation at most `4 * H` (X23). -/
theorem otherHalf_slab_vertical_gap_le {V_s c : SurfaceEuclideanSpace}
    (hunit : ‖V_s‖ = 1) (htilt : ‖V_s - verticalUnit‖ ≤ 1 / 2) {H : ℝ}
    {P₁ P₂ : Fin 3 → ℝ}
    (hproj : spatialGraphProjection 0 1 P₁ = spatialGraphProjection 0 1 P₂)
    (h₁ : |⟪V_s, coordinateToEuclidean P₁ - c⟫| ≤ H)
    (h₂ : |⟪V_s, coordinateToEuclidean P₂ - c⟫| ≤ H) :
    |P₁ 2 - P₂ 2| ≤ 4 * H := by
  have hdiff : coordinateToEuclidean P₁ - coordinateToEuclidean P₂ =
      (P₁ 2 - P₂ 2) • verticalUnit := by
    rw [← map_sub, ← map_smul]
    congr 1
    ext i
    fin_cases i
    · have h0 := congrArg Complex.re hproj
      change P₁ 0 - P₂ 0 = (P₁ 2 - P₂ 2) * 0
      change P₁ 0 = P₂ 0 at h0
      linarith
    · have h1 := congrArg Complex.im hproj
      change P₁ 1 - P₂ 1 = (P₁ 2 - P₂ 2) * 0
      change P₁ 1 = P₂ 1 at h1
      linarith
    · change P₁ 2 - P₂ 2 = (P₁ 2 - P₂ 2) * 1
      ring
  have hinner_diff : |⟪V_s, coordinateToEuclidean P₁ - coordinateToEuclidean P₂⟫| ≤ 2 * H := by
    have hrew : coordinateToEuclidean P₁ - coordinateToEuclidean P₂ =
        (coordinateToEuclidean P₁ - c) - (coordinateToEuclidean P₂ - c) := by abel
    rw [hrew, inner_sub_right]
    have h1' := abs_le.mp h₁
    have h2' := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff, real_inner_smul_right, abs_mul] at hinner_diff
  have hinner_ge : (1 / 2 : ℝ) ≤ ⟪V_s, verticalUnit⟫ := by
    have hsq : ‖V_s - verticalUnit‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htilt 2
    rw [norm_sub_sq_real, hunit, cartesian_vertical_physical_unit] at hsq
    nlinarith
  have hinner_abs : (1 / 2 : ℝ) ≤ |⟪V_s, verticalUnit⟫| :=
    hinner_ge.trans (le_abs_self _)
  nlinarith [abs_nonneg (P₁ 2 - P₂ 2)]

section Domain

variable {δb : 𝔼 → ℝ}
  (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δb)
  (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δb x)

/-- Curvature estimate wrapper on an unconditionally immersed F6 Morrey disk from extrinsic
distance to the boundary loop `γU`. -/
theorem barrier_regular_curvature_of_extrinsic_dist
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0 < R)
    (hFar : ∀ θ : loopCircle, 2 * R < dist (Q p : 𝔼) (γU θ : 𝔼)) :
    R * surfaceCurvatureScale (regularLocusCartesian Q) p ≤ universalStableCurvatureConstant :=
  barrier_regular_locus_curvature_estimate hδ U hU flat hγ hq hQ core harmonic p positive
    (barrier_regular_intrinsic_ball_isCompact_of_extrinsic_dist hq hQ hReg p (by linarith) hFar)

/-- Localized intrinsic-ball slab bound yields a quantitative `ChartTilt` bound at `p`
(via `stable_immersed_positive_height_gradient`). -/
theorem barrier_regular_local_slab_chartTilt
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0 < R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R)})
    (V : SurfaceEuclideanSpace) {h : ℝ} (positiveH : 0 < h)
    (localSlab : ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R →
      |⟪V, (Q x : 𝔼) - (Q p : 𝔼)⟫| ≤ h) :
    ChartTilt (regularLocusCartesian Q) V
      (65536 * universalStableCurvatureConstant * h / R) p := by
  have _ := (barrier_regular_locus_data hδ U hU hγ hq hQ harmonic).2.1
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let Y : N → Fin 3 → ℝ := regularLocusCartesian Q
  obtain ⟨smooth, isometric, reg, minimal, nonpositive, stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have hactual : coordinateToEuclidean ∘ Y = (fun x : N => (Q x : 𝔼)) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have hside : ∀ x : N, riemannianEDistOf g p x ≤ ENNReal.ofReal R →
      0 < inner ℝ V (coordinateToEuclidean (Y x - Y p)) + 2 * h := by
    intro x hx
    have heq : coordinateToEuclidean (Y x - Y p) = (Q x : 𝔼) - (Q p : 𝔼) := by
      rw [map_sub]
      exact congrFun hactual x ▸ congrFun hactual p ▸ rfl
    rw [heq]
    have hab := (abs_le.mp (localSlab x hx)).1
    linarith
  intro w
  have hgrad := stable_immersed_positive_height_gradient g smooth isometric reg minimal
    nonpositive stable p positive compact V (2 * h) hside w
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w =
      coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w) := by
    have hp_eq : (chartAt ℂ p) p = p.1 := rfl
    have hev : (Y ∘ (chartAt ℂ p).symm) =ᶠ[𝓝 p.1]
        (fun z => surfaceCartesianEquiv (Q z : 𝔼)) := by
      filter_upwards [(chartAt ℂ p).open_target.mem_nhds
        ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
      have hsym : ((chartAt ℂ p).symm z : ℂ) = z := (chartAt ℂ p).right_inv hz
      change surfaceCartesianEquiv (Q ((chartAt ℂ p).symm z : ℂ) : 𝔼) = _
      rw [hsym]
    have hsmoothQ : DifferentiableAt ℝ (fun z => (Q z : 𝔼)) p.1 :=
      ((canonical_domain_extension_smoothOn hQ N (barrierRegularLocus_inside Q) p.1 p.2).contDiffAt
        (N.isOpen.mem_nhds p.2)).differentiableAt (by simp)
    have hcompF : fderiv ℝ (fun z => surfaceCartesianEquiv (Q z : 𝔼)) p.1 =
        surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ (fun z => (Q z : 𝔼)) p.1) :=
      (surfaceCartesianEquiv.hasFDerivAt.comp p.1 hsmoothQ.hasFDerivAt).fderiv
    rw [hactual]
    have hmf1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) p :
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        fderiv ℝ (fun z : ℂ => (Q z : EuclideanSpace ℝ (Fin 3))) p.1 :=
      Eq.trans (mfderiv_restrict_open (fun z : ℂ => (Q z : EuclideanSpace ℝ (Fin 3))) N p)
        mfderiv_eq_fderiv
    have hmf2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) p) w =
        fderiv ℝ (fun z : ℂ => (Q z : EuclideanSpace ℝ (Fin 3))) p.1 w :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) hmf1
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) p) w = _
    rw [hmf2, hp_eq, hev.fderiv_eq, hcompF, ContinuousLinearMap.comp_apply]
    exact (surfaceEuclidean_toCartesian _).symm
  rw [hmf, real_inner_comm] at hgrad
  convert hgrad using 1
  ring

/-- Intrinsic-ball tilted graph with embedded component inclusion over any unit plane `V^⊥`
(wraps `stable_immersed_tilted_graph` + `smooth_immersed_graph_component`). -/
theorem barrier_regular_intrinsic_tilted_graph_component
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0 < R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1) {κ ρ : ℝ} (nonnegativeκ : 0 ≤ κ)
    (tiltP : ChartTilt (regularLocusCartesian Q) V κ p)
    (positiveρ : 0 < ρ) (inside : ρ ≤ 1 / 4096)
    (tilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2) :
    let rG := R / universalStableCurvatureConstant * (ρ / 16)
    ∃ f : normalReferencePlane V → barrierRegularLocus Q, f 0 = p ∧
      IsEmbedding (fun u : ball (0 : normalReferencePlane V) rG => (Q (f u) : 𝔼)) ∧
      connectedComponentIn {x : barrierRegularLocus Q | dist (Q x : 𝔼) (Q p : 𝔼) < rG / 4} p ⊆
        f '' ball (0 : normalReferencePlane V) (rG / 2) ∧
      ∀ u ∈ ball (0 : normalReferencePlane V) rG,
        riemannianEDistOf (barrierRegularMetric hQ) p (f u) ≤ ENNReal.ofReal R ∧
        (normalReferencePlane V).orthogonalProjectionOnto ((Q (f u) : 𝔼) - (Q p : 𝔼)) = u ∧
        ContMDiffAt 𝓘(ℝ, normalReferencePlane V) 𝓘(ℝ, ℂ) ∞ f u ∧
        ContDiffAt ℝ ∞ (fun w => (Q (f w) : 𝔼)) u ∧
        (∀ v, ‖fderiv ℝ (fun w => (Q (f w) : 𝔼)) u v‖ ≤ 2 * ‖v‖) ∧
        ∀ v, |⟪fderiv ℝ (fun w => (Q (f w) : 𝔼)) u v, V⟫| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖v‖ := by
  intro rG
  have _ := (barrier_regular_locus_data hδ U hU hγ hq hQ harmonic).2.1
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let Y : N → Fin 3 → ℝ := regularLocusCartesian Q
  obtain ⟨smooth, isometric, reg, minimal, nonpositive, stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have hactual : coordinateToEuclidean ∘ Y = (fun x : N => (Q x : 𝔼)) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  obtain ⟨f, hcenter, hgraph⟩ := stable_immersed_tilted_graph g smooth isometric reg minimal
    nonpositive stable p positive compact unit nonnegativeκ tiltP positiveρ inside tilt
  have hCpos : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  have hrGpos : 0 < rG := by dsimp [rG]; positivity
  obtain ⟨hemb, hcomp⟩ := smooth_immersed_graph_component smooth unit
    (ρ := rG / 4) (r := rG) (by positivity) (by linarith) hcenter
    (fun u hu => (hgraph u hu).2.2.1) (fun u hu => (hgraph u hu).2.1)
  refine ⟨f, hcenter, ?_, ?_, ?_⟩
  · simpa only [Y, surfaceEuclidean_toCartesian] using hemb
  · simpa only [Y, surfaceEuclidean_toCartesian] using hcomp
  · intro u hu
    obtain ⟨hd, hproj, hsf, hsg, hspd, hslp⟩ := hgraph u hu
    refine ⟨hd, ?_, hsf, ?_, ?_, ?_⟩
    · simpa only [Y, map_sub, surfaceEuclidean_toCartesian] using hproj
    · simpa only [Y, surfaceEuclidean_toCartesian] using hsg
    · simpa only [Y, surfaceEuclidean_toCartesian] using hspd
    · simpa only [Y, surfaceEuclidean_toCartesian] using hslp

/-- **X24: Localized intrinsic-ball small-slope thin-slab graph** over ANY unit normal `V` and
ANY target slope `s ∈ (0, 1]` (no global slab assumption). -/
theorem barrier_regular_intrinsic_small_slope_graph
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0 < R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1) {h s : ℝ} (positiveH : 0 < h)
    (positiveS : 0 < s) (hs1 : s ≤ 1)
    (localSlab : ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R →
      |⟪V, (Q x : 𝔼) - (Q p : 𝔼)⟫| ≤ h)
    (thin : h ≤ s * R / (10000000 * universalStableCurvatureConstant)) :
    let rG := R / universalStableCurvatureConstant * (s / 163577856)
    ∃ f : normalReferencePlane V → barrierRegularLocus Q, f 0 = p ∧
      IsEmbedding (fun u : ball (0 : normalReferencePlane V) rG => (Q (f u) : 𝔼)) ∧
      connectedComponentIn {x : barrierRegularLocus Q | dist (Q x : 𝔼) (Q p : 𝔼) < rG / 4} p ⊆
        f '' ball (0 : normalReferencePlane V) (rG / 2) ∧
      ∀ u ∈ ball (0 : normalReferencePlane V) rG,
        riemannianEDistOf (barrierRegularMetric hQ) p (f u) ≤ ENNReal.ofReal R ∧
        (normalReferencePlane V).orthogonalProjectionOnto ((Q (f u) : 𝔼) - (Q p : 𝔼)) = u ∧
        ContMDiffAt 𝓘(ℝ, normalReferencePlane V) 𝓘(ℝ, ℂ) ∞ f u ∧
        ContDiffAt ℝ ∞ (fun w => (Q (f w) : 𝔼)) u ∧
        (∀ v, ‖fderiv ℝ (fun w => (Q (f w) : 𝔼)) u v‖ ≤ 2 * ‖v‖) ∧
        ∀ v, |⟪fderiv ℝ (fun w => (Q (f w) : 𝔼)) u v, V⟫| ≤ s * ‖v‖ := by
  intro rG
  have hCpos : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  let κ := 65536 * universalStableCurvatureConstant * h / R
  let ρ := s / 10223616
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρin : ρ ≤ 1 / 4096 := by dsimp [ρ]; linarith
  have hκbound : κ ≤ s / 150 := by
    dsimp [κ]
    have hmul := (le_div_iff₀ (by positivity : 0 < 10000000 * universalStableCurvatureConstant)).mp thin
    rw [div_le_div_iff₀ positive (by norm_num : (0 : ℝ) < 150)]
    nlinarith
  have hKbound : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ s / 2 := by
    dsimp [ρ]
    nlinarith
  have htilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2 := by
    linarith
  have htiltP := barrier_regular_local_slab_chartTilt hδ U hU flat hγ hq hQ core harmonic p
    positive compact V positiveH localSlab
  have hrGeq : R / universalStableCurvatureConstant * (ρ / 16) = rG := by
    dsimp [ρ, rG]; ring
  obtain ⟨f, hcenter, hemb, hcomp, hgraph⟩ :=
    barrier_regular_intrinsic_tilted_graph_component hδ U hU flat hγ hq hQ core harmonic p
      positive compact unit hκ0 htiltP hρ0 hρin htilt
  rw [hrGeq] at hemb hcomp hgraph
  refine ⟨f, hcenter, hemb, hcomp, fun u hu => ?_⟩
  obtain ⟨hd, hproj, hsf, hsg, hspd, hslp⟩ := hgraph u hu
  refine ⟨hd, hproj, hsf, hsg, hspd, fun v => ?_⟩
  exact (hslp v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

/-- **X23 + X24 combined:** From a localized intrinsic-ball slab in a slightly tilted unit
direction `V_s` (`‖V_s - verticalUnit‖ ≤ θ_tilt`), produces a **horizontal** smooth graph over
the base plane `verticalUnit^⊥` with slope `≤ s`, `ChartTilt`, `LocallyInjectiveAt`, embedding,
and component inclusion. -/
theorem barrier_regular_intrinsic_tilted_slab_horizontal_graph
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0 < R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R)})
    {V_s : SurfaceEuclideanSpace} {h θ_tilt s : ℝ} (positiveH : 0 < h)
    (positiveS : 0 < s) (hs1 : s < 1)
    (localSlab : ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal R →
      |⟪V_s, (Q x : 𝔼) - (Q p : 𝔼)⟫| ≤ h)
    (htiltV : ‖verticalUnit - V_s‖ ≤ θ_tilt)
    (hθ : θ_tilt ≤ s / 300)
    (thin : h ≤ s * R / (20000000 * universalStableCurvatureConstant)) :
    let rG := R / universalStableCurvatureConstant * (s / 163577856)
    ∃ f : ℂ → barrierRegularLocus Q,
      f (spatialGraphProjection 0 1 (regularLocusCartesian Q p)) = p ∧
      ∀ z ∈ ball (spatialGraphProjection 0 1 (regularLocusCartesian Q p)) rG,
        riemannianEDistOf (barrierRegularMetric hQ) p (f z) ≤ ENNReal.ofReal R ∧
        spatialGraphProjection 0 1 (regularLocusCartesian Q (f z)) = z ∧
        ContinuousAt f z ∧
        ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (f w)) z ∧
        (∀ v, |fderiv ℝ (fun w => regularLocusCartesian Q (f w) 2) z v| ≤ s * ‖v‖) ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit s (f z) ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y))
          (f z) := by
  intro rG
  have hCpos : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  let κ₀ := 65536 * universalStableCurvatureConstant * h / R
  let κ := κ₀ + ‖verticalUnit - V_s‖
  let ρ := s / 10223616
  have hκ0 : 0 ≤ κ := add_nonneg (by dsimp [κ₀]; positivity) (norm_nonneg _)
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρin : ρ ≤ 1 / 4096 := by dsimp [ρ]; linarith
  have hκ₀bound : κ₀ ≤ s / 300 := by
    dsimp [κ₀]
    have hmul := (le_div_iff₀ (by positivity : 0 < 20000000 * universalStableCurvatureConstant)).mp thin
    rw [div_le_div_iff₀ positive (by norm_num : (0 : ℝ) < 300)]
    nlinarith
  have hκbound : κ ≤ s / 150 := by
    change κ₀ + ‖verticalUnit - V_s‖ ≤ s / 150
    linarith [hκ₀bound, htiltV, hθ]
  have hKbound : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ s / 2 := by
    dsimp [ρ]
    nlinarith
  have htilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2 := by
    linarith
  have htrans : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) < 1 := by
    linarith
  have htiltVs := barrier_regular_local_slab_chartTilt hδ U hU flat hγ hq hQ core harmonic p
    positive compact V_s positiveH localSlab
  have htiltVert : ChartTilt (regularLocusCartesian Q) verticalUnit κ p :=
    chartTilt_of_unit_perturb htiltVs
  have hrGeq : R / universalStableCurvatureConstant * (ρ / 16) = rG := by
    dsimp [ρ, rG]; ring
  obtain ⟨f, hcenter, hsheet⟩ := barrier_regular_locus_horizontal_tilted_sheet hδ U hU flat hγ hq
    hQ core harmonic p positive compact hκ0 htiltVert hρ0 hρin htilt htrans
  rw [hrGeq] at hsheet
  refine ⟨f, hcenter, fun z hz => ?_⟩
  obtain ⟨hd, hproj, hcont, hsm, hslp, htiltZ, hinjZ⟩ := hsheet z hz
  refine ⟨hd, hproj, hcont, hsm, fun v => (hslp v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)), ?_, hinjZ⟩
  intro w
  exact (htiltZ w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Domain

/-! ### 3. Unconditionally immersed foot-linking (`T_I` + `LoopLinkingFoot`) -/

/-- **Unconditionally immersed CM foot-linking configuration.**
Combines `tube_pushoff_stable_disk_immersed` (unconditional `T_I`) with
`loop_linking_pushoff_tangent`, `loop_linking_pushoff_single_crossing`, and
`loop_linking_traced_disk_meets_segment`: for every small `ℓ`, the unconditionally immersed F6
Morrey disk (`(barrierRegularLocus Q : Set ℂ) = ball 0 1`) meets the foot segment
`[φ z₀, φ z₀ + e]` at an interior point `z_hit ∈ ball 0 1` (and avoids `range (X)`). -/
theorem tube_pushoff_immersed_disk_meets_foot_segment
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
    (surface : ∀ z ∈ closedBall (0:ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n 0 ∈ Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0:ℂ) 1) (immersed₀ : Injective (fderiv ℝ φ z₀)) {e : 𝔼}
    (outward : 0 < ⟪n z₀, e⟫)
    (only : ∀ z ∈ closedBall (0:ℂ) 1, ∀ t ∈ Icc (0:ℝ) 1, φ z = φ z₀ + t • e → z = z₀ ∧ t = 0)
    (μ : Path (φ z₀ + e) (φ z₀)) (onSurface : ∀ t, μ t ∈ range (coordinateToEuclidean ∘ Y)) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6 * ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          (∀ θ, infDist (γU θ : 𝔼) (range (coordinateToEuclidean ∘ Y)) = 3 * ℓ) ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0:ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0:ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1 ∧
              ∃ z_hit ∈ ball (0:ℂ) 1, (Q z_hit : 𝔼) ∈ openSegment ℝ (φ z₀) (φ z₀ + e) := by
  obtain ⟨ℓ₁, hℓ₁, hTI⟩ := tube_pushoff_stable_disk_immersed embedded regular minimal hR
    transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  obtain ⟨ℓ₂, hℓ₂, hPush⟩ := tube_pushoff_disk embedded regular hΩ clopen smoothφ smoothn surface
    inside injective immersed side
  have htang := loop_linking_pushoff_tangent embedded regular smoothφ surface
  have hunitNear : ∀ᶠ z in 𝓝 z₀, ‖n z‖ = 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    obtain ⟨m, -, hn⟩ := surface z (ball_subset_closedBall hz)
    exact hn.1
  have htangNear : ∀ᶠ z in 𝓝 z₀, ∀ v, ⟪n z, fderiv ℝ φ z v⟫ = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    exact htang z hz
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨ℓ₃, hℓ₃, hCross⟩ := loop_linking_pushoff_single_crossing (smoothφ.of_le htwo)
    (smoothn.of_le htwo) hz₀ hunitNear htangNear immersed₀ outward only
  -- Keep the boundary `γU` away from `[φ z₀, φ z₀ + e]` so the hit point lies in `ball 0 1`.
  have hSegComp : IsCompact (segment ℝ (φ z₀) (φ z₀ + e)) := by
    rw [segment_eq_image', add_sub_cancel_left]
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hSphComp : IsCompact (φ '' sphere (0:ℂ) 1) :=
    (isCompact_sphere (0:ℂ) 1).image smoothφ.continuous
  have hDisjSph : Disjoint (φ '' sphere (0:ℂ) 1) (segment ℝ (φ z₀) (φ z₀ + e)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hmem
    rw [segment_eq_image', add_sub_cancel_left] at hmem
    obtain ⟨t, ht, hEq⟩ := hmem
    obtain ⟨rfl, -⟩ := only w (sphere_subset_closedBall hw) t ht hEq.symm
    have h1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have h2 : ‖w‖ < 1 := mem_ball_zero_iff.mp hz₀
    linarith
  obtain ⟨d₀, hd₀pos, hd₀sep⟩ := hDisjSph.exists_thickenings hSphComp hSegComp.isClosed
  refine ⟨min (min ℓ₁ ℓ₂) (min ℓ₃ (d₀ / 3)),
    lt_min (lt_min hℓ₁ hℓ₂) (lt_min hℓ₃ (by positivity)), fun ℓ hℓ hℓ' => ?_⟩
  have h1 : ℓ < ℓ₁ := hℓ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ℓ < ℓ₂ := hℓ'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ℓ < ℓ₃ := hℓ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : 3 * ℓ < d₀ := by
    have := hℓ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨h, γU, hγ, formula, loopDist, -, -, -, -, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, -, -,
    hReg⟩ := hTI ℓ hℓ h1
  obtain ⟨disk, -, -⟩ := hPush ℓ hℓ h2
  obtain ⟨z₁, hz₁, hiff, htransv⟩ := hCross ℓ hℓ h3
  have hSdiff : Differentiable ℝ (fun w => φ w + (3 * ℓ) • n w) :=
    (smoothφ.add (smoothn.const_smul (3 * ℓ))).differentiable (by simp)
  have hbd : ∀ θ : loopCircle,
      (γU θ : 𝔼) = φ (orientationRay θ) + (3 * ℓ) • n (orientationRay θ) := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show ((t : ℝ) : loopCircle) = ((t : ℝ) : OrientationCircle) from rfl,
      loop_linking_orientationRay_coe t]
    exact formula t
  have hoff : ∀ x ∈ Ω, ∀ t, x ≠ μ t := fun x hx t he => (hsub hx).2 (he ▸ onSurface t)
  have hqΩ : ∀ z : closedDisk, (q z : 𝔼) ∈ Ω := fun z => by
    rw [← hQ.1 z]
    exact (inΩB z z.2).1
  obtain ⟨z_d, hz_seg⟩ := loop_linking_traced_disk_meets_segment hq.trace hSdiff hbd μ
    (fun z t => hoff _ (hqΩ z) t)
    (fun t z hz => hoff _ (disk z hz).1 t)
    {z₁}
    (fun z hz => by rw [Finset.mem_singleton] at hz; rw [hz]; exact mem_ball_zero_iff.mp hz₁)
    (by simp)
    (fun z hz => by rw [Finset.mem_singleton]; exact hiff z hz)
    (fun z hz ζ s hs => by
      rw [Finset.mem_singleton] at hz; rw [hz] at hs; rw [add_sub_cancel_left] at hs
      exact htransv ζ s hs)
  have hQz_seg : (Q z_d.1 : 𝔼) ∈ segment ℝ (φ z₀) (φ z₀ + e) := by
    have hEq : (Q z_d.1 : 𝔼) = (q z_d : 𝔼) := congrArg Subtype.val (hQ.1 z_d)
    rwa [hEq]
  have hz_ball : z_d.1 ∈ ball (0:ℂ) 1 := by
    by_contra hnot
    have hwsph : z_d.1 ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hle : ‖z_d.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z_d.2
      rw [mem_ball_zero_iff] at hnot
      linarith
    obtain ⟨θ, hθ⟩ := morrey_extension_boundary_mem_range hq hQ hwsph
    have hQeq : (Q z_d.1 : 𝔼) = (γU θ : 𝔼) := congrArg Subtype.val hθ.symm
    rw [hbd θ] at hQeq
    have hray : orientationRay θ ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, orientationRay_norm]
    obtain ⟨-, -, hunit, -⟩ := surface (orientationRay θ) (sphere_subset_closedBall hray)
    have hdist : dist (Q z_d.1 : 𝔼) (φ (orientationRay θ)) < d₀ := by
      rw [hQeq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        hunit, mul_one]
      exact h4
    have h1m : (Q z_d.1 : 𝔼) ∈ thickening d₀ (φ '' sphere (0:ℂ) 1) :=
      mem_thickening_iff.mpr ⟨φ (orientationRay θ), ⟨orientationRay θ, hray, rfl⟩, hdist⟩
    have h2m : (Q z_d.1 : 𝔼) ∈ thickening d₀ (segment ℝ (φ z₀) (φ z₀ + e)) :=
      self_subset_thickening hd₀pos _ hQz_seg
    exact Set.disjoint_left.mp hd₀sep h1m h2m
  have hz_open : (Q z_d.1 : 𝔼) ∈ openSegment ℝ (φ z₀) (φ z₀ + e) := by
    refine mem_openSegment_of_ne_left_right ?_ ?_ hQz_seg
    · intro hEq
      have hΩm := (inΩB z_d.1 z_d.2).1
      exact hoff _ hΩm 1 (by rw [μ.target]; exact hEq.symm)
    · intro hEq
      have hΩm := (inΩB z_d.1 z_d.2).1
      exact hoff _ hΩm 0 (by rw [μ.source]; exact hEq.symm)
  exact ⟨h, γU, hγ, formula, loopDist, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, hReg, z_d.1,
    hz_ball, hz_open⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.barrier_regular_edist_le_riemannianEDist
#print axioms TwoAxisHelicoid.barrier_regular_dist_le_riemannianEDist
#print axioms TwoAxisHelicoid.barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds
#print axioms TwoAxisHelicoid.barrier_regular_intrinsic_ball_isCompact_of_extrinsic_dist
#print axioms TwoAxisHelicoid.barrier_regular_intrinsic_ball_isCompact_of_curve_length
#print axioms TwoAxisHelicoid.barrier_regular_path_speed_eq
#print axioms TwoAxisHelicoid.chartTilt_of_unit_perturb
#print axioms TwoAxisHelicoid.otherHalf_slab_vertical_gap_le
#print axioms TwoAxisHelicoid.barrier_regular_curvature_of_extrinsic_dist
#print axioms TwoAxisHelicoid.barrier_regular_local_slab_chartTilt
#print axioms TwoAxisHelicoid.barrier_regular_intrinsic_tilted_graph_component
#print axioms TwoAxisHelicoid.barrier_regular_intrinsic_small_slope_graph
#print axioms TwoAxisHelicoid.barrier_regular_intrinsic_tilted_slab_horizontal_graph
#print axioms TwoAxisHelicoid.tube_pushoff_immersed_disk_meets_foot_segment
