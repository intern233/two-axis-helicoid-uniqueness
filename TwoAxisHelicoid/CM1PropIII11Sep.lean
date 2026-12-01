import TwoAxisHelicoid.CM1PropIII11SepFoot
import TwoAxisHelicoid.CM1PushoffIsolate
import TwoAxisHelicoid.OtherHalfDiskData
import TwoAxisHelicoid.OtherHalfThinGraph
import TwoAxisHelicoid.HarmonicClosedDiskHull
import TwoAxisHelicoid.TubeLiftContinuation
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# CM I Proposition III.1.1 — Stage 2B: F6 Barrier Graph Separation & Three-Component Middle Sandwich

Non-circular F6-only barrier separation for thin-slab minimal disk components (zero imports of
`CM1PropI016NBA*` or `ThinSlabPropII13CM1Bridge`):

* `cm1_propIII11_f6_barrier_separates_components`: given two points `a₀, b₀ ∈ U_loc ∩ ball c (R / 17)`
  lying in distinct components of `U_loc ∩ ball c R` (inside an ambient transverse closed minimal disk
  `U_loc ⊆ ball x_loc R_loc` in a thin horizontal slab `{|x₃ - c 2| ≤ h_slab}`), produces a smooth
  horizontal barrier graph `v : ball (π c) (0.85 * R) → ℝ` with `|v - c 2| ≤ 2 * h_slab`,
  `‖∇v‖ ≤ 1 / 1000`, avoiding ALL of `Y '' U_loc`, and strictly separating `a₀` from `b₀`
  (`σ * Y a₀ 2 < σ * v (π (Y a₀))` and `σ * v (π (Y b₀)) < σ * Y b₀ 2` for `σ ∈ {1, -1}`).
* `cm1_propIII11_three_components_middle_sandwich`: given three points `p₁, p₂, p₃ ∈ U_loc ∩ ball c (R / 17)`
  in pairwise distinct components of `U_loc ∩ ball c R`, orders them (up to relabeling) as
  `q_bot, q_mid, q_top` sandwiched by two smooth barrier graphs `v_lo, v_hi` on `ball (π c) (0.85 * R)`
  avoiding all of `Y '' U_loc`: `q_bot < v_lo < q_mid < v_hi < q_top`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Universal thin-slab ratio `h_slab / R` guaranteeing F6 barrier small-slope graphing (`‖∇v‖ ≤ 1 / 1000`). -/
def cm1PropIII11SepSlabRatio : ℝ := 1 / (10 ^ 13 * universalStableCurvatureConstant)

lemma cm1PropIII11SepSlabRatio_pos : 0 < cm1PropIII11SepSlabRatio := by
  have hC : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  unfold cm1PropIII11SepSlabRatio; positivity

/-! ### 1. Disk-isolated unconditionally immersed F6 foot-linking -/

/-- Disk-isolated version of `tube_pushoff_immersed_disk_meets_foot_segment`, using
`cm1_disk_isolated_TI_pushoff_with_escape_path` so extraneous components of `M \ U_loc` cannot
interfere with the F6 barrier disk `Q`. -/
private theorem cm1_propIII11_disk_isolated_meets_foot_segment
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {S_disk : Set 𝔼} {r_iso : ℝ} (hr_iso : 0 < r_iso)
    (hS_closed : IsClosed S_disk) (hS_sub : S_disk ⊆ range (coordinateToEuclidean ∘ Y))
    (hInfEq : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
      (fun z => infDist z S_disk) =ᶠ[𝓝 y] (fun z => infDist z (range (coordinateToEuclidean ∘ Y))))
    (hMemEq : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
      ∀ᶠ z in 𝓝 y, z ∈ range (coordinateToEuclidean ∘ Y) ↔ z ∈ S_disk)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ ball x₀ R \ S_disk)
    (clopen : IsOpen ((ball x₀ R \ S_disk) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      φ z ∈ S_disk ∧ TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0 : ℂ) 1))
    (immersed : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (immersed₀ : Injective (fderiv ℝ φ z₀)) {e : 𝔼}
    (outward : 0 < ⟪n z₀, e⟫)
    (only : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ z = φ z₀ + t • e → z = z₀ ∧ t = 0)
    (μ : Path (φ z₀ + e) (φ z₀)) (onSurface : ∀ t, μ t ∈ S_disk) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier S_disk Ω x₀ R (6 * ℓ) (tubeBarrier Ω S_disk x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          (∀ θ, infDist (γU θ : 𝔼) S_disk = 3 * ℓ) ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0 : ℂ) 1,
                tubeBarrier Ω S_disk x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0 : ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1 ∧
              ∃ z_hit ∈ ball (0 : ℂ) 1, (Q z_hit : 𝔼) ∈ openSegment ℝ (φ z₀) (φ z₀ + e) := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXclosed : IsClosed (range X) := tube_surface_isClosed embedded
  obtain ⟨ℓ₁, hℓ₁, hTI⟩ := cm1_disk_isolated_TI_pushoff_with_escape_path embedded regular minimal hR
    transverse hr_iso hS_closed hS_sub hInfEq hMemEq hΩ hsub clopen smoothφ smoothn surface inside
    injective immersed side
  -- Push-off disk into `Ω' := Ω \ range X ⊆ Ω`.
  let Ω' : Set 𝔼 := Ω \ range X
  have hΩ'_open : IsOpen Ω' := hΩ.sdiff hXclosed
  have hΩ'_clopen : IsOpen ((ball x₀ R \ range X) \ Ω') := by
    have hEq : (ball x₀ R \ range X) \ Ω' = ((ball x₀ R \ S_disk) \ Ω) \ range X := by
      ext y; constructor
      · rintro ⟨⟨hyB, hyX⟩, hyNot⟩
        exact ⟨⟨⟨hyB, fun hyS => hyX (hS_sub hyS)⟩, fun hyΩ => hyNot ⟨hyΩ, hyX⟩⟩, hyX⟩
      · rintro ⟨⟨⟨hyB, -⟩, hyNotΩ⟩, hyX⟩
        exact ⟨⟨hyB, hyX⟩, fun h => hyNotΩ h.1⟩
    rw [hEq]; exact clopen.sdiff hXclosed
  have hside' : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω' := by
    obtain ⟨m₀, hm₀, -, hn₀⟩ := surface 0 (by simp)
    obtain ⟨r_p, hr_p, hpush0⟩ := tube_pushoff_compact embedded regular (isCompact_singleton (x := m₀))
    filter_upwards [side, Ioo_mem_nhdsGT hr_p] with s hsΩ hs_pos
    refine ⟨hsΩ, fun hmemX => ?_⟩
    have hd := (hpush0 m₀ (mem_singleton m₀) (n 0) hn₀ s (by rw [abs_of_pos hs_pos.1]; exact hs_pos.2)).1
    rw [← hm₀] at hd
    have h0 : infDist (φ 0 + s • n 0) (range X) = 0 := infDist_zero_of_mem hmemX
    rw [hd, abs_of_pos hs_pos.1] at h0
    exact hs_pos.1.ne' h0
  have hsurfX : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : M, φ z = X m ∧ TubeUnitNormalAt Y m (n z) := fun z hz => by
    obtain ⟨m, hm, -, hn⟩ := surface z hz; exact ⟨m, hm, hn⟩
  obtain ⟨ℓ₂, hℓ₂, hPush⟩ := tube_pushoff_disk embedded regular hΩ'_open hΩ'_clopen
    smoothφ smoothn hsurfX inside injective immersed hside'
  have htang := loop_linking_pushoff_tangent embedded regular smoothφ hsurfX
  have hunitNear : ∀ᶠ z in 𝓝 z₀, ‖n z‖ = 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    obtain ⟨m, -, hn⟩ := hsurfX z (ball_subset_closedBall hz)
    exact hn.1
  have htangNear : ∀ᶠ z in 𝓝 z₀, ∀ v, ⟪n z, fderiv ℝ φ z v⟫ = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    exact htang z hz
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨ℓ₃, hℓ₃, hCross⟩ := loop_linking_pushoff_single_crossing (smoothφ.of_le htwo)
    (smoothn.of_le htwo) hz₀ hunitNear htangNear immersed₀ outward only
  have hSegComp : IsCompact (segment ℝ (φ z₀) (φ z₀ + e)) := by
    rw [segment_eq_image', add_sub_cancel_left]
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hSphComp : IsCompact (φ '' sphere (0 : ℂ) 1) :=
    (isCompact_sphere (0 : ℂ) 1).image smoothφ.continuous
  have hDisjSph : Disjoint (φ '' sphere (0 : ℂ) 1) (segment ℝ (φ z₀) (φ z₀ + e)) := by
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
  obtain ⟨h, γU, hγ, formula, loopDist, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, hReg, -⟩ :=
    hTI ℓ hℓ h1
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
    rw [← hQ.1 z]; exact (inΩB z z.2).1
  obtain ⟨z_d, hz_seg⟩ := loop_linking_traced_disk_meets_segment hq.trace hSdiff hbd μ
    (fun z t => hoff _ (hqΩ z) t)
    (fun t z hz => hoff _ (disk z hz).1.1 t)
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
  have hz_ball : z_d.1 ∈ ball (0 : ℂ) 1 := by
    by_contra hnot
    have hwsph : z_d.1 ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hle : ‖z_d.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z_d.2
      rw [mem_ball_zero_iff] at hnot
      linarith
    obtain ⟨θ, hθ⟩ := morrey_extension_boundary_mem_range hq hQ hwsph
    have hQeq : (Q z_d.1 : 𝔼) = (γU θ : 𝔼) := congrArg Subtype.val hθ.symm
    rw [hbd θ] at hQeq
    have hray : orientationRay θ ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, orientationRay_norm]
    obtain ⟨-, -, hunit, -⟩ := hsurfX (orientationRay θ) (sphere_subset_closedBall hray)
    have hdist : dist (Q z_d.1 : 𝔼) (φ (orientationRay θ)) < d₀ := by
      rw [hQeq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        hunit, mul_one]
      exact h4
    have h1m : (Q z_d.1 : 𝔼) ∈ thickening d₀ (φ '' sphere (0 : ℂ) 1) :=
      mem_thickening_iff.mpr ⟨φ (orientationRay θ), ⟨orientationRay θ, hray, rfl⟩, hdist⟩
    have h2m : (Q z_d.1 : 𝔼) ∈ thickening d₀ (segment ℝ (φ z₀) (φ z₀ + e)) :=
      self_subset_thickening hd₀pos _ hQz_seg
    exact Set.disjoint_left.mp hd₀sep h1m h2m
  have hz_open : (Q z_d.1 : 𝔼) ∈ openSegment ℝ (φ z₀) (φ z₀ + e) := by
    refine mem_openSegment_of_ne_left_right ?_ ?_ hQz_seg
    · intro hEq
      exact hoff _ (inΩB z_d.1 z_d.2).1 1 (by rw [μ.target]; exact hEq.symm)
    · intro hEq
      exact hoff _ (inΩB z_d.1 z_d.2).1 0 (by rw [μ.source]; exact hEq.symm)
  exact ⟨h, γU, hγ, formula, loopDist, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, hReg, z_d.1,
    hz_ball, hz_open⟩

/-! ### 2. Main F6 barrier graph separation theorem -/

private lemma cm1_propIII11_verticalUnit_inner (x : 𝔼) :
    ⟪verticalUnit, x⟫ = surfaceCartesianEquiv x 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [verticalUnit, surfaceCartesianEquiv, dotProduct, Fin.sum_univ_three]

private lemma cm1_propIII11_euclid_dist_le_proj_add_z (a b : Fin 3 → ℝ) :
    dist (coordinateToEuclidean a) (coordinateToEuclidean b) ≤
      ‖spatialGraphProjection 0 1 (a - b)‖ + |a 2 - b 2| := by
  have hsq : dist (coordinateToEuclidean a) (coordinateToEuclidean b) ^ 2 =
      ‖spatialGraphProjection 0 1 (a - b)‖ ^ 2 + |a 2 - b 2| ^ 2 := by
    rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change ‖a 0 - b 0‖ ^ 2 + ‖a 1 - b 1‖ ^ 2 + ‖a 2 - b 2‖ ^ 2 =
      (a 0 - b 0) * (a 0 - b 0) + (a 1 - b 1) * (a 1 - b 1) + |a 2 - b 2| ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hnn1 : 0 ≤ dist (coordinateToEuclidean a) (coordinateToEuclidean b) := dist_nonneg
  have hnn2 : 0 ≤ ‖spatialGraphProjection 0 1 (a - b)‖ := norm_nonneg _
  have hnn3 : 0 ≤ |a 2 - b 2| := abs_nonneg _
  nlinarith only [hsq, hnn1, hnn2, hnn3]

/-- **F6 barrier graph separating two disjoint thin-slab components**: given an ambient transverse
closed minimal disk `U_loc ⊆ ball x_loc R_loc` in a thin horizontal slab `{|x₃ - c 2| ≤ h_slab}`
(`h_slab ≤ cm1PropIII11SepSlabRatio * R`) and two points `a₀, b₀ ∈ U_loc ∩ ball c (R / 17)` in
distinct components of `U_loc ∩ ball c R`, produces a smooth horizontal barrier graph
`v : ball (π c) (0.85 * R) → ℝ` with `|v - c 2| ≤ 2 * h_slab`, `‖∇v‖ ≤ 1 / 1000`, avoiding ALL of
`Y '' U_loc`, and strictly separating `a₀` from `b₀`. -/
theorem cm1_propIII11_f6_barrier_separates_components
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x_loc : 𝔼} {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {p_loc : M} (hUloc_open : IsOpen U_loc) (hploc_mem : p_loc ∈ U_loc)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball x_loc R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere x_loc R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) x_loc = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x_loc - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {c : Fin 3 → ℝ} {R h_slab : ℝ} (hR : 0 < R)
    (hhR : h_slab ≤ cm1PropIII11SepSlabRatio * R)
    (hball_in : dist (coordinateToEuclidean c) x_loc + R < R_loc)
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2 - c 2| ≤ h_slab)
    {a₀ b₀ : M} (ha₀_U : a₀ ∈ U_loc) (hb₀_U : b₀ ∈ U_loc)
    (ha₀_near : dist (coordinateToEuclidean (Y a₀)) (coordinateToEuclidean c) < R / 17)
    (hb₀_near : dist (coordinateToEuclidean (Y b₀)) (coordinateToEuclidean c) < R / 17)
    (hsep : b₀ ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) a₀) :
    ∃ (v : ℂ → ℝ) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧
      ContDiffOn ℝ ∞ v (ball (spatialGraphProjection 0 1 c) (0.85 * R)) ∧
      (∀ w ∈ ball (spatialGraphProjection 0 1 c) (0.85 * R),
        |v w - c 2| ≤ 2 * h_slab ∧ ∀ u : ℂ, |fderiv ℝ v w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 c) (0.85 * R) →
        Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q))) ∧
      σ * Y a₀ 2 < σ * v (spatialGraphProjection 0 1 (Y a₀)) ∧
      σ * v (spatialGraphProjection 0 1 (Y b₀)) < σ * Y b₀ 2 := by
  classical
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let xc : 𝔼 := coordinateToEuclidean c
  let πc : ℂ := spatialGraphProjection 0 1 c
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp contY
  have hCge1 : (1 : ℝ) ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hCpos : 0 < universalStableCurvatureConstant := lt_of_lt_of_le zero_lt_one hCge1
  -- Step 1: Isolate `U_loc` in `ball x_loc R_loc` via `cm1_disk_isolated_collar`.
  obtain ⟨S_disk, r_iso, hr_iso, _, hS_closed, hS_sub, _, hS_ball, hInfEq, hMemEq⟩ :=
    cm1_disk_isolated_collar embedded regular hR_loc hUloc_open hploc_mem ⟨D_loc, hDloc⟩
      hUloc_maps hUloc_fr htransv_loc
  have hclU_comp : IsCompact (closure U_loc) := by
    have hcomp1 : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)).isCompact_univ
    have hEq : closure U_loc = (Subtype.val : closure U_loc → M) '' (D_loc '' univ) := by
      rw [Set.image_univ, D_loc.surjective.range_eq]; simp
    rw [hEq]; exact (hcomp1.image D_loc.continuous).image continuous_subtype_val
  -- Step 2: Generic transverse subball radius `R' ∈ (0.98 * R, 0.99 * R)` cutting out closed disks `Sa, Sb`.
  have hfr_away : ∀ q ∈ frontier U_loc, 0.99 * R < dist (X q) xc := fun q hq => by
    have hqR : dist (X q) x_loc = R_loc := mem_sphere.mp (hUloc_fr q hq)
    have htri := dist_triangle (X q) xc x_loc
    linarith only [hqR, htri, hball_in, hR]
  obtain ⟨R', hR'_Ioo, _, hsub_disk⟩ :=
    thin_slab_transverse_subball_closed_disk_generic contY regular minimal hUloc_open D_loc hDloc
      xc (r₁ := 0.98 * R) (r₂ := 0.99 * R) (by linarith only [hR]) (by linarith only [hR]) hfr_away
  have hR'_pos : 0 < R' := lt_trans (by linarith only [hR]) hR'_Ioo.1
  have ha₀_inR' : X a₀ ∈ ball xc R' := by
    rw [mem_ball]; change dist (X a₀) xc < R'
    have h1 : dist (X a₀) xc < R / 17 := ha₀_near
    linarith only [h1, hR'_Ioo.1, hR]
  have hb₀_inR' : X b₀ ∈ ball xc R' := by
    rw [mem_ball]; change dist (X b₀) xc < R'
    have h1 : dist (X b₀) xc < R / 17 := hb₀_near
    linarith only [h1, hR'_Ioo.1, hR]
  obtain ⟨hSa_open, ha₀_Sa, hSa_cl_sub, _, hSa_maps, hSa_fr, D_a, hDa⟩ :=
    hsub_disk a₀ ha₀_U ha₀_inR'
  obtain ⟨hSb_open, hb₀_Sb, hSb_cl_sub, _, _, hSb_fr, _, _⟩ :=
    hsub_disk b₀ hb₀_U hb₀_inR'
  let Sa : Set M := connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R') a₀
  let Sb : Set M := connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R') b₀
  have hSa_conn : IsPreconnected Sa := isPreconnected_connectedComponentIn
  have hdisj : Disjoint Sa Sb := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hsubR : U_loc ∩ X ⁻¹' ball xc R' ⊆ U_loc ∩ X ⁻¹' ball xc R := fun q hq =>
      ⟨hq.1, ball_subset_ball (by linarith only [hR'_Ioo.2, hR]) hq.2⟩
    have hxA' : x ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R) a₀ :=
      connectedComponentIn_mono a₀ hsubR hxA
    have hxB' : x ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R) b₀ :=
      connectedComponentIn_mono b₀ hsubR hxB
    have hEq := (connectedComponentIn_eq hxB').trans (connectedComponentIn_eq hxA').symm
    exact hsep (hEq ▸ mem_connectedComponentIn ⟨hb₀_U, ball_subset_ball (by linarith only [hR'_Ioo.2, hR]) hb₀_inR'⟩)
  -- Step 3: Steep transverse foot `(a_star, m_a, m_b, b', σ)` via `cm1_propIII11_steep_transverse_foot`!
  have hhR' : h_slab ≤ R' / 800 := by
    have hratio : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
      unfold cm1PropIII11SepSlabRatio
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
    have h1 : h_slab ≤ (1 / 10 ^ 13) * R := hhR.trans (mul_le_mul_of_nonneg_right hratio hR.le)
    linarith only [h1, hR'_Ioo.1, hR]
  obtain ⟨a_star, m_a, m_b, b', σ, hσ, ha_star_Sa0, hma_Sa, hmb_diff, hb'_Sb0,
      ha_star_near, hma_near, hmb_near, hb'_near, hseg_sub, hσ_pos, hsteep_ab, _, honly, htransv_ma⟩ :=
    cm1_propIII11_steep_transverse_foot embedded regular minimal hR'_pos hhR' hclU_comp
      hSa_open hSa_conn (hSa_cl_sub.trans subset_closure)
      (fun q hq => mem_sphere.mp (hSa_fr q hq))
      (fun q hq => hUloc_slab q (subset_closure (hSa_cl_sub hq)))
      ha₀_Sa (by have h1 : dist (X a₀) xc < R / 17 := ha₀_near; change dist (X a₀) xc < R' / 16; linarith only [h1, hR'_Ioo.1, hR])
      hSb_open (hSb_cl_sub.trans subset_closure)
      (fun q hq => mem_sphere.mp (hSb_fr q hq))
      (fun q hq => hUloc_slab q (subset_closure (hSb_cl_sub hq)))
      hb₀_Sb (by have h1 : dist (X b₀) xc < R / 17 := hb₀_near; change dist (X b₀) xc < R' / 16; linarith only [h1, hR'_Ioo.1, hR])
      hdisj
  have hh_pos : 0 < h_slab := by
    have h1 := hUloc_slab a_star (subset_closure (hSa_cl_sub (subset_closure ((connectedComponentIn_subset _ _ ha_star_Sa0).1))))
    have h2 := hUloc_slab b' (subset_closure (hSb_cl_sub (subset_closure ((connectedComponentIn_subset _ _ hb'_Sb0).1))))
    rw [abs_le] at h1 h2
    rcases hσ with rfl | rfl <;> linarith only [hσ_pos, h1.1, h1.2, h2.1, h2.2]
  -- Step 4: Smooth immersed Green sub-disk `(φ, n_use)` inside `Sa` covering `closure Sa ∩ closedBall xc (0.97 * R')`!
  let K_a : Set M := closure Sa ∩ X ⁻¹' closedBall xc (0.97 * R')
  have hKa_comp : IsCompact K_a :=
    (hclU_comp.of_isClosed_subset isClosed_closure (hSa_cl_sub.trans subset_closure)).inter_right
      (isClosed_closedBall.preimage hXcont)
  have hKa_sub : K_a ⊆ Sa := fun q hq => by
    by_contra hnot
    have hfr : q ∈ frontier Sa := ⟨hq.1, by rwa [hSa_open.interior_eq]⟩
    have hR_eq : dist (X q) xc = R' := mem_sphere.mp (hSa_fr q hfr)
    have hle : dist (X q) xc ≤ 0.97 * R' := mem_closedBall.mp hq.2
    linarith only [hR_eq, hle, hR'_pos]
  obtain ⟨φ, n_raw, hφ_sm, hnraw_sm, hφ_surf, hφ_inj_cl, hφ_inj_fd, _, hφ_sph_imm, hφ_cov, hφ_sph_miss⟩ :=
    otherHalf_closed_disk_green_immersed_data embedded.injective regular minimal
      (V := ⟨Sa, hSa_open⟩) D_a hDa hKa_comp hKa_sub
  have hma_Ka : m_a ∈ K_a := ⟨subset_closure hma_Sa, mem_closedBall.mpr (by
    have h1 : dist (X m_a) xc < R' / 2 := hma_near; linarith only [h1, hR'_pos])⟩
  obtain ⟨z₀, hz₀_ball, hz₀_eq⟩ := hφ_cov m_a hma_Ka
  obtain ⟨m_z0, _, hm_z0_eq, hn_z0⟩ := hφ_surf z₀ (ball_subset_closedBall hz₀_ball)
  have hm_z0_ma : m_z0 = m_a := embedded.injective (tube_coordinate_injective (hm_z0_eq.symm.trans hz₀_eq))
  rw [hm_z0_ma] at hn_z0
  let e_vec : 𝔼 := X m_b - X m_a
  have hinner_ne : ⟪n_raw z₀, e_vec⟫ ≠ 0 := by
    have hEq : e_vec = coordinateToEuclidean (Y m_b - Y m_a) := (map_sub coordinateToEuclidean _ _).symm
    rw [hEq]; exact htransv_ma (n_raw z₀) hn_z0
  let sgn_n : ℝ := if 0 < ⟪n_raw z₀, e_vec⟫ then 1 else -1
  let n : ℂ → 𝔼 := fun z => sgn_n • n_raw z
  have hn_sm : ContDiff ℝ ∞ n := hnraw_sm.const_smul sgn_n
  have houtward : 0 < ⟪n z₀, e_vec⟫ := by
    dsimp only [n, sgn_n]; rw [inner_smul_left, RCLike.conj_to_real]
    split_ifs with hpos
    · simpa using hpos
    · have hneg : ⟪n_raw z₀, e_vec⟫ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hinner_ne
      linarith only [hneg]
  have hφ_in_Uloc : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m ∈ U_loc, φ z = X m ∧ φ z ∈ S_disk ∧ TubeUnitNormalAt Y m (n z) := by
    intro z hz
    obtain ⟨m, hmSa, hφm, hnm⟩ := hφ_surf z hz
    have hmU : m ∈ U_loc := hSa_cl_sub (subset_closure hmSa)
    have hφS : φ z ∈ S_disk := by
      have hmem : X m ∈ X '' U_loc := ⟨m, hmU, rfl⟩
      rw [← hS_ball] at hmem; rw [hφm]; exact hmem.1
    refine ⟨m, hmU, hφm, hφS, ?_⟩
    dsimp only [n, sgn_n]; split_ifs
    · simpa only [one_smul] using hnm
    · refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, hnm.1], ?_⟩
      obtain ⟨d, hd, hmd, hperp⟩ := hnm.2
      exact ⟨d, hd, hmd, fun v => by rw [inner_smul_left, RCLike.conj_to_real, hperp v, mul_zero]⟩
  have hφ_inside : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ ball x_loc R_loc := fun z hz => by
    obtain ⟨m, hmU, hφm, -, -⟩ := hφ_in_Uloc z hz
    rw [hφm]; exact hUloc_maps hmU
  -- Step 5: Automatic positive-side component `Ω ⊆ ball x_loc R_loc \ S_disk` and path `μ` in `X '' U_loc ⊆ S_disk`.
  obtain ⟨m₀, hm₀U, hφ0, _, hn0⟩ := hφ_in_Uloc 0 (by simp)
  obtain ⟨Ω, hΩ_open, hΩ_sub, hΩ_clopen, hΩ_side⟩ :=
    cm1_disk_isolated_auto_side_component embedded regular hS_closed hS_sub (hUloc_maps hm₀U) hn0
  have hΩ_side' : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω := by
    rw [hφ0]; exact hΩ_side
  have hmb_Uloc : m_b ∈ U_loc := by
    by_contra hnot
    have hfr : m_b ∈ frontier U_loc := ⟨hmb_diff.1, by rwa [hUloc_open.interior_eq]⟩
    have hR_eq : dist (X m_b) x_loc = R_loc := mem_sphere.mp (hUloc_fr m_b hfr)
    have htri := dist_triangle (X m_b) xc x_loc
    have h1 : dist (X m_b) xc < R' / 2 := hmb_near
    linarith only [hR_eq, htri, h1, hR'_Ioo.2, hball_in, hR]
  have hma_Uloc : m_a ∈ U_loc := hSa_cl_sub (subset_closure hma_Sa)
  have hpath_Uloc : JoinedIn U_loc m_b m_a := by
    have hU_path : IsPathConnected U_loc := by
      have hEq : U_loc = (fun z : ball (0 : ℂ) 1 => (D_loc ⟨z.1, ball_subset_closedBall z.2⟩).1) '' univ := by
        ext m; constructor
        · intro hm
          let w := D_loc.symm ⟨m, subset_closure hm⟩
          have hw_ball : w.1 ∈ ball (0 : ℂ) 1 := (hDloc w).mpr (by simp [w, hm])
          refine ⟨⟨w.1, hw_ball⟩, mem_univ _, ?_⟩
          have hsub : (⟨w.1, ball_subset_closedBall hw_ball⟩ : closedBall (0 : ℂ) 1) = w := Subtype.ext rfl
          dsimp only; rw [hsub]; simp [w]
        · rintro ⟨z, -, rfl⟩
          exact (hDloc ⟨z.1, ball_subset_closedBall z.2⟩).mp z.2
      rw [hEq]
      have hball_pc : IsPathConnected (univ : Set (ball (0 : ℂ) 1)) := by
        let _instPC : PathConnectedSpace (ball (0 : ℂ) 1) :=
          isPathConnected_iff_pathConnectedSpace.mp
            ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, mem_ball_self zero_lt_one⟩)
        exact isPathConnected_univ
      exact hball_pc.image (continuous_subtype_val.comp (D_loc.continuous.comp
        (continuous_subtype_val.subtype_mk _)))
    exact hU_path.joinedIn m_b hmb_Uloc m_a hma_Uloc
  let γ_M := hpath_Uloc.somePath
  let μ : Path (φ z₀ + e_vec) (φ z₀) :=
    (γ_M.map hXcont).cast (by simp [e_vec, hz₀_eq, X]) hz₀_eq
  have hμ_onS : ∀ t, μ t ∈ S_disk := fun t => by
    have hm : γ_M t ∈ U_loc := hpath_Uloc.somePath_mem t
    have hmem : X (γ_M t) ∈ X '' U_loc := ⟨γ_M t, hm, rfl⟩
    rw [← hS_ball] at hmem; exact hmem.1
  have honly_E : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      φ z = φ z₀ + t • e_vec → z = z₀ ∧ t = 0 := by
    intro z hz t ht hEq
    obtain ⟨m, hmSa, hφm, -⟩ := hφ_surf z hz
    have hYeq : Y m = Y m_a + t • (Y m_b - Y m_a) := by
      apply tube_coordinate_injective
      rw [← hφm, hEq, hz₀_eq, map_add, map_smul, map_sub]; rfl
    obtain ⟨rfl, rfl⟩ := honly m (subset_closure hmSa) t ht hYeq
    exact ⟨hφ_inj_cl hz (ball_subset_closedBall hz₀_ball) (hφm.trans hz₀_eq.symm), rfl⟩
  have hφ_sph_far : ∀ w ∈ sphere (0 : ℂ) 1, 0.97 * R' < dist (φ w) xc := by
    intro w hw
    by_contra hle; push Not at hle
    obtain ⟨m, hmSa, hφm, -⟩ := hφ_surf w (sphere_subset_closedBall hw)
    have hmKa : m ∈ K_a := ⟨subset_closure hmSa, mem_closedBall.mpr (by
      change dist (coordinateToEuclidean (Y m)) xc ≤ 0.97 * R'
      rw [← hφm]; exact hle)⟩
    exact hφ_sph_miss w hw m hmKa hφm
  -- Step 6: Disk-isolated F6 Morrey disk `Q` avoiding `S_disk` (`X '' U_loc`) and hitting `openSegment (X m_a) (X m_b)`!
  obtain ⟨ℓ₀, hℓ₀_pos, hmeet⟩ := cm1_propIII11_disk_isolated_meets_foot_segment embedded regular minimal
    hR_loc htransv_loc hr_iso hS_closed hS_sub hInfEq hMemEq hΩ_open hΩ_sub hΩ_clopen
    hφ_sm hn_sm (fun z hz => by obtain ⟨m, -, h1, h2, h3⟩ := hφ_in_Uloc z hz; exact ⟨m, h1, h2, h3⟩)
    hφ_inside (hφ_inj_cl.mono sphere_subset_closedBall) hφ_sph_imm hΩ_side'
    hz₀_ball (hφ_inj_fd z₀ (ball_subset_closedBall hz₀_ball)) houtward honly_E μ hμ_onS
  let ℓ : ℝ := min (ℓ₀ / 2) (min (h_slab / 6) (R / 1000))
  have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓ₀_pos) (lt_min (by linarith only [hh_pos]) (by linarith only [hR]))
  have hℓ_lt : ℓ < ℓ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hℓ₀_pos)
  have h3ℓ_h : 3 * ℓ ≤ h_slab / 2 := by
    have h : ℓ ≤ h_slab / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have h3ℓ_R : 3 * ℓ ≤ 0.003 * R := by
    have h : ℓ ≤ R / 1000 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h]
  obtain ⟨h, γU, hγ, formula, _, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, hReg, z_hit, hz_hit, hhit_seg⟩ :=
    hmeet ℓ hℓ_pos hℓ_lt
  have hγU_form : ∀ θ : loopCircle,
      (γU θ : 𝔼) = φ (orientationRay θ) + (3 * ℓ) • n (orientationRay θ) := fun θ => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show ((t : ℝ) : loopCircle) = ((t : ℝ) : OrientationCircle) from rfl,
      loop_linking_orientationRay_coe t]
    exact formula t
  -- Step 7: Harmonic maximum principle bounds `Q` in `{|x₃ - c 2| ≤ 2 * h_slab}`!
  have hQ_cont : ContinuousOn (fun z => (Q z : 𝔼)) (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    exact ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
  have hQ_slab : ∀ z ∈ closedBall (0 : ℂ) 1, |surfaceCartesianEquiv (Q z : 𝔼) 2 - c 2| ≤ 2 * h_slab := by
    have hbd := harmonic_closed_disk_slab_bound (a := (0 : ℂ)) (r := 1) (c := c 2) (δ := 2 * h_slab)
      zero_lt_one hQ_cont harmonicQ (innerSL ℝ verticalUnit) fun w hw => by
        obtain ⟨θ, hθ⟩ := morrey_extension_boundary_mem_range hq hQ hw
        have hQeq : (Q w : 𝔼) = (γU θ : 𝔼) := congrArg Subtype.val hθ.symm
        rw [hQeq, hγU_form θ]
        have hray : orientationRay θ ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, orientationRay_norm]
        obtain ⟨m, hmU, hφm, -, hnm⟩ := hφ_in_Uloc _ (sphere_subset_closedBall hray)
        change |⟪verticalUnit, φ (orientationRay θ) + (3 * ℓ) • n (orientationRay θ)⟫ - c 2| ≤ 2 * h_slab
        rw [inner_add_right, inner_smul_right, hφm, cm1_propIII11_verticalUnit_inner]
        have h1 : |surfaceCartesianEquiv (X m) 2 - c 2| ≤ h_slab := by
          change |Y m 2 - c 2| ≤ h_slab
          exact hUloc_slab m (subset_closure hmU)
        have h2 : |⟪verticalUnit, n (orientationRay θ)⟫| ≤ 1 := by
          have hcs := abs_real_inner_le_norm verticalUnit (n (orientationRay θ))
          have hv1 : ‖verticalUnit‖ = 1 := by
            rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct]
            simp [verticalUnit, dotProduct, Fin.sum_univ_three]
          rw [hv1, hnm.1, mul_one] at hcs; exact hcs
        have h3 : |3 * ℓ * ⟪verticalUnit, n (orientationRay θ)⟫| ≤ 3 * ℓ := by
          rw [abs_mul, abs_of_pos (by linarith only [hℓ_pos])]
          nlinarith only [h2, hℓ_pos]
        have htri := abs_add_le (surfaceCartesianEquiv (X m) 2 - c 2)
          (3 * ℓ * ⟪verticalUnit, n (orientationRay θ)⟫)
        rw [show surfaceCartesianEquiv (X m) 2 + 3 * ℓ * ⟪verticalUnit, n (orientationRay θ)⟫ - c 2 =
            (surfaceCartesianEquiv (X m) 2 - c 2) + 3 * ℓ * ⟪verticalUnit, n (orientationRay θ)⟫ by ring]
        linarith only [htri, h1, h3, h3ℓ_h, hh_pos]
    intro z hz
    have := hbd z hz
    rwa [show innerSL ℝ verticalUnit (Q z : 𝔼) = surfaceCartesianEquiv (Q z : 𝔼) 2 from
      cm1_propIII11_verticalUnit_inner (Q z : 𝔼)] at this
  -- Step 8: Uniform local small-slope sections + `convex_exhaustion_lift` over `K := closedBall πc (0.85 * R)`!
  let K : Set ℂ := closedBall πc (0.85 * R)
  let πQ : barrierRegularLocus Q → ℂ := fun x => spatialGraphProjection 0 1 (regularLocusCartesian Q x)
  let Good : barrierRegularLocus Q → Prop := fun x => πQ x ∈ K
  let R_int : ℝ := 0.04 * R
  have hRint_pos : 0 < R_int := by dsimp only [R_int]; linarith only [hR]
  let rG : ℝ := R_int / universalStableCurvatureConstant * ((1 / 1000 : ℝ) / 163577856)
  have hrG_pos : 0 < rG := by dsimp only [rG]; positivity
  have hγU_far : ∀ θ : loopCircle, 0.94 * R < dist (γU θ : 𝔼) xc := fun θ => by
    rw [hγU_form θ]
    have hray : orientationRay θ ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, orientationRay_norm]
    have h1 := hφ_sph_far (orientationRay θ) hray
    obtain ⟨_, _, _, _, hnm⟩ := hφ_in_Uloc _ (sphere_subset_closedBall hray)
    have htri := dist_triangle (φ (orientationRay θ)) (φ (orientationRay θ) + (3 * ℓ) • n (orientationRay θ)) xc
    have hstep : dist (φ (orientationRay θ)) (φ (orientationRay θ) + (3 * ℓ) • n (orientationRay θ)) = 3 * ℓ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hnm.1, mul_one]
    linarith only [h1, htri, hstep, hR'_Ioo.1, h3ℓ_R, hR]
  have hGood_sec : ∀ x : barrierRegularLocus Q, Good x →
      ∃ f : ℂ → barrierRegularLocus Q, f (πQ x) = x ∧
        ∀ z ∈ ball (πQ x) rG,
          πQ (f z) = z ∧ ContinuousAt f z ∧
          ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (f w)) z ∧
          (∀ u : ℂ, |fderiv ℝ (fun w => regularLocusCartesian Q (f w) 2) z u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
          LocallyInjectiveAt πQ (f z) := by
    intro x hx
    have hx_ball : x.1 ∈ ball (0 : ℂ) 1 := barrierRegularLocus_inside Q x.2
    have hx_dist : dist (Q x : 𝔼) xc < 0.86 * R := by
      have h1 := cm1_propIII11_euclid_dist_le_proj_add_z (regularLocusCartesian Q x) c
      have hEq : coordinateToEuclidean (regularLocusCartesian Q x) = (Q x : 𝔼) := by
        ext j; rfl
      rw [hEq] at h1
      have hproj : ‖spatialGraphProjection 0 1 (regularLocusCartesian Q x - c)‖ ≤ 0.85 * R := by
        rw [map_sub, ← dist_eq_norm]; exact mem_closedBall.mp hx
      have hz := hQ_slab x.1 (ball_subset_closedBall hx_ball)
      have hratio : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
        unfold cm1PropIII11SepSlabRatio
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
      have hh_small : h_slab ≤ (1 / 10 ^ 13) * R := hhR.trans (mul_le_mul_of_nonneg_right hratio hR.le)
      linarith only [h1, hproj, hz, hh_small, hR]
    have hcomp_ball : IsCompact {y : barrierRegularLocus Q |
        riemannianEDistOf (barrierRegularMetric hQ) x y ≤ ENNReal.ofReal (2 * R_int)} := by
      refine barrier_regular_intrinsic_ball_isCompact_of_extrinsic_dist hq hQ hReg x (by positivity) fun θ => ?_
      have h1 := hγU_far θ
      have htri := dist_triangle (γU θ : 𝔼) (Q x : 𝔼) xc
      rw [dist_comm (γU θ : 𝔼) (Q x : 𝔼)] at htri
      dsimp only [R_int]; linarith only [h1, hx_dist, htri, hR]
    have hlocal_slab : ∀ y : barrierRegularLocus Q,
        riemannianEDistOf (barrierRegularMetric hQ) x y ≤ ENNReal.ofReal R_int →
        |⟪verticalUnit, (Q y : 𝔼) - (Q x : 𝔼)⟫| ≤ 4 * h_slab := fun y _ => by
      rw [inner_sub_right, cm1_propIII11_verticalUnit_inner, cm1_propIII11_verticalUnit_inner]
      have hy := hQ_slab y.1 (ball_subset_closedBall (barrierRegularLocus_inside Q y.2))
      have hx' := hQ_slab x.1 (ball_subset_closedBall hx_ball)
      rw [abs_le] at hy hx' ⊢
      constructor <;> linarith only [hy.1, hy.2, hx'.1, hx'.2]
    have hthin_hyp : 4 * h_slab ≤ (1 / 1000 : ℝ) * R_int / (20000000 * universalStableCurvatureConstant) := by
      have h1 : 4 * h_slab ≤ 4 * (cm1PropIII11SepSlabRatio * R) := by linarith only [hhR]
      refine h1.trans ?_
      unfold cm1PropIII11SepSlabRatio
      dsimp only [R_int]
      rw [show 4 * (1 / (10 ^ 13 * universalStableCurvatureConstant) * R) =
          (4 * R) / (10 ^ 13 * universalStableCurvatureConstant) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hR, hCpos]
    obtain ⟨f, hcenter, hf⟩ := barrier_regular_intrinsic_tilted_slab_horizontal_graph
      h.smooth h.positive h.mem_positive h.flat hγ hq hQ coreQ harmonicQ x hRint_pos hcomp_ball
      (V_s := verticalUnit) (h := 4 * h_slab) (θ_tilt := 0) (s := 1 / 1000)
      (by linarith only [hh_pos]) (by norm_num) (by norm_num)
      hlocal_slab (by simp) (by norm_num) hthin_hyp
    exact ⟨f, hcenter, fun z hz => by
      obtain ⟨-, h1, h2, h3, h4, -, h5⟩ := hf z hz
      exact ⟨h1, h2, h3, h4, h5⟩⟩
  let σ_sec : barrierRegularLocus Q → ℂ → barrierRegularLocus Q := fun x =>
    if hx : Good x then Classical.choose (hGood_sec x hx) else fun _ => x
  have hσ_spec : ∀ x (hx : Good x),
      σ_sec x (πQ x) = x ∧
      ∀ z ∈ ball (πQ x) rG,
        πQ (σ_sec x z) = z ∧ ContinuousAt (σ_sec x) z ∧
        ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (σ_sec x w)) z ∧
        (∀ u : ℂ, |fderiv ℝ (fun w => regularLocusCartesian Q (σ_sec x w) 2) z u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
        LocallyInjectiveAt πQ (σ_sec x z) := fun x hx => by
    simpa only [σ_sec, dite_eq_left hx] using Classical.choose_spec (hGood_sec x hx)
  let x_hit : barrierRegularLocus Q := ⟨z_hit, by
    change z_hit ∈ (barrierRegularLocus Q : Set ℂ); rw [hReg]; exact hz_hit⟩
  let k₀ : ℂ := πQ x_hit
  -- `Q z_hit ∈ openSegment (Y m_a) (Y m_b) ⊆ openSegment (Y a_star) (Y b')`!
  have hhit_ab : regularLocusCartesian Q x_hit ∈ openSegment ℝ (Y a_star) (Y b') := by
    have h1 : regularLocusCartesian Q x_hit ∈ openSegment ℝ (Y m_a) (Y m_b) := by
      rw [openSegment_eq_image] at hhit_seg ⊢
      obtain ⟨t, ht, hEq⟩ := hhit_seg
      refine ⟨t, ht, ?_⟩
      apply tube_coordinate_injective
      have hcart : coordinateToEuclidean (regularLocusCartesian Q x_hit) = (Q z_hit : 𝔼) := by ext j; rfl
      rw [hcart, ← hEq, map_add, map_smul, map_smul, hz₀_eq]
      have hmb_e : coordinateToEuclidean (Y m_a) + e_vec = coordinateToEuclidean (Y m_b) := by
        simp [e_vec, X]
      dsimp only; rw [hmb_e]
    exact hseg_sub h1
  have hk₀_ball : k₀ ∈ ball πc (0.85 * R) := by
    rw [openSegment_eq_image] at hhit_ab
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := hhit_ab
    have ha_dist : dist (spatialGraphProjection 0 1 (Y a_star)) πc < R' / 2 := by
      have h1 : dist (X a_star) xc < R' / 2 := ha_star_near
      rw [dist_eq_norm, ← map_sub]
      have hle : ‖spatialGraphProjection 0 1 (Y a_star - c)‖ ≤ dist (X a_star) xc := by
        have hsq : dist (X a_star) xc ^ 2 = ‖spatialGraphProjection 0 1 (Y a_star - c)‖ ^ 2 + (Y a_star 2 - c 2) ^ 2 := by
          dsimp only [X, xc, Function.comp_apply]
          rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          change ‖Y a_star 0 - c 0‖ ^ 2 + ‖Y a_star 1 - c 1‖ ^ 2 + ‖Y a_star 2 - c 2‖ ^ 2 =
            (Y a_star 0 - c 0) * (Y a_star 0 - c 0) + (Y a_star 1 - c 1) * (Y a_star 1 - c 1) + (Y a_star 2 - c 2) ^ 2
          simp only [Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [hsq, dist_nonneg (x := X a_star) (y := xc),
          norm_nonneg (spatialGraphProjection 0 1 (Y a_star - c)), sq_nonneg (Y a_star 2 - c 2)]
      linarith only [hle, h1]
    have hb_dist : dist (spatialGraphProjection 0 1 (Y b')) πc < R' / 2 := by
      have h1 : dist (X b') xc < R' / 2 := hb'_near
      rw [dist_eq_norm, ← map_sub]
      have hle : ‖spatialGraphProjection 0 1 (Y b' - c)‖ ≤ dist (X b') xc := by
        have hsq : dist (X b') xc ^ 2 = ‖spatialGraphProjection 0 1 (Y b' - c)‖ ^ 2 + (Y b' 2 - c 2) ^ 2 := by
          dsimp only [X, xc, Function.comp_apply]
          rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          change ‖Y b' 0 - c 0‖ ^ 2 + ‖Y b' 1 - c 1‖ ^ 2 + ‖Y b' 2 - c 2‖ ^ 2 =
            (Y b' 0 - c 0) * (Y b' 0 - c 0) + (Y b' 1 - c 1) * (Y b' 1 - c 1) + (Y b' 2 - c 2) ^ 2
          simp only [Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [hsq, dist_nonneg (x := X b') (y := xc),
          norm_nonneg (spatialGraphProjection 0 1 (Y b' - c)), sq_nonneg (Y b' 2 - c 2)]
      linarith only [hle, h1]
    have hk₀_eq : k₀ = (1 - t₀) • spatialGraphProjection 0 1 (Y a_star) + t₀ • spatialGraphProjection 0 1 (Y b') := by
      dsimp only [k₀, πQ]; rw [← ht₀_eq, map_add, map_smul, map_smul]
    rw [hk₀_eq]
    exact (convex_ball πc (0.85 * R))
      (mem_ball.mpr (by linarith only [ha_dist, hR'_Ioo.2, hR]))
      (mem_ball.mpr (by linarith only [hb_dist, hR'_Ioo.2, hR]))
      (sub_nonneg.mpr ht₀.2.le) ht₀.1.le (by ring)
  obtain ⟨φ_lift, hφlift_cont, hφlift_prop, hφlift_init⟩ := convex_exhaustion_lift
    (convex_closedBall πc (0.85 * R)) (isBounded_closedBall) (ball_subset_closedBall hk₀_ball)
    (x₀ := x_hit) rfl (half_pos hrG_pos) (half_lt_self hrG_pos) Good (ball_subset_closedBall hk₀_ball) σ_sec
    (fun x hx => (hσ_spec x hx).1)
    (fun x hx => fun z hz => ((hσ_spec x hx).2 z hz).2.1.continuousWithinAt)
    (fun x hx w hw => ((hσ_spec x hx).2 w hw).1)
    (fun x hx w hw => ((hσ_spec x hx).2 w hw).2.2.2.2)
    (fun n ψ _ liftψ _ _ _ u hu => by
      have hcov := convex_ball_step_subset_thickening (convex_closedBall πc (0.85 * R))
        (ball_subset_closedBall hk₀_ball) (mul_nonneg (Nat.cast_nonneg n) (half_pos hrG_pos).le)
        hrG_pos (half_lt_self hrG_pos)
      change πQ (ψ u) ∈ K; rw [liftψ u (hcov hu)]; exact hu.1)
  -- Local agreement of `φ_lift` with `σ_sec (φ_lift w)` on `ball πc (0.85 * R)` → smoothness & slope `≤ 1 / 1000`!
  let v : ℂ → ℝ := fun w => regularLocusCartesian Q (φ_lift w) 2
  have hv_loc : ∀ w ∈ ball πc (0.85 * R),
      ContDiffAt ℝ ∞ v w ∧ |v w - c 2| ≤ 2 * h_slab ∧ ∀ u : ℂ, |fderiv ℝ v w u| ≤ (1 / 1000 : ℝ) * ‖u‖ := by
    intro w hw
    have hwK : w ∈ K := ball_subset_closedBall hw
    have hxw := hφlift_prop w hwK
    have hsp := hσ_spec (φ_lift w) hxw.2
    let O_w : Set ℂ := ball πc (0.85 * R) ∩ ball w rG
    have hOw_open : IsOpen O_w := isOpen_ball.inter isOpen_ball
    have hw_Ow : w ∈ O_w := ⟨hw, mem_ball_self hrG_pos⟩
    have hEq_Ow : EqOn φ_lift (σ_sec (φ_lift w)) O_w :=
      @lift_eqOn_of_isPreconnected _ _ _ _ _ πQ O_w
        ((convex_ball πc (0.85 * R)).inter (convex_ball w rG)).isPreconnected
        φ_lift (σ_sec (φ_lift w))
        (hφlift_cont.mono (inter_subset_left.trans ball_subset_closedBall))
        (fun z hz => (hsp.2 z (by rw [hxw.1]; exact hz.2)).2.1.continuousWithinAt)
        (fun z hz => by rw [(hφlift_prop z (ball_subset_closedBall hz.1)).1,
          (hsp.2 z (by rw [hxw.1]; exact hz.2)).1])
        (fun z hz => by
          have hspz := hσ_spec (φ_lift z) (hφlift_prop z (ball_subset_closedBall hz.1)).2
          have h0 := (hspz.2 (πQ (φ_lift z)) (mem_ball_self hrG_pos)).2.2.2.2
          rwa [hspz.1] at h0)
        w hw_Ow (by
          have h0 : σ_sec (φ_lift w) (πQ (φ_lift w)) = φ_lift w := hsp.1
          rw [hxw.1] at h0; exact h0.symm)
    have hv_ev : v =ᶠ[𝓝 w] fun z => regularLocusCartesian Q (σ_sec (φ_lift w) z) 2 :=
      Filter.eventually_of_mem (hOw_open.mem_nhds hw_Ow) fun z hz => by dsimp only [v]; rw [hEq_Ow hz]
    have hsm_sec := (hsp.2 w (by rw [hxw.1]; exact mem_ball_self hrG_pos)).2.2.1
    have hslp_sec := (hsp.2 w (by rw [hxw.1]; exact mem_ball_self hrG_pos)).2.2.2.1
    refine ⟨((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp w hsm_sec).congr_of_eventuallyEq hv_ev,
      hQ_slab (φ_lift w).1 (ball_subset_closedBall (barrierRegularLocus_inside Q (φ_lift w).2)),
      fun u => by rw [hv_ev.fderiv_eq]; exact hslp_sec u⟩
  have hv_miss : ∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball πc (0.85 * R) →
      Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q)) := by
    intro q hqU hqB hEq
    let w := spatialGraphProjection 0 1 (Y q)
    have hwK : w ∈ K := ball_subset_closedBall hqB
    have hproj : spatialGraphProjection 0 1 (regularLocusCartesian Q (φ_lift w)) = w := (hφlift_prop w hwK).1
    have hY_eq : Y q = regularLocusCartesian Q (φ_lift w) := by
      ext j; fin_cases j
      · exact (congrArg Complex.re hproj).symm
      · exact (congrArg Complex.im hproj).symm
      · exact hEq
    have hX_eq : X q = (Q (φ_lift w) : 𝔼) := by
      dsimp only [X, Function.comp_apply]; rw [hY_eq]; ext j; rfl
    have hmemΩ : (Q (φ_lift w) : 𝔼) ∈ Ω := (inΩB (φ_lift w).1 (ball_subset_closedBall (barrierRegularLocus_inside Q (φ_lift w).2))).1
    have hmemS : X q ∈ S_disk := by
      have h1 : X q ∈ X '' U_loc := ⟨q, hqU, rfl⟩
      rw [← hS_ball] at h1; exact h1.1
    exact (hΩ_sub hmemΩ).2 (hX_eq ▸ hmemS)
  -- Step 9: MVT on `v` (`‖fderiv ℝ v‖ ≤ 1 / 1000`) + 1D IVT on `Sa0, Sb0` separates `a₀` from `b₀`!
  have hv_lip : ∀ w₁ ∈ ball πc (0.85 * R), ∀ w₂ ∈ ball πc (0.85 * R),
      |v w₁ - v w₂| ≤ (1 / 1000 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := v) (s := ball πc (0.85 * R))
      (C := (1 / 1000 : ℝ))
      (fun w hw => (hv_loc w hw).1.differentiableAt (by simp))
      (fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => by
        rw [Real.norm_eq_abs]; exact (hv_loc w hw).2.2 u)
      (convex_ball πc (0.85 * R)) hw₂ hw₁
    simpa only [Real.norm_eq_abs] using hmvt
  rw [openSegment_eq_image] at hhit_ab
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := hhit_ab
  have hvk₀ : v k₀ = regularLocusCartesian Q x_hit 2 := by
    dsimp only [v]; rw [hφlift_init]
  have hv_k₀_val : v k₀ = (1 - t₀) * Y a_star 2 + t₀ * Y b' 2 := by
    rw [hvk₀, ← ht₀_eq]; rfl
  have hk₀_eq : k₀ = (1 - t₀) • spatialGraphProjection 0 1 (Y a_star) + t₀ • spatialGraphProjection 0 1 (Y b') := by
    dsimp only [k₀, πQ]; rw [← ht₀_eq, map_add, map_smul, map_smul]
  have hproj_in : ∀ m : M, dist (X m) xc < R' / 2 → spatialGraphProjection 0 1 (Y m) ∈ ball πc (0.85 * R) := fun m hm => by
    rw [mem_ball, dist_eq_norm, ← map_sub]
    have hsq : dist (X m) xc ^ 2 = ‖spatialGraphProjection 0 1 (Y m - c)‖ ^ 2 + (Y m 2 - c 2) ^ 2 := by
      dsimp only [X, xc, Function.comp_apply]
      rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y m 0 - c 0‖ ^ 2 + ‖Y m 1 - c 1‖ ^ 2 + ‖Y m 2 - c 2‖ ^ 2 =
        (Y m 0 - c 0) * (Y m 0 - c 0) + (Y m 1 - c 1) * (Y m 1 - c 1) + (Y m 2 - c 2) ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hle : ‖spatialGraphProjection 0 1 (Y m - c)‖ ≤ dist (X m) xc := by
      nlinarith only [hsq, dist_nonneg (x := X m) (y := xc),
        norm_nonneg (spatialGraphProjection 0 1 (Y m - c)), sq_nonneg (Y m 2 - c 2)]
    linarith only [hle, hm, hR'_Ioo.2, hR]
  have ha_star_lt : σ * Y a_star 2 < σ * v (spatialGraphProjection 0 1 (Y a_star)) := by
    have hlip := hv_lip (spatialGraphProjection 0 1 (Y a_star)) (hproj_in a_star ha_star_near) k₀ hk₀_ball
    have hdiff_w : spatialGraphProjection 0 1 (Y a_star) - k₀ = (-t₀) • spatialGraphProjection 0 1 (Y b' - Y a_star) := by
      rw [hk₀_eq, map_sub]; module
    rw [hdiff_w, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht₀.1] at hlip
    have hgap : σ * (v k₀ - Y a_star 2) = t₀ * (σ * (Y b' 2 - Y a_star 2)) := by rw [hv_k₀_val]; ring
    have hsig : |σ * (v (spatialGraphProjection 0 1 (Y a_star)) - v k₀)| =
        |v (spatialGraphProjection 0 1 (Y a_star)) - v k₀| := by
      rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
    rw [← hsig, abs_le] at hlip
    have h1 : (1 / 1000 : ℝ) * (t₀ * ‖spatialGraphProjection 0 1 (Y b' - Y a_star)‖) <
        t₀ * (σ * (Y b' 2 - Y a_star 2)) := by
      nlinarith only [ht₀.1, hsteep_ab, hσ_pos]
    linarith only [hgap, hlip.1, h1]
  have hb'_gt : σ * v (spatialGraphProjection 0 1 (Y b')) < σ * Y b' 2 := by
    have hlip := hv_lip (spatialGraphProjection 0 1 (Y b')) (hproj_in b' hb'_near) k₀ hk₀_ball
    have hdiff_w : spatialGraphProjection 0 1 (Y b') - k₀ = (1 - t₀) • spatialGraphProjection 0 1 (Y b' - Y a_star) := by
      rw [hk₀_eq, map_sub]; module
    rw [hdiff_w, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht₀.2)] at hlip
    have hgap : σ * (Y b' 2 - v k₀) = (1 - t₀) * (σ * (Y b' 2 - Y a_star 2)) := by rw [hv_k₀_val]; ring
    have hsig : |σ * (v (spatialGraphProjection 0 1 (Y b')) - v k₀)| =
        |v (spatialGraphProjection 0 1 (Y b')) - v k₀| := by
      rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
    rw [← hsig, abs_le] at hlip
    have h1 : (1 / 1000 : ℝ) * ((1 - t₀) * ‖spatialGraphProjection 0 1 (Y b' - Y a_star)‖) <
        (1 - t₀) * (σ * (Y b' 2 - Y a_star 2)) := by
      nlinarith only [ht₀.2, hsteep_ab, hσ_pos]
    linarith only [hgap, hlip.2, h1]
  -- Transfer strict sign from `a_star` to `a₀` along `Sa0`, and from `b'` to `b₀` along `Sb0` via 1D IVT!
  have hsign_conn : ∀ {S : Set M} {p₁ p₂ : M}, IsPreconnected S → p₁ ∈ S → p₂ ∈ S →
      (∀ m ∈ S, m ∈ U_loc ∧ spatialGraphProjection 0 1 (Y m) ∈ ball πc (0.85 * R)) →
      (0 < σ * (v (spatialGraphProjection 0 1 (Y p₁)) - Y p₁ 2) →
        0 < σ * (v (spatialGraphProjection 0 1 (Y p₂)) - Y p₂ 2)) ∧
      (σ * (v (spatialGraphProjection 0 1 (Y p₁)) - Y p₁ 2) < 0 →
        σ * (v (spatialGraphProjection 0 1 (Y p₂)) - Y p₂ 2) < 0) := by
    intro S p₁ p₂ hSc hp₁ hp₂ hS_in
    let g : M → ℝ := fun m => σ * (v (spatialGraphProjection 0 1 (Y m)) - Y m 2)
    have hg_cont : ContinuousOn g S := by
      have hv_c : ContinuousOn v (ball πc (0.85 * R)) := fun w hw => (hv_loc w hw).1.continuousAt.continuousWithinAt
      exact continuousOn_const.mul ((hv_c.comp ((spatialGraphProjection 0 1).continuous.comp contY).continuousOn
        fun m hm => (hS_in m hm).2).sub ((continuous_apply 2).comp contY).continuousOn)
    have hg_ne : ∀ m ∈ S, g m ≠ 0 := fun m hm h0 => by
      have hne := hv_miss m (hS_in m hm).1 (hS_in m hm).2
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hsub0 : v (spatialGraphProjection 0 1 (Y m)) - Y m 2 = 0 := (mul_eq_zero.mp h0).resolve_left hσ_ne
      exact hne (by linarith only [hsub0])
    constructor
    · intro h1
      by_contra hle; push Not at hle
      obtain ⟨m, hmS, hm0⟩ := (hSc.image g hg_cont).Icc_subset (mem_image_of_mem g hp₂) (mem_image_of_mem g hp₁) ⟨hle, h1.le⟩
      exact hg_ne m hmS hm0
    · intro h1
      by_contra hge; push Not at hge
      obtain ⟨m, hmS, hm0⟩ := (hSc.image g hg_cont).Icc_subset (mem_image_of_mem g hp₁) (mem_image_of_mem g hp₂) ⟨h1.le, hge⟩
      exact hg_ne m hmS hm0
  have ha₀_lt : σ * Y a₀ 2 < σ * v (spatialGraphProjection 0 1 (Y a₀)) := by
    have h1 := (hsign_conn (S := connectedComponentIn (Sa ∩ X ⁻¹' ball xc (R' / 2)) a₀)
      isPreconnected_connectedComponentIn ha_star_Sa0
      (mem_connectedComponentIn ⟨ha₀_Sa, mem_ball.mpr (by
        have h : dist (X a₀) xc < R / 17 := ha₀_near; linarith only [h, hR'_Ioo.1, hR])⟩)
      fun m hm => ⟨hSa_cl_sub (subset_closure (connectedComponentIn_subset _ _ hm).1),
        hproj_in m (mem_ball.mp (connectedComponentIn_subset _ _ hm).2)⟩).1
      (by linarith only [ha_star_lt])
    linarith only [h1]
  have hb₀_gt : σ * v (spatialGraphProjection 0 1 (Y b₀)) < σ * Y b₀ 2 := by
    have h1 := (hsign_conn (S := connectedComponentIn (Sb ∩ X ⁻¹' ball xc (R' / 2)) b₀)
      isPreconnected_connectedComponentIn hb'_Sb0
      (mem_connectedComponentIn ⟨hb₀_Sb, mem_ball.mpr (by
        have h : dist (X b₀) xc < R / 17 := hb₀_near; linarith only [h, hR'_Ioo.1, hR])⟩)
      fun m hm => ⟨hSb_cl_sub (subset_closure (connectedComponentIn_subset _ _ hm).1),
        hproj_in m (mem_ball.mp (connectedComponentIn_subset _ _ hm).2)⟩).2
      (by linarith only [hb'_gt])
    linarith only [h1]
  exact ⟨v, σ, hσ, fun w hw => (hv_loc w hw).1.contDiffWithinAt,
    fun w hw => (hv_loc w hw).2, hv_miss, ha₀_lt, hb₀_gt⟩

/-! ### 3. Three-component middle sandwich -/

/-- **Three-component middle sandwich**: given three points `p₁, p₂, p₃ ∈ U_loc ∩ ball c (R / 17)`
lying in pairwise distinct components of `U_loc ∩ ball c R`, orders them (up to relabeling) as
`q_bot, q_mid, q_top ∈ {p₁, p₂, p₃}` sandwiched by two smooth barrier graphs `v_lo, v_hi` on
`ball (π c) (0.85 * R)` avoiding ALL of `Y '' U_loc`, with `q_bot < v_lo < q_mid < v_hi < q_top`. -/
theorem cm1_propIII11_three_components_middle_sandwich
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x_loc : 𝔼} {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {p_loc : M} (hUloc_open : IsOpen U_loc) (hploc_mem : p_loc ∈ U_loc)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball x_loc R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere x_loc R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) x_loc = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x_loc - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {c : Fin 3 → ℝ} {R h_slab : ℝ} (hR : 0 < R)
    (hhR : h_slab ≤ cm1PropIII11SepSlabRatio * R)
    (hball_in : dist (coordinateToEuclidean c) x_loc + R < R_loc)
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2 - c 2| ≤ h_slab)
    {p₁ p₂ p₃ : M} (hp₁U : p₁ ∈ U_loc) (hp₂U : p₂ ∈ U_loc) (hp₃U : p₃ ∈ U_loc)
    (hp₁_near : dist (coordinateToEuclidean (Y p₁)) (coordinateToEuclidean c) < R / 17)
    (hp₂_near : dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean c) < R / 17)
    (hp₃_near : dist (coordinateToEuclidean (Y p₃)) (coordinateToEuclidean c) < R / 17)
    (hsep12 : p₂ ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) p₁)
    (hsep13 : p₃ ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) p₁)
    (hsep23 : p₃ ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) p₂) :
    ∃ (q_bot q_mid q_top : M) (v_lo v_hi : ℂ → ℝ),
      (q_bot = p₁ ∨ q_bot = p₂ ∨ q_bot = p₃) ∧
      (q_mid = p₁ ∨ q_mid = p₂ ∨ q_mid = p₃) ∧
      (q_top = p₁ ∨ q_top = p₂ ∨ q_top = p₃) ∧
      q_bot ≠ q_mid ∧ q_bot ≠ q_top ∧ q_mid ≠ q_top ∧
      ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 c) (0.85 * R)) ∧
      ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 c) (0.85 * R)) ∧
      (∀ w ∈ ball (spatialGraphProjection 0 1 c) (0.85 * R),
        |v_lo w - c 2| ≤ 2 * h_slab ∧ ∀ u : ℂ, |fderiv ℝ v_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
      (∀ w ∈ ball (spatialGraphProjection 0 1 c) (0.85 * R),
        |v_hi w - c 2| ≤ 2 * h_slab ∧ ∀ u : ℂ, |fderiv ℝ v_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 c) (0.85 * R) →
        Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧
        Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
      Y q_bot 2 < v_lo (spatialGraphProjection 0 1 (Y q_bot)) ∧
      v_lo (spatialGraphProjection 0 1 (Y q_mid)) < Y q_mid 2 ∧
      Y q_mid 2 < v_hi (spatialGraphProjection 0 1 (Y q_mid)) ∧
      v_hi (spatialGraphProjection 0 1 (Y q_top)) < Y q_top 2 := by
  let πc : ℂ := spatialGraphProjection 0 1 c
  -- Helper: order any two separated points `(a, b)` into `Y x 2 < v (π (Y x))` and `v (π (Y y)) < Y y 2`.
  have hsep_pair : ∀ {a b : M}, a ∈ U_loc → b ∈ U_loc →
      dist (coordinateToEuclidean (Y a)) (coordinateToEuclidean c) < R / 17 →
      dist (coordinateToEuclidean (Y b)) (coordinateToEuclidean c) < R / 17 →
      b ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) a →
      ∃ (x y : M) (v : ℂ → ℝ), ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
        ContDiffOn ℝ ∞ v (ball πc (0.85 * R)) ∧
        (∀ w ∈ ball πc (0.85 * R), |v w - c 2| ≤ 2 * h_slab ∧ ∀ u : ℂ, |fderiv ℝ v w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball πc (0.85 * R) → Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q))) ∧
        Y x 2 < v (spatialGraphProjection 0 1 (Y x)) ∧
        v (spatialGraphProjection 0 1 (Y y)) < Y y 2 := by
    intro a b haU hbU haN hbN hns
    obtain ⟨v, σ, hσ, hsm, hbd, hmiss, h1, h2⟩ :=
      cm1_propIII11_f6_barrier_separates_components embedded regular minimal hR_loc hUloc_open
        hploc_mem D_loc hDloc hUloc_maps hUloc_fr htransv_loc hR hhR hball_in hUloc_slab
        haU hbU haN hbN hns
    rcases hσ with rfl | rfl
    · exact ⟨a, b, v, Or.inl ⟨rfl, rfl⟩, hsm, hbd, hmiss, by linarith only [h1], by linarith only [h2]⟩
    · exact ⟨b, a, v, Or.inr ⟨rfl, rfl⟩, hsm, hbd, hmiss, by linarith only [h2], by linarith only [h1]⟩
  have hproj_in : ∀ m : M, dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean c) < R / 17 →
      spatialGraphProjection 0 1 (Y m) ∈ ball πc (0.85 * R) := fun m hm => by
    rw [mem_ball, dist_eq_norm, ← map_sub]
    have hsq : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean c) ^ 2 =
        ‖spatialGraphProjection 0 1 (Y m - c)‖ ^ 2 + (Y m 2 - c 2) ^ 2 := by
      rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y m 0 - c 0‖ ^ 2 + ‖Y m 1 - c 1‖ ^ 2 + ‖Y m 2 - c 2‖ ^ 2 =
        (Y m 0 - c 0) * (Y m 0 - c 0) + (Y m 1 - c 1) * (Y m 1 - c 1) + (Y m 2 - c 2) ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hle : ‖spatialGraphProjection 0 1 (Y m - c)‖ ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean c) := by
      nlinarith only [hsq, dist_nonneg (x := coordinateToEuclidean (Y m)) (y := coordinateToEuclidean c),
        norm_nonneg (spatialGraphProjection 0 1 (Y m - c)), sq_nonneg (Y m 2 - c 2)]
    linarith only [hle, hm, hR]
  -- Pairwise distinctness of `p₁, p₂, p₃`.
  have hne12 : p₁ ≠ p₂ := fun hEq => hsep12 (hEq ▸ mem_connectedComponentIn ⟨hp₁U, mem_ball.mpr (by change dist (coordinateToEuclidean (Y p₁)) (coordinateToEuclidean c) < R; linarith only [hp₁_near, hR])⟩)
  have hne13 : p₁ ≠ p₃ := fun hEq => hsep13 (hEq ▸ mem_connectedComponentIn ⟨hp₁U, mem_ball.mpr (by change dist (coordinateToEuclidean (Y p₁)) (coordinateToEuclidean c) < R; linarith only [hp₁_near, hR])⟩)
  have hne23 : p₂ ≠ p₃ := fun hEq => hsep23 (hEq ▸ mem_connectedComponentIn ⟨hp₂U, mem_ball.mpr (by change dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean c) < R; linarith only [hp₂_near, hR])⟩)
  -- Separate `p₁, p₂` into `a < v₁₂ < b`!
  obtain ⟨a, b, v₁₂, hab_ord, hv12_sm, hv12_bd, hv12_miss, ha_lt, hb_gt⟩ :=
    hsep_pair hp₁U hp₂U hp₁_near hp₂_near hsep12
  -- Check which side of `v₁₂` the third point `p₃` falls on!
  have hp3_ne := hv12_miss p₃ hp₃U (hproj_in p₃ hp₃_near)
  rcases lt_or_gt_of_ne hp3_ne with hp3_lt | hp3_gt
  · -- `p₃ < v₁₂` and `a < v₁₂ < b`: separate `a` and `p₃` by `v_a3`!
    have hsep_a3 : p₃ ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) a := by
      rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep13
      · exact hsep23
    have haU : a ∈ U_loc := by rcases hab_ord with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have haN : dist (coordinateToEuclidean (Y a)) (coordinateToEuclidean c) < R / 17 := by
      rcases hab_ord with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    obtain ⟨x, y, v_a3, hxy_ord, hva3_sm, hva3_bd, hva3_miss, hx_lt, hy_gt⟩ :=
      hsep_pair haU hp₃U haN hp₃_near hsep_a3
    -- `x < v_a3 < y < v₁₂ < b`!
    refine ⟨x, y, b, v_a3, v₁₂, ?_, ?_, ?_, ?_, ?_, ?_, hva3_sm, hv12_sm, hva3_bd, hv12_bd,
      fun q hq hqB => ⟨hva3_miss q hq hqB, hv12_miss q hq hqB⟩, hx_lt, hy_gt, ?_, hb_gt⟩
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hne13 | exact hne13.symm | exact hne23 | exact hne23.symm
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hne12 | exact hne12.symm | exact hne13.symm | exact hne23.symm
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hne12 | exact hne12.symm | exact hne13.symm | exact hne23.symm
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp3_lt
      · exact ha_lt
  · -- `a < v₁₂ < b` and `v₁₂ < p₃`: separate `b` and `p₃` by `v_b3`!
    have hsep_b3 : p₃ ∉ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R) b := by
      rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep23
      · exact hsep13
    have hbU : b ∈ U_loc := by rcases hab_ord with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    have hbN : dist (coordinateToEuclidean (Y b)) (coordinateToEuclidean c) < R / 17 := by
      rcases hab_ord with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    obtain ⟨x, y, v_b3, hxy_ord, hvb3_sm, hvb3_bd, hvb3_miss, hx_lt, hy_gt⟩ :=
      hsep_pair hbU hp₃U hbN hp₃_near hsep_b3
    -- `a < v₁₂ < x < v_b3 < y`!
    refine ⟨a, x, y, v₁₂, v_b3, ?_, ?_, ?_, ?_, ?_, ?_, hv12_sm, hvb3_sm, hv12_bd, hvb3_bd,
      fun q hq hqB => ⟨hv12_miss q hq hqB, hvb3_miss q hq hqB⟩, ha_lt, ?_, hx_lt, hy_gt⟩
    · rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hne12 | exact hne12.symm | exact hne13 | exact hne23
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hne12 | exact hne12.symm | exact hne13 | exact hne23
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hne13 | exact hne13.symm | exact hne23 | exact hne23.symm
    · rcases hxy_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb_gt
      · exact hp3_gt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_f6_barrier_separates_components
#print axioms TwoAxisHelicoid.cm1_propIII11_three_components_middle_sandwich
