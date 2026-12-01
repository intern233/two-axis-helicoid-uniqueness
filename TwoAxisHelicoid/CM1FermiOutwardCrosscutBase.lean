import TwoAxisHelicoid.CM1FermiOutwardCore
import TwoAxisHelicoid.SpacerSwept
import TwoAxisHelicoid.ConformalDomainStableImmersion

/-!
# CM I §II.1–II.3 Outward-Ray Crosscut Foundations (`CM1FermiOutwardCrosscutBase`)

Provides the four modular building blocks connecting `CM1FermiOutwardCore`,
`CM1FermiOutwardNonreturn`, `ParamDiskCrosscutCounting`, and `SpacerSwept`:

1. `cm1_corII123_of_outward_rays_quarter`: quarter-radius (`r₁ / 4`) companion to
   `cm1_corII123_of_outward_rays` using `Cs := 4 * almostFlatUnconditionalStableBound`.
2. `cm1_barrier_metric_conformal_factor`: explicit smooth positive conformal factor `lam` on
   `ball (0 : ℂ) 1` for `barrierRegularMetric hQ` on a regular harmonic F6 Morrey disk.
3. `cm1_crosscut_wing_return_length`: returning from `φ (ρ, θx)` (`θx ∈ [2π kM, 2π kP]`) through
   `Σ(iL, iR)` to the wing `φ ({ρ} × ([θ' iL, 2π iL + π] ∪ [2π iR - π, θ' iR]))` forces Euclidean
   variation `≥ (M - 2) * ρ`.
4. `cm1_crosscut_circle_near_distance`: every closed-disk path from `φ (ρ, θ₁)` (`θ₁ ∈ [-π, (2m₀ - 1)π]`)
   to `Near` (where `|F · 0| ≤ a`) has Euclidean variation `≥ min (ρ / 2) (min (ρ / 2 - a) (7 ρ / 12 - a))`
   via `spacer_recov_lemmaII38_distance_any` at `s = ρ / 3`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric MeasureTheory InnerProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators Interval
  RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Quarter-radius (`r₁ / 4`) outward-ray CM I Corollary II.1.23 -/

/-- Potential bound `[Sc]` on the outward Fermi strip from `r₁ / 4`-ball compactness
(`4 * almostFlatUnconditionalStableBound / r₁ ^ 2`). -/
theorem cm1_unconditional_fermi_potential_of_smallBall_quarter
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} {L R r₁ : ℝ} {W : Set ℂ} {J : ℂ → ℝ}
    (data : AlmostFlatFermiChartData g Y ν L R W J) (hr : 0 < r₁)
    (smallBall : ∀ z ∈ almostFlatStrip L R,
      IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 4)}) :
    ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧
        almostFlatPotential J z ≤ (4 * almostFlatUnconditionalStableBound) / r₁ ^ 2 := by
  obtain ⟨-, -, -, scale, nonneg⟩ := almost_flat_chart_fermi_surface g smooth isometric regular
    minimal data.openW data.diffeo data.smoothJ data.positiveJ data.metric data.closed
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  intro z hz
  refine ⟨nonneg z (stripW hz), ?_⟩
  have hball : IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤
      ENNReal.ofReal (2 * (r₁ / 8))} := by
    rw [show 2 * (r₁ / 8) = r₁ / 4 by ring]
    exact smallBall z hz
  have hsc := stable_immersed_universal_curvature_estimate g smooth isometric regular minimal
    nonpositive stable (almostFlatFermiMap g ν z) (r₁ / 8) (by positivity) hball
  have hκ0 := surfaceCurvatureScale_nonnegative Y (almostFlatFermiMap g ν z)
  have hκ : surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ≤
      8 * universalStableCurvatureConstant / r₁ := by
    rw [le_div_iff₀ hr]
    linarith only [hsc]
  have hsq : surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ^ 2 ≤
      (8 * universalStableCurvatureConstant / r₁) ^ 2 :=
    pow_le_pow_left₀ hκ0 hκ 2
  have heq : (4 * almostFlatUnconditionalStableBound) / r₁ ^ 2 =
      2 * (8 * universalStableCurvatureConstant / r₁) ^ 2 := by
    unfold almostFlatUnconditionalStableBound
    field_simp [hr.ne']
    ring
  rw [scale z (stripW hz), heq]
  linarith only [hsq]

/-- **Unconditional CM I Corollary II.1.23 with outward-ray hypotheses (`inD` + quarter-radius `r₁ / 4` `smallBall`).** -/
theorem cm1_corII123_of_outward_rays_quarter.{u} {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ},
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
          inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
              g.inner p v w) →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        (∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
          g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) →
        (∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
          0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f) →
        ∀ {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M}, AlmostFlatNormalCurve g ν →
        ∀ {r₁ : ℝ}, 0 < r₁ →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s ∧
            almostFlatGeodesicCurvature Y ν s ≤ 2 / r₁) →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁) →
        (∀ t ∈ Icc 0 (Ω₁ ^ 2 * ω₀ * r₁), ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) →
        (∀ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
          IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 4)}) →
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
            (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
              Ψ w = almostFlatFermiMap g ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
              Ψ w = almostFlatFermiMap g ν z ∧ z.re < 2 * Ω₁ * r₁ ∧
              riemannianEDistOf g (ν z.im).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  obtain ⟨m₁, Ω₁, hm, hΩ12, core⟩ := almost_flat_sector_statement_exists (ω₀ := ω₀) (ε := ε / 2)
    hω (half_pos hε) 2 (c := 1) (Λ := 32 * Real.pi) (K₀ := 64 * Real.pi)
    (Cs := 4 * almostFlatUnconditionalStableBound) (by norm_num) (by positivity)
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric regular minimal nonpositive stable ν curve r₁ hr
    curvature ball inD smallBall
  set L : ℝ := 32 * Real.pi * (m₁ : ℝ) * r₁ with hLdef
  set R : ℝ := Ω₁ ^ 2 * ω₀ * r₁ with hRdef
  have hΩ : 0 < Ω₁ := by linarith only [hΩ12]
  have hωpos : 0 < ω₀ := by linarith only [hω]
  have hmReal : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hLpos : 0 < L := by rw [hLdef]; positivity
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hconvex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s := fun s hs =>
    (by positivity : (0 : ℝ) ≤ 1 / (2 * r₁)).trans (curvature s hs).1
  obtain ⟨W, J, data, fermi, -, scaleEq, -, -⟩ :=
    cm1_fermi_chart_surface_of_inD g smooth isometric regular minimal nonpositive curve
      hRpos.le hconvex inD
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  have hlenEq : almostFlatLevelLength J 0 L 0 = 32 * Real.pi * (m₁ : ℝ) * r₁ :=
    (almost_flat_fermi_chart_base_length data hLpos.le).trans hLdef
  have hkg : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)) := by
    intro s hs
    rw [(data.initial s hs).1, (data.initial s hs).2]
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r₁)).mp (curvature s hs).1).trans_eq
      (mul_comm _ _)
  have hturning : almostFlatLevelCurvature J 0 L 0 ≤ 64 * Real.pi * (m₁ : ℝ) := by
    have hInt : IntervalIntegrable (fun s => radialPartial J (polarParameterCLM (0, s))) volume 0 L :=
      (almost_flat_slice_continuous (radialPartial_smooth data.smoothJ).continuous 0).intervalIntegrable 0 L
    have hle : almostFlatLevelCurvature J 0 L 0 ≤ ∫ _ in (0 : ℝ)..L, (2 / r₁) := by
      unfold almostFlatLevelCurvature
      apply intervalIntegral.integral_mono_on hLpos.le hInt intervalIntegrable_const
      intro s hs
      rw [(data.initial s hs).2]
      exact (curvature s hs).2
    have heval : (∫ _ in (0 : ℝ)..L, (2 / r₁)) = 64 * Real.pi * (m₁ : ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hLdef]
      field_simp [hr.ne']
      ring
    exact hle.trans_eq heval
  have hbase : ∀ s ∈ Icc 0 L,
      ‖coordinateToEuclidean ((Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s)))‖ ≤ 2 * r₁ := by
    intro s hs
    simp only [Function.comp_apply, data.base s]
    exact ball s hs
  have hpot := cm1_unconditional_fermi_potential_of_smallBall_quarter g smooth isometric regular
    minimal nonpositive stable data hr smallBall
  have stableU : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ univ →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * 1 * surfaceGaussianCurvature g x) f := by
    intro f hf hc _
    have e : (fun x => -2 * 1 * surfaceGaussianCurvature g x) =
        fun x => -2 * surfaceGaussianCurvature g x := by
      funext x; ring
    rw [e]; exact stable f hf hc
  have hstab := almost_flat_chart_stability g stableU data.openW data.diffeo data.smoothJ
    data.positiveJ data.metric (isOpen_almostFlatStrip L R) stripW (subset_univ _)
  obtain ⟨T, Ψc, u, α, graph, located⟩ :=
    core (Y ∘ almostFlatFermiMap g ν) J W r₁ L hr hLpos fermi hlenEq hkg hturning hbase hpot hstab
  have continuousΦ : ContinuousOn (almostFlatFermiMap g ν) W := fun z hz =>
    (data.diffeo ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  have mapsΦ : MapsTo Ψc (almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2) W :=
    fun w hw => stripW (located w hw).1
  have graphM := graph.comp continuousΦ mapsΦ (fun _ _ => rfl) (fun z hz => (scaleEq z hz).symm)
  have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩ hr
  let w₀ : ℂ := ⟨Real.log (3 * (Ω₁ * r₁) / 4), α + Real.pi⟩
  have hw₀ : w₀ ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 := by
    refine ⟨Real.log_lt_log (by positivity) (by linarith only [hΩr]),
      Real.log_lt_log (by positivity) (by nlinarith only [hω, hΩr]),
      by simp only [w₀]; linarith only [hpi],
      by simp only [w₀]; push_cast; linarith only [hpi]⟩
  obtain ⟨hinside, hre⟩ := located w₀ hw₀
  have hexp : Real.exp w₀.re = 3 * (Ω₁ * r₁) / 4 := Real.exp_log (by positivity)
  rw [hexp] at hre
  have hdist := data.distance (Ψc w₀) (stripW hinside) hinside.1.le
  refine ⟨T, almostFlatFermiMap g ν ∘ Ψc, u, α, graphM,
    fun w hw => ⟨Ψc w, (located w hw).1, rfl⟩,
    w₀, hw₀, Ψc w₀, hinside, rfl, by linarith only [hre, hΩr],
    lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)⟩
  linarith only [hre, hΩr]

/-! ## 2. Smooth positive conformal factor of `barrierRegularMetric hQ` -/

/-- On a regular harmonic Morrey disk (`(barrierRegularLocus Q : Set ℂ) = ball 0 1`), the induced
metric `barrierRegularMetric hQ` is conformal with smooth positive factor
`lam z = ‖fderiv ℝ (fun w => (Q w : 𝔼)) z 1‖`. -/
theorem cm1_barrier_metric_conformal_factor
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {γU : freeLoop U} {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) :
    ∃ lam : ℂ → ℝ,
      ContDiffOn ℝ ∞ lam (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < lam z) ∧
      (∀ (x : barrierRegularLocus Q) (v w : ℂ),
        (barrierRegularMetric hQ).inner x v w = (lam x.1) ^ 2 * inner ℝ v w) := by
  let f : ℂ → 𝔼 := fun z => (Q z : 𝔼)
  let X : ℂ → Fin 3 → ℝ := surfaceCartesianEquiv ∘ f
  have ⟨_, O, openO, subO, smoothQ⟩ := hQ
  have hf_smO : ContDiffOn ℝ ∞ f O :=
    contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn smoothQ)
  have hf_smB : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1) :=
    hf_smO.mono (ball_subset_closedBall.trans subO)
  have hdx_sm : ContDiffOn ℝ ∞ (fun z : ℂ => fderiv ℝ f z (1 : ℂ)) (ball (0 : ℂ) 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => fderivWithin ℝ f (ball (0 : ℂ) 1) z) (ball (0 : ℂ) 1) :=
      hf_smB.fderivWithin isOpen_ball.uniqueDiffOn (by simp)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => fderiv ℝ f z) (ball (0 : ℂ) 1) :=
      h1.congr fun z hz => (fderivWithin_of_isOpen isOpen_ball hz).symm
    exact h2.clm_apply contDiffOn_const
  let sq_lam : ℂ → ℝ := fun z => inner ℝ (fderiv ℝ f z 1) (fderiv ℝ f z 1)
  have hsq_sm : ContDiffOn ℝ ∞ sq_lam (ball (0 : ℂ) 1) := hdx_sm.inner ℝ hdx_sm
  have hsq_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < sq_lam z := by
    intro z hz
    have hreg_z : Function.Injective (fderiv ℝ X z) :=
      barrierRegularLocus_regular Q z (by change z ∈ (barrierRegularLocus Q : Set ℂ); rw [hReg]; exact hz)
    have hX_ne : fderiv ℝ X z 1 ≠ 0 := fun h0 =>
      one_ne_zero (hreg_z (h0.trans (map_zero _).symm))
    have hf_ne : fderiv ℝ f z 1 ≠ 0 := by
      intro h0
      have hfd := (surfaceCartesianEquiv.hasFDerivAt.comp z
        ((hf_smB.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
      have h1 : fderiv ℝ X z 1 = surfaceCartesianEquiv (fderiv ℝ f z 1) := by
        change fderiv ℝ (surfaceCartesianEquiv ∘ f) z 1 = _
        rw [hfd]; rfl
      rw [h0, map_zero] at h1
      exact hX_ne h1
    dsimp only [sq_lam]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
  let lam : ℂ → ℝ := fun z => Real.sqrt (sq_lam z)
  have hlam_sm : ContDiffOn ℝ ∞ lam (ball (0 : ℂ) 1) :=
    fun z hz => ((hsq_sm.contDiffAt (isOpen_ball.mem_nhds hz)).sqrt (hsq_pos z hz).ne').contDiffWithinAt
  have hlam_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < lam z := fun z hz =>
    Real.sqrt_pos.mpr (hsq_pos z hz)
  refine ⟨lam, hlam_sm, hlam_pos, ?_⟩
  intro x v w
  have hxB : x.1 ∈ ball (0 : ℂ) 1 := barrierRegularLocus_inside Q x.2
  have hf_diff : DifferentiableAt ℝ f x.1 :=
    (hf_smB.contDiffAt (isOpen_ball.mem_nhds hxB)).differentiableAt (by simp)
  have hX_diff : DifferentiableAt ℝ X x.1 :=
    surfaceCartesianEquiv.differentiableAt.comp x.1 hf_diff
  have hcoord := euclidean_coordinate_data_of_harmonic_conformal (harmonic x.1 hxB)
    (canonical_domain_morrey_bridge hδ U hU hq hQ hxB).2.1
  obtain ⟨hequal, horth⟩ := (conformalCoordinateDerivatives_iff_dot hX_diff).mp hcoord.2
  have hfd_X : ∀ u : ℂ, fderiv ℝ X x.1 u = surfaceCartesianEquiv (fderiv ℝ f x.1 u) := fun u => by
    have hfd := (surfaceCartesianEquiv.hasFDerivAt.comp x.1 hf_diff.hasFDerivAt).fderiv
    change fderiv ℝ (surfaceCartesianEquiv ∘ f) x.1 u = _
    rw [hfd]; rfl
  have hdot_eq : ∀ a b : 𝔼, surfaceCartesianEquiv a ⬝ᵥ surfaceCartesianEquiv b = inner ℝ a b := by
    intro a b
    symm
    calc inner ℝ a b
        = inner ℝ (coordinateToEuclidean (surfaceCartesianEquiv a))
            (coordinateToEuclidean (surfaceCartesianEquiv b)) := by
          rw [surfaceEuclidean_toCartesian, surfaceEuclidean_toCartesian]
      _ = surfaceCartesianEquiv a ⬝ᵥ surfaceCartesianEquiv b := by
          rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply,
            EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have h11_eq_II : inner ℝ (fderiv ℝ f x.1 1) (fderiv ℝ f x.1 1) =
      inner ℝ (fderiv ℝ f x.1 I) (fderiv ℝ f x.1 I) := by
    rw [← hdot_eq, ← hdot_eq, ← hfd_X 1, ← hfd_X I]; exact hequal
  have h1I_zero : inner ℝ (fderiv ℝ f x.1 1) (fderiv ℝ f x.1 I) = 0 := by
    rw [← hdot_eq, ← hfd_X 1, ← hfd_X I]; exact horth
  have hI1_zero : inner ℝ (fderiv ℝ f x.1 I) (fderiv ℝ f x.1 1) = 0 := by
    rw [real_inner_comm]; exact h1I_zero
  have hmf_eq : ∀ u : ℂ,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) (fun y : barrierRegularLocus Q => (Q y : 𝔼)) x u = fderiv ℝ f x.1 u := by
    intro u
    have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,𝔼)) x
      hf_diff.mdifferentiableAt ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)
    have h2 := congrArg (fun L : ℂ →L[ℝ] 𝔼 => L u) h1
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) (fun y : barrierRegularLocus Q => (Q y : 𝔼)) x u =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) f x.1
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : barrierRegularLocus Q → ℂ) x u) at h2
    rw [mfderiv_subtype_val_apply (barrierRegularLocus Q) x u, mfderiv_eq_fderiv] at h2
    exact h2
  have hmetric_eq : (barrierRegularMetric hQ).inner x v w =
      inner ℝ (fderiv ℝ f x.1 v) (fderiv ℝ f x.1 w) := by
    change inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) (fun y : barrierRegularLocus Q => (Q y : 𝔼)) x v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) (fun y : barrierRegularLocus Q => (Q y : 𝔼)) x w) = _
    rw [hmf_eq v, hmf_eq w]
    rfl
  rw [hmetric_eq]
  have hv_exp : fderiv ℝ f x.1 v = v.re • fderiv ℝ f x.1 1 + v.im • fderiv ℝ f x.1 I :=
    real_linear_complex_expansion (fderiv ℝ f x.1) v
  have hw_exp : fderiv ℝ f x.1 w = w.re • fderiv ℝ f x.1 1 + w.im • fderiv ℝ f x.1 I :=
    real_linear_complex_expansion (fderiv ℝ f x.1) w
  rw [hv_exp, hw_exp, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    h1I_zero, hI1_zero, ← h11_eq_II]
  have hlam2 : (lam x.1) ^ 2 = inner ℝ (fderiv ℝ f x.1 1) (fderiv ℝ f x.1 1) :=
    Real.sq_sqrt (hsq_pos x.1 hxB).le
  have hvw : inner ℝ v w = v.re * w.re + v.im * w.im := by
    change (w * star v).re = _
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hlam2, hvw]
  ring

/-! ## 3. Wing return length lower bound (`(M - 2) * ρ`) -/

/-- If a curve `u : [0, T] → closedBall 0 1` starts at `φ (ρ, θx)` (`θx ∈ [2π kM, 2π kP]`),
runs inside `Σ(iL, iR)` on `(0, T)`, and returns to the circle `φ ({ρ} × [θ' iL, θ' iR])`
in either extreme wing `[θ' iL, 2π iL + π]` or `[2π iR - π, θ' iR]`, then it must cross at
least `M - 1` distinct arcs `σ k` and hence has Euclidean variation at least `(M - 2) * ρ`. -/
theorem cm1_crosscut_wing_return_length
    {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} {θη : ℝ} {K Near : Set ℂ}
    {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 2 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m₀ : ℤ) - 1)
    {θx : ℝ} (hθx : θx ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    {u : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (cont : ContinuousOn u (Icc 0 T))
    (inDisk : MapsTo u (Icc 0 T) (closedBall (0 : ℂ) 1)) (start : u 0 = φ (ρ, θx))
    (inside : ∀ t ∈ Ioo 0 T,
      u t ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    {θ₁ : ℝ} (hθ₁_wing : θ₁ ∈ Icc (θ' iL) (2 * Real.pi * iL + Real.pi) ∨
      θ₁ ∈ Icc (2 * Real.pi * iR - Real.pi) (θ' iR))
    (finish : u T = φ (ρ, θ₁)) :
    ENNReal.ofReal (((M : ℝ) - 2) * ρ) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (u t))) (Icc 0 T) := by
  have pipos := Real.pi_pos
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have hLR : iL < iR := by omega
  have hL1 : iL ≤ (m₀ : ℤ) - 1 := by omega
  have hR0 : (0 : ℤ) ≤ iR := by omega
  have m0ge1 : (1 : ℝ) ≤ m₀ := by
    have : (1 : ℤ) ≤ m₀ := by omega
    exact_mod_cast this
  have θlo : 2 * Real.pi * iL + Real.pi ≤ θx := by
    have h : (iL : ℝ) + 1 ≤ kM := by exact_mod_cast (show iL + 1 ≤ kM by omega)
    nlinarith [hθx.1]
  have θhi : θx ≤ 2 * Real.pi * iR - Real.pi := by
    have h : (kP : ℝ) + 1 ≤ iR := by exact_mod_cast (show kP + 1 ≤ iR by omega)
    nlinarith [hθx.2]
  have sepAt : ∀ i j : ℤ, 0 ≤ i → i ≤ (m₀ : ℤ) - 1 → 0 ≤ j → j ≤ (m₀ : ℤ) - 1 → i ≠ j →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → u a ∈ σ i → u b ∈ σ j →
        ENNReal.ofReal ρ ≤ eVariationOn (fun t => coordinateToEuclidean (F (u t))) (Icc a b) := by
    intro i j hi0 hi1 hj0 hj1 hij a b ha hab hb hua hub
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
    exact H.sigma.apart i j hi0 hi1 hj0 hj1 hij u a b hab (cont.mono hsub) (inDisk.mono_left hsub)
      hua hub
  have hθ₁_dom : θ₁ ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi) := by
    have dL := H.thetaDom low hL1
    have dR := H.thetaDom hR0 high
    have hLiR := H.thetaLt low hLR high
    rcases hθ₁_wing with h | h
    · have hiL_le : (iL : ℝ) ≤ (m₀ : ℝ) - 1 := by exact_mod_cast hL1
      exact ⟨dL.1.trans h.1, h.2.trans (by nlinarith)⟩
    · have hiR_ge : (0 : ℝ) ≤ iR := by exact_mod_cast hR0
      exact ⟨(by nlinarith : -Real.pi ≤ 2 * Real.pi * iR - Real.pi).trans h.1, h.2.trans dR.2⟩
  rcases hθ₁_wing with hLeft | hRight
  · -- Left wing: `u` must hit `σ k` for every `k ∈ Finset.Ico (iL + 1) kM` (`card ≥ M - 1`).
    have visit : ∀ k ∈ Finset.Ico (iL + 1) kM, ∃ t ∈ Icc 0 T, u t ∈ σ k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk0 : (0 : ℤ) ≤ k := by omega
      have hk1 : k ≤ (m₀ : ℤ) - 1 := by omega
      have hkR : k < iR := by omega
      have kθ : 2 * Real.pi * k + Real.pi ≤ θx := by
        have h : (k : ℝ) + 1 ≤ kM := by exact_mod_cast (show k + 1 ≤ kM by omega)
        nlinarith [hθx.1]
      obtain ⟨t₀, ht₀, in₀⟩ := param_disk_cross_starts_inside H low hLR high hk0 hkR high
        θlo θhi kθ θhi hT cont start inside
      have hθ'k_gt : 2 * Real.pi * iL + Real.pi < θ' k := by
        have h1 := (H.thetaBounds hk0 hk1).1
        have h2 : (iL : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
        nlinarith
      have hout : u T ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α k iR) := by
        rw [finish]
        refine param_disk_cross_circle_outside H hk0 hkR high hθ₁_dom
          ⟨le_rfl, by nlinarith⟩ (by rw [Real.cos_neg, Real.cos_pi]) ?_
        rw [Set.disjoint_left]
        intro s hs hs'
        rw [uIcc_of_ge hθ₁_dom.1] at hs
        linarith [hs.2, hs'.1, hLeft.2]
      have rest : param_disk_cross_kappa φ ρ σ θ' k iR ⊆
          param_disk_cross_loop φ ρ σ θ' α iL iR ∪ σ k := by
        have hLk : iL < k := by omega
        have leL := (H.thetaLt low hLk hk1).le
        rintro w ((hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hw)
        · exact Or.inr hw
        · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inr (Or.inl
            ⟨x, ⟨hx1, by linarith [hx2.1, pipos], hx2.2⟩, rfl⟩)))
        · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inr (Or.inr (Or.inl hw))))
      obtain ⟨t, ht, hut⟩ := param_disk_cross_nest H hk0 hkR high rest ht₀ cont inDisk in₀ hout inside
      exact ⟨t, Ioo_subset_Icc_self ht, hut⟩
    choose! time htime using visit
    have count := param_disk_cross_visits_at (fun t => coordinateToEuclidean (F (u t)))
      (fun k t => u t ∈ σ k) time (d := ENNReal.ofReal ρ) (Finset.Ico (iL + 1) kM) htime
      (fun i hi j hj hij a b ha hab hb hua hub => by
        rw [Finset.mem_Ico] at hi hj
        exact sepAt i j (by omega) (by omega) (by omega) (by omega) hij a b ha hab hb hua hub)
    have hcard : M - 1 ≤ (Finset.Ico (iL + 1) kM).card := by
      rw [Int.card_Ico]
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ kM - (iL + 1) by omega)
      omega
    have hbound := param_disk_cross_count_bound (M := M - 1) ρpos.le hcard count
    have hcast : (((M - 1 : ℕ) : ℝ) - 1) * ρ = ((M : ℝ) - 2) * ρ := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
    rwa [hcast] at hbound
  · -- Right wing: `u` must hit `σ k` for every `k ∈ Finset.Ioc kP (iR - 1)` (`card ≥ M - 1`).
    have visit : ∀ k ∈ Finset.Ioc kP (iR - 1), ∃ t ∈ Icc 0 T, u t ∈ σ k := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk0 : (0 : ℤ) ≤ k := by omega
      have hk1 : k ≤ (m₀ : ℤ) - 1 := by omega
      have hLk : iL < k := by omega
      have kθ : θx ≤ 2 * Real.pi * k - Real.pi := by
        have h : (kP : ℝ) + 1 ≤ k := by exact_mod_cast (show kP + 1 ≤ k by omega)
        nlinarith [hθx.2]
      obtain ⟨t₀, ht₀, in₀⟩ := param_disk_cross_starts_inside H low hLR high low hLk hk1
        θlo θhi θlo kθ hT cont start inside
      have hθ'k_lt : θ' k < 2 * Real.pi * iR - Real.pi := by
        have h1 := (H.thetaBounds hk0 hk1).2.1
        have h2 : (k : ℝ) + 1 ≤ iR := by exact_mod_cast (show k + 1 ≤ iR by omega)
        nlinarith
      have hout : u T ∈ param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α iL k) := by
        rw [finish]
        refine param_disk_cross_circle_outside H low hLk hk1 hθ₁_dom
          ⟨by nlinarith, le_rfl⟩ (param_disk_cross_cos_end m₀) ?_
        rw [Set.disjoint_left]
        intro s hs hs'
        rw [uIcc_of_le hθ₁_dom.2] at hs
        linarith [hs.1, hs'.2, hRight.1]
      have rest : param_disk_cross_kappa φ ρ σ θ' iL k ⊆
          param_disk_cross_loop φ ρ σ θ' α iL iR ∪ σ k := by
        have hkR : k < iR := by omega
        have leR := (H.thetaLt hk0 hkR high).le
        rintro w ((hw | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hw)
        · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inl hw))
        · exact Or.inl (param_disk_cross_mem_loop.mpr (Or.inr (Or.inl
            ⟨x, ⟨hx1, hx2.1, by linarith [hx2.2, pipos]⟩, rfl⟩)))
        · exact Or.inr hw
      obtain ⟨t, ht, hut⟩ := param_disk_cross_nest H low hLk hk1 rest ht₀ cont inDisk in₀ hout inside
      exact ⟨t, Ioo_subset_Icc_self ht, hut⟩
    choose! time htime using visit
    have count := param_disk_cross_visits_at (fun t => coordinateToEuclidean (F (u t)))
      (fun k t => u t ∈ σ k) time (d := ENNReal.ofReal ρ) (Finset.Ioc kP (iR - 1)) htime
      (fun i hi j hj hij a b ha hab hb hua hub => by
        rw [Finset.mem_Ioc] at hi hj
        exact sepAt i j (by omega) (by omega) (by omega) (by omega) hij a b ha hab hb hua hub)
    have hcard : M - 1 ≤ (Finset.Ioc kP (iR - 1)).card := by
      rw [Int.card_Ioc]
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (iR - 1) - kP by omega)
      omega
    have hbound := param_disk_cross_count_bound (M := M - 1) ρpos.le hcard count
    have hcast : (((M - 1 : ℕ) : ℝ) - 1) * ρ = ((M : ℝ) - 2) * ρ := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
    rwa [hcast] at hbound

/-! ## 4. Recovery distance from the circle `r = ρ` to `Near` -/

/-- Every closed-disk path from any circle point `φ (ρ, θ₁)` (`θ₁ ∈ [-π, (2 m₀ - 1) π]`) to
`Near` (where `|F · 0| ≤ a`) has Euclidean variation at least
`min (ρ / 2) (min (ρ / 2 - a) (7 * ρ / 12 - a))`. -/
theorem cm1_crosscut_circle_near_distance
    {F : ℂ → Fin 3 → ℝ} (continuousF : ContinuousOn F (closedBall (0 : ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ : ℝ} {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (strip : param_disk_minp_strip F φ r₂ R₂ (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi))
    {Near : Set ℂ} (nearSub : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ w ∈ Near, |F w 0| ≤ a)
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) {K : Set ℂ}
    (connK : IsPreconnected K) (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K)
    (sphereE : e ∈ sphere (0 : ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ ≤ r₂})
    (etaNear : K ∩ sphere (0 : ℂ) 1 ⊆ Near)
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi))
    {q : ℂ} (hqNear : q ∈ Near) (ν : Path (φ (ρ, θ₁)) q)
    (inDisk : ∀ t, ν t ∈ closedBall (0 : ℂ) 1) :
    ENNReal.ofReal (min (ρ / 2) (min (ρ / 2 - a) (7 * ρ / 12 - a))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  have hπ := Real.pi_pos
  have hr₂_pos : 0 < r₂ := strip.pos
  set s_rec : ℝ := ρ / 3 with hs_def
  have hs_pos : 0 < s_rec := by dsimp [s_rec]; linarith
  have hr₂_lt_s : r₂ < s_rec := by dsimp [s_rec]; linarith
  have h3s_eq : 3 * s_rec = ρ := by dsimp [s_rec]; ring
  have h2s_lt_R₂ : 2 * s_rec < R₂ := by dsimp [s_rec]; linarith
  -- Shift angle by `σ_ang = (m₀ - 1) * π` so `[-m₀ π, m₀ π] ↦ [-π, (2 m₀ - 1) π]`!
  set σ_ang : ℝ := ((m₀ : ℝ) - 1) * Real.pi
  let sh : ℝ × ℝ → ℝ × ℝ := fun y => (y.1, y.2 + σ_ang)
  have hsh_cont : Continuous sh := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hsh_ang : ∀ θ ∈ Icc (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi),
      θ + σ_ang ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi) := fun θ hθ =>
    ⟨by dsimp [σ_ang]; linarith [hθ.1], by dsimp [σ_ang]; linarith [hθ.2]⟩
  have hsh_ang_open : ∀ θ ∈ Ioo (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi),
      θ + σ_ang ∈ Ioo (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi) := fun θ hθ =>
    ⟨by dsimp [σ_ang]; linarith [hθ.1], by dsimp [σ_ang]; linarith [hθ.2]⟩
  have hsh_sub : Icc s_rec (2 * s_rec) ×ˢ Icc (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi) ⊆
      sh ⁻¹' (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) := fun y hy =>
    ⟨⟨hr₂_lt_s.le.trans hy.1.1, hy.1.2.trans h2s_lt_R₂.le⟩, hsh_ang y.2 hy.2⟩
  have hsh_open_sub : Ioo s_rec (2 * s_rec) ×ˢ Ioo (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi) ⊆
      sh ⁻¹' (Ioo r₂ R₂ ×ˢ Ioo (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) := fun y hy =>
    ⟨⟨hr₂_lt_s.trans hy.1.1, hy.1.2.trans h2s_lt_R₂⟩, hsh_ang_open y.2 hy.2⟩
  -- Escape continuum `K'` from `φ (s_rec, θη)` to `e ∈ Near` inside `{|Π| ≤ s_rec}`.
  let Seg : Set ℂ := (fun r : ℝ => φ (r, θη)) '' Icc r₂ s_rec
  have hseg_maps : MapsTo (fun r : ℝ => (r, θη)) (Icc r₂ s_rec)
      (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) := fun r hr =>
    ⟨⟨hr.1, hr.2.trans (by linarith [outer, h3s_eq])⟩, hθη⟩
  have hSeg_conn : IsPreconnected Seg :=
    isPreconnected_Icc.image _ (strip.cont.comp (continuous_id.prodMk continuous_const).continuousOn hseg_maps)
  let K' : Set ℂ := K ∪ Seg
  have hK'_conn : IsPreconnected K' :=
    connK.union (φ (r₂, θη)) startK ⟨r₂, left_mem_Icc.mpr hr₂_lt_s.le, rfl⟩ hSeg_conn
  have hK'_start : φ (s_rec, θη) ∈ K' := Or.inr ⟨s_rec, right_mem_Icc.mpr hr₂_lt_s.le, rfl⟩
  have hK'_near : K' ∩ sphere (0 : ℂ) 1 ⊆ Near := by
    rintro w ⟨hw | ⟨r, hr, rfl⟩, hwS⟩
    · exact etaNear ⟨hw, hwS⟩
    · exfalso
      have h1 := mem_ball_zero_iff.mp (strip.disk (hseg_maps hr))
      rw [mem_sphere_zero_iff_norm.mp hwS] at h1
      exact lt_irrefl _ h1
  have hK'_sub : ∀ w ∈ K', w ∈ closedBall (0 : ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F w)‖ ≤ s_rec := by
    rintro w (hw | ⟨r, hr, rfl⟩)
    · exact ⟨(subK hw).1, (subK hw).2.trans hr₂_lt_s.le⟩
    · refine ⟨ball_subset_closedBall (strip.disk (hseg_maps hr)), ?_⟩
      rw [param_disk_minp_strip_radius strip (hseg_maps hr)]; exact hr.2
  -- Rotate `F` by `π` iff `m₀ - 1` is odd!
  let F' : ℂ → Fin 3 → ℝ := if Even (m₀ - 1) then F else spacerHorizontalPiRot ∘ F
  have hcontF' : ContinuousOn F' (closedBall (0 : ℂ) 1) := by
    dsimp only [F']; split_ifs
    · exact continuousF
    · exact spacerHorizontalPiRot_continuous.comp_continuousOn continuousF
  have hharmF' : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F' w 0) z := by
    intro z hz; dsimp only [F']; split_ifs
    · exact harmonic₁ z hz
    · have hfun : (fun w => (spacerHorizontalPiRot ∘ F) w 0) = fun w => -(F w 0) := by
        funext w; change (if (0 : Fin 3) = 2 then F w 2 else -(F w 0)) = -(F w 0); simp
      rw [hfun]; exact (harmonic₁ z hz).neg
  have hnearF' : ∀ w ∈ Near, |F' w 0| ≤ a := by
    intro w hw; dsimp only [F']; split_ifs
    · exact nearSlab w hw
    · have h0 : (spacerHorizontalPiRot (F w)) 0 = -(F w 0) := by
        change (if (0 : Fin 3) = 2 then F w 2 else -(F w 0)) = -(F w 0); simp
      change |(spacerHorizontalPiRot (F w)) 0| ≤ a
      rw [h0, abs_neg]; exact nearSlab w hw
  have hpolar_F' : ∀ y : ℝ × ℝ,
      y ∈ Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi) →
      spatialGraphProjection 0 1 (F' (φ y)) = param_disk_minp_polar (y.1, y.2 - σ_ang) := by
    intro y hy
    have hbase := strip.polar y hy
    have hshift : Complex.exp (((y.2 - σ_ang : ℝ) : ℂ) * I) =
        Complex.exp ((y.2 : ℂ) * I) * Complex.exp (-((σ_ang : ℂ) * I)) := by
      rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add]
    have hexp_σ : Complex.exp (-((σ_ang : ℂ) * I)) = if Even (m₀ - 1) then 1 else -1 := by
      have hm1 : σ_ang = ((m₀ - 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [σ_ang]; rw [Nat.cast_sub hm₀, Nat.cast_one]
      rw [hm1, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, ← neg_mul,
        show -((m₀ - 1 : ℕ) : ℂ) * ((Real.pi : ℂ) * I) =
          ((-((m₀ - 1 : ℕ) : ℤ) : ℂ) * (Real.pi * I)) by push_cast; ring]
      rcases Nat.even_or_odd (m₀ - 1) with hev | hodd
      · simp only [hev, ↓reduceIte]
        obtain ⟨k, hk⟩ := hev
        have h1 : ((-((m₀ - 1 : ℕ) : ℤ) : ℂ) * (Real.pi * I)) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
          rw [hk]; push_cast; ring
        rw [h1, Complex.exp_int_mul_two_pi_mul_I]
      · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
        obtain ⟨k, hk⟩ := hodd
        have h1 : ((-((m₀ - 1 : ℕ) : ℤ) : ℂ) * (Real.pi * I)) =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * I) + -(Real.pi * I) := by
          rw [hk]; push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
          Complex.exp_pi_mul_I, inv_neg, inv_one]
    dsimp only [F']
    split_ifs with hev
    · rw [hbase]; simp only [param_disk_minp_polar, hshift, hexp_σ, hev, ↓reduceIte, mul_one]
    · change spatialGraphProjection 0 1 (spacerHorizontalPiRot (F (φ y))) = _
      rw [spacerHorizontalPiRot_proj, hbase]
      simp only [param_disk_minp_polar, hshift, hexp_σ, hev, ↓reduceIte]; ring
  have hvarEq : eVariationOn (fun t => coordinateToEuclidean (F' (ν t))) univ =
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
    dsimp only [F']; split_ifs
    · rfl
    · unfold eVariationOn
      refine iSup_congr fun p => Finset.sum_congr rfl fun i _ =>
        spacerHorizontalPiRot_edist (F (ν (p.2.1 (i + 1)))) (F (ν (p.2.1 i)))
  rw [← hvarEq]
  let φ' : ℝ × ℝ → ℂ := φ ∘ sh
  have strip' : param_disk_minp_strip F' φ' s_rec (2 * s_rec)
      (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi) :=
    { pos := hs_pos
      radii := by linarith
      angles := by
        have hm1 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
        nlinarith
      cont := strip.cont.comp hsh_cont.continuousOn hsh_sub
      inj := fun y₁ hy₁ y₂ hy₂ heq => by
        have h := strip.inj (hsh_sub hy₁) (hsh_sub hy₂) heq
        have h1 : (sh y₁).1 = (sh y₂).1 := congrArg Prod.fst h
        have h2 : (sh y₁).2 = (sh y₂).2 := congrArg Prod.snd h
        exact Prod.ext h1 (add_right_cancel h2)
      disk := fun y hy => strip.disk (hsh_sub hy)
      isOpenAt := fun y hy W hW => by
        have himg : φ' '' W = φ '' (sh '' W) := image_comp φ sh W
        rw [himg]
        let hshHomeo : Homeomorph (ℝ × ℝ) (ℝ × ℝ) :=
          Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.addRight σ_ang)
        have hshW : sh '' W ∈ 𝓝 (sh y) := hshHomeo.isOpenMap.image_mem_nhds hW
        exact strip.isOpenAt (sh y) (hsh_open_sub hy) (sh '' W) hshW
      polar := fun y hy => by
        have h := hpolar_F' (sh y) (hsh_sub hy)
        simpa only [φ', sh, Function.comp_apply, add_sub_cancel_right] using h }
  have heta' : param_disk_recov_escape F' Near s_rec (φ' (s_rec, θη - σ_ang)) := by
    have heq : φ' (s_rec, θη - σ_ang) = φ (s_rec, θη) := by simp [φ', sh]
    rw [heq]
    refine ⟨K', hK'_conn, hK'_start, ⟨e, Or.inl eK, sphereE⟩, hK'_near, fun w hw => ?_⟩
    have h2 := (hK'_sub w hw).2
    dsimp only [F']; split_ifs
    · exact h2
    · change ‖spatialGraphProjection 0 1 (spacerHorizontalPiRot (F w))‖ ≤ s_rec
      rwa [spacerHorizontalPiRot_proj, norm_neg]
  have hθη' : θη - σ_ang ∈ Icc (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi) :=
    ⟨by dsimp [σ_ang]; linarith [hθη.1], by dsimp [σ_ang]; linarith [hθη.2]⟩
  let A : Set (ℝ × ℝ) :=
    Icc (2 * s_rec) (3 * s_rec) ×ˢ Icc (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi)
  have hA_sub : A ⊆ sh ⁻¹' (Icc r₂ R₂ ×ˢ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) := fun y hy =>
    ⟨⟨by linarith [hy.1.1, hr₂_lt_s, hs_pos], by linarith [hy.1.2, h3s_eq, outer]⟩, hsh_ang y.2 hy.2⟩
  have hθ₁' : θ₁ - σ_ang ∈ Icc (-((m₀ : ℝ) * Real.pi)) ((m₀ : ℝ) * Real.pi) :=
    ⟨by dsimp [σ_ang]; linarith [hθ₁.1], by dsimp [σ_ang]; linarith [hθ₁.2]⟩
  have hxA : (ρ, θ₁ - σ_ang) ∈ A := ⟨⟨by linarith [h3s_eq, hs_pos], by linarith [h3s_eq]⟩, hθ₁'⟩
  have hres := spacer_recov_lemmaII38_distance_any hcontF' hharmF' hm₀ strip' nearSub connNear
    hnearF' hθη' heta' (φc := φ') (A := A) subset_rfl
    (fun y hy r hr => ⟨⟨hr.1, hr.2.trans hy.1.2⟩, hy.2⟩)
    (strip.cont.comp hsh_cont.continuousOn hA_sub)
    (fun y hy => strip.disk (hA_sub hy))
    (fun _ _ _ => rfl)
    (fun y hy => by
      have h := hpolar_F' (sh y) (hA_sub hy)
      simpa only [φ', sh, Function.comp_apply, add_sub_cancel_right] using h)
    (x := (ρ, θ₁ - σ_ang)) (p := φ (ρ, θ₁))
    (Or.inl ⟨hxA, by simp [φ', sh]⟩) hqNear ν inDisk
  have hmin_eq : min (ρ - 3 * s_rec / 2) (min (3 * s_rec / 2 - a) (7 * s_rec / 4 - a)) =
      min (ρ / 2) (min (ρ / 2 - a) (7 * ρ / 12 - a)) := by
    dsimp [s_rec]; ring_nf
  rwa [hmin_eq] at hres

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_unconditional_fermi_potential_of_smallBall_quarter
#print axioms TwoAxisHelicoid.cm1_corII123_of_outward_rays_quarter
#print axioms TwoAxisHelicoid.cm1_barrier_metric_conformal_factor
#print axioms TwoAxisHelicoid.cm1_crosscut_wing_return_length
#print axioms TwoAxisHelicoid.cm1_crosscut_circle_near_distance
