import TwoAxisHelicoid.PStarSurfaceLemmaD
set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceLemmaD

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section MainTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance pstarLemmaDBorelMeas : MeasurableSpace M := borel M
private local instance pstarLemmaDBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Band `k` subset of `T_open` (`k = 0`: inner ball `≤ 32 s`; `k ≥ 1`: `[r_k, 2 r_k]`). -/
def materialFirstHitBand (Y : M → Fin 3 → ℝ) (y₀ : M) (T_open : Set M) (s : ℝ) (k : ℕ) : Set M :=
  {q ∈ T_open |
    (k = 0 ∨ pstarBandR s k ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀))) ∧
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ 2 * pstarBandR s k}

omit [T2Space M] [SigmaCompactSpace M] in
/-- Euclidean distance is bounded by intrinsic Riemannian distance on an isometric immersion. -/
theorem ambient_distance_le_marked_intrinsic_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    {p q : M} {R : ℝ} (hR : 0 ≤ R) (hle : riemannianEDistOf g p q ≤ ENNReal.ofReal R) :
    dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤ R := by
  have hSmoothX : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) 1 (coordinateToEuclidean ∘ Y) :=
    (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).of_le (by simp)
  have h1 : edist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤
      riemannianEDistOf g p q := by
    let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    exact edist_le_riemannianEDist_of_differential_bound hSmoothX
      (fun z v => by
        change ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) z v‖ ≤ ‖v‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
        have heq : ⟪mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) z v,
            mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) z v⟫ = g.inner z v v := by
          rw [← isometric z v v]; rfl
        rw [heq]; rfl) p q
  have h2 : edist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤ ENNReal.ofReal R :=
    h1.trans hle
  rw [edist_dist] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp h2

omit [T2Space M] [SigmaCompactSpace M] in
/-- Curvature bound `κ(x) ≤ pstarBandB C₁bar s k` on `ℬ_{r_k / 32}(q)` for every `q ∈ materialFirstHitBand`. -/
theorem material_first_hit_band_bounds_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    {y₀ : M} {s C₁bar : ℝ} (hs : 0 < s) (hC₁ : 1 ≤ C₁bar)
    {S_cl T_open : Set M}
    (hcurv_T : ∀ q ∈ T_open, ∀ x : M,
      riemannianEDistOf g q x ≤ ENNReal.ofReal
        (max (s / 2) (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 4)) →
      x ∈ S_cl ∧
      (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s) *
        surfaceCurvatureScale Y x ≤ 2 * C₁bar)
    {k : ℕ} {q : M} (hq : q ∈ materialFirstHitBand Y y₀ T_open s k)
    {x : M} (hx : riemannianEDistOf g q x ≤ ENNReal.ofReal (pstarBandR s k / 32)) :
    x ∈ S_cl ∧ surfaceCurvatureScale Y x ≤ pstarBandB C₁bar s k := by
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁]
  have hrk := pstarBandR_pos hs k
  have hrad_le : pstarBandR s k / 32 ≤
      max (s / 2) (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 4) := by
    rcases hq.2.1 with hk0 | hge
    · have hr0 : pstarBandR s k = 16 * s := by unfold pstarBandR; simp [hk0]
      rw [hr0]; exact (by linarith only [hs] : 16 * s / 32 ≤ s / 2).trans (le_max_left _ _)
    · exact (by linarith only [hge, hrk] :
        pstarBandR s k / 32 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 4).trans
        (le_max_right _ _)
  obtain ⟨hxS, hcx⟩ := hcurv_T q hq.1 x (hx.trans (ENNReal.ofReal_le_ofReal hrad_le))
  refine ⟨hxS, ?_⟩
  unfold pstarBandB
  rcases hq.2.1 with hk0 | hge
  · have hr0 : pstarBandR s k = 16 * s := by unfold pstarBandR; simp [hk0]
    have hden_pos : 0 < dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s :=
      add_pos_of_nonneg_of_pos dist_nonneg hs
    have h1 := (le_div_iff₀' hden_pos).mpr hcx
    refine h1.trans ?_
    calc 2 * C₁bar / (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s)
        ≤ 2 * C₁bar / s := div_le_div_of_nonneg_left (by positivity) hs
          (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y x)) (y := coordinateToEuclidean (Y y₀))])
      _ = 32 * C₁bar / pstarBandR s k := by rw [hr0]; ring
  · have hdx_q : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x)) ≤ pstarBandR s k / 32 :=
      ambient_distance_le_marked_intrinsic_radius g smoothY isometric (by linarith only [hrk]) hx
    have hdx_y : pstarBandR s k / 2 ≤ dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) := by
      have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x))
        (coordinateToEuclidean (Y y₀))
      linarith only [htri, hdx_q, hge, hrk]
    have hden_pos : 0 < dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s := by
      linarith only [hdx_y, hrk, hs]
    have h1 := (le_div_iff₀' hden_pos).mpr hcx
    refine h1.trans ?_
    calc 2 * C₁bar / (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s)
        ≤ 2 * C₁bar / (pstarBandR s k / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith only [hrk]) (by linarith only [hdx_y, hs])
      _ = 4 * C₁bar / pstarBandR s k := by rw [div_div_eq_mul_div]; ring
      _ ≤ 32 * C₁bar / pstarBandR s k := div_le_div_of_nonneg_right (by linarith only [hC₁_pos]) hrk.le

/-- **Step 8 helper (`½`-stability on `Ω_M`):** extracted so the typechecker sees a compact context. -/
theorem dyadic_first_hit_separation_implies_half_stability_in_an_arbitrary_oriented_conformal_window
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (y₀ : M) {s t C₁bar : ℝ}
    (hs : 0 < s) (ht : 16 * s ≤ t) (hC₁ : 1 ≤ C₁bar)
    {S_cl S_int K_edge T_open Ω_M : Set M}
    (openSint : IsOpen S_int) (hSint_sub : S_int ⊆ S_cl)
    (hT_sub_Sint : T_open ⊆ S_int) (openΩ : IsOpen Ω_M) (hΩ_sub_T : Ω_M ⊆ T_open)
    (hT_rad : ∀ q ∈ T_open, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ t)
    (hproper_S : ∀ q ∈ S_cl,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ 4 * t →
      IsClosed (range Y ∩ closedBall (Y q) (2 * t)) ∧
      IsCompact ((Y '' S_cl) ∩ closedBall (Y q) (2 * t)))
    (hcurv_T : ∀ q ∈ T_open, ∀ x : M,
      riemannianEDistOf g q x ≤ ENNReal.ofReal
        (max (s / 2) (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 4)) →
      x ∈ S_cl ∧
      (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s) *
        surfaceCurvatureScale Y x ≤ 2 * C₁bar)
    (hcurv_int : ∀ m ∈ S_cl \ K_edge,
      dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * t →
      m ∈ S_int ∧
      ∀ x : M,
        riemannianEDistOf g m x ≤ ENNReal.ofReal
          (max (s / 10) (dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) / 10)) →
        x ∈ S_cl ∧
        (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s) *
          surfaceCurvatureScale Y x ≤ 2 * C₁bar)
    (G_band : ∀ (k : Fin (pstarShellCount s t + 1)) (q : M),
      q ∈ materialFirstHitBand Y y₀ T_open s k.1 →
      UniformTangentGraph Y N q (pstarBandB C₁bar s k.1)
        (pstarPackSheetR1 (pstarBandB C₁bar s k.1)))
    (hnot_bad1 : ∀ (k : Fin (pstarShellCount s t + 1)) (m : M)
      (hm : m ∈ materialFirstHitBand Y y₀ T_open s k.1), m ∈ Ω_M →
      ∃ m0 ∈ S_cl, coordinateToEuclidean (Y m0) ∈
        pstarUpperHalfBall (G_band k m hm) (pstarBandRho C₁bar s k.1))
    (hnot_bad2_hb : ∀ (k : Fin (pstarShellCount s t + 1)) (m : M)
      (hm : m ∈ materialFirstHitBand Y y₀ T_open s k.1), m ∈ Ω_M →
      ∀ m_min ∈ S_cl,
        coordinateToEuclidean (Y m_min) ∈ pstarUpperHalfBall (G_band k m hm) (pstarBandRho C₁bar s k.1) →
        (∀ m' ∈ S_cl, coordinateToEuclidean (Y m') ∈
            pstarUpperHalfBall (G_band k m hm) (pstarBandRho C₁bar s k.1) →
          ‖coordinateToEuclidean (Y m_min) - coordinateToEuclidean (Y m)‖ ≤
            ‖coordinateToEuclidean (Y m') - coordinateToEuclidean (Y m)‖) →
        m_min ∉ K_edge)
    (hnot_bad2_ray : ∀ (k : Fin (pstarShellCount s t + 1)) (m : M)
      (_hm : m ∈ materialFirstHitBand Y y₀ T_open s k.1), m ∈ Ω_M →
      ∀ p₂ ∈ S_cl, ∀ τ ∈ Ioo (0 : ℝ) (4 * pstarBandRho C₁bar s k.1),
        coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y m) + τ • N m →
        (∀ σ ∈ Ioo (0 : ℝ) τ, ∀ m' ∈ S_cl,
          coordinateToEuclidean (Y m') ≠ coordinateToEuclidean (Y m) + σ • N m) →
        p₂ ∉ K_edge)
    {X' : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (hX'onY : ∀ z ∈ D, X' z ∈ range Y) (hX'an : ∀ z ∈ D, AnalyticAt ℝ X' z)
    (hX'conf : ∀ z ∈ D, ConformalCoordinateDerivatives X' z) (hX'imm : ∀ z ∈ D, Injective (fderiv ℝ X' z))
    (hX'inj : InjOn X' D) (hX'align : ∀ z∈D,∀m,X' z=Y m→coordinateToEuclidean (harmonicChartNormal X' z)=N m)
    (covers : ∀m∈Ω_M,∃z∈D,X' z=Y m)
    {f : M → ℝ} (hfsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (hfcomp : HasCompactSupport f) (hfsupp : tsupport f ⊆ Ω_M) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f := by
  have : Nonempty M := ⟨y₀⟩
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁]
  have ht_pos : 0 < t := by linarith only [hs, ht]
  let K := pstarShellCount s t
  refine pstar_surface_unbounded_first_hit_half_stable (S_cl:=S_cl) g embedded smoothY isometric regular minimal unit perpendicular
    D hX'onY hX'an hX'conf hX'imm hX'inj openΩ covers (fun z hzD m hmΩ hzYm=>?_) hfsm hfcomp hfsupp
  have hmT : m ∈ T_open := hΩ_sub_T hmΩ
  -- Find band `k : Fin (K + 1)` containing `m`.
  have hex_k : ∃ k : Fin (K + 1), m ∈ materialFirstHitBand Y y₀ T_open s k.1 := by
    by_cases hm_lt : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) < 16 * s
    · refine ⟨⟨0, Nat.zero_lt_succ K⟩, hmT, Or.inl rfl, ?_⟩
      have hr0 : pstarBandR s 0 = 16 * s := rfl
      rw [hr0]; linarith only [hm_lt, hs]
    · push Not at hm_lt
      have hm_le_t : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ t := hT_rad m hmT
      set r_m := dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))
      set k_nat : ℕ := Nat.floor (Real.log (r_m / (16 * s)) / Real.log 2)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hrm_ge : 1 ≤ r_m / (16 * s) := (one_le_div (by positivity)).mpr hm_lt
      have hkn_lt : k_nat < K := by
        have hle : Real.log (r_m / (16 * s)) / Real.log 2 ≤ Real.log (t / (16 * s)) / Real.log 2 :=
          div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right hm_le_t (by positivity))) hlog2.le
        have hfl := Nat.floor_mono hle
        dsimp only [K, pstarShellCount, k_nat] at hfl ⊢
        omega
      refine ⟨⟨k_nat + 1, Nat.succ_lt_succ hkn_lt⟩, hmT, Or.inr ?_, ?_⟩
      · have heq : pstarBandR s (k_nat + 1) = pstarShellR s k_nat := by unfold pstarBandR; simp
        rw [heq]; unfold pstarShellR
        have hfl : (k_nat : ℝ) ≤ Real.log (r_m / (16 * s)) / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hrm_ge) hlog2.le)
        have h1 : (2 : ℝ) ^ k_nat ≤ r_m / (16 * s) := by
          rw [← Real.exp_log (by positivity : 0 < r_m / (16 * s)),
            show (2 : ℝ) ^ k_nat = Real.exp ((k_nat : ℝ) * Real.log 2) by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
          exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hfl)
        exact (le_div_iff₀ (by positivity)).mp h1
      · have heq : pstarBandR s (k_nat + 1) = pstarShellR s k_nat := by unfold pstarBandR; simp
        rw [heq]; unfold pstarShellR
        have hfl : Real.log (r_m / (16 * s)) / Real.log 2 < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : r_m / (16 * s) < (2 : ℝ) ^ (k_nat + 1) := by
          rw [← Real.exp_log (by positivity : 0 < r_m / (16 * s)),
            show (2 : ℝ) ^ (k_nat + 1) = Real.exp (((k_nat + 1 : ℕ) : ℝ) * Real.log 2) by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
          exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp (by push_cast; exact hfl))
        have h2 := (div_lt_iff₀ (by positivity)).mp h1
        rw [pow_succ] at h2
        linarith only [h2]
  obtain ⟨k, hm_sh⟩ := hex_k
  have hrk := pstarBandR_pos hs k.1
  have hrk_ge := pstarBandR_ge hs k.1
  have hrk_le := pstarBandR_le hs ht k
  have hρk := pstarBandRho_pos hC₁_pos hs k.1
  have hρk_eq := pstarBandRho_eq C₁bar s k.1
  have hB := pstarBandB_pos hC₁_pos hs k.1
  have h4ρ_eq : 4 * pstarBandRho C₁bar s k.1 = pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1 := by
    unfold pstarBandRho pstarPackRho pstarFirstHitRadiusFactor; ring
  have hr1_eq : pstarPackSheetR1 (pstarBandB C₁bar s k.1) =
      pstarFirstHitSheetFactor / pstarBandB C₁bar s k.1 := rfl
  have h2rad_le_2t : 2 * (pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1) ≤ 2 * t := by
    rw [← h4ρ_eq, hρk_eq]
    have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
      div_le_self (by norm_num) (by linarith only [hC₁])
    nlinarith only [h1, hrk, hrk_le]
  have hcomp_S : IsCompact ((Y '' S_cl) ∩ closedBall (X' z) (2 * (pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1))) := by
    rw [hzYm]
    have hcomp2t := (hproper_S m (hSint_sub (hT_sub_Sint hmT)) (by linarith only [hT_rad m hmT, ht_pos])).2
    have hsub : (Y '' S_cl) ∩ closedBall (Y m) (2 * (pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1)) ⊆
        (Y '' S_cl) ∩ closedBall (Y m) (2 * t) :=
      inter_subset_inter_right _ (closedBall_subset_closedBall h2rad_le_2t)
    have hcl_inter : IsClosed ((Y '' S_cl) ∩ closedBall (Y m) (2 * (pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1))) := by
      have heq : (Y '' S_cl) ∩ closedBall (Y m) (2 * (pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1)) =
          ((Y '' S_cl) ∩ closedBall (Y m) (2 * t)) ∩
            closedBall (Y m) (2 * (pstarFirstHitRadiusFactor / pstarBandB C₁bar s k.1)) := by
        ext w; simp only [mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨⟨a, closedBall_subset_closedBall h2rad_le_2t b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
      rw [heq]; exact hcomp2t.isClosed.inter isClosed_closedBall
    exact hcomp2t.of_isClosed_subset hcl_inter hsub
  have h4ρ_lt : 4 * pstarBandRho C₁bar s k.1 ≤ pstarBandR s k.1 / 4 := by
    rw [hρk_eq]
    have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
      div_le_self (by norm_num) (by linarith only [hC₁])
    nlinarith only [h1, hrk]
  -- Helper: build `UniformTangentGraph` at any `p₂ ∈ S_cl \ K_edge` within `4 * ρBand k` of `m`.
  have hsheet_near : ∀ p₂ ∈ S_cl \ K_edge,
      ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y m)‖ ≤ 4 * pstarBandRho C₁bar s k.1 →
      S_cl ∈ 𝓝 p₂ ∧ Nonempty (UniformTangentGraph Y N p₂ (pstarBandB C₁bar s k.1)
        (pstarPackSheetR1 (pstarBandB C₁bar s k.1))) := by
    intro p₂ hp₂ hdist_p2
    have hp2_hi : dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) ≤ 3 * pstarBandR s k.1 := by
      have htri := dist_triangle (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y m))
        (coordinateToEuclidean (Y y₀))
      rw [← dist_eq_norm] at hdist_p2
      linarith only [htri, hdist_p2, h4ρ_lt, hm_sh.2.2, hrk]
    have hp2_lo : k.1 = 0 ∨ (3 / 4) * pstarBandR s k.1 ≤ dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) := by
      rcases hm_sh.2.1 with hk0 | hge
      · exact Or.inl hk0
      · refine Or.inr ?_
        have htri := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y p₂))
          (coordinateToEuclidean (Y y₀))
        rw [dist_comm (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y p₂))] at htri
        rw [← dist_eq_norm] at hdist_p2
        linarith only [htri, hdist_p2, h4ρ_lt, hge, hrk]
    obtain ⟨hp2_int, hp2_curv⟩ := hcurv_int p₂ hp₂ (by linarith only [hp2_hi, hrk_le, ht_pos])
    refine ⟨Filter.mem_of_superset (openSint.mem_nhds hp2_int) hSint_sub, ?_⟩
    have hr1 : 0 < pstarPackSheetR1 (pstarBandB C₁bar s k.1) := by
      unfold pstarPackSheetR1; exact div_pos (by norm_num) hB
    have h4r1_le : 4 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) ≤
        max (s / 10) (dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) / 10) := by
      unfold pstarPackSheetR1 pstarBandB
      have heq : 4 * ((1 / 40 : ℝ) / (32 * C₁bar / pstarBandR s k.1)) = pstarBandR s k.1 / (320 * C₁bar) := by
        rw [div_div_eq_mul_div]; ring
      rw [heq]
      have h1 : pstarBandR s k.1 / (320 * C₁bar) ≤ pstarBandR s k.1 / 320 :=
        div_le_div_of_nonneg_left hrk.le (by norm_num) (by linarith only [hC₁])
      rcases hp2_lo with hk0 | hge
      · have hr0 : pstarBandR s k.1 = 16 * s := by unfold pstarBandR; simp [hk0]
        rw [hr0] at h1 ⊢
        exact (by linarith only [h1, hs] : 16 * s / (320 * C₁bar) ≤ s / 10).trans (le_max_left _ _)
      · exact (by linarith only [h1, hge, hrk] :
          pstarBandR s k.1 / (320 * C₁bar) ≤ dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) / 10).trans
          (le_max_right _ _)
    have hangle : 4 * pstarBandB C₁bar s k.1 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) ≤ 1 / 4 := by
      unfold pstarPackSheetR1
      calc 4 * pstarBandB C₁bar s k.1 * ((1 / 40 : ℝ) / pstarBandB C₁bar s k.1)
          = (4 * (1 / 40)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
        _ = 1 / 10 := by rw [div_self hB.ne']; norm_num
        _ ≤ 1 / 4 := by norm_num
    have h8r1_lt : 8 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) < 2 * t := by
      have h1 : max (s / 10) (dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) / 10) ≤
          max (s / 10) (3 * pstarBandR s k.1 / 10) :=
        max_le_max_left _ (div_le_div_of_nonneg_right hp2_hi (by norm_num))
      have h2 : max (s / 10) (3 * pstarBandR s k.1 / 10) ≤ 3 * t / 10 :=
        max_le (by linarith only [hs, ht]) (by linarith only [hrk_le])
      linarith only [h4r1_le, h1, h2, ht_pos]
    have hprop := (hproper_S p₂ hp₂.1 (by linarith only [hp2_hi, hrk_le, ht_pos])).1
    refine cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
      continuousN unit perpendicular p₂ hB.le hr1 h4r1_le hangle ?_ hprop h8r1_lt
    intro x hx
    have hcx := (hp2_curv x hx).2
    unfold pstarBandB
    rcases hp2_lo with hk0 | hge
    · have hr0 : pstarBandR s k.1 = 16 * s := by unfold pstarBandR; simp [hk0]
      have hden_pos : 0 < dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s :=
        add_pos_of_nonneg_of_pos dist_nonneg hs
      have h1 := (le_div_iff₀' hden_pos).mpr hcx
      refine h1.trans ?_
      calc 2 * C₁bar / (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s)
          ≤ 2 * C₁bar / s := div_le_div_of_nonneg_left (by positivity) hs
            (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y x)) (y := coordinateToEuclidean (Y y₀))])
        _ = 32 * C₁bar / pstarBandR s k.1 := by rw [hr0]; ring
    · have hmax_eq : max (s / 10) (dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) / 10) =
          dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) / 10 :=
        max_eq_right (by linarith only [hge, hrk_ge, hs])
      rw [hmax_eq] at hx
      have hdx_p2 : dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y x)) ≤
          dist (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y y₀)) / 10 :=
        ambient_distance_le_marked_intrinsic_radius g smoothY isometric (by positivity) hx
      have hdx_y : pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) := by
        have htri := dist_triangle (coordinateToEuclidean (Y p₂)) (coordinateToEuclidean (Y x))
          (coordinateToEuclidean (Y y₀))
        linarith only [htri, hdx_p2, hge, hrk]
      have hden_pos : 0 < dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s := by
        linarith only [hdx_y, hrk, hs]
      have h1 := (le_div_iff₀' hden_pos).mpr hcx
      refine h1.trans ?_
      calc 2 * C₁bar / (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s)
          ≤ 2 * C₁bar / (pstarBandR s k.1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith only [hrk]) (by linarith only [hdx_y, hs])
        _ = 4 * C₁bar / pstarBandR s k.1 := by rw [div_div_eq_mul_div]; ring
        _ ≤ 32 * C₁bar / pstarBandR s k.1 := div_le_div_of_nonneg_right (by linarith only [hC₁_pos]) hrk.le
  -- Attain minimum in upper half-ball, get `G_min`, and produce positive normal-ray hit.
  have hne_hb := hnot_bad1 k m hm_sh hmΩ
  have h4ρ_le_R1 : 4 * pstarBandRho C₁bar s k.1 ≤ pstarPackSheetR1 (pstarBandB C₁bar s k.1) := by
    unfold pstarBandRho pstarPackRho pstarPackSheetR1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by norm_num) hB.le
  have hcomp_hb : IsCompact ((Y '' S_cl) ∩ closedBall (Y m) (2 * pstarBandRho C₁bar s k.1)) := by
    have h2ρ_le_2t : 2 * pstarBandRho C₁bar s k.1 ≤ 2 * t := by
      rw [hρk_eq]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, hrk, hrk_le, ht_pos]
    have hcomp2t := (hproper_S m (hSint_sub (hT_sub_Sint hmT)) (by linarith only [hT_rad m hmT, ht_pos])).2
    have hsub : (Y '' S_cl) ∩ closedBall (Y m) (2 * pstarBandRho C₁bar s k.1) ⊆
        (Y '' S_cl) ∩ closedBall (Y m) (2 * t) :=
      inter_subset_inter_right _ (closedBall_subset_closedBall h2ρ_le_2t)
    have hcl : IsClosed ((Y '' S_cl) ∩ closedBall (Y m) (2 * pstarBandRho C₁bar s k.1)) := by
      have heq : (Y '' S_cl) ∩ closedBall (Y m) (2 * pstarBandRho C₁bar s k.1) =
          ((Y '' S_cl) ∩ closedBall (Y m) (2 * t)) ∩ closedBall (Y m) (2 * pstarBandRho C₁bar s k.1) := by
        ext w; simp only [mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨⟨a, closedBall_subset_closedBall h2ρ_le_2t b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
      rw [heq]; exact hcomp2t.isClosed.inter isClosed_closedBall
    exact hcomp2t.of_isClosed_subset hcl hsub
  obtain ⟨m_min, hm_minS, hm_min_hb, _, hm_min_le⟩ := pstar_upperHalfBall_min_attained g embedded
    smoothY isometric regular (G_band k m hm_sh) (unit m) hρk h4ρ_le_R1 hcomp_hb hne_hb
  have hm_min_notK : m_min ∉ K_edge := hnot_bad2_hb k m hm_sh hmΩ m_min hm_minS hm_min_hb hm_min_le
  obtain ⟨_, ⟨G_min⟩⟩ := hsheet_near m_min ⟨hm_minS, hm_min_notK⟩
    (le_of_lt (hm_min_hb.1.trans (by linarith only [hρk])))
  have hGmin_in_S : ∀ b ∈ ball (0 : normalReferencePlane (N m_min)) (6 * pstarPackRho (pstarBandB C₁bar s k.1)),
      G_min.parameter b ∈ S_cl := by
    intro b hb
    have h6_le_r : 6 * pstarPackRho (pstarBandB C₁bar s k.1) ≤ pstarPackSheetR (pstarBandB C₁bar s k.1) := by
      unfold pstarPackRho pstarPackSheetR
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by norm_num) hB.le
    have hb_r : b ∈ ball (0 : normalReferencePlane (N m_min)) (pstarPackSheetR (pstarBandB C₁bar s k.1)) :=
      ball_subset_ball h6_le_r hb
    have hmin_hi : dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y y₀)) ≤ 3 * pstarBandR s k.1 := by
      have htri := dist_triangle (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y m))
        (coordinateToEuclidean (Y y₀))
      have hdm : dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y m)) < pstarBandRho C₁bar s k.1 := by
        rw [dist_eq_norm]; exact hm_min_hb.1
      linarith only [htri, hdm, h4ρ_lt, hm_sh.2.2, hrk, hρk]
    have hmin_lo : k.1 = 0 ∨ (3 / 4) * pstarBandR s k.1 ≤
        dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y y₀)) := by
      rcases hm_sh.2.1 with hk0 | hge
      · exact Or.inl hk0
      · refine Or.inr ?_
        have htri := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y m_min))
          (coordinateToEuclidean (Y y₀))
        rw [dist_comm (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y m_min))] at htri
        have hdm : dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y m)) < pstarBandRho C₁bar s k.1 := by
          rw [dist_eq_norm]; exact hm_min_hb.1
        linarith only [htri, hdm, h4ρ_lt, hge, hrk, hρk]
    have hsmall : 200 * pstarBandB C₁bar s k.1 * pstarPackSheetR (pstarBandB C₁bar s k.1) ≤ 1 := by
      unfold pstarPackSheetR
      calc 200 * pstarBandB C₁bar s k.1 * ((1 / 200 : ℝ) / pstarBandB C₁bar s k.1)
          = (200 * (1 / 200)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
        _ = 1 := by rw [div_self hB.ne']; norm_num
        _ ≤ 1 := le_rfl
    have hrad : pstarPackSheetR (pstarBandB C₁bar s k.1) ≤ pstarPackSheetR1 (pstarBandB C₁bar s k.1) := by
      unfold pstarPackSheetR pstarPackSheetR1
      exact div_le_div_of_nonneg_right (by norm_num) hB.le
    have hd := cm2_uniformTangentGraph_riemannianEDist_tight g embedded smoothY isometric regular
      perpendicular (G_min.restrict hrad) (unit m_min) hB.le hsmall hb_r
    have hb_norm : ‖b‖ ≤ pstarPackSheetR (pstarBandB C₁bar s k.1) := (mem_ball_zero_iff.mp hb_r).le
    have h11_le : (11 / 10 : ℝ) * ‖b‖ ≤
        max (s / 10) (dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y y₀)) / 10) := by
      have h2r_le : 2 * pstarPackSheetR (pstarBandB C₁bar s k.1) ≤
          max (s / 10) (dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y y₀)) / 10) := by
        unfold pstarPackSheetR pstarBandB
        have heq : 2 * ((1 / 200 : ℝ) / (32 * C₁bar / pstarBandR s k.1)) = pstarBandR s k.1 / (3200 * C₁bar) := by
          rw [div_div_eq_mul_div]; ring
        rw [heq]
        have h1 : pstarBandR s k.1 / (3200 * C₁bar) ≤ pstarBandR s k.1 / 3200 :=
          div_le_div_of_nonneg_left hrk.le (by norm_num) (by linarith only [hC₁])
        rcases hmin_lo with hk0 | hge
        · have hr0 : pstarBandR s k.1 = 16 * s := by unfold pstarBandR; simp [hk0]
          rw [hr0] at h1 ⊢
          exact (by linarith only [h1, hs] : 16 * s / (3200 * C₁bar) ≤ s / 10).trans (le_max_left _ _)
        · exact (by linarith only [h1, hge, hrk] :
            pstarBandR s k.1 / (3200 * C₁bar) ≤ dist (coordinateToEuclidean (Y m_min)) (coordinateToEuclidean (Y y₀)) / 10).trans
            (le_max_right _ _)
      have hrp : 0 < pstarPackSheetR (pstarBandB C₁bar s k.1) := by
        unfold pstarPackSheetR; exact div_pos (by norm_num) hB
      nlinarith only [hb_norm, h2r_le, hrp]
    exact ((hcurv_int m_min ⟨hm_minS, hm_min_notK⟩ (by linarith only [hmin_hi, hrk_le, ht_pos])).2 _
      (hd.trans (ENNReal.ofReal_le_ofReal h11_le))).1
  obtain ⟨τ_hit, hτ_hit, hhit_Y⟩ := pstar_upperHalfBall_normal_hit g embedded
    smoothY isometric regular minimal unit perpendicular hB
    (G_band k m hm_sh) G_min hm_min_hb hGmin_in_S
  have hn_align : coordinateToEuclidean (harmonicChartNormal X' z) = N m := hX'align z hzD m hzYm
  have hn_fin3 : harmonicChartNormal X' z = surfaceCartesianEquiv (N m) := by
    rw [← hn_align, surfaceCartesian_toEuclidean]
  have hhit_fin3 : X' z + τ_hit • harmonicChartNormal X' z ∈ Y '' S_cl := by
    rwa [hzYm, hn_fin3]
  have hκ_m : surfaceCurvatureScale Y m ≤ pstarBandB C₁bar s k.1 :=
    (material_first_hit_band_bounds_curvature g smoothY isometric hs hC₁ hcurv_T hm_sh
      (by rw [riemannianEDistOf_self]; exact bot_le)).2
  refine ⟨pstarBandB C₁bar s k.1, hB, hκ_m, ⟨hr1_eq ▸ G_band k m hm_sh⟩, hcomp_S,
    ⟨τ_hit, h4ρ_eq ▸ hτ_hit, hhit_fin3⟩, ?_⟩
  intro t₀ p₂ ht₀ hp₂S hp₂Y hfirst
  have hp₂_euc : coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y m) + t₀ • N m := by
    rw [hp₂Y, map_add, map_smul, hzYm, hn_align]
  have hfirst_euc : ∀ σ ∈ Ioo (0 : ℝ) t₀, ∀ m' ∈ S_cl,
      coordinateToEuclidean (Y m') ≠ coordinateToEuclidean (Y m) + σ • N m := by
    intro σ hσ m' hm'S heq
    apply hfirst σ hσ
    refine ⟨m', hm'S, ?_⟩
    apply pstarPack_toEuclidean_injective
    rw [map_add, map_smul, hzYm, hn_align]
    exact heq
  have hp₂_notK : p₂ ∉ K_edge :=
    hnot_bad2_ray k m hm_sh hmΩ p₂ hp₂S t₀ (h4ρ_eq.symm ▸ ht₀) hp₂_euc hfirst_euc
  have hdist_p2 : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y m)‖ ≤
      4 * pstarBandRho C₁bar s k.1 := by
    rw [hp₂_euc, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.1.le, unit m, mul_one]
    exact (h4ρ_eq.symm ▸ ht₀).2.le
  obtain ⟨hnhds, hGp2⟩ := hsheet_near p₂ ⟨hp₂S, hp₂_notK⟩ hdist_p2
  exact ⟨hnhds, hr1_eq ▸ hGp2⟩


end MainTheorem
end PStarSurfaceLemmaD
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.dyadic_first_hit_separation_implies_half_stability_in_an_arbitrary_oriented_conformal_window
