import TwoAxisHelicoid.PStarSurfaceLemmaD
import TwoAxisHelicoid.PStarSurfacePolarWedge
import TwoAxisHelicoid.PStarSurfaceWedgeGeom

/-!
# Surface Bridge Module 3B-4A: Uniform Preconnected Edge Covers (`K_core` and 4 Log-Graph Collars)

Provides the uniform finite preconnected cover primitives needed for `hK_cover` in
`pstar_surface_lemma_D`:
1. `pstar_intrinsic_ball_preconnected`: open intrinsic balls inside a compact normal ball are
   preconnected.
2. `pstar_wedge_core_collar_cover`: maximal `ρ₀`-separated net cover `K_core_cov` of the core
   collar `{3 r_in / 8 ≤ d(y₀, ·) ≤ 5 r_in / 8}` with uniform cardinality
   `pstarWedgeCoreCoverCount N ε C₁ C₁bar` (depending ONLY on `(N, ε, C₁, C₁bar)`).
3. `pstar_wedge_strip_band_cover`: dyadic-band rectangular grid cover of any `2π`-wide log-graph
   collar rectangle `[log(4 s), log(6 t)] × [θ_a, θ_b]` with uniform cardinality
   `pstarWedgeStripCoverCount C₁bar` (depending ONLY on `C₁bar`).
4. `pstar_wedge_combine_covers`: disjoint-union combiner for two edge covers.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeCover

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Preconnectedness of Open Intrinsic Balls -/

theorem pstar_intrinsic_ball_preconnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)}) :
    IsPreconnected {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
  have hnorm : IsNormalIntrinsicBall g p R :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p
      (by linarith only [hr, hrR] : R ≤ 3 * R)
      compact isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  have hdom : ∀ w ∈ ball (0 : ℂ) R, normalFrame g p w ∈ expDomain g p :=
    fun w hw => framed_exp_domain_of_compact_distance_ball g p compact
      (ball_subset_ball (by linarith only [hr, hrR]) hw)
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) Uexp :=
    (finite_exponential_metric_data g p isOpen_ball hdom nonpos).2.2.2.2
  let Φ := injectiveLocalPartialChart Uexp localF hnorm.injective
  have himg : Φ '' ball (0 : ℂ) r = {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
    rw [injectiveLocalPartialChart_coe]
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩
      have hwR : w ∈ ball (0 : ℂ) R := ball_subset_ball hrR.le hw
      show riemannianEDistOf g p (framedExpMap g p w) < ENNReal.ofReal r
      rw [hnorm.distance w hwR]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hw)
    · intro hq
      have hqR : riemannianEDistOf g p q < ENNReal.ofReal R :=
        hq.trans (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hr, hrR]) |>.mpr hrR)
      obtain ⟨w, hwR, rfl⟩ := hnorm.surjective q hqR
      refine ⟨w, mem_ball_zero_iff.mpr ?_, rfl⟩
      have hd : riemannianEDistOf g p (framedExpMap g p w) < ENNReal.ofReal r := hq
      rw [hnorm.distance w hwR] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hd
  rw [← himg]
  have hsub : ball (0 : ℂ) r ⊆ Φ.source := by
    rw [injectiveLocalPartialChart_source]; exact ball_subset_ball hrR.le
  exact (convex_ball (0 : ℂ) r).isPreconnected.image Φ (Φ.contMDiffOn_toFun.continuousOn.mono hsub)

/-! ## 2. Uniform Core-Collar Cover via Maximal Separated Net -/

/-- Uniform cardinality bound for the core collar `K_core_cov` covering `{3 r_in / 8 ≤ d ≤ 5 r_in / 8}`
by intrinsic balls of radius `ρ₀ = pstarBandRho C₁bar s 0 / 2`. Depends ONLY on `(N, ε, C₁, C₁bar)`. -/
def pstarWedgeCoreCoverCount (N : ℕ) (ε C₁ C₁bar : ℝ) : ℕ :=
  Nat.ceil (pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * pstarWedgeRin N ε C₁ ^ 2 /
    (Real.pi * (5 / (8 * 10000000000 * C₁bar)) ^ 2)) + 1

theorem pstar_wedge_core_collar_cover
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (y₀ : M)
    {N : ℕ} {ε C₁ C₁bar s t : ℝ}
    (hC₁ : 1 ≤ C₁) (hC₁bar : 1 ≤ C₁bar) (hs : 0 < s) (_ht : 16 * s ≤ t)
    (hcomp_y : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (6 * (pstarWedgeRin N ε C₁ * s))})
    (hcomp_z : ∀ z : M, riemannianEDistOf g y₀ z ≤ ENNReal.ofReal (5 * (pstarWedgeRin N ε C₁ * s) / 8) →
      IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (6 * s)})
    (hcurv : ∀ q : M, riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) →
      surfaceCurvatureScale Y q ≤ 2 * C₁ / s) :
    let r_in := pstarWedgeRin N ε C₁ * s
    ∃ K_core_cov : Set M,
      ({q : M | ENNReal.ofReal (3 * r_in / 8) ≤ riemannianEDistOf g y₀ q ∧
          riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (5 * r_in / 8)} ⊆ K_core_cov) ∧
      (K_core_cov ⊆ {q : M | ENNReal.ofReal (r_in / 4) ≤ riemannianEDistOf g y₀ q ∧
          riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (3 * r_in / 4)}) ∧
      ∀ k : Fin (pstarShellCount s t + 1),
        ∃ (P_cov : Fin (pstarWedgeCoreCoverCount N ε C₁ C₁bar) → Set SurfaceEuclideanSpace)
          (c_cov : Fin (pstarWedgeCoreCoverCount N ε C₁ C₁bar) → SurfaceEuclideanSpace),
          (∀ j, IsPreconnected (P_cov j)) ∧
          (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
          (∀ m ∈ K_core_cov, ∃ j, coordinateToEuclidean (Y m) ∈ P_cov j) ∧
          (∀ j, P_cov j ⊆ coordinateToEuclidean '' (Y '' K_core_cov)) := by
  intro r_in
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hpi := Real.pi_pos
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  have hC₁bar_pos : 0 < C₁bar := by linarith only [hC₁bar]
  have hRin_ge : 4 ≤ pstarWedgeRin N ε C₁ := by
    have h8 := pstarWedgeR1_ge_8 N ε C₁; unfold pstarWedgeR1 at h8; linarith only [h8]
  have hRin_pos : 0 < pstarWedgeRin N ε C₁ := by linarith only [hRin_ge]
  have hrin_pos : 0 < r_in := mul_pos hRin_pos hs
  set ρ₀ : ℝ := pstarBandRho C₁bar s 0 / 2 with hρ₀_def
  have hR0_eq : pstarBandR s 0 = 16 * s := by unfold pstarBandR; simp
  have hρ₀_eq : ρ₀ = (5 / (4 * 10000000000 * C₁bar)) * s := by
    rw [hρ₀_def, pstarBandRho_eq, hR0_eq]; field_simp [hC₁bar_pos.ne']; ring
  have hρ₀_pos : 0 < ρ₀ := by rw [hρ₀_eq]; positivity
  have hρ₀_lt_s : ρ₀ < s / 100 := by
    rw [hρ₀_eq]
    have h1 : 5 / (4 * 10000000000 * C₁bar) ≤ 5 / (4 * 10000000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hC₁bar])
    nlinarith only [h1, hs]
  have hρ₀_lt_rin8 : ρ₀ < r_in / 8 := by dsimp only [r_in]; nlinarith only [hρ₀_lt_s, hRin_ge, hs]
  have hρ₀_lt_band : ∀ k : ℕ, ρ₀ < pstarBandRho C₁bar s k := fun k => by
    have hge : pstarBandRho C₁bar s 0 ≤ pstarBandRho C₁bar s k := by
      rw [pstarBandRho_eq, pstarBandRho_eq, hR0_eq]
      exact mul_le_mul_of_nonneg_left (pstarBandR_ge hs k) (by positivity)
    linarith only [hge, hρ₀_def, hρ₀_pos]
  let K_ball : Set M := {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (5 * r_in / 8)}
  let E_core : Set M := {q : M | ENNReal.ofReal (3 * r_in / 8) ≤ riemannianEDistOf g y₀ q ∧
    riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (5 * r_in / 8)}
  have hK_comp : IsCompact K_ball :=
    hcomp_y.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g y₀ (by positivity))
      (fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hrin_pos])))
  have hcomp_3ρ : ∀ z ∈ K_ball, IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * ρ₀)} :=
    fun z hz => (hcomp_z z hz).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g z (by positivity))
      (fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hρ₀_lt_s, hs])))
  obtain ⟨F, hFE, hFsep, hFcov⟩ := pstar_exists_maximal_separated_net g smoothY isometric regular minimal hM
    (E := E_core) hK_comp (fun _ h => h.2) hρ₀_pos hcomp_3ρ
  -- Cardinality bound via disjoint `ℬ_{ρ₀ / 2}(z) ⊆ ℬ_{r_in}(y₀)` and Sturm–Liouville area.
  have hcard_le : F.card ≤ pstarWedgeCoreCoverCount N ε C₁ C₁bar := by
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
    let B : M → Set M := fun z => {q : M | riemannianEDistOf g z q < ENNReal.ofReal (ρ₀ / 2)}
    have hB_open : ∀ z ∈ F, IsOpen (B z) := fun z hz =>
      pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM z
        (by positivity) (by linarith only [hρ₀_pos] : ρ₀ / 2 < ρ₀) (hcomp_3ρ z (hFE hz).2)
    have hB_disj : (F : Set M).PairwiseDisjoint B := by
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro q hq₁ hq₂
      have htri : riemannianEDistOf g z₁ z₂ ≤ riemannianEDistOf g z₁ q + riemannianEDistOf g z₂ q := by
        rw [riemannianEDistOf_comm g z₂ q]; exact riemannianEDistOf_triangle g z₁ q z₂
      have hlt : riemannianEDistOf g z₁ z₂ < ENNReal.ofReal ρ₀ := by
        calc riemannianEDistOf g z₁ z₂ ≤ riemannianEDistOf g z₁ q + riemannianEDistOf g z₂ q := htri
          _ < ENNReal.ofReal (ρ₀ / 2) + ENNReal.ofReal (ρ₀ / 2) := ENNReal.add_lt_add hq₁ hq₂
          _ = ENNReal.ofReal ρ₀ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact not_lt_of_ge (hFsep z₁ hz₁ z₂ hz₂ hne) hlt
    have hB_sub : (⋃ z ∈ F, B z) ⊆ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal r_in} := by
      intro q hq
      obtain ⟨z, hzF, hqz⟩ := mem_iUnion₂.mp hq
      have htri := riemannianEDistOf_triangle g y₀ z q
      have h1 : riemannianEDistOf g y₀ z + riemannianEDistOf g z q <
          ENNReal.ofReal (5 * r_in / 8) + ENNReal.ofReal (ρ₀ / 2) :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFE hzF).2) (hFE hzF).2 hqz
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
      exact (htri.trans_lt h1).trans ((ENNReal.ofReal_lt_ofReal_iff hrin_pos).mpr (by linarith only [hρ₀_lt_rin8, hrin_pos]))
    have hB_low : ∀ z ∈ F, ENNReal.ofReal (Real.pi * (ρ₀ / 2) ^ 2) ≤ μ (B z) := fun z hz =>
      pstar_surface_ball_area_lower g smoothY isometric regular minimal hM z
        (by positivity) (by linarith only [hρ₀_pos] : ρ₀ / 2 < ρ₀) (hcomp_3ρ z (hFE hz).2)
    have hArea_up := (pstar_polar_core_in_bounds g smoothY isometric regular minimal hM y₀
      hC₁_pos hRin_pos hs hcomp_y hcurv).1
    have hsum_le : ENNReal.ofReal ((F.card : ℝ) * (Real.pi * (ρ₀ / 2) ^ 2)) ≤
        ENNReal.ofReal (pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * r_in ^ 2) := by
      calc ENNReal.ofReal ((F.card : ℝ) * (Real.pi * (ρ₀ / 2) ^ 2))
          = (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * (ρ₀ / 2) ^ 2) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = ∑ _z ∈ F, ENNReal.ofReal (Real.pi * (ρ₀ / 2) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ F, μ (B z) := Finset.sum_le_sum fun z hz => hB_low z hz
        _ = μ (⋃ z ∈ F, B z) := (MeasureTheory.measure_biUnion_finset hB_disj fun z hz => (hB_open z hz).measurableSet).symm
        _ ≤ μ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal r_in} := measure_mono hB_sub
        _ ≤ ENNReal.ofReal (pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * r_in ^ 2) := hArea_up
    have hCst_nn : 0 ≤ pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) :=
      (pstarPolarSturmConst_pos (by positivity)).le
    have hreal : (F.card : ℝ) * (Real.pi * (ρ₀ / 2) ^ 2) ≤
        pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * r_in ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le
    have hρ2_eq : ρ₀ / 2 = (5 / (8 * 10000000000 * C₁bar)) * s := by rw [hρ₀_eq]; ring
    have hdiv_le : (F.card : ℝ) ≤ pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) *
        pstarWedgeRin N ε C₁ ^ 2 / (Real.pi * (5 / (8 * 10000000000 * C₁bar)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (F.card : ℝ) * (Real.pi * (5 / (8 * 10000000000 * C₁bar)) ^ 2) * s ^ 2 ≤
          pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * pstarWedgeRin N ε C₁ ^ 2 * s ^ 2 := by
        have hL : (F.card : ℝ) * (Real.pi * (5 / (8 * 10000000000 * C₁bar)) ^ 2) * s ^ 2 =
            (F.card : ℝ) * (Real.pi * (ρ₀ / 2) ^ 2) := by rw [hρ2_eq]; ring
        have hR : pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * pstarWedgeRin N ε C₁ ^ 2 * s ^ 2 =
            pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) * r_in ^ 2 := by dsimp only [r_in]; ring
        rw [hL, hR]; exact hreal
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hs)
    have hceil : F.card ≤ Nat.ceil (pstarPolarSturmConst (2 * C₁ * pstarWedgeRin N ε C₁) *
        pstarWedgeRin N ε C₁ ^ 2 / (Real.pi * (5 / (8 * 10000000000 * C₁bar)) ^ 2)) := by
      exact_mod_cast (hdiv_le.trans (Nat.le_ceil _))
    unfold pstarWedgeCoreCoverCount; omega
  let K_core_cov : Set M := ⋃ z ∈ F, {q : M | riemannianEDistOf g z q < ENNReal.ofReal ρ₀}
  refine ⟨K_core_cov, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨z, hzF, hqz⟩ := hFcov q hq
    exact mem_iUnion₂.mpr ⟨z, hzF, by show riemannianEDistOf g z q < ENNReal.ofReal ρ₀; rw [riemannianEDistOf_comm]; exact hqz⟩
  · intro q hq
    obtain ⟨z, hzF, hqz⟩ := mem_iUnion₂.mp hq
    constructor
    · by_contra hlt; push Not at hlt
      have htri := riemannianEDistOf_triangle g y₀ q z
      rw [riemannianEDistOf_comm g q z] at htri
      have hsum : riemannianEDistOf g y₀ z < ENNReal.ofReal (r_in / 4 + ρ₀) := by
        rw [ENNReal.ofReal_add (by positivity) hρ₀_pos.le]
        exact htri.trans_lt (ENNReal.add_lt_add hlt hqz)
      have hlt' : riemannianEDistOf g y₀ z < ENNReal.ofReal (3 * r_in / 8) :=
        hsum.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r_in / 8)).mpr (by linarith only [hρ₀_lt_rin8]))
      exact not_lt_of_ge (hFE hzF).1 hlt'
    · have htri := riemannianEDistOf_triangle g y₀ z q
      have hsum : riemannianEDistOf g y₀ q < ENNReal.ofReal (5 * r_in / 8 + ρ₀) := by
        rw [ENNReal.ofReal_add (by positivity) hρ₀_pos.le]
        exact htri.trans_lt (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFE hzF).2) (hFE hzF).2 hqz)
      exact hsum.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hρ₀_lt_rin8]))
  · intro k
    let e : Fin F.card ≃ F := F.equivFin.symm
    let P_cov : Fin (pstarWedgeCoreCoverCount N ε C₁ C₁bar) → Set SurfaceEuclideanSpace := fun j =>
      if hj : j.1 < F.card then
        (coordinateToEuclidean ∘ Y) '' {q : M | riemannianEDistOf g (e ⟨j.1, hj⟩).1 q < ENNReal.ofReal ρ₀}
      else ∅
    let c_cov : Fin (pstarWedgeCoreCoverCount N ε C₁ C₁bar) → SurfaceEuclideanSpace := fun j =>
      if hj : j.1 < F.card then coordinateToEuclidean (Y (e ⟨j.1, hj⟩).1) else 0
    refine ⟨P_cov, c_cov, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp only [P_cov]; split_ifs with hj
      · let z := (e ⟨j.1, hj⟩).1
        have hzK : z ∈ K_ball := (hFE (e ⟨j.1, hj⟩).2).2
        have hcomp2 : IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * (2 * ρ₀))} :=
          (hcomp_z z hzK).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g z (by positivity))
            (fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hρ₀_lt_s, hs])))
        have hpc := pstar_intrinsic_ball_preconnected g smoothY isometric regular minimal hM z
          hρ₀_pos (by linarith only [hρ₀_pos] : ρ₀ < 2 * ρ₀) hcomp2
        exact hpc.image (coordinateToEuclidean ∘ Y)
          (coordinateToEuclidean.continuous.comp smoothY.continuous).continuousOn
      · exact isPreconnected_empty
    · intro j x hx; dsimp only [P_cov, c_cov] at hx ⊢; split_ifs with hj
      · simp only [hj, ↓reduceDIte] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        rw [← dist_eq_norm, dist_comm]
        have hd := pstar_surface_dist_le_riemannianEDist g smoothY isometric hρ₀_pos.le hq.le
        exact lt_of_le_of_lt hd (hρ₀_lt_band k.1)
      · simp only [hj, ↓reduceDIte] at hx; exact hx.elim
    · intro m hm
      obtain ⟨z, hzF, hzm⟩ := mem_iUnion₂.mp hm
      let i : Fin F.card := e.symm ⟨z, hzF⟩
      have hi_lt : i.1 < pstarWedgeCoreCoverCount N ε C₁ C₁bar := lt_of_lt_of_le i.2 hcard_le
      refine ⟨⟨i.1, hi_lt⟩, ?_⟩
      dsimp only [P_cov]; simp only [i.2, ↓reduceDIte]
      have heq : (e ⟨i.1, i.2⟩).1 = z := by
        have h1 : (⟨i.1, i.2⟩ : Fin F.card) = i := rfl
        rw [h1]; exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hzF⟩)
      rw [heq]; exact ⟨m, hzm, rfl⟩
    · intro j x hx; dsimp only [P_cov] at hx; split_ifs at hx with hj
      · obtain ⟨q, hq, rfl⟩ := hx
        exact ⟨Y q, ⟨q, mem_iUnion₂.mpr ⟨(e ⟨j.1, hj⟩).1, (e ⟨j.1, hj⟩).2, hq⟩, rfl⟩, rfl⟩
      · exact hx.elim

/-! ## 3. Uniform Dyadic-Band Rectangular Grid Cover for a `2π`-Wide Log-Graph Collar -/

/-- Side count `M_strip(C₁bar)` for covering a dyadic band of a `2π`-wide log-graph collar rectangle. -/
def pstarWedgeStripGridSide (C₁bar : ℝ) : ℕ :=
  Nat.ceil (16 * (3 + 2 * Real.pi) / ((5 / 10000000000 : ℝ) / (32 * C₁bar))) + 1

/-- Total patch count `M_strip(C₁bar)²` for one log-graph collar strip (depends ONLY on `C₁bar`). -/
def pstarWedgeStripCoverCount (C₁bar : ℝ) : ℕ :=
  pstarWedgeStripGridSide C₁bar * pstarWedgeStripGridSide C₁bar

theorem pstar_wedge_strip_band_cover
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (hsmooth : ∀ w ∈ U, ContDiffAt ℝ ∞ u w)
    (hgraph : ∀ w ∈ U, T (Y (Ψ w) - Y y₀) = logarithmicGraph u w)
    (hslope : ∀ w ∈ U, ‖utsMgSlope u w‖ ≤ 1)
    (hu_le : ∀ w ∈ U, |u w| ≤ Real.exp w.re)
    {s t C₁bar θ_a θ_b : ℝ} (hs : 0 < s) (_ht : 16 * s ≤ t) (hC₁bar : 1 ≤ C₁bar)
    (hθ_width : θ_b - θ_a = 2 * Real.pi)
    (hrect_sub : {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ θ_a ≤ w.im ∧ w.im ≤ θ_b} ⊆ U)
    (P_flag : Prop) :
    let K_strip : Set M :=
      if P_flag then Ψ '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ θ_a ≤ w.im ∧ w.im ≤ θ_b}
      else ∅
    ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P_cov : Fin (pstarWedgeStripCoverCount C₁bar) → Set SurfaceEuclideanSpace)
        (c_cov : Fin (pstarWedgeStripCoverCount C₁bar) → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P_cov j)) ∧
        (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K_strip,
          (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))) →
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 →
          ∃ j, coordinateToEuclidean (Y m) ∈ P_cov j) ∧
        (∀ j, P_cov j ⊆ coordinateToEuclidean '' (Y '' K_strip)) := by
  intro K_strip k
  have hpi := Real.pi_pos
  have hC₁bar_pos : 0 < C₁bar := by linarith only [hC₁bar]
  have hrk_pos : 0 < pstarBandR s k.1 := pstarBandR_pos hs k.1
  have hρk_pos : 0 < pstarBandRho C₁bar s k.1 := pstarBandRho_pos hC₁bar_pos hs k.1
  by_cases hP : P_flag
  · set r_k := pstarBandR s k.1
    set x_lo := max (Real.log (4 * s)) (Real.log (r_k / 4))
    set x_hi := min (Real.log (6 * t)) (Real.log (4 * r_k))
    have hK_eq : K_strip = Ψ '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ θ_a ≤ w.im ∧ w.im ≤ θ_b} := by
      dsimp only [K_strip]; simp only [hP, ↓reduceIte]
    have hrad_bounds : ∀ w ∈ U, Real.exp w.re ≤ dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ∧
        dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ≤ 2 * Real.exp w.re := fun w hw => by
      have hnsq : dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ^ 2 =
          Real.exp w.re ^ 2 + (u w) ^ 2 := by
        rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T horth, hgraph w hw,
          coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
          have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h1, Complex.norm_exp]
        linarith only [hxy]
      have husq : (u w) ^ 2 ≤ Real.exp w.re ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_le w hw) 2
      exact ⟨(sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u w)]),
        (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [hnsq, husq, sq_nonneg (Real.exp w.re)])⟩
    have hmem_re : ∀ w, Real.log (4 * s) ≤ w.re → w.re ≤ Real.log (6 * t) → θ_a ≤ w.im → w.im ≤ θ_b →
        (k.1 = 0 ∨ r_k / 2 ≤ dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀))) →
        dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ≤ 4 * r_k →
        x_lo ≤ w.re ∧ w.re ≤ x_hi := by
      intro w h1 h2 h3 h4 hlo hhi
      have hwU : w ∈ U := hrect_sub ⟨h1, h2, h3, h4⟩
      obtain ⟨hge, hle⟩ := hrad_bounds w hwU
      constructor
      · apply max_le h1
        rcases hlo with hk0 | hdist_lo
        · have hr0 : r_k = 16 * s := by dsimp only [r_k]; rw [hk0]; unfold pstarBandR; simp
          rw [hr0, show 16 * s / 4 = 4 * s by ring]; exact h1
        · rw [← Real.log_exp w.re]
          exact Real.log_le_log (by positivity) (by linarith only [hdist_lo, hle])
      · apply le_min h2
        rw [← Real.log_exp w.re]
        exact Real.log_le_log (Real.exp_pos _) (hge.trans hhi)
    by_cases hx_ord : x_lo ≤ x_hi
    · set M : ℕ := pstarWedgeStripGridSide C₁bar with hM_def
      have hM_pos : 0 < M := Nat.succ_pos _
      have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hM_gt : 16 * (3 + 2 * Real.pi) / ((5 / 10000000000 : ℝ) / (32 * C₁bar)) < (M : ℝ) := by
        rw [hM_def]; unfold pstarWedgeStripGridSide; push_cast
        linarith only [Nat.le_ceil (16 * (3 + 2 * Real.pi) / ((5 / 10000000000 : ℝ) / (32 * C₁bar)))]
      have hx_span : x_hi - x_lo ≤ 3 := by
        have h1 : x_hi - x_lo ≤ Real.log (4 * r_k) - Real.log (r_k / 4) :=
          sub_le_sub (min_le_right _ _) (le_max_right _ _)
        have h2 : Real.log (4 * r_k) - Real.log (r_k / 4) = 4 * Real.log 2 := by
          rw [← Real.log_div (by positivity) (by positivity),
            show 4 * r_k / (r_k / 4) = (2 : ℝ) ^ (4 : ℕ) by field_simp [hrk_pos.ne']; ring,
            Real.log_pow]; norm_num
        linarith only [h1, h2, Real.log_two_lt_d9]
      set dx : ℝ := (x_hi - x_lo) / (M : ℝ)
      set dθ : ℝ := (θ_b - θ_a) / (M : ℝ)
      have hdx_nn : 0 ≤ dx := div_nonneg (sub_nonneg.mpr hx_ord) hM_real.le
      have hdθ_pos : 0 < dθ := div_pos (by linarith only [hθ_width, hpi]) hM_real
      have hΨ_cont : ContinuousOn Ψ U := fun w hw => by
        have hev : Y ∘ Ψ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
          filter_upwards [openU.mem_nhds hw] with z hz
          have h1 := congrArg T.symm (hgraph z hz)
          rw [T.symm_apply_apply] at h1; change Y (Ψ z) = _; rw [← h1]; abel
        have hY_at : ContinuousAt (Y ∘ Ψ) w :=
          (continuousAt_const.add (T.symm.continuous.continuousAt.comp
            (logarithmicGraph_contDiffAt (hsmooth w hw)).continuousAt)).congr hev.symm
        exact (embedded.isInducing.continuousAt_iff.mpr hY_at).continuousWithinAt
      let box : Fin (M * M) → Set ℂ := fun j =>
        let ix := j.1 / M; let iθ := j.1 % M
        {w : ℂ | x_lo + (ix : ℝ) * dx ≤ w.re ∧ w.re ≤ x_lo + ((ix + 1 : ℕ) : ℝ) * dx ∧
          θ_a + (iθ : ℝ) * dθ ≤ w.im ∧ w.im ≤ θ_a + ((iθ + 1 : ℕ) : ℝ) * dθ}
      let wctr : Fin (M * M) → ℂ := fun j =>
        let ix := j.1 / M; let iθ := j.1 % M
        ((x_lo + (ix : ℝ) * dx : ℝ) : ℂ) + ((θ_a + (iθ : ℝ) * dθ : ℝ) : ℂ) * I
      have hbox_sub : ∀ j : Fin (M * M),
          box j ⊆ {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ θ_a ≤ w.im ∧ w.im ≤ θ_b} := by
        intro j w hw
        have hix_lt : j.1 / M < M := Nat.div_lt_of_lt_mul j.2
        have hiθ_lt : j.1 % M < M := Nat.mod_lt j.1 hM_pos
        have hix1 : ((j.1 / M + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j.1 / M + 1 ≤ M by omega)
        have hiθ1 : ((j.1 % M + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j.1 % M + 1 ≤ M by omega)
        have hMdx : (M : ℝ) * dx = x_hi - x_lo := mul_div_cancel₀ _ hM_real.ne'
        have hMdθ : (M : ℝ) * dθ = θ_b - θ_a := mul_div_cancel₀ _ hM_real.ne'
        have hix_nn : (0 : ℝ) ≤ ((j.1 / M : ℕ) : ℝ) := Nat.cast_nonneg _
        have hiθ_nn : (0 : ℝ) ≤ ((j.1 % M : ℕ) : ℝ) := Nat.cast_nonneg _
        refine ⟨(le_max_left _ _).trans (by nlinarith only [hw.1, hdx_nn, hix_nn]),
          (hw.2.1.trans (by nlinarith only [hix1, hdx_nn, hMdx])).trans (min_le_left _ _),
          by nlinarith only [hw.2.2.1, hdθ_pos, hiθ_nn],
          hw.2.2.2.trans (by nlinarith only [hiθ1, hdθ_pos, hMdθ])⟩
      have hbox_conv : ∀ j : Fin (M * M), Convex ℝ (box j) := fun j z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ hsum => by
        simp only [box, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have hlin : ∀ {a b c₀ : ℝ}, c₀ ≤ a → c₀ ≤ b → c₀ ≤ t₁ * a + t₂ * b := fun {a b c₀} ha hb => by
          have h1 := mul_le_mul_of_nonneg_left ha ht₁
          have h2 := mul_le_mul_of_nonneg_left hb ht₂
          have h3 : (t₁ + t₂) * c₀ = c₀ := by rw [hsum, one_mul]
          linarith only [h1, h2, h3]
        have hlin2 : ∀ {a b c₀ : ℝ}, a ≤ c₀ → b ≤ c₀ → t₁ * a + t₂ * b ≤ c₀ := fun {a b c₀} ha hb => by
          have h1 := mul_le_mul_of_nonneg_left ha ht₁
          have h2 := mul_le_mul_of_nonneg_left hb ht₂
          have h3 : (t₁ + t₂) * c₀ = c₀ := by rw [hsum, one_mul]
          linarith only [h1, h2, h3]
        exact ⟨hlin hz₁.1 hz₂.1, hlin2 hz₁.2.1 hz₂.2.1, hlin hz₁.2.2.1 hz₂.2.2.1, hlin2 hz₁.2.2.2 hz₂.2.2.2⟩
      have hwctr_mem : ∀ j : Fin (M * M), wctr j ∈ box j := fun j => by
        refine ⟨by simp [wctr], by simp [wctr]; linarith only [hdx_nn],
          by simp [wctr], by simp [wctr]; linarith only [hdθ_pos]⟩
      let P_cov : Fin (pstarWedgeStripCoverCount C₁bar) → Set SurfaceEuclideanSpace :=
        fun j => (coordinateToEuclidean ∘ Y ∘ Ψ) '' box j
      let c_cov : Fin (pstarWedgeStripCoverCount C₁bar) → SurfaceEuclideanSpace :=
        fun j => coordinateToEuclidean (Y (Ψ (wctr j)))
      refine ⟨P_cov, c_cov, ?_, ?_, ?_, ?_⟩
      · intro j
        exact (hbox_conv j).isPreconnected.image (coordinateToEuclidean ∘ Y ∘ Ψ)
          ((coordinateToEuclidean.continuous.comp smoothY.continuous).comp_continuousOn
            (hΨ_cont.mono ((hbox_sub j).trans hrect_sub)))
      · intro j x hx
        obtain ⟨w, hw, rfl⟩ := hx
        have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, wctr j + (τ : ℂ) * (w - wctr j) ∈ U := fun τ hτ => by
          have heq : wctr j + (τ : ℂ) * (w - wctr j) = (1 - τ) • wctr j + τ • w := by
            simp only [Complex.real_smul]; push_cast; ring
          rw [heq]
          exact hrect_sub (hbox_sub j (hbox_conv j (hwctr_mem j) hw (by linarith only [hτ.2]) hτ.1 (by ring)))
        have hdist_seg := (pstar_surface_log_graph_segment_dist g embedded smoothY isometric regular y₀
          horth openU hsmooth hgraph zero_le_one hseg (fun τ hτ => hslope _ (hseg τ hτ))).2
        have hdist_euc := pstar_surface_dist_le_riemannianEDist g smoothY isometric (by positivity) hdist_seg
        rw [← dist_eq_norm, dist_comm]
        refine hdist_euc.trans_lt ?_
        have hmax_le : max (Real.exp (wctr j).re) (Real.exp w.re) ≤ 4 * r_k := by
          have hle_xhi : ∀ z ∈ box j, Real.exp z.re ≤ 4 * r_k := fun z hz => by
            have hix_lt : j.1 / M < M := Nat.div_lt_of_lt_mul j.2
            have hix1 : ((j.1 / M + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j.1 / M + 1 ≤ M by omega)
            have hMdx : (M : ℝ) * dx = x_hi - x_lo := mul_div_cancel₀ _ hM_real.ne'
            have hz_le : z.re ≤ Real.log (4 * r_k) :=
              (hz.2.1.trans (by nlinarith only [hix1, hdx_nn, hMdx])).trans (min_le_right _ _)
            rw [← Real.exp_log (by positivity : 0 < 4 * r_k)]; exact Real.exp_le_exp.mpr hz_le
          exact max_le (hle_xhi _ (hwctr_mem j)) (hle_xhi _ hw)
        have hnorm_le : ‖w - wctr j‖ ≤ dx + dθ := by
          have hre_a : |(w - wctr j).re| ≤ dx := by
            rw [Complex.sub_re, abs_le]; simp only [wctr, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
            have h1 := hw.1; have h2 := hw.2.1; push_cast at h2; constructor <;> linarith only [h1, h2, hdx_nn]
          have him_a : |(w - wctr j).im| ≤ dθ := by
            rw [Complex.sub_im, abs_le]; simp only [wctr, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            have h1 := hw.2.2.1; have h2 := hw.2.2.2; push_cast at h2; constructor <;> linarith only [h1, h2, hdθ_pos]
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hre_a, him_a])
        have hsum_le : dx + dθ ≤ (3 + 2 * Real.pi) / (M : ℝ) := by
          dsimp only [dx, dθ]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hx_span, hθ_width]) hM_real.le
        have h1 : (1 + 1 : ℝ) * max (Real.exp (wctr j).re) (Real.exp w.re) * ‖w - wctr j‖ ≤
            8 * r_k * ((3 + 2 * Real.pi) / (M : ℝ)) := by
          have h1a : (1 + 1 : ℝ) * max (Real.exp (wctr j).re) (Real.exp w.re) ≤ 8 * r_k := by linarith only [hmax_le]
          exact mul_le_mul h1a (hnorm_le.trans hsum_le) (norm_nonneg _) (by positivity)
        have h2 : 8 * r_k * ((3 + 2 * Real.pi) / (M : ℝ)) < pstarBandRho C₁bar s k.1 := by
          rw [pstarBandRho_eq]
          have hM_mul := (div_lt_iff₀ (by positivity : 0 < (5 / 10000000000 : ℝ) / (32 * C₁bar))).mp hM_gt
          have hdiv : (3 + 2 * Real.pi) / (M : ℝ) < ((5 / 10000000000 : ℝ) / (32 * C₁bar)) / 16 := by
            rw [div_lt_div_iff₀ hM_real (by norm_num : (0 : ℝ) < 16)]; linarith only [hM_mul]
          have hmul := mul_lt_mul_of_pos_left hdiv (by positivity : 0 < 8 * r_k)
          have hhalves : 8 * pstarBandR s k.1 * (((5 / 10000000000 : ℝ) / (32 * C₁bar)) / 16) =
              (1 / 2 : ℝ) * (((5 / 10000000000 : ℝ) / (32 * C₁bar)) * pstarBandR s k.1) := by ring
          have hpos : 0 < ((5 / 10000000000 : ℝ) / (32 * C₁bar)) * pstarBandR s k.1 := by positivity
          dsimp only [r_k] at hmul ⊢; linarith only [hmul, hhalves, hpos]
        exact lt_of_le_of_lt h1 h2
      · intro m hm hlo hhi
        rw [hK_eq] at hm
        obtain ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩ := hm
        obtain ⟨hw_lo, hw_hi⟩ := hmem_re w h1 h2 h3 h4 hlo hhi
        let ix : ℕ := if hdx : 0 < dx then min (M - 1) (Nat.floor ((w.re - x_lo) / dx)) else 0
        let iθ : ℕ := min (M - 1) (Nat.floor ((w.im - θ_a) / dθ))
        have hix_lt : ix < M := by dsimp only [ix]; split_ifs <;> omega
        have hiθ_lt : iθ < M := by dsimp only [iθ]; omega
        have hidx_lt : ix * M + iθ < M * M := by nlinarith only [hix_lt, hiθ_lt, hM_pos]
        refine ⟨⟨ix * M + iθ, hidx_lt⟩, ⟨w, ?_, rfl⟩⟩
        have hdiv_eq : (ix * M + iθ) / M = ix := by
          rw [mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hiθ_lt, add_zero]
        have hmod_eq : (ix * M + iθ) % M = iθ := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiθ_lt]
        dsimp only [box]; rw [hdiv_eq, hmod_eq]
        have hMdx : (M : ℝ) * dx = x_hi - x_lo := mul_div_cancel₀ _ hM_real.ne'
        have hMdθ : (M : ℝ) * dθ = θ_b - θ_a := mul_div_cancel₀ _ hM_real.ne'
        have hre_in : x_lo + (ix : ℝ) * dx ≤ w.re ∧ w.re ≤ x_lo + ((ix + 1 : ℕ) : ℝ) * dx := by
          by_cases hdx : 0 < dx
          · have hix_eq : ix = min (M - 1) (Nat.floor ((w.re - x_lo) / dx)) := by dsimp only [ix]; simp only [hdx, ↓reduceDIte]
            rw [hix_eq]
            have hq_nn : 0 ≤ (w.re - x_lo) / dx := div_nonneg (sub_nonneg.mpr hw_lo) hdx.le
            have hle1 : ((min (M - 1) (Nat.floor ((w.re - x_lo) / dx)) : ℕ) : ℝ) ≤ (w.re - x_lo) / dx :=
              (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hq_nn)
            constructor
            · have := (le_div_iff₀ hdx).mp hle1; linarith only [this]
            · by_cases hcap : Nat.floor ((w.re - x_lo) / dx) ≤ M - 1
              · rw [min_eq_right hcap]; push_cast
                have hlt := Nat.lt_floor_add_one ((w.re - x_lo) / dx)
                have := (div_lt_iff₀ hdx).mp hlt; linarith only [this]
              · rw [min_eq_left (by omega : M - 1 ≤ _)]
                have hM1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
                rw [hM1, hMdx]; linarith only [hw_hi]
          · have hdx0 : dx = 0 := le_antisymm (not_lt.mp hdx) hdx_nn
            have hxeq : x_hi = x_lo := by
              have : (M : ℝ) * dx = 0 := by rw [hdx0, mul_zero]
              linarith only [hMdx, this]
            rw [hdx0]; simp; constructor <;> linarith only [hw_lo, hw_hi, hxeq]
        have him_in : θ_a + (iθ : ℝ) * dθ ≤ w.im ∧ w.im ≤ θ_a + ((iθ + 1 : ℕ) : ℝ) * dθ := by
          dsimp only [iθ]
          have hq_nn : 0 ≤ (w.im - θ_a) / dθ := div_nonneg (sub_nonneg.mpr h3) hdθ_pos.le
          have hle1 : ((min (M - 1) (Nat.floor ((w.im - θ_a) / dθ)) : ℕ) : ℝ) ≤ (w.im - θ_a) / dθ :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hq_nn)
          constructor
          · have := (le_div_iff₀ hdθ_pos).mp hle1; linarith only [this]
          · by_cases hcap : Nat.floor ((w.im - θ_a) / dθ) ≤ M - 1
            · rw [min_eq_right hcap]; push_cast
              have hlt := Nat.lt_floor_add_one ((w.im - θ_a) / dθ)
              have := (div_lt_iff₀ hdθ_pos).mp hlt; linarith only [this]
            · rw [min_eq_left (by omega : M - 1 ≤ _)]
              have hM1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
              rw [hM1, hMdθ]; linarith only [h4]
        exact ⟨hre_in.1, hre_in.2, him_in.1, him_in.2⟩
      · intro j x hx
        obtain ⟨w, hw, rfl⟩ := hx
        exact ⟨Y (Ψ w), ⟨Ψ w, hK_eq ▸ ⟨w, hbox_sub j hw, rfl⟩, rfl⟩, rfl⟩
    · refine ⟨fun _ => ∅, fun _ => 0, fun _ => isPreconnected_empty, fun _ _ h => h.elim, ?_, fun _ => empty_subset _⟩
      intro m hm hlo hhi
      rw [hK_eq] at hm
      obtain ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩ := hm
      obtain ⟨hw_lo, hw_hi⟩ := hmem_re w h1 h2 h3 h4 hlo hhi
      exact absurd (hw_lo.trans hw_hi) hx_ord
  · have hK_empty : K_strip = ∅ := by dsimp only [K_strip]; simp only [hP, ↓reduceIte]
    exact ⟨fun _ => ∅, fun _ => 0, fun _ => isPreconnected_empty, fun _ _ h => h.elim,
      fun _ hm _ _ => (hK_empty ▸ hm).elim, fun _ => empty_subset _⟩

/-! ## 4. Disjoint-Union Cover Combiner -/

theorem pstar_wedge_combine_covers {M : Type*} {Y : M → Fin 3 → ℝ} {y₀ : M}
    {s t C₁bar : ℝ} {N₁ N₂ : ℕ} {K₁ K₂ : Set M}
    (h₁ : ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P₁ : Fin N₁ → Set SurfaceEuclideanSpace) (c₁ : Fin N₁ → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P₁ j)) ∧
        (∀ j, ∀ q ∈ P₁ j, ‖q - c₁ j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K₁, (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))) →
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 →
          ∃ j, coordinateToEuclidean (Y m) ∈ P₁ j) ∧
        (∀ j, P₁ j ⊆ coordinateToEuclidean '' (Y '' K₁)))
    (h₂ : ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P₂ : Fin N₂ → Set SurfaceEuclideanSpace) (c₂ : Fin N₂ → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P₂ j)) ∧
        (∀ j, ∀ q ∈ P₂ j, ‖q - c₂ j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K₂, (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))) →
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 →
          ∃ j, coordinateToEuclidean (Y m) ∈ P₂ j) ∧
        (∀ j, P₂ j ⊆ coordinateToEuclidean '' (Y '' K₂))) :
    ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P : Fin (N₁ + N₂) → Set SurfaceEuclideanSpace) (c : Fin (N₁ + N₂) → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P j)) ∧
        (∀ j, ∀ q ∈ P j, ‖q - c j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K₁ ∪ K₂, (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))) →
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 →
          ∃ j, coordinateToEuclidean (Y m) ∈ P j) ∧
        (∀ j, P j ⊆ coordinateToEuclidean '' (Y '' (K₁ ∪ K₂))) := by
  intro k
  obtain ⟨P₁, c₁, hpc₁, hrad₁, hcov₁, hsub₁⟩ := h₁ k
  obtain ⟨P₂, c₂, hpc₂, hrad₂, hcov₂, hsub₂⟩ := h₂ k
  let P : Fin (N₁ + N₂) → Set SurfaceEuclideanSpace := fun j =>
    if hj : j.1 < N₁ then P₁ ⟨j.1, hj⟩ else P₂ ⟨j.1 - N₁, by omega⟩
  let c : Fin (N₁ + N₂) → SurfaceEuclideanSpace := fun j =>
    if hj : j.1 < N₁ then c₁ ⟨j.1, hj⟩ else c₂ ⟨j.1 - N₁, by omega⟩
  refine ⟨P, c, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [P]; split_ifs with hj
    · exact hpc₁ _
    · exact hpc₂ _
  · intro j q hq; dsimp only [P, c] at hq ⊢; split_ifs with hj
    · simp only [hj, ↓reduceDIte] at hq; exact hrad₁ _ q hq
    · simp only [hj, ↓reduceDIte] at hq; exact hrad₂ _ q hq
  · intro m hm hlo hhi
    rcases hm with hm₁ | hm₂
    · obtain ⟨j, hj⟩ := hcov₁ m hm₁ hlo hhi
      refine ⟨⟨j.1, by omega⟩, ?_⟩; dsimp only [P]; simp only [j.2, ↓reduceDIte]; exact hj
    · obtain ⟨j, hj⟩ := hcov₂ m hm₂ hlo hhi
      refine ⟨⟨N₁ + j.1, by omega⟩, ?_⟩
      have hnot : ¬ N₁ + j.1 < N₁ := by omega
      dsimp only [P]; simp only [hnot, ↓reduceDIte]
      have heq : (⟨N₁ + j.1 - N₁, by omega⟩ : Fin N₂) = j := Fin.ext (show N₁ + j.1 - N₁ = j.1 by omega)
      rw [heq]; exact hj
  · intro j; dsimp only [P]; split_ifs with hj
    · exact (hsub₁ _).trans (image_mono (image_mono subset_union_left))
    · exact (hsub₂ _).trans (image_mono (image_mono subset_union_right))

end PStarSurfaceWedgeCover
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_intrinsic_ball_preconnected
#print axioms TwoAxisHelicoid.pstar_wedge_core_collar_cover
#print axioms TwoAxisHelicoid.pstar_wedge_strip_band_cover
#print axioms TwoAxisHelicoid.pstar_wedge_combine_covers
