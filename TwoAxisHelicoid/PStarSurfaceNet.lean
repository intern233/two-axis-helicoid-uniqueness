import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.PStarSurfaceHalfBall
import TwoAxisHelicoid.PStarSurfaceCutoff

/-!
# PStar Surface Bridge, Module 2D: Maximal Separated Nets, 3D Ball Covers & `C^∞` Cutoff Energy

Standalone geometric-analytic primitives feeding `PStarSurfaceLemmaD`:
1. `pstar_open_intrinsic_ball_isOpen`: open intrinsic balls `ℬ_r(p)` are open inside a normal
   intrinsic ball on a `K ≤ 0` minimal disk `M ≃ₜ ℂ`.
2. `pstar_exists_maximal_separated_net`: every subset `E` of a compact set `K ⊆ M` admits a
   maximal `ρ`-intrinsically-separated finite net `F : Finset M` (no Zorn's lemma, pure finite
   subcover + `Nat.findGreatest`).
3. `pstar_ball_cover_5_by_4`: explicit `Fin 125` (`5 × 5 × 5` cube grid) cover of `ball c₀ (5 * ρ)`
   in `SurfaceEuclideanSpace` by balls of radius `4 * ρ` centered inside `ball c₀ (5 * ρ)`.
4. `pstar_single_bump_exists_with_energy`: for any center `z : M`, scale `ρ' > 0`, and curvature
   bound `κ ≤ B` with `B * (3 * ρ') ≤ 1`, constructs `η_z : M → ℝ` (`C^∞`, `= 1` on `ℬ_{9/4 ρ'}(z)`,
   `tsupport η_z ⊆ ℬ_{3 ρ'}(z)`) with scale-invariant `L²` Dirichlet energy
   `∫⁻ normGradSqFun g η_z ≤ pstarSingleBumpEnergyConst` and support area `≤ 9 * pstarUnitSturmConst * ρ'²`.
5. `pstar_product_cutoff_lintegral_bound`: combines `pstarSmoothProductCutoff_normGradSq_le` with
   `pstar_single_bump_exists_with_energy` to bound both the Bochner & Lebesgue Dirichlet energy and
   the bad-set measure of `pstarSmoothProductCutoff η`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceNet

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

/-! ## 1. Openness of intrinsic balls and maximal separated finite nets -/

section MaximalNet

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- Inside a compact normal radius `3 * R` on a `K ≤ 0` minimal disk `M ≃ₜ ℂ`, every open
intrinsic ball `{q | riemannianEDistOf g p q < ENNReal.ofReal r}` (`0 < r < R`) is open. -/
theorem pstar_open_intrinsic_ball_isOpen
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
    IsOpen {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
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
  have hsub_src : (⟨ball (0 : ℂ) r, isOpen_ball⟩ : TopologicalSpace.Opens ℂ).1 ⊆ Φ.source := by
    rw [injectiveLocalPartialChart_source]; exact ball_subset_ball hrR.le
  exact image_opens_isOpen Φ hsub_src

/-- **Maximal `ρ`-separated finite net inside any subset of a compact set `K ⊆ M`.** -/
theorem pstar_exists_maximal_separated_net
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) {K E : Set M} (hK : IsCompact K) (hEK : E ⊆ K) {ρ : ℝ} (hρ : 0 < ρ)
    (hcompK : ∀ z ∈ K, IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * ρ)}) :
    ∃ F : Finset M,
      (F : Set M) ⊆ E ∧
      (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ENNReal.ofReal ρ ≤ riemannianEDistOf g x₁ x₂) ∧
      (∀ x ∈ E, ∃ z ∈ F, riemannianEDistOf g x z < ENNReal.ofReal ρ) := by
  classical
  -- Cover `K` by finitely many open intrinsic balls of radius `ρ / 2`.
  have hopen : ∀ z ∈ K, IsOpen {q : M | riemannianEDistOf g z q < ENNReal.ofReal (ρ / 2)} :=
    fun z hz => pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM z
      (by positivity) (by linarith only [hρ]) (hcompK z hz)
  have hcover : K ⊆ ⋃ z ∈ K, {q : M | riemannianEDistOf g z q < ENNReal.ofReal (ρ / 2)} := by
    intro z hz
    exact mem_biUnion hz (by
      show riemannianEDistOf g z z < ENNReal.ofReal (ρ / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨Cset, _, hCfin, hCcov⟩ := hK.elim_finite_subcover_image hopen hcover
  let C : Finset M := hCfin.toFinset
  -- Every `ρ`-separated `Finset` `F ⊆ E` has `F.card ≤ C.card` via injection into `C`.
  have hcard_le : ∀ F : Finset M, (F : Set M) ⊆ E →
      (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ENNReal.ofReal ρ ≤ riemannianEDistOf g x₁ x₂) →
      F.card ≤ C.card := by
    intro F hFE hFsep
    have hmap : ∀ x ∈ F, ∃ c ∈ C, riemannianEDistOf g c x < ENNReal.ofReal (ρ / 2) := fun x hx => by
      have hxK : x ∈ K := hEK (hFE hx)
      obtain ⟨c, hcC, hcx⟩ := mem_iUnion₂.mp (hCcov hxK)
      exact ⟨c, hCfin.mem_toFinset.mpr hcC, hcx⟩
    choose f hfC hfd using hmap
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ F then f x hx else x)
      (fun x hx => by
        have hxF : x ∈ F := hx
        show (if hx' : x ∈ F then f x hx' else x) ∈ (C : Set M)
        simp only [Finset.mem_coe, hxF, ↓reduceDIte]
        exact hfC x hxF) ?_
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁F : x₁ ∈ F := hx₁
    have hx₂F : x₂ ∈ F := hx₂
    dsimp only at heq
    simp only [hx₁F, hx₂F, ↓reduceDIte] at heq
    by_contra hne
    have hd₁ := hfd x₁ hx₁F
    have hd₂ := hfd x₂ hx₂F
    rw [heq] at hd₁
    have htri := riemannianEDistOf_triangle g x₁ (f x₂ hx₂F) x₂
    rw [riemannianEDistOf_comm g x₁ (f x₂ hx₂F)] at htri
    have hsum : riemannianEDistOf g (f x₂ hx₂F) x₁ + riemannianEDistOf g (f x₂ hx₂F) x₂ <
        ENNReal.ofReal ρ := by
      have h1 := ENNReal.add_lt_add hd₁ hd₂
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h1
      exact h1
    exact not_lt_of_ge (hFsep x₁ hx₁F x₂ hx₂F hne) (htri.trans_lt hsum)
  -- Maximize `F.card` up to `C.card` via `Nat.findGreatest`.
  let P : ℕ → Prop := fun n =>
    ∃ F : Finset M, F.card = n ∧ (F : Set M) ⊆ E ∧
      ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ENNReal.ofReal ρ ≤ riemannianEDistOf g x₁ x₂
  have hP0 : P 0 := ⟨∅, Finset.card_empty, by simp, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  set nMax := Nat.findGreatest P C.card with hnMax_def
  have hPmax : P nMax := Nat.findGreatest_spec (Nat.zero_le C.card) hP0
  obtain ⟨F, hFcard, hFE, hFsep⟩ := hPmax
  refine ⟨F, hFE, hFsep, ?_⟩
  intro x hxE
  by_contra hfar
  push Not at hfar
  have hxnotF : x ∉ F := fun hxF => by
    have h0 := hfar x hxF
    rw [riemannianEDistOf_self] at h0
    exact not_lt_of_ge h0 (ENNReal.ofReal_pos.mpr hρ)
  let F' : Finset M := insert x F
  have hF'E : (F' : Set M) ⊆ E := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqF
    · exact hxE
    · exact hFE hqF
  have hF'sep : ∀ x₁ ∈ F', ∀ x₂ ∈ F', x₁ ≠ x₂ → ENNReal.ofReal ρ ≤ riemannianEDistOf g x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁F <;> rcases Finset.mem_insert.mp hx₂ with rfl | hx₂F
    · exact (hne rfl).elim
    · exact hfar x₂ hx₂F
    · rw [riemannianEDistOf_comm]; exact hfar x₁ hx₁F
    · exact hFsep x₁ hx₁F x₂ hx₂F hne
  have hF'card : F'.card = nMax + 1 := by
    rw [Finset.card_insert_of_notMem hxnotF, hFcard]
  have hleC : nMax + 1 ≤ C.card := hF'card ▸ hcard_le F' hF'E hF'sep
  have hgt : ¬ P (nMax + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self nMax) hleC
  exact hgt ⟨F', hF'card, hF'E, hF'sep⟩

end MaximalNet

/-! ## 2. Covering `ball c₀ (5 * ρ)` in `ℝ³` by `125` balls of radius `4 * ρ` -/

/-- Explicit `5 × 5 × 5` cube-grid cover of `ball c₀ (5 * ρ)` in `SurfaceEuclideanSpace` by `125`
balls of radius `4 * ρ` whose centers lie inside `ball c₀ (5 * ρ)`. -/
theorem pstar_ball_cover_5_by_4 (c₀ : SurfaceEuclideanSpace) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ centers : Fin 125 → SurfaceEuclideanSpace,
      (∀ m, ‖centers m - c₀‖ < 5 * ρ) ∧
      ∀ x : SurfaceEuclideanSpace, ‖x - c₀‖ < 5 * ρ →
        ∃ m : Fin 125, ‖x - centers m‖ < 4 * ρ := by
  let idxEquiv : Fin 125 ≃ (Fin 5 × Fin 5 × Fin 5) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 5 × Fin 5 × Fin 5) = 125)).symm
  let coordShift : Fin 5 → ℝ := fun k => (2 * (k.1 : ℝ) - 4) * ρ
  let clampVec : SurfaceEuclideanSpace → SurfaceEuclideanSpace := fun v =>
    if ‖v‖ < 5 * ρ then v else ((9 / 2) * ρ / ‖v‖) • v
  let centers : Fin 125 → SurfaceEuclideanSpace := fun m =>
    c₀ + clampVec (coordinateToEuclidean
      ![coordShift (idxEquiv m).1, coordShift (idxEquiv m).2.1, coordShift (idxEquiv m).2.2])
  refine ⟨centers, ?_, ?_⟩
  · intro m
    dsimp only [centers]
    rw [add_sub_cancel_left]
    set v := coordinateToEuclidean
      ![coordShift (idxEquiv m).1, coordShift (idxEquiv m).2.1, coordShift (idxEquiv m).2.2]
    dsimp only [clampVec]
    split_ifs with hv
    · exact hv
    · have hv_pos : 0 < ‖v‖ := by linarith only [not_lt.mp hv, hρ]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
      linarith only [hρ]
  · intro x hx
    have hcoord : ∀ j : Fin 3, ∃ k : Fin 5, |(x - c₀) j - coordShift k| ≤ ρ := by
      intro j
      have hj_abs : |(x - c₀) j| < 5 * ρ := by
        have h1 : ‖(x - c₀) j‖ ≤ ‖x - c₀‖ := PiLp.norm_apply_le (x - c₀) j
        simpa [Real.norm_eq_abs] using h1.trans_lt hx
      have hj := abs_lt.mp hj_abs
      set t : ℝ := ((x - c₀) j + 5 * ρ) / (2 * ρ)
      have ht0 : 0 < t := div_pos (by linarith only [hj.1]) (by positivity)
      have ht5 : t < 5 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hj.2])
      let k : Fin 5 := ⟨Nat.floor t, (Nat.floor_lt ht0.le).mpr ht5⟩
      refine ⟨k, ?_⟩
      have hlo : (k.1 : ℝ) ≤ t := Nat.floor_le ht0.le
      have hhi : t < (k.1 : ℝ) + 1 := Nat.lt_floor_add_one t
      have ht_mul : t * (2 * ρ) = (x - c₀) j + 5 * ρ := div_mul_cancel₀ _ (by positivity)
      dsimp only [coordShift]
      rw [abs_le]
      constructor <;> nlinarith only [hlo, hhi, ht_mul, hρ]
    obtain ⟨k0, hk0⟩ := hcoord 0
    obtain ⟨k1, hk1⟩ := hcoord 1
    obtain ⟨k2, hk2⟩ := hcoord 2
    let m : Fin 125 := idxEquiv.symm (k0, k1, k2)
    refine ⟨m, ?_⟩
    set v := coordinateToEuclidean ![coordShift k0, coordShift k1, coordShift k2]
    have hidx : idxEquiv m = (k0, k1, k2) := idxEquiv.apply_symm_apply _
    have hcm : centers m = c₀ + clampVec v := by
      dsimp only [centers]; rw [hidx]
    rw [hcm]
    have hxv : ‖(x - c₀) - v‖ ≤ Real.sqrt 3 * ρ := by
      have hsq : ‖(x - c₀) - v‖ ^ 2 ≤ (Real.sqrt 3 * ρ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Fin.sum_univ_three]
        have h0 : ‖((x - c₀) - v) 0‖ ^ 2 ≤ ρ ^ 2 := by
          simpa [v, Real.norm_eq_abs, coordinateToEuclidean] using pow_le_pow_left₀ (abs_nonneg _) hk0 2
        have h1 : ‖((x - c₀) - v) 1‖ ^ 2 ≤ ρ ^ 2 := by
          simpa [v, Real.norm_eq_abs, coordinateToEuclidean] using pow_le_pow_left₀ (abs_nonneg _) hk1 2
        have h2 : ‖((x - c₀) - v) 2‖ ^ 2 ≤ ρ ^ 2 := by
          simpa [v, Real.norm_eq_abs, coordinateToEuclidean] using pow_le_pow_left₀ (abs_nonneg _) hk2 2
        linarith only [h0, h1, h2]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsqrt3 : Real.sqrt 3 < 2 := by
      have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith only [this, h4]
    have hdiff_eq : x - (c₀ + clampVec v) = (x - c₀) - clampVec v := by abel
    rw [hdiff_eq]
    dsimp only [clampVec]
    split_ifs with hv
    · nlinarith only [hxv, hsqrt3, hρ]
    · -- `‖v‖ ≥ 5 * ρ`, while `‖x - c₀‖ < 5 * ρ` and `‖(x - c₀) - v‖ ≤ √3 * ρ`.
      -- Hence `‖v‖ < (5 + √3) * ρ`, so `‖v - (9/2 ρ / ‖v‖) v‖ = ‖v‖ - 9/2 ρ < (1/2 + √3) ρ`,
      -- and `‖(x - c₀) - clampVec v‖ < (1/2 + 2 √3) ρ < (1/2 + 7/2) ρ = 4 ρ`.
      have hv_ge : 5 * ρ ≤ ‖v‖ := not_lt.mp hv
      have hv_pos : 0 < ‖v‖ := by linarith only [hv_ge, hρ]
      have hv_le : ‖v‖ < (5 + Real.sqrt 3) * ρ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub v (x - c₀) 0
        simp only [sub_zero] at htri
        rw [norm_sub_rev] at htri
        linarith only [htri, hx, hxv]
      have hshrink : ‖v - ((9 / 2) * ρ / ‖v‖) • v‖ = ‖v‖ - (9 / 2) * ρ := by
        have h1 : v - ((9 / 2) * ρ / ‖v‖) • v = (1 - (9 / 2) * ρ / ‖v‖) • v := by
          rw [sub_smul, one_smul]
        have hfac_nn : 0 ≤ 1 - (9 / 2) * ρ / ‖v‖ := by
          have hlt : (9 / 2) * ρ / ‖v‖ ≤ 1 := (div_le_one hv_pos).mpr (by linarith only [hv_ge, hρ])
          linarith only [hlt]
        rw [h1, norm_smul, Real.norm_of_nonneg hfac_nn, sub_mul, one_mul,
          div_mul_cancel₀ _ hv_pos.ne']
      have htri := norm_sub_le_norm_sub_add_norm_sub (x - c₀) v (((9 / 2) * ρ / ‖v‖) • v)
      have hsqrt3_18 : Real.sqrt 3 < 7 / 4 := by
        have hsq : Real.sqrt 3 ^ 2 < (7 / 4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 3]
      nlinarith only [htri, hxv, hshrink, hv_le, hsqrt3_18, hρ]

/-! ## 3. Single-bump and product-cutoff `L²` Dirichlet energy bounds on `(M, g)` -/

/-- Universal Sturm–Liouville unit-scale constant `(2π) (cosh 1 - 1)`. -/
def pstarUnitSturmConst : ℝ := (2 * Real.pi) * (Real.cosh 1 - 1)

theorem pstarUnitSturmConst_pos : 0 < pstarUnitSturmConst := by
  unfold pstarUnitSturmConst
  have hcosh : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  exact mul_pos (by positivity [Real.pi_pos]) (sub_pos.mpr hcosh)

/-- Scale-invariant `L²` Dirichlet energy constant for a single smooth ball bump `η_z`. -/
def pstarSingleBumpEnergyConst : ℝ :=
  9 * pstarSmoothBumpGradConst ^ 2 * pstarUnitSturmConst

theorem pstarSingleBumpEnergyConst_pos : 0 < pstarSingleBumpEnergyConst := by
  unfold pstarSingleBumpEnergyConst
  have h1 := pstarSmoothBumpGradConst_pos
  have h2 := pstarUnitSturmConst_pos
  positivity

section CutoffEnergy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

private local instance pstarNetBorelMeas : MeasurableSpace M := borel M
private local instance pstarNetBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **Single-bump construction with scale-invariant `L²` Dirichlet energy and support area.** -/
theorem pstar_single_bump_exists_with_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (z : M) {ρ' B : ℝ} (hρ' : 0 < ρ') (hBρ : B * (3 * ρ') ≤ 1)
    (compact : IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (12 * ρ')})
    (curv : ∀ q : M, riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * ρ') →
      surfaceCurvatureScale Y q ≤ B) :
    ∃ η : M → ℝ,
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η ∧
      (∀ q, 0 ≤ η q ∧ η q ≤ 1) ∧
      (∀ q, riemannianEDistOf g z q < ENNReal.ofReal (9 / 4 * ρ') → η q = 1) ∧
      (∀ q, ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g z q → η q = 0) ∧
      tsupport η ⊆ {q | riemannianEDistOf g z q < ENNReal.ofReal (3 * ρ')} ∧
      (∀ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q ≤ (pstarSmoothBumpGradConst / ρ') ^ 2) ∧
      riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
          {q | riemannianEDistOf g z q < ENNReal.ofReal (3 * ρ')} ≤
        ENNReal.ofReal (9 * pstarUnitSturmConst * ρ' ^ 2) ∧
      ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤
        ENNReal.ofReal pstarSingleBumpEnergyConst := by
  have hcomp3 : IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * (4 * ρ'))} := by
    simpa [show (3 : ℝ) * (4 * ρ') = 12 * ρ' by ring] using compact
  have hnorm : IsNormalIntrinsicBall g z (4 * ρ') :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal z
      (by linarith only [hρ'] : 4 * ρ' ≤ 3 * (4 * ρ'))
      hcomp3 isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  have hdom : ∀ w ∈ ball (0 : ℂ) (4 * ρ'), normalFrame g z w ∈ expDomain g z :=
    fun w hw => framed_exp_domain_of_compact_distance_ball g z hcomp3
      (ball_subset_ball (by linarith only [hρ']) hw)
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (4 * ρ'), isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g z) Uexp :=
    (finite_exponential_metric_data g z isOpen_ball hdom nonpos).2.2.2.2
  let Φz := injectiveLocalPartialChart Uexp localF hnorm.injective
  have hΦsrc : Φz.source = ball (0 : ℂ) (4 * ρ') := injectiveLocalPartialChart_source Uexp localF hnorm.injective
  have hΦcoe : (Φz : ℂ → M) = framedExpMap g z := injectiveLocalPartialChart_coe Uexp localF hnorm.injective
  have hΦtgt : Φz.target = {q : M | riemannianEDistOf g z q < ENNReal.ofReal (4 * ρ')} := by
    ext q; constructor
    · intro hq
      have hw : Φz.symm q ∈ Φz.source := Φz.map_target hq
      rw [hΦsrc] at hw
      have heq : framedExpMap g z (Φz.symm q) = q := by
        rw [← hΦcoe]; exact Φz.toPartialEquiv.right_inv hq
      rw [← heq]
      show riemannianEDistOf g z (framedExpMap g z (Φz.symm q)) < ENNReal.ofReal (4 * ρ')
      rw [hnorm.distance (Φz.symm q) hw]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mem_ball_zero_iff.mp hw)
    · intro hq
      obtain ⟨w, hw, rfl⟩ := hnorm.surjective q hq
      rw [← hΦcoe]
      exact Φz.map_source (by rw [hΦsrc]; exact hw)
  obtain ⟨hsm, hbd, heq1, heq0, htsupp, hgrad⟩ :=
    pstar_smoothSingleBump_properties g z hρ' hdom hnorm Φz hΦsrc hΦcoe hΦtgt
  set η := pstarSmoothSingleBump Φz ρ'
  set B3 : Set M := {q : M | riemannianEDistOf g z q < ENNReal.ofReal (3 * ρ')}
  have harea : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g B3 ≤
      ENNReal.ofReal (9 * pstarUnitSturmConst * ρ' ^ 2) := by
    have hup := pstar_surface_ball_area_upper_scaled g smoothY isometric regular minimal hM z
      (by positivity : 0 < 3 * ρ') (by linarith only [hρ'] : 3 * ρ' < 4 * ρ') zero_lt_one hBρ
      hcomp3 curv
    refine hup.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold pstarUnitSturmConst; ring
  have hB3_meas : MeasurableSet B3 :=
    (pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM z
      (by positivity) (by linarith only [hρ']) hcomp3).measurableSet
  have hlent : ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤
      ENNReal.ofReal pstarSingleBumpEnergyConst := by
    set Cg : ℝ := (pstarSmoothBumpGradConst / ρ') ^ 2
    have hpt : ∀ q : M, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q) ≤
        B3.indicator (fun _ => ENNReal.ofReal Cg) q := by
      intro q
      by_cases hq : q ∈ B3
      · rw [Set.indicator_of_mem hq]
        exact ENNReal.ofReal_le_ofReal (hgrad q)
      · rw [Set.indicator_of_notMem hq]
        have hnot : q ∉ tsupport η := fun h => hq (htsupp h)
        have h0 : gradFun (I := 𝓘(ℝ,ℂ)) g η q = 0 :=
          gradFun_eq_zero_of_eventuallyEq_zero (I := 𝓘(ℝ,ℂ)) g
            (notMem_tsupport_iff_eventuallyEq.mp hnot)
        have hng0 : normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q = 0 := by
          rw [normGradSqFun_def, h0, map_zero]
        rw [hng0, ENNReal.ofReal_zero]
    calc ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        ≤ ∫⁻ q, B3.indicator (fun _ => ENNReal.ofReal Cg) q
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
          lintegral_mono hpt
      _ = ENNReal.ofReal Cg * riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g B3 := by
          rw [lintegral_indicator hB3_meas, setLIntegral_const]
      _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal (9 * pstarUnitSturmConst * ρ' ^ 2) :=
          mul_le_mul' le_rfl harea
      _ = ENNReal.ofReal pstarSingleBumpEnergyConst := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          unfold pstarSingleBumpEnergyConst
          field_simp [hρ'.ne']
  exact ⟨η, hsm, hbd, heq1, heq0, htsupp, hgrad, harea, hlent⟩

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] in
/-- **Global `L²` Dirichlet energy & bad-set area for a `C^∞` product cutoff `∏ (1 - η_i)`.** -/
theorem pstar_product_cutoff_energy_and_area
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {ι : Type*} [Fintype ι]
    {η : ι → M → ℝ} (hsm : ∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (η i))
    (hb : ∀ i q, 0 ≤ η i q ∧ η i q ≤ 1)
    {m : ℕ}
    (hmult : ∀ q, (Finset.univ.filter (fun i => q ∈ tsupport (η i))).card ≤ m)
    {E_single : ℝ} (hE_nn : 0 ≤ E_single)
    (hE_each : ∀ i,
      ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤
        ENNReal.ofReal E_single) :
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
    let ψ := pstarSmoothProductCutoff η
    ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q) ∂μ ≤
      ENNReal.ofReal ((m : ℝ) * (Fintype.card ι : ℝ) * E_single) ∧
    Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ) μ ∧
    ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤
      (m : ℝ) * (Fintype.card ι : ℝ) * E_single := by
  intro μ ψ
  have hmeas_each : ∀ i, Measurable (fun q => ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q)) :=
    fun i => ENNReal.continuous_ofReal.measurable.comp
      ((normGradSqFun_contMDiff g (hsm i)).continuous.measurable)
  have hmeas_ψ : AEStronglyMeasurable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ) μ :=
    (normGradSqFun_contMDiff g (pstarSmoothProductCutoff_smooth hsm)).continuous.measurable.aestronglyMeasurable
  have hlent : ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q) ∂μ ≤
      ENNReal.ofReal ((m : ℝ) * (Fintype.card ι : ℝ) * E_single) := by
    have hpt : ∀ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q) ≤
        ENNReal.ofReal (m : ℝ) * ∑ i : ι, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q) := by
      intro q
      have h1 := pstarSmoothProductCutoff_normGradSq_le g hsm hb (hmult q)
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m),
        ENNReal.ofReal_sum_of_nonneg fun i _ => normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g (η i) q]
    calc ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q) ∂μ
        ≤ ∫⁻ q, ENNReal.ofReal (m : ℝ) *
            ∑ i : ι, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (m : ℝ) *
            ∑ i : ι, ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q) ∂μ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeas_each i),
            lintegral_finsetSum _ fun i _ => hmeas_each i]
      _ ≤ ENNReal.ofReal (m : ℝ) * ∑ _i : ι, ENNReal.ofReal E_single :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hE_each i)
      _ = ENNReal.ofReal ((m : ℝ) * (Fintype.card ι : ℝ) * E_single) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hint : Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ) μ := by
    refine ⟨hmeas_ψ, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q =>
      normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g ψ q)]
    exact hlent.trans_lt ENNReal.ofReal_lt_top
  have hboch : ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤
      (m : ℝ) * (Fintype.card ι : ℝ) * E_single := by
    have hnn : 0 ≤ᵐ[μ] normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ :=
      Filter.Eventually.of_forall fun q => normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g ψ q
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas_ψ]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hlent)
  exact ⟨hlent, hint, hboch⟩

end CutoffEnergy

end PStarSurfaceNet
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_open_intrinsic_ball_isOpen
#print axioms TwoAxisHelicoid.pstar_exists_maximal_separated_net
#print axioms TwoAxisHelicoid.pstar_ball_cover_5_by_4
#print axioms TwoAxisHelicoid.pstar_single_bump_exists_with_energy
#print axioms TwoAxisHelicoid.pstar_product_cutoff_energy_and_area
