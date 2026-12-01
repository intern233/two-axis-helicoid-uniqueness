import TwoAxisHelicoid.PStarSurfaceNet
import TwoAxisHelicoid.PStarSurfaceFirstHit
import TwoAxisHelicoid.PStarSurfaceVB1
import TwoAxisHelicoid.PStarSurfaceScreening
import TwoAxisHelicoid.ConformalDiskCover
import TwoAxisHelicoid.CM2Cor213IntrinsicSheet
import TwoAxisHelicoid.CM2Cor213LocalSheets
import TwoAxisHelicoid.ImmersionLengthDistance

/-!
# PStar Surface Bridge, Module 2: Concrete Surface `$S$-only` Lemma D (`pstar_surface_lemma_D`)

Assembles `PStarSurfaceFirstHit`, `PStarSurfaceHalfBall`, `PStarSurfaceVB1`,
`PStarSurfaceScreening`, `PStarSurfaceCutoff`, and `PStarSurfaceNet` into the complete,
unconditional surface-level `$S$-only` Lemma D on a `K ≤ 0` minimal disk `(M, g, Y, N)` (`M ≃ₜ ℂ`):

Given a controlled subsurface `S_cl` with interior `S_int`, edge collar `K_edge` covered on each
band `k : Fin (K + 1)` (both the inner ball `B_{16 s}` at `k = 0` and every dyadic shell
`[r_j, 2 r_j]` at `k = j + 1`) by `≤ N_cov` preconnected patches of radius `< ρ_k`, and an open
target region `T_open ⊆ S_int ∩ B_t(y₀)` separated from `K_edge` by `≥ max (s / 10) (r / 10)`,
constructs (with **no** inner-area hypothesis on `T_open ∩ B_{16 s}` — valid for arbitrarily many
sheets!):
1. A **`C^∞` smooth product cutoff** `ψ : M → ℝ` (`0 ≤ ψ ≤ 1`),
2. An **open `½`-stable domain** `Ω_M ⊆ T_open` containing `T_open ∩ tsupport ψ`,
3. **Bad-set area bound:** `Area_g({q ∈ T_open | ψ q < 1}) ≤ C_d_area * t²`,
4. **Bad-set Gaussian curvature bound:**
   `∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-K_g q) ∂μ ≤ C_d_curv_slope * log(t / s) + C_d_curv_const`,
5. **Logarithmic Dirichlet energy:** `∫ normGradSqFun g ψ ∂μ ≤ C_d_energy * log(t / s) + C_d_const`,
6. **Unconditional `½`-stability on `Ω_M`:**
   `∀ smooth compactly supported f, tsupport f ⊆ Ω_M → 0 ≤ intrinsicJacobiEnergy g (-K) f`,
   with all constants **strictly independent of `s`, `t`, and `M`**.
-/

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

/-! ## 1. Explicit band scales and uniform Lemma D constants -/

/-- Dyadic shell inner radius `r_j = 2^j * (16 * s)` for `j : ℕ`. -/
def pstarShellR (s : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ j * (16 * s)

/-- Unified band scale: `16 * s` for the inner ball `k = 0`, and `2^(k - 1) * (16 * s)` for `k ≥ 1`. -/
def pstarBandR (s : ℝ) (k : ℕ) : ℝ := if k = 0 then 16 * s else pstarShellR s (k - 1)

/-- Unified curvature scale `B_k = 32 * C̄₁ / pstarBandR s k` (`= 2 * C̄₁ / s` for `k = 0`). -/
def pstarBandB (C₁bar s : ℝ) (k : ℕ) : ℝ := 32 * C₁bar / pstarBandR s k

/-- Half-ball scale `ρ_k = pstarPackRho (B_k)` on band `k`. -/
def pstarBandRho (C₁bar s : ℝ) (k : ℕ) : ℝ := pstarPackRho (pstarBandB C₁bar s k)

/-- Number of dyadic outer shells covering `[16 * s, t]`. -/
def pstarShellCount (s t : ℝ) : ℕ :=
  Nat.floor (Real.log (t / (16 * s)) / Real.log 2) + 1

/-- Uniform `VB^(1)` band cardinality bound `(48 * 32 * C̄₁ / (5 * 10⁻¹⁰))³`. -/
def pstarVB1BandMax (C₁bar : ℝ) : ℕ :=
  Nat.floor ((48 * (32 * C₁bar / (5 / 10000000000 : ℝ))) ^ 3)

/-- Uniform combined bad-ball cardinality bound per band (`VB^(1) + VB^(2)`). -/
def pstarBandPackMax (C₁bar : ℝ) (N_cov : ℕ) : ℕ :=
  pstarVB1BandMax C₁bar + 250 * N_cov

/-- Uniform overlap multiplicity bound `m_max = 3 * C_band` (band `0` + at most 2 outer dyadic shells). -/
def pstarOverlapMultMax (C₁bar : ℝ) (N_cov : ℕ) : ℕ :=
  3 * pstarBandPackMax C₁bar N_cov

/-- Uniform Lemma D bad-set area constant `C_d_area(C̄₁, N_cov)`. -/
def pstarLemmaDAreaConst (C₁bar : ℝ) (N_cov : ℕ) : ℝ :=
  (pstarBandPackMax C₁bar N_cov : ℝ) * (21 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)

/-- Uniform Lemma D bad-set curvature slope `C_d_curv_slope(C̄₁, N_cov)`. -/
def pstarLemmaDCurvSlope (C₁bar : ℝ) (N_cov : ℕ) : ℝ :=
  2 * (pstarBandPackMax C₁bar N_cov : ℝ) * pstarUnitSturmConst

/-- Uniform Lemma D bad-set curvature offset `C_d_curv_const(C̄₁, N_cov)`. -/
def pstarLemmaDCurvConst (C₁bar : ℝ) (N_cov : ℕ) : ℝ :=
  2 * (pstarBandPackMax C₁bar N_cov : ℝ) * pstarUnitSturmConst

/-- Uniform Lemma D logarithmic Dirichlet energy slope `C_d_energy(C̄₁, N_cov)`. -/
def pstarLemmaDEnergySlope (C₁bar : ℝ) (N_cov : ℕ) : ℝ :=
  2 * (pstarOverlapMultMax C₁bar N_cov : ℝ) *
    (pstarBandPackMax C₁bar N_cov : ℝ) * pstarSingleBumpEnergyConst

/-- Uniform Lemma D constant Dirichlet energy offset `C_d_const(C̄₁, N_cov)`. -/
def pstarLemmaDEnergyConst (C₁bar : ℝ) (N_cov : ℕ) : ℝ :=
  2 * (pstarOverlapMultMax C₁bar N_cov : ℝ) *
    (pstarBandPackMax C₁bar N_cov : ℝ) * pstarSingleBumpEnergyConst

theorem pstarShellR_pos {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < pstarShellR s j := by
  unfold pstarShellR; positivity

theorem pstarBandR_pos {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < pstarBandR s k := by
  unfold pstarBandR
  split_ifs
  · positivity
  · exact pstarShellR_pos hs (k - 1)

theorem pstarBandR_ge {s : ℝ} (hs : 0 < s) (k : ℕ) : 16 * s ≤ pstarBandR s k := by
  unfold pstarBandR
  split_ifs
  · exact le_rfl
  · unfold pstarShellR
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    nlinarith only [hpow, hs]

theorem pstarBandB_pos {C₁bar s : ℝ} (hC : 0 < C₁bar) (hs : 0 < s) (k : ℕ) :
    0 < pstarBandB C₁bar s k := by
  unfold pstarBandB; exact div_pos (by positivity) (pstarBandR_pos hs k)

theorem pstarBandRho_eq (C₁bar s : ℝ) (k : ℕ) :
    pstarBandRho C₁bar s k = ((5 / 10000000000 : ℝ) / (32 * C₁bar)) * pstarBandR s k := by
  unfold pstarBandRho pstarPackRho pstarBandB
  rw [div_div_eq_mul_div]; ring

theorem pstarBandRho_pos {C₁bar s : ℝ} (hC : 0 < C₁bar) (hs : 0 < s) (k : ℕ) :
    0 < pstarBandRho C₁bar s k := by
  rw [pstarBandRho_eq C₁bar s k]; have := pstarBandR_pos hs k; positivity

theorem pstarBandR_le {s t : ℝ} (hs : 0 < s) (ht : 16 * s ≤ t) (k : Fin (pstarShellCount s t + 1)) :
    pstarBandR s k.1 ≤ t := by
  have ht_pos : 0 < t := by linarith only [hs, ht]
  unfold pstarBandR
  split_ifs with hk0
  · exact ht
  · let K := pstarShellCount s t
    have hk : k.1 - 1 ≤ K - 1 := by omega
    have hpow : (2 : ℝ) ^ (k.1 - 1) ≤ (2 : ℝ) ^ (K - 1) := pow_le_pow_right₀ (by norm_num) hk
    have h1 : pstarShellR s (k.1 - 1) ≤ pstarShellR s (K - 1) := by
      unfold pstarShellR; nlinarith only [hpow, hs]
    have h2 : pstarShellR s (K - 1) ≤ t := by
      have hK_eq : K - 1 = Nat.floor (Real.log (t / (16 * s)) / Real.log 2) := by
        dsimp only [K, pstarShellCount]; omega
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hfl : ((K - 1 : ℕ) : ℝ) ≤ Real.log (t / (16 * s)) / Real.log 2 := by
        rw [hK_eq]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr ht)) hlog2.le)
      have hmul : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (t / (16 * s)) := (le_div_iff₀ hlog2).mp hfl
      have hexp : (2 : ℝ) ^ (K - 1) ≤ t / (16 * s) := by
        rw [← Real.exp_log (by positivity : 0 < t / (16 * s)),
          show (2 : ℝ) ^ (K - 1) = Real.exp (((K - 1 : ℕ) : ℝ) * Real.log 2) by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
        exact Real.exp_le_exp.mpr hmul
      unfold pstarShellR
      exact (le_div_iff₀ (by positivity)).mp hexp
    exact h1.trans h2

/-- Shell count arithmetic: `2^K * (16 s) > t`, `K ≤ 2 log(t/s) + 1`, and
`∑_{j < K} r_j² ≤ (4 / 3) t²`. -/
theorem pstar_shellCount_bounds {s t : ℝ} (hs : 0 < s) (ht : 16 * s ≤ t) :
    t < pstarShellR s (pstarShellCount s t) ∧
    (pstarShellCount s t : ℝ) ≤ 2 * Real.log (t / s) + 1 ∧
    ∑ j ∈ Finset.range (pstarShellCount s t), (pstarShellR s j) ^ 2 ≤ (4 / 3) * t ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) he
  have hratio_ge : 1 ≤ t / (16 * s) := (one_le_div (by positivity)).mpr ht
  have hlog_nn : 0 ≤ Real.log (t / (16 * s)) := Real.log_nonneg hratio_ge
  have hq_nn : 0 ≤ Real.log (t / (16 * s)) / Real.log 2 := div_nonneg hlog_nn hlog2_pos.le
  set K := pstarShellCount s t
  have hK_gt : Real.log (t / (16 * s)) / Real.log 2 < (K : ℝ) := by
    dsimp only [K, pstarShellCount]; push_cast; exact Nat.lt_floor_add_one _
  have hK_le : ((K - 1 : ℕ) : ℝ) ≤ Real.log (t / (16 * s)) / Real.log 2 := by
    have : K - 1 = Nat.floor (Real.log (t / (16 * s)) / Real.log 2) := by
      dsimp only [K, pstarShellCount]; omega
    rw [this]; exact Nat.floor_le hq_nn
  have hcov : t < pstarShellR s K := by
    unfold pstarShellR
    have h1 : Real.log (t / (16 * s)) < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hK_gt
    have h2 : t / (16 * s) < (2 : ℝ) ^ K := by
      rw [← Real.exp_log (by positivity : 0 < t / (16 * s)),
        show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
      exact Real.exp_lt_exp.mpr h1
    exact (div_lt_iff₀ (by positivity)).mp h2
  have hcount : (K : ℝ) ≤ 2 * Real.log (t / s) + 1 := by
    have hlog_le : Real.log (t / (16 * s)) ≤ Real.log (t / s) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by linarith only [hs, ht]) hs (by linarith only [hs]))
    have hfl : (Nat.floor (Real.log (t / (16 * s)) / Real.log 2) : ℝ) ≤ 2 * Real.log (t / s) := by
      have h1 : (Nat.floor (Real.log (t / (16 * s)) / Real.log 2) : ℝ) ≤
          Real.log (t / (16 * s)) / Real.log 2 := Nat.floor_le hq_nn
      have h2 : Real.log (t / (16 * s)) / Real.log 2 ≤ 2 * Real.log (t / (16 * s)) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_half, hlog_nn]
      linarith only [h1, h2, hlog_le]
    dsimp only [K, pstarShellCount]; push_cast; linarith only [hfl]
  have hgeom : ∑ j ∈ Finset.range K, (pstarShellR s j) ^ 2 ≤ (4 / 3) * t ^ 2 := by
    have hsum4 : ∀ n : ℕ, ∑ k ∈ Finset.range n, (4 : ℝ) ^ k = ((4 : ℝ) ^ n - 1) / 3 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have heq : ∑ k ∈ Finset.range K, (pstarShellR s k) ^ 2 =
        (16 * s) ^ 2 * ∑ k ∈ Finset.range K, (4 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold pstarShellR
      rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring, pow_mul]
      norm_num
      ring
    rw [heq, hsum4]
    have h2Km1 : (2 : ℝ) ^ (K - 1) * (16 * s) ≤ t := by
      have h1 : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (t / (16 * s)) :=
        (le_div_iff₀ hlog2_pos).mp hK_le
      have h2 : (2 : ℝ) ^ (K - 1) ≤ t / (16 * s) := by
        rw [← Real.exp_log (by positivity : 0 < t / (16 * s)),
          show (2 : ℝ) ^ (K - 1) = Real.exp (((K - 1 : ℕ) : ℝ) * Real.log 2) by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
        exact Real.exp_le_exp.mpr h1
      exact (le_div_iff₀ (by positivity)).mp h2
    have hKpos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have h4K : (4 : ℝ) ^ K * (16 * s) ^ 2 ≤ 4 * t ^ 2 := by
      have h4split : (4 : ℝ) ^ K = 4 * ((2 : ℝ) ^ (K - 1)) ^ 2 := by
        have h1 : (4 : ℝ) ^ K = 4 * (4 : ℝ) ^ (K - 1) := by
          conv_lhs => rw [show K = (K - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        rw [h1, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (K - 1), pow_mul]
      rw [h4split]
      have hsq : ((2 : ℝ) ^ (K - 1) * (16 * s)) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2Km1 2
      nlinarith only [hsq]
    nlinarith only [h4K, sq_nonneg (16 * s)]
  exact ⟨hcov, hcount, hgeom⟩

/-! ## 2. Single-band `VB^(2)` packing (`F2_k.card ≤ 250 * N_cov`) -/

/-- **Single-band `VB^(2)` cardinality bound:** combining `pstar_ball_cover_5_by_4` with
`pstar_vb2_slab_screening_le_two`, any `16 ρ₁`-separated `Finset` `F₂` whose targets land in
`N_cov` preconnected patches `P_j ⊆ ball c_j ρ₁` disjoint from all `G_x` satisfies
`F₂.card ≤ 250 * N_cov`. -/
theorem pstar_vb2_shell_card_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {S_cl : Set M} {B : ℝ} (hBpos : 0 < B)
    {N_cov : ℕ} (P_cov : Fin N_cov → Set SurfaceEuclideanSpace)
    (c_cov : Fin N_cov → SurfaceEuclideanSpace)
    (hP_conn : ∀ j, IsPreconnected (P_cov j))
    (hP_rad : ∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarPackRho B)
    (F₂ : Finset M)
    (hG : ∀ x ∈ F₂, UniformTangentGraph Y N x B (pstarPackSheetR1 B))
    (hG_in_S : ∀ x (hx : x ∈ F₂), ∀ b ∈ ball (0 : normalReferencePlane (N x)) (pstarPackSheetR B),
      (hG x hx).parameter b ∈ S_cl)
    (hG_disj_P : ∀ j, ∀ x (hx : x ∈ F₂), ∀ b ∈ ball (0 : normalReferencePlane (N x)) (pstarPackSheetR B),
      coordinateToEuclidean (Y ((hG x hx).parameter b)) ∉ P_cov j)
    (hF₂_sep : ∀ x₁ ∈ F₂, ∀ x₂ ∈ F₂, x₁ ≠ x₂ →
      ENNReal.ofReal (16 * pstarPackRho B) ≤ riemannianEDistOf g x₁ x₂)
    (htarget : ∀ x (hx : x ∈ F₂), ∃ j : Fin N_cov, ∃ q ∈ P_cov j,
      (q ∈ pstarUpperHalfBall (hG x hx) (pstarPackRho B) ∧
        ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall (hG x hx) (pstarPackRho B) →
          ‖q - coordinateToEuclidean (Y x)‖ ≤ ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y x)‖) ∨
      (∃ t ∈ Ioo (0 : ℝ) (4 * pstarPackRho B),
        q = coordinateToEuclidean (Y x) + t • N x ∧
        ∀ s ∈ Ioo (0 : ℝ) t, ∀ m ∈ S_cl,
          coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y x) + s • N x)) :
    F₂.card ≤ 250 * N_cov := by
  set ρ₁ := pstarPackRho B
  have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁, pstarPackRho]; positivity
  have hcov : ∀ j : Fin N_cov, ∃ centers : Fin 125 → SurfaceEuclideanSpace,
      (∀ m, ‖centers m - c_cov j‖ < 5 * ρ₁) ∧
      ∀ x : SurfaceEuclideanSpace, ‖x - c_cov j‖ < 5 * ρ₁ →
        ∃ m : Fin 125, ‖x - centers m‖ < 4 * ρ₁ :=
    fun j => pstar_ball_cover_5_by_4 (c_cov j) hρ₁
  choose centers hcent_in hcent_cov using hcov
  let J : Fin N_cov × Fin 125 → Finset M := fun ⟨j, m⟩ =>
    F₂.filter fun x =>
      ‖coordinateToEuclidean (Y x) - centers j m‖ < 4 * ρ₁ ∧
      ∃ hx : x ∈ F₂, ∃ q ∈ P_cov j,
        (q ∈ pstarUpperHalfBall (hG x hx) ρ₁ ∧
          ∀ m' ∈ S_cl, coordinateToEuclidean (Y m') ∈ pstarUpperHalfBall (hG x hx) ρ₁ →
            ‖q - coordinateToEuclidean (Y x)‖ ≤ ‖coordinateToEuclidean (Y m') - coordinateToEuclidean (Y x)‖) ∨
        (∃ t ∈ Ioo (0 : ℝ) (4 * ρ₁),
          q = coordinateToEuclidean (Y x) + t • N x ∧
          ∀ s ∈ Ioo (0 : ℝ) t, ∀ m' ∈ S_cl,
            coordinateToEuclidean (Y m') ≠ coordinateToEuclidean (Y x) + s • N x)
  have hJ_le2 : ∀ p : Fin N_cov × Fin 125, (J p).card ≤ 2 := by
    rintro ⟨j, m⟩
    have hsub : J (j, m) ⊆ F₂ := Finset.filter_subset _ _
    refine pstar_vb2_slab_screening_le_two g embedded smoothY isometric regular minimal unit
      perpendicular hBpos (hP_conn j) (fun q hq => ?_) (J (j, m))
      (fun x hx => hG x (hsub hx))
      (fun x hx => hG_in_S x (hsub hx))
      (fun x hx => hG_disj_P j x (hsub hx))
      (fun x hx => (Finset.mem_filter.mp hx).2.1)
      (fun x₁ hx₁ x₂ hx₂ hne => hF₂_sep x₁ (hsub hx₁) x₂ (hsub hx₂) hne)
      (fun x hx => ?_)
    · have htri := norm_sub_le_norm_sub_add_norm_sub q (c_cov j) (centers j m)
      rw [norm_sub_rev (c_cov j)] at htri
      linarith only [htri, hP_rad j q hq, hcent_in j m, hρ₁]
    · obtain ⟨_, q, hqP, hqcase⟩ := (Finset.mem_filter.mp hx).2.2
      exact ⟨q, hqP, hqcase⟩
  have hcoverF₂ : F₂ ⊆ Finset.univ.biUnion J := by
    intro x hx
    obtain ⟨j, q, hqP, hqcase⟩ := htarget x hx
    have hxq : ‖coordinateToEuclidean (Y x) - q‖ < 4 * ρ₁ := by
      rcases hqcase with ⟨hqhb, _⟩ | ⟨t, ht, hqeq, _⟩
      · rw [norm_sub_rev]; linarith only [hqhb.1, hρ₁]
      · rw [hqeq, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le, unit x, mul_one]
        exact ht.2
    have hxc : ‖coordinateToEuclidean (Y x) - c_cov j‖ < 5 * ρ₁ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (coordinateToEuclidean (Y x)) q (c_cov j)
      linarith only [htri, hxq, hP_rad j q hqP]
    obtain ⟨m, hm⟩ := hcent_cov j (coordinateToEuclidean (Y x)) hxc
    exact Finset.mem_biUnion.mpr ⟨(j, m), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hx, hm, hx, q, hqP, hqcase⟩⟩
  calc F₂.card
      ≤ (Finset.univ.biUnion J).card := Finset.card_le_card hcoverF₂
    _ ≤ ∑ p : Fin N_cov × Fin 125, (J p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin N_cov × Fin 125, 2 := Finset.sum_le_sum fun p _ => hJ_le2 p
    _ = 250 * N_cov := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          smul_eq_mul]
        ring

/-! ## 3. Modular band helpers and Step 8 (`½`-stability on `Ω_M`) -/

section MainTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance pstarLemmaDBorelMeas : MeasurableSpace M := borel M
private local instance pstarLemmaDBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Band `k` subset of `T_open` (`k = 0`: inner ball `≤ 32 s`; `k ≥ 1`: `[r_k, 2 r_k]`). -/
private def pstarBandSet (Y : M → Fin 3 → ℝ) (y₀ : M) (T_open : Set M) (s : ℝ) (k : ℕ) : Set M :=
  {q ∈ T_open |
    (k = 0 ∨ pstarBandR s k ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀))) ∧
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ 2 * pstarBandR s k}

omit [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M] in
/-- Euclidean distance is bounded by intrinsic Riemannian distance on an isometric immersion. -/
private theorem pstar_dist_le_riemannianEDist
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

omit [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M] in
/-- Curvature bound `κ(x) ≤ pstarBandB C₁bar s k` on `ℬ_{r_k / 32}(q)` for every `q ∈ pstarBandSet`. -/
private theorem pstar_band_curv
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
    {k : ℕ} {q : M} (hq : q ∈ pstarBandSet Y y₀ T_open s k)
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
      pstar_dist_le_riemannianEDist g smoothY isometric (by linarith only [hrk]) hx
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
private theorem pstar_surface_lemma_D_half_stable
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (hM : M ≃ₜ ℂ)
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
      q ∈ pstarBandSet Y y₀ T_open s k.1 →
      UniformTangentGraph Y N q (pstarBandB C₁bar s k.1)
        (pstarPackSheetR1 (pstarBandB C₁bar s k.1)))
    (hnot_bad1 : ∀ (k : Fin (pstarShellCount s t + 1)) (m : M)
      (hm : m ∈ pstarBandSet Y y₀ T_open s k.1), m ∈ Ω_M →
      ∃ m0 ∈ S_cl, coordinateToEuclidean (Y m0) ∈
        pstarUpperHalfBall (G_band k m hm) (pstarBandRho C₁bar s k.1))
    (hnot_bad2_hb : ∀ (k : Fin (pstarShellCount s t + 1)) (m : M)
      (hm : m ∈ pstarBandSet Y y₀ T_open s k.1), m ∈ Ω_M →
      ∀ m_min ∈ S_cl,
        coordinateToEuclidean (Y m_min) ∈ pstarUpperHalfBall (G_band k m hm) (pstarBandRho C₁bar s k.1) →
        (∀ m' ∈ S_cl, coordinateToEuclidean (Y m') ∈
            pstarUpperHalfBall (G_band k m hm) (pstarBandRho C₁bar s k.1) →
          ‖coordinateToEuclidean (Y m_min) - coordinateToEuclidean (Y m)‖ ≤
            ‖coordinateToEuclidean (Y m') - coordinateToEuclidean (Y m)‖) →
        m_min ∉ K_edge)
    (hnot_bad2_ray : ∀ (k : Fin (pstarShellCount s t + 1)) (m : M)
      (_hm : m ∈ pstarBandSet Y y₀ T_open s k.1), m ∈ Ω_M →
      ∀ p₂ ∈ S_cl, ∀ τ ∈ Ioo (0 : ℝ) (4 * pstarBandRho C₁bar s k.1),
        coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y m) + τ • N m →
        (∀ σ ∈ Ioo (0 : ℝ) τ, ∀ m' ∈ S_cl,
          coordinateToEuclidean (Y m') ≠ coordinateToEuclidean (Y m) + σ • N m) →
        p₂ ∉ K_edge)
    {f : M → ℝ} (hfsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (hfcomp : HasCompactSupport f) (hfsupp : tsupport f ⊆ Ω_M) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f := by
  have : PreconnectedSpace M :=
    ⟨by
      have h1 : IsPreconnected (hM.symm '' (univ : Set ℂ)) :=
        isPreconnected_univ.image hM.symm hM.symm.continuous.continuousOn
      rwa [Set.image_univ, hM.symm.surjective.range_eq] at h1⟩
  have : Nonempty M := ⟨y₀⟩
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁]
  have ht_pos : 0 < t := by linarith only [hs, ht]
  let K := pstarShellCount s t
  obtain ⟨X0, hX0data, hX0inj, hX0onY, hX0cov⟩ := minimal_surface_conformal_disk_cover embedded
    regular minimal conformalAtlas hM hfcomp
  have hX0an : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X0 z := fun z hz =>
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hX0data z hz).1 j)
  obtain ⟨X', hX'img, hX'onY, hX'an, hX'conf, hX'imm, hX'inj, hX'align⟩ :=
    pstar_conformal_disk_aligned_normal embedded regular continuousN unit perpendicular
      hX0onY hX0an (fun z hz => (hX0data z hz).2.1) (fun z hz => (hX0data z hz).2.2) hX0inj
  let D : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  obtain ⟨Φ, hΦsrc, hYΦ, _⟩ := cm2_conformal_disk_partialDiffeomorph g embedded smoothY isometric
    regular D hX'onY (fun z hz => (hX'an z hz).contDiffAt) hX'imm hX'inj
  let Ω_f : Set M := Ω_M ∩ Φ.target
  have hΩf_open : IsOpen Ω_f := openΩ.inter Φ.open_target
  have hfsupp_f : tsupport f ⊆ Ω_f := by
    intro q hq
    refine ⟨hfsupp hq, ?_⟩
    obtain ⟨w0, hw0, hw0Y⟩ := hX0cov q hq
    have hmemImg : X0 w0 ∈ X' '' ball (0 : ℂ) 1 := hX'img.symm ▸ ⟨w0, hw0, rfl⟩
    obtain ⟨w, hw, hwEq⟩ := hmemImg
    have hΦw : Φ w = q := embedded.injective ((hYΦ w hw).trans (hwEq.trans hw0Y))
    rw [← hΦw]
    exact Φ.map_source (by rw [hΦsrc]; exact hw)
  refine pstar_surface_unbounded_first_hit_half_stable (S_cl := S_cl) g embedded smoothY isometric
    regular minimal unit perpendicular D hX'onY hX'an hX'conf hX'imm hX'inj hΩf_open
    (fun m hm => by
      have hmemD : Φ.symm m ∈ (D : Set ℂ) := by
        rw [← hΦsrc]; exact Φ.map_target hm.2
      exact ⟨Φ.symm m, hmemD,
        (hYΦ _ hmemD).symm.trans (congrArg Y (Φ.toPartialEquiv.right_inv hm.2))⟩)
    (fun z hzD m hmΩf hzYm => ?_) hfsm hfcomp hfsupp_f
  have hmΩ : m ∈ Ω_M := hmΩf.1
  have hmT : m ∈ T_open := hΩ_sub_T hmΩ
  -- Find band `k : Fin (K + 1)` containing `m`.
  have hex_k : ∃ k : Fin (K + 1), m ∈ pstarBandSet Y y₀ T_open s k.1 := by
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
        pstar_dist_le_riemannianEDist g smoothY isometric (by positivity) hx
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
    (pstar_band_curv g smoothY isometric hs hC₁ hcurv_T hm_sh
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

/-! ## 4. Main theorem: Unconditional Concrete Surface `$S$-only` Lemma D -/

set_option maxHeartbeats 800000 in
/-- **Unconditional Concrete Surface `$S$-only` Lemma D (`pstar-hnb-resolution.md` §3):**
Builds a single global `C^∞` cutoff `ψ : M → [0, 1]` and open `½`-stable domain `Ω_M ⊆ T_open`
covering `T_open ∩ tsupport ψ` with uniform bad-set area `≤ C_d_area * t²`, logarithmic bad-set
Gaussian curvature `≤ C_d_curv_slope * log(t / s) + C_d_curv_const`, logarithmic Dirichlet energy
`≤ C_d_energy * log(t / s) + C_d_const`, and unconditional `½`-stability on `Ω_M` — valid for
arbitrarily many sheets in `B_{16 s}` (no inner area bound required). -/
theorem pstar_surface_lemma_D
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (y₀ : M) {s t C₁bar : ℝ} {N_cov : ℕ}
    (hs : 0 < s) (ht : 16 * s ≤ t) (hC₁ : 1 ≤ C₁bar)
    {S_cl S_int K_edge T_open K_comp : Set M}
    (openT : IsOpen T_open) (openSint : IsOpen S_int) (hSint_sub : S_int ⊆ S_cl)
    (hT_sub_Sint : T_open ⊆ S_int) (hT_sub_comp : T_open ⊆ K_comp) (hK_comp : IsCompact K_comp)
    (hT_rad : ∀ q ∈ T_open, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ t)
    (hcomp_ball : ∀ q ∈ K_comp,
      IsCompact {x : M | riemannianEDistOf g q x ≤ ENNReal.ofReal (4 * t)})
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
    (hT_disj_Kedge : ∀ q ∈ T_open, ∀ x : M,
      riemannianEDistOf g q x ≤ ENNReal.ofReal
        (max (s / 10) (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 10)) →
      x ∉ K_edge)
    (hK_cover : ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P_cov : Fin N_cov → Set SurfaceEuclideanSpace) (c_cov : Fin N_cov → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P_cov j)) ∧
        (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K_edge,
          (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))) →
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 →
          ∃ j : Fin N_cov, coordinateToEuclidean (Y m) ∈ P_cov j) ∧
        (∀ j, P_cov j ⊆ coordinateToEuclidean '' (Y '' K_edge))) :
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
    ∃ (ψ : M → ℝ) (Ω_M : Set M),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ ∧
      (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1) ∧
      IsOpen Ω_M ∧
      Ω_M ⊆ T_open ∧
      T_open ∩ tsupport ψ ⊆ Ω_M ∧
      μ {q ∈ T_open | ψ q < 1} ≤ ENNReal.ofReal (pstarLemmaDAreaConst C₁bar N_cov * t ^ 2) ∧
      ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
        ENNReal.ofReal (pstarLemmaDCurvSlope C₁bar N_cov * Real.log (t / s) +
          pstarLemmaDCurvConst C₁bar N_cov) ∧
      Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ) μ ∧
      ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤
        pstarLemmaDEnergySlope C₁bar N_cov * Real.log (t / s) +
        pstarLemmaDEnergyConst C₁bar N_cov ∧
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        tsupport f ⊆ Ω_M →
        0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f := by
  intro μ
  have : PreconnectedSpace M :=
    ⟨by
      have h1 : IsPreconnected (hM.symm '' (univ : Set ℂ)) :=
        isPreconnected_univ.image hM.symm hM.symm.continuous.continuousOn
      rwa [Set.image_univ, hM.symm.surjective.range_eq] at h1⟩
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁]
  have ht_pos : 0 < t := by linarith only [hs, ht]
  obtain ⟨_, hK_log, hK_geom⟩ := pstar_shellCount_bounds hs ht
  set K := pstarShellCount s t
  -- Step 1: Local `UniformTangentGraph` on every `q ∈ pstarBandSet Y y₀ T_open s k.1`.
  have hG_band : ∀ (k : Fin (K + 1)) (q : M), q ∈ pstarBandSet Y y₀ T_open s k.1 →
      Nonempty (UniformTangentGraph Y N q (pstarBandB C₁bar s k.1)
        (pstarPackSheetR1 (pstarBandB C₁bar s k.1))) := by
    intro k q hq
    have hrk := pstarBandR_pos hs k.1
    have hB := pstarBandB_pos hC₁_pos hs k.1
    have hr1 : 0 < pstarPackSheetR1 (pstarBandB C₁bar s k.1) := by
      unfold pstarPackSheetR1; exact div_pos (by norm_num) hB
    have h4r1_le : 4 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) ≤ pstarBandR s k.1 / 32 := by
      unfold pstarPackSheetR1 pstarBandB
      have heq : 4 * ((1 / 40 : ℝ) / (32 * C₁bar / pstarBandR s k.1)) = pstarBandR s k.1 / (320 * C₁bar) := by
        rw [div_div_eq_mul_div]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hrk.le (by norm_num) (by linarith only [hC₁])
    have h8r1_lt : 8 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) < 2 * t := by
      have h1 := pstarBandR_le hs ht k; linarith only [h4r1_le, h1, ht_pos]
    have hangle : 4 * pstarBandB C₁bar s k.1 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) ≤ 1 / 4 := by
      unfold pstarPackSheetR1
      calc 4 * pstarBandB C₁bar s k.1 * ((1 / 40 : ℝ) / pstarBandB C₁bar s k.1)
          = (4 * (1 / 40)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
        _ = 1 / 10 := by rw [div_self hB.ne']; norm_num
        _ ≤ 1 / 4 := by norm_num
    have hprop := (hproper_S q (hSint_sub (hT_sub_Sint hq.1)) (by linarith only [hT_rad q hq.1, ht_pos])).1
    exact cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
      continuousN unit perpendicular q hB.le hr1 h4r1_le hangle
      (fun x hx => (pstar_band_curv g smoothY isometric hs hC₁ hcurv_T hq hx).2) hprop h8r1_lt
  let G_band : (k : Fin (K + 1)) → (q : M) → q ∈ pstarBandSet Y y₀ T_open s k.1 →
      UniformTangentGraph Y N q (pstarBandB C₁bar s k.1) (pstarPackSheetR1 (pstarBandB C₁bar s k.1)) :=
    fun k q hq => Classical.choice (hG_band k q hq)
  have hG_band_dist : ∀ (k : Fin (K + 1)) (q : M) (hq : q ∈ pstarBandSet Y y₀ T_open s k.1)
      (b : normalReferencePlane (N q)),
      b ∈ ball (0 : normalReferencePlane (N q)) (pstarPackSheetR (pstarBandB C₁bar s k.1)) →
      riemannianEDistOf g q ((G_band k q hq).parameter b) ≤ ENNReal.ofReal (pstarBandR s k.1 / 160) := by
    intro k q hq b hb
    have hB := pstarBandB_pos hC₁_pos hs k.1
    have hrk := pstarBandR_pos hs k.1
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
      perpendicular ((G_band k q hq).restrict hrad) (unit q) hB.le hsmall hb
    have hb_norm : ‖b‖ ≤ pstarPackSheetR (pstarBandB C₁bar s k.1) := (mem_ball_zero_iff.mp hb).le
    have h11_le : (11 / 10 : ℝ) * ‖b‖ ≤ pstarBandR s k.1 / 160 := by
      have h2r_le : 2 * pstarPackSheetR (pstarBandB C₁bar s k.1) ≤ pstarBandR s k.1 / 160 := by
        unfold pstarPackSheetR pstarBandB
        have heq : 2 * ((1 / 200 : ℝ) / (32 * C₁bar / pstarBandR s k.1)) = pstarBandR s k.1 / (3200 * C₁bar) := by
          rw [div_div_eq_mul_div]; ring
        rw [heq]
        exact div_le_div_of_nonneg_left hrk.le (by norm_num) (by linarith only [hC₁])
      have hrp : 0 < pstarPackSheetR (pstarBandB C₁bar s k.1) := by
        unfold pstarPackSheetR; exact div_pos (by norm_num) hB
      nlinarith only [hb_norm, h2r_le, hrp]
    exact hd.trans (ENNReal.ofReal_le_ofReal h11_le)
  -- Step 2: Partition bad points on each band into `VB1 k`, `VB2 k` and extract separated nets `F1 k`, `F2 k`.
  let VB1 : Fin (K + 1) → Set M := fun k =>
    {q : M | ∃ hq : q ∈ pstarBandSet Y y₀ T_open s k.1,
      ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∉ pstarUpperHalfBall (G_band k q hq) (pstarBandRho C₁bar s k.1)}
  let VB2 : Fin (K + 1) → Set M := fun k =>
    {q : M | ∃ hq : q ∈ pstarBandSet Y y₀ T_open s k.1, q ∉ VB1 k ∧
      ((∃ m ∈ K_edge, m ∈ S_cl ∧
          coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall (G_band k q hq) (pstarBandRho C₁bar s k.1) ∧
          ∀ m' ∈ S_cl, coordinateToEuclidean (Y m') ∈ pstarUpperHalfBall (G_band k q hq) (pstarBandRho C₁bar s k.1) →
            ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y q)‖ ≤
              ‖coordinateToEuclidean (Y m') - coordinateToEuclidean (Y q)‖) ∨
       (∃ m ∈ K_edge, m ∈ S_cl ∧ ∃ τ ∈ Ioo (0 : ℝ) (4 * pstarBandRho C₁bar s k.1),
          coordinateToEuclidean (Y m) = coordinateToEuclidean (Y q) + τ • N q ∧
          ∀ σ ∈ Ioo (0 : ℝ) τ, ∀ m' ∈ S_cl,
            coordinateToEuclidean (Y m') ≠ coordinateToEuclidean (Y q) + σ • N q))}
  have hnet1 : ∀ k : Fin (K + 1), ∃ F₁ : Finset M,
      (F₁ : Set M) ⊆ VB1 k ∧
      (∀ x₁ ∈ F₁, ∀ x₂ ∈ F₁, x₁ ≠ x₂ → ENNReal.ofReal (8 * pstarBandRho C₁bar s k.1) ≤ riemannianEDistOf g x₁ x₂) ∧
      (∀ x ∈ VB1 k, ∃ z ∈ F₁, riemannianEDistOf g x z < ENNReal.ofReal (8 * pstarBandRho C₁bar s k.1)) := by
    intro k
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    have hle4t : 3 * (8 * pstarBandRho C₁bar s k.1) ≤ 4 * t := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, pstarBandR_pos hs k.1, pstarBandR_le hs ht k]
    exact pstar_exists_maximal_separated_net g smoothY isometric regular minimal hM hK_comp
      (fun q hq => hT_sub_comp hq.choose.1) (by linarith only [hρk])
      (fun z hz => (hcomp_ball z hz).of_isClosed_subset
        (intrinsic_surface_closed_ball_isClosed g z (by linarith only [hρk]))
        (fun x hx => hx.trans (ENNReal.ofReal_le_ofReal hle4t)))
  choose F1 hF1_sub hF1_sep hF1_cov using hnet1
  have hnet2 : ∀ k : Fin (K + 1), ∃ F₂ : Finset M,
      (F₂ : Set M) ⊆ VB2 k ∧
      (∀ x₁ ∈ F₂, ∀ x₂ ∈ F₂, x₁ ≠ x₂ → ENNReal.ofReal (16 * pstarBandRho C₁bar s k.1) ≤ riemannianEDistOf g x₁ x₂) ∧
      (∀ x ∈ VB2 k, ∃ z ∈ F₂, riemannianEDistOf g x z < ENNReal.ofReal (16 * pstarBandRho C₁bar s k.1)) := by
    intro k
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    have hle4t : 3 * (16 * pstarBandRho C₁bar s k.1) ≤ 4 * t := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, pstarBandR_pos hs k.1, pstarBandR_le hs ht k]
    exact pstar_exists_maximal_separated_net g smoothY isometric regular minimal hM hK_comp
      (fun q hq => hT_sub_comp hq.choose.1) (by linarith only [hρk])
      (fun z hz => (hcomp_ball z hz).of_isClosed_subset
        (intrinsic_surface_closed_ball_isClosed g z (by linarith only [hρk]))
        (fun x hx => hx.trans (ENNReal.ofReal_le_ofReal hle4t)))
  choose F2 hF2_sub hF2_sep hF2_cov using hnet2
  have hF1_card : ∀ k : Fin (K + 1), (F1 k).card ≤ pstarVB1BandMax C₁bar := by
    intro k
    have hrk := pstarBandR_pos hs k.1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    have hpack := pstar_vb1_shell_packing g embedded smoothY isometric regular unit perpendicular
      (by linarith only [hrk] : 0 < 2 * pstarBandR s k.1) (pstarBandB_pos hC₁_pos hs k.1) (F1 k)
      (fun p hp => hSint_sub (hT_sub_Sint (hF1_sub k hp).choose.1))
      (fun p hp => G_band k p (hF1_sub k hp).choose)
      (fun p hp => (hF1_sub k hp).choose.2.2)
      (hF1_sep k)
      (fun p hp => (hF1_sub k hp).choose_spec)
    have hρ_le_r : pstarBandRho C₁bar s k.1 ≤ pstarBandR s k.1 := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith only [hC₁])
      nlinarith only [h1, hrk]
    have hcube : (2 * pstarBandR s k.1 + pstarBandRho C₁bar s k.1) ^ 3 ≤ (3 * pstarBandR s k.1) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hrk, hρk]) (by linarith only [hρ_le_r]) 3
    have h1 : ((F1 k).card : ℝ) * (pstarBandRho C₁bar s k.1 / 16) ^ 3 ≤ (3 * pstarBandR s k.1) ^ 3 :=
      hpack.trans hcube
    have hratio : (3 * pstarBandR s k.1) / (pstarBandRho C₁bar s k.1 / 16) =
        48 * (32 * C₁bar / (5 / 10000000000 : ℝ)) := by
      rw [pstarBandRho_eq C₁bar s k.1]
      field_simp [hrk.ne', hC₁_pos.ne']
      ring
    have hdiv : ((F1 k).card : ℝ) ≤ (48 * (32 * C₁bar / (5 / 10000000000 : ℝ))) ^ 3 := by
      rw [← hratio, div_pow, le_div_iff₀ (pow_pos (by linarith only [hρk] : 0 < pstarBandRho C₁bar s k.1 / 16) 3)]
      exact h1
    exact Nat.le_floor hdiv
  have hF2_card : ∀ k : Fin (K + 1), (F2 k).card ≤ 250 * N_cov := by
    intro k
    have hrk := pstarBandR_pos hs k.1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    obtain ⟨P_cov, c_cov, hP_conn, hP_rad, hP_cov, hP_sub_K⟩ := hK_cover k
    refine pstar_vb2_shell_card_le g embedded smoothY isometric regular minimal unit perpendicular
      (pstarBandB_pos hC₁_pos hs k.1) P_cov c_cov hP_conn hP_rad (F2 k)
      (fun x hx => G_band k x (hF2_sub k hx).choose)
      (fun x hx b hb => (pstar_band_curv g smoothY isometric hs hC₁ hcurv_T (hF2_sub k hx).choose
        ((hG_band_dist k x (hF2_sub k hx).choose b hb).trans
          (ENNReal.ofReal_le_ofReal (by linarith only [hrk])))).1)
      (fun j x hx b hb hmem => by
        obtain ⟨_, ⟨m, hmK, rfl⟩, hmEq⟩ := hP_sub_K j hmem
        have hpeq : (G_band k x (hF2_sub k hx).choose).parameter b = m :=
          embedded.injective (pstarPack_toEuclidean_injective hmEq.symm)
        have h160 : pstarBandR s k.1 / 160 ≤
            max (s / 10) (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) / 10) := by
          rcases (hF2_sub k hx).choose.2.1 with hk0 | hge
          · have hr0 : pstarBandR s k.1 = 16 * s := by unfold pstarBandR; simp [hk0]
            rw [hr0]; exact (by linarith only [hs] : 16 * s / 160 ≤ s / 10).trans (le_max_left _ _)
          · exact (by linarith only [hge, hrk] :
              pstarBandR s k.1 / 160 ≤ dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) / 10).trans
              (le_max_right _ _)
        exact hT_disj_Kedge x (hF2_sub k hx).choose.1 m
          (hpeq ▸ (hG_band_dist k x (hF2_sub k hx).choose b hb).trans
            (ENNReal.ofReal_le_ofReal h160)) hmK)
      (hF2_sep k) (fun x hx => by
        have hspec := (hF2_sub k hx).choose_spec.2
        have h4ρ_lt : 4 * pstarBandRho C₁bar s k.1 ≤ pstarBandR s k.1 / 2 := by
          rw [pstarBandRho_eq C₁bar s k.1]
          have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
            div_le_self (by norm_num) (by linarith only [hC₁])
          nlinarith only [h1, hrk]
        rcases hspec with ⟨m, hmK, hmS, hmhb, hmmin⟩ | ⟨m, hmK, hmS, τ, hτ, hmeq, hmfirst⟩
        · have hmq : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x)) < pstarBandRho C₁bar s k.1 := by
            rw [dist_eq_norm]; exact hmhb.1
          have htri1 := dist_triangle (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))
            (coordinateToEuclidean (Y y₀))
          have htri2 := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x))
            (coordinateToEuclidean (Y y₀))
          rw [dist_comm (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))] at htri1
          have hlo : k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) := by
            rcases (hF2_sub k hx).choose.2.1 with hk0 | hge
            · exact Or.inl hk0
            · exact Or.inr (by linarith only [htri1, hmq, hge, h4ρ_lt, hρk, hrk])
          have hhi : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 := by
            linarith only [htri2, hmq, (hF2_sub k hx).choose.2.2, h4ρ_lt, hρk, hrk]
          obtain ⟨j, hj⟩ := hP_cov m hmK hlo hhi
          exact ⟨j, coordinateToEuclidean (Y m), hj, Or.inl ⟨hmhb, hmmin⟩⟩
        · have hmq : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x)) < 4 * pstarBandRho C₁bar s k.1 := by
            rw [dist_eq_norm, hmeq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le,
              unit x, mul_one]
            exact hτ.2
          have htri1 := dist_triangle (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))
            (coordinateToEuclidean (Y y₀))
          have htri2 := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x))
            (coordinateToEuclidean (Y y₀))
          rw [dist_comm (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))] at htri1
          have hlo : k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) := by
            rcases (hF2_sub k hx).choose.2.1 with hk0 | hge
            · exact Or.inl hk0
            · exact Or.inr (by linarith only [htri1, hmq, hge, h4ρ_lt, hρk, hrk])
          have hhi : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 := by
            linarith only [htri2, hmq, (hF2_sub k hx).choose.2.2, h4ρ_lt, hρk, hrk]
          obtain ⟨j, hj⟩ := hP_cov m hmK hlo hhi
          exact ⟨j, coordinateToEuclidean (Y m), hj, Or.inr ⟨τ, hτ, hmeq, hmfirst⟩⟩)
  -- Step 3: Build smooth bumps `η i`, product cutoff `ψ`, and open `½`-stable domain `Ω_M`.
  let ι := Σ k : Fin (K + 1), {z : M // z ∈ F1 k ∪ F2 k}
  let centerOf : ι → M := fun i => i.2.1
  let scaleOf : ι → ℝ := fun i => 8 * pstarBandRho C₁bar s i.1.1
  let curvOf : ι → ℝ := fun i => pstarBandB C₁bar s i.1.1
  have hcurv_ball : ∀ (i : ι) (x : M),
      riemannianEDistOf g (centerOf i) x ≤ ENNReal.ofReal (3 * scaleOf i) →
      surfaceCurvatureScale Y x ≤ curvOf i := by
    rintro ⟨k, ⟨z, hz⟩⟩ x hx
    have hzT : z ∈ pstarBandSet Y y₀ T_open s k.1 := by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (hF1_sub k h1).choose
      · exact (hF2_sub k h2).choose
    have hrk := pstarBandR_pos hs k.1
    have h24_le : 3 * (8 * pstarBandRho C₁bar s k.1) ≤ pstarBandR s k.1 / 32 := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, hrk]
    exact (pstar_band_curv g smoothY isometric hs hC₁ hcurv_T hzT
      (hx.trans (ENNReal.ofReal_le_ofReal h24_le))).2
  have hBρ_all : ∀ i : ι, curvOf i * (3 * scaleOf i) ≤ 1 := by
    rintro ⟨k, _⟩
    have hB := pstarBandB_pos hC₁_pos hs k.1
    dsimp only [curvOf, scaleOf]; unfold pstarBandRho pstarPackRho
    calc pstarBandB C₁bar s k.1 * (3 * (8 * ((5 / 10000000000 : ℝ) / pstarBandB C₁bar s k.1)))
        = (3 * 8 * (5 / 10000000000 : ℝ)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
      _ = 3 * 8 * (5 / 10000000000 : ℝ) := by rw [div_self hB.ne', mul_one]
      _ ≤ 1 := by norm_num
  have hbump_exists : ∀ i : ι, ∃ η : M → ℝ,
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η ∧
      (∀ q, 0 ≤ η q ∧ η q ≤ 1) ∧
      (∀ q, riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (9 / 4 * scaleOf i) → η q = 1) ∧
      (∀ q, ENNReal.ofReal (11 / 4 * scaleOf i) < riemannianEDistOf g (centerOf i) q → η q = 0) ∧
      tsupport η ⊆ {q | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} ∧
      (∀ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q ≤ (pstarSmoothBumpGradConst / scaleOf i) ^ 2) ∧
      μ {q | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} ≤
        ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) ∧
      ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q) ∂μ ≤
        ENNReal.ofReal pstarSingleBumpEnergyConst := by
    rintro ⟨k, ⟨z, hz⟩⟩
    have hzT : z ∈ pstarBandSet Y y₀ T_open s k.1 := by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (hF1_sub k h1).choose
      · exact (hF2_sub k h2).choose
    have hrk := pstarBandR_pos hs k.1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    have h12_le : 12 * (8 * pstarBandRho C₁bar s k.1) ≤ 4 * t := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, hrk, pstarBandR_le hs ht k]
    exact pstar_single_bump_exists_with_energy g smoothY isometric regular minimal hM z
      (by linarith only [hρk]) (hBρ_all ⟨k, ⟨z, hz⟩⟩)
      ((hcomp_ball z (hT_sub_comp hzT.1)).of_isClosed_subset
        (intrinsic_surface_closed_ball_isClosed g z (by linarith only [hρk]))
        fun x hx => hx.trans (ENNReal.ofReal_le_ofReal h12_le))
      (fun x hx => hcurv_ball ⟨k, ⟨z, hz⟩⟩ x hx)
  choose η hη_sm hη_bd hη_1 hη_0 hη_tsupp hη_grad hη_area hη_en using hbump_exists
  let ψ : M → ℝ := pstarSmoothProductCutoff η
  let Ω_M : Set M := T_open ∩
    ⋂ i : ι, {q : M | ENNReal.ofReal (17 / 8 * scaleOf i) < riemannianEDistOf g (centerOf i) q}
  -- Step 4: Openness of `Ω_M` and `T_open ∩ tsupport ψ ⊆ Ω_M`.
  have hΩ_open : IsOpen Ω_M := by
    refine openT.inter (isOpen_iInter_of_finite fun i => ?_)
    have hsc_pos : 0 < scaleOf i := by dsimp only [scaleOf]; have := pstarBandRho_pos hC₁_pos hs i.1.1; linarith
    have hcl : IsClosed {q : M | riemannianEDistOf g (centerOf i) q ≤ ENNReal.ofReal (17 / 8 * scaleOf i)} :=
      intrinsic_surface_closed_ball_isClosed g (centerOf i) (by linarith only [hsc_pos])
    have heq : {q : M | ENNReal.ofReal (17 / 8 * scaleOf i) < riemannianEDistOf g (centerOf i) q} =
        {q : M | riemannianEDistOf g (centerOf i) q ≤ ENNReal.ofReal (17 / 8 * scaleOf i)}ᶜ := by
      ext q; simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    rw [heq]; exact hcl.isOpen_compl
  have htsupp_sub : T_open ∩ tsupport ψ ⊆ Ω_M := by
    intro q ⟨hqT, hqsupp⟩
    refine ⟨hqT, mem_iInter.mpr fun i => ?_⟩
    change ENNReal.ofReal (17 / 8 * scaleOf i) < riemannianEDistOf g (centerOf i) q
    by_contra hle; push Not at hle
    have hsc_pos : 0 < scaleOf i := by dsimp only [scaleOf]; have := pstarBandRho_pos hC₁_pos hs i.1.1; linarith
    have hlt94 : riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (9 / 4 * scaleOf i) :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hsc_pos])).mpr (by linarith only [hsc_pos]))
    have hopen94 : IsOpen {x : M | riemannianEDistOf g (centerOf i) x < ENNReal.ofReal (9 / 4 * scaleOf i)} := by
      have h9_le : 3 * (3 * scaleOf i) ≤ 4 * t := by
        dsimp only [scaleOf]; rw [pstarBandRho_eq C₁bar s i.1.1]
        have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
          div_le_self (by norm_num) (by linarith only [hC₁])
        nlinarith only [h1, pstarBandR_pos hs i.1.1, pstarBandR_le hs ht i.1]
      have hci_comp : centerOf i ∈ K_comp := by
        rcases Finset.mem_union.mp i.2.2 with h1 | h2
        · exact hT_sub_comp (hF1_sub i.1 h1).choose.1
        · exact hT_sub_comp (hF2_sub i.1 h2).choose.1
      have hcomp_i : IsCompact {x : M | riemannianEDistOf g (centerOf i) x ≤ ENNReal.ofReal (3 * (3 * scaleOf i))} :=
        (hcomp_ball (centerOf i) hci_comp).of_isClosed_subset
          (intrinsic_surface_closed_ball_isClosed g (centerOf i) (by linarith only [hsc_pos]))
          fun x hx => hx.trans (ENNReal.ofReal_le_ofReal h9_le)
      exact pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM (centerOf i)
        (by linarith only [hsc_pos]) (by linarith only [hsc_pos]) hcomp_i
    have hone : η i =ᶠ[𝓝 q] fun _ => 1 :=
      Filter.eventually_of_mem (hopen94.mem_nhds hlt94) fun x hx => hη_1 i x hx
    exact pstarSmoothProductCutoff_not_mem_tsupport hone hqsupp
  -- Step 5: Overlap multiplicity `≤ 3 * pstarBandPackMax C₁bar N_cov` and total `Fintype.card ι`.
  have hmult : ∀ q : M,
      (Finset.univ.filter (fun i : ι => q ∈ tsupport (η i))).card ≤
        pstarOverlapMultMax C₁bar N_cov := by
    intro q
    let S := Finset.univ.filter (fun i : ι => q ∈ tsupport (η i))
    let activeK : Finset (Fin (K + 1)) :=
      Finset.univ.filter fun k => ∃ z : {z : M // z ∈ F1 k ∪ F2 k}, (⟨k, z⟩ : ι) ∈ S
    let activePos : Finset (Fin (K + 1)) := activeK.filter fun k => 0 < k.1
    have hact_band : ∀ k ∈ activePos,
        (3 / 4) * pstarBandR s k.1 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ∧
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < (9 / 4) * pstarBandR s k.1 := by
      intro k hk
      have hρk := pstarBandRho_pos hC₁_pos hs k.1
      have hrk := pstarBandR_pos hs k.1
      have hk_pos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      obtain ⟨z, hzS⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have hqsupp : q ∈ tsupport (η ⟨k, z⟩) := (Finset.mem_filter.mp hzS).2
      have hqball : riemannianEDistOf g z.1 q < ENNReal.ofReal (24 * pstarBandRho C₁bar s k.1) := by
        have h0 : riemannianEDistOf g (centerOf ⟨k, z⟩) q < ENNReal.ofReal (3 * scaleOf ⟨k, z⟩) :=
          hη_tsupp ⟨k, z⟩ hqsupp
        dsimp only [centerOf, scaleOf] at h0
        rwa [show (3 : ℝ) * (8 * pstarBandRho C₁bar s k.1) = 24 * pstarBandRho C₁bar s k.1 by ring] at h0
      have hdist_qz : dist (coordinateToEuclidean (Y z.1)) (coordinateToEuclidean (Y q)) ≤
          24 * pstarBandRho C₁bar s k.1 :=
        pstar_dist_le_riemannianEDist g smoothY isometric (by linarith only [hρk]) (le_of_lt hqball)
      have h24_lt : 24 * pstarBandRho C₁bar s k.1 < pstarBandR s k.1 / 4 := by
        rw [pstarBandRho_eq C₁bar s k.1]
        have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
          div_le_self (by norm_num) (by linarith only [hC₁])
        nlinarith only [h1, hrk]
      have hz_band : z.1 ∈ pstarBandSet Y y₀ T_open s k.1 := by
        rcases Finset.mem_union.mp z.2 with h1 | h2
        · exact (hF1_sub k h1).choose
        · exact (hF2_sub k h2).choose
      have hz_ge : pstarBandR s k.1 ≤ dist (coordinateToEuclidean (Y z.1)) (coordinateToEuclidean (Y y₀)) :=
        hz_band.2.1.resolve_left (Nat.ne_of_gt hk_pos)
      have htri1 := dist_triangle (coordinateToEuclidean (Y z.1)) (coordinateToEuclidean (Y q))
        (coordinateToEuclidean (Y y₀))
      have htri2 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z.1))
        (coordinateToEuclidean (Y y₀))
      rw [dist_comm (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z.1))] at htri2
      constructor <;> linarith only [htri1, htri2, hdist_qz, h24_lt, hz_ge, hz_band.2.2]
    have hactPos_card : activePos.card ≤ 2 := by
      by_cases hemp : activePos.Nonempty
      · let kMin := activePos.min' hemp
        have hkMin_mem : kMin ∈ activePos := Finset.min'_mem activePos hemp
        have hkMin_pos : 0 < kMin.1 := (Finset.mem_filter.mp hkMin_mem).2
        have hsub2 : activePos ⊆ Finset.univ.filter (fun k : Fin (K + 1) => k.1 = kMin.1 ∨ k.1 = kMin.1 + 1) := by
          intro k hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          have hge : kMin.1 ≤ k.1 := Finset.min'_le activePos k hk
          have hk_pos : 0 < k.1 := (Finset.mem_filter.mp hk).2
          have hlt2 : k.1 < kMin.1 + 2 := by
            by_contra hge2; push Not at hge2
            have hpow : (4 : ℝ) * (2 : ℝ) ^ (kMin.1 - 1) ≤ (2 : ℝ) ^ (k.1 - 1) := by
              calc (4 : ℝ) * (2 : ℝ) ^ (kMin.1 - 1) = (2 : ℝ) ^ ((kMin.1 - 1) + 2) := by rw [pow_add]; ring
                _ ≤ (2 : ℝ) ^ (k.1 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hr4 : 4 * pstarBandR s kMin.1 ≤ pstarBandR s k.1 := by
              unfold pstarBandR
              simp only [Nat.ne_of_gt hkMin_pos, Nat.ne_of_gt hk_pos, ↓reduceIte]
              unfold pstarShellR; nlinarith only [hpow, hs]
            have hb1 := (hact_band k hk).1
            have hb2 := (hact_band kMin hkMin_mem).2
            linarith only [hr4, hb1, hb2, pstarBandR_pos hs kMin.1]
          omega
        have hcard_pair : (Finset.univ.filter (fun k : Fin (K + 1) => k.1 = kMin.1 ∨ k.1 = kMin.1 + 1)).card ≤ 2 := by
          have hinj : (Finset.univ.filter (fun k : Fin (K + 1) => k.1 = kMin.1 ∨ k.1 = kMin.1 + 1)).card ≤
              ({kMin.1, kMin.1 + 1} : Finset ℕ).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun k hk => by rcases (Finset.mem_filter.mp hk).2 with h | h <;> simp [h])
              (fun _ _ _ _ h => Fin.ext h)
          exact hinj.trans Finset.card_le_two
        exact (Finset.card_le_card hsub2).trans hcard_pair
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    have hact_card : activeK.card ≤ 3 := by
      have hsub : activeK ⊆ insert ⟨0, Nat.zero_lt_succ K⟩ activePos := by
        intro k hk
        by_cases hk0 : k.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hk0))
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hk0⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hS_sub : S ⊆ activeK.biUnion fun k =>
        Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι) := by
      rintro ⟨k, z⟩ hi
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, z, hi⟩,
        Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩
    change S.card ≤ pstarOverlapMultMax C₁bar N_cov
    unfold pstarOverlapMultMax
    calc S.card
        ≤ (activeK.biUnion fun k =>
            Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ k ∈ activeK, (Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ activeK, pstarBandPackMax C₁bar N_cov := Finset.sum_le_sum fun k _ => by
          calc (Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι)).card
              ≤ (Finset.univ : Finset {z : M // z ∈ F1 k ∪ F2 k}).card := Finset.card_image_le
            _ = (F1 k ∪ F2 k).card := Fintype.card_coe _
            _ ≤ (F1 k).card + (F2 k).card := Finset.card_union_le _ _
            _ ≤ pstarBandPackMax C₁bar N_cov := Nat.add_le_add (hF1_card k) (hF2_card k)
      _ = activeK.card * pstarBandPackMax C₁bar N_cov := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 * pstarBandPackMax C₁bar N_cov := Nat.mul_le_mul_right _ hact_card
  have hcard_ι_log : (Fintype.card ι : ℝ) ≤
      (2 * Real.log (t / s) + 2) * (pstarBandPackMax C₁bar N_cov : ℝ) := by
    have hnat : Fintype.card ι ≤ (K + 1) * pstarBandPackMax C₁bar N_cov := by
      dsimp only [ι]; rw [Fintype.card_sigma]
      calc ∑ k : Fin (K + 1), Fintype.card {z : M // z ∈ F1 k ∪ F2 k}
          ≤ ∑ _k : Fin (K + 1), pstarBandPackMax C₁bar N_cov := Finset.sum_le_sum fun k _ => by
            rw [Fintype.card_coe]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hF1_card k) (hF2_card k))
        _ = (K + 1) * pstarBandPackMax C₁bar N_cov := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcast : (Fintype.card ι : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (pstarBandPackMax C₁bar N_cov : ℝ) := by
      exact_mod_cast hnat
    have hKp1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.log (t / s) + 2 := by push_cast; linarith only [hK_log]
    exact hcast.trans (mul_le_mul_of_nonneg_right hKp1 (Nat.cast_nonneg _))
  -- Step 6: Bad-set area bound & bad-set Gaussian curvature bound.
  have hsub_bad : {q ∈ T_open | ψ q < 1} ⊆
      ⋃ i : ι, {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} := by
    intro q ⟨_, hlt⟩
    obtain ⟨i, hne⟩ := pstarSmoothProductCutoff_lt_one hlt
    exact mem_iUnion.mpr ⟨i, hη_tsupp i (subset_tsupport (η i) hne)⟩
  have hArea_bad : μ {q ∈ T_open | ψ q < 1} ≤
      ENNReal.ofReal (pstarLemmaDAreaConst C₁bar N_cov * t ^ 2) := by
    have hsum_le : μ {q ∈ T_open | ψ q < 1} ≤
        ∑ i : ι, ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) := by
      calc μ {q ∈ T_open | ψ q < 1}
          ≤ μ (⋃ i : ι, {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)}) :=
            measure_mono hsub_bad
        _ ≤ ∑ i : ι, μ {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ i : ι, ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hη_area i
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity [pstarUnitSturmConst_pos]] at hsum_le
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Fintype.sum_sigma]
    have h1 : ∀ k : Fin (K + 1),
        ∑ _z : {z : M // z ∈ F1 k ∪ F2 k}, 9 * pstarUnitSturmConst * (8 * pstarBandRho C₁bar s k.1) ^ 2 ≤
          ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * (pstarBandR s k.1) ^ 2 := by
      intro k
      have hρk := pstarBandRho_pos hC₁_pos hs k.1
      have hrk := pstarBandR_pos hs k.1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hρk_le : pstarBandRho C₁bar s k.1 ≤ (5 / 10000000000 : ℝ) * pstarBandR s k.1 := by
        rw [pstarBandRho_eq C₁bar s k.1]
        have ha : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
          div_le_self (by norm_num) (by linarith only [hC₁])
        nlinarith only [ha, hrk]
      have hsq : (8 * pstarBandRho C₁bar s k.1) ^ 2 ≤ (8 * (5 / 10000000000 : ℝ)) ^ 2 * (pstarBandR s k.1) ^ 2 := by
        have hb := pow_le_pow_left₀ (by linarith only [hρk])
          (show 8 * pstarBandRho C₁bar s k.1 ≤ (8 * (5 / 10000000000 : ℝ)) * pstarBandR s k.1 by linarith only [hρk_le]) 2
        linarith only [hb, show ((8 * (5 / 10000000000 : ℝ)) * pstarBandR s k.1) ^ 2 =
          (8 * (5 / 10000000000 : ℝ)) ^ 2 * (pstarBandR s k.1) ^ 2 by ring]
      have hcard : ((F1 k ∪ F2 k).card : ℝ) ≤ (pstarBandPackMax C₁bar N_cov : ℝ) := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add (hF1_card k) (hF2_card k))
      have hst := pstarUnitSturmConst_pos
      calc ((F1 k ∪ F2 k).card : ℝ) * (9 * pstarUnitSturmConst * (8 * pstarBandRho C₁bar s k.1) ^ 2)
          ≤ (pstarBandPackMax C₁bar N_cov : ℝ) *
              (9 * pstarUnitSturmConst * ((8 * (5 / 10000000000 : ℝ)) ^ 2 * (pstarBandR s k.1) ^ 2)) :=
            mul_le_mul hcard (mul_le_mul_of_nonneg_left hsq (by positivity))
              (by positivity) (Nat.cast_nonneg _)
        _ = ((pstarBandPackMax C₁bar N_cov : ℝ) *
              (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * (pstarBandR s k.1) ^ 2 := by ring
    have hsum_r2 : ∑ k : Fin (K + 1), (pstarBandR s k.1) ^ 2 ≤ (7 / 3) * t ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : (pstarBandR s 0) ^ 2 ≤ t ^ 2 := by
        have h0eq : pstarBandR s 0 = 16 * s := rfl
        rw [h0eq]; exact pow_le_pow_left₀ (by positivity) ht 2
      have htail : ∑ j : Fin K, (pstarBandR s j.succ.1) ^ 2 = ∑ j ∈ Finset.range K, (pstarShellR s j) ^ 2 := by
        have hcongr : ∑ j : Fin K, (pstarBandR s j.succ.1) ^ 2 = ∑ j : Fin K, (pstarShellR s j.1) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold pstarBandR; simp
        rw [hcongr]
        exact Fin.sum_univ_eq_sum_range (fun j => (pstarShellR s j) ^ 2) K
      rw [htail, Fin.val_zero]; linarith only [h0, hK_geom]
    dsimp only [scaleOf]
    unfold pstarLemmaDAreaConst
    calc ∑ k : Fin (K + 1), ∑ _z : {z : M // z ∈ F1 k ∪ F2 k}, 9 * pstarUnitSturmConst * (8 * pstarBandRho C₁bar s k.1) ^ 2
        ≤ ∑ k : Fin (K + 1), ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * (pstarBandR s k.1) ^ 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) *
            ∑ k : Fin (K + 1), (pstarBandR s k.1) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * ((7 / 3) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_r2 (by positivity [pstarUnitSturmConst_pos])
      _ = (pstarBandPackMax C₁bar N_cov : ℝ) *
            (21 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2) * t ^ 2 := by ring
  have hCurv_bad : ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
      ENNReal.ofReal (pstarLemmaDCurvSlope C₁bar N_cov * Real.log (t / s) +
        pstarLemmaDCurvConst C₁bar N_cov) := by
    let Bi : ι → Set M := fun i => {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)}
    have hball_curv : ∀ i : ι, ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
        ENNReal.ofReal pstarUnitSturmConst := by
      intro i
      have hsc_pos : 0 < scaleOf i := by dsimp only [scaleOf]; have := pstarBandRho_pos hC₁_pos hs i.1.1; linarith
      have hBi_meas : MeasurableSet (Bi i) := by
        have h9_le : 3 * (4 * scaleOf i) ≤ 4 * t := by
          dsimp only [scaleOf]; rw [pstarBandRho_eq C₁bar s i.1.1]
          have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
            div_le_self (by norm_num) (by linarith only [hC₁])
          nlinarith only [h1, pstarBandR_pos hs i.1.1, pstarBandR_le hs ht i.1]
        have hci_comp : centerOf i ∈ K_comp := by
          rcases Finset.mem_union.mp i.2.2 with h1 | h2
          · exact hT_sub_comp (hF1_sub i.1 h1).choose.1
          · exact hT_sub_comp (hF2_sub i.1 h2).choose.1
        exact (pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM (centerOf i)
          (by linarith only [hsc_pos]) (by linarith only [hsc_pos])
          ((hcomp_ball (centerOf i) hci_comp).of_isClosed_subset
            (intrinsic_surface_closed_ball_isClosed g (centerOf i) (by linarith only [hsc_pos]))
            fun x hx => hx.trans (ENNReal.ofReal_le_ofReal h9_le))).measurableSet
      calc ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ
          ≤ ∫⁻ _q in Bi i, ENNReal.ofReal ((curvOf i) ^ 2) ∂μ :=
            setLIntegral_mono' hBi_meas fun q hq => by
              refine ENNReal.ofReal_le_ofReal ?_
              have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
              have hκ := hcurv_ball i q (le_of_lt hq)
              have hsq : surfaceCurvatureScale Y q ^ 2 ≤ (curvOf i) ^ 2 :=
                pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) hκ 2
              linarith only [hK, hsq]
        _ = ENNReal.ofReal ((curvOf i) ^ 2) * μ (Bi i) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((curvOf i) ^ 2) * ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) :=
            mul_le_mul' le_rfl (hη_area i)
        _ = ENNReal.ofReal ((curvOf i) ^ 2 * (9 * pstarUnitSturmConst * (scaleOf i) ^ 2)) :=
            (ENNReal.ofReal_mul (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal pstarUnitSturmConst := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hnn : 0 ≤ curvOf i * (3 * scaleOf i) := by
              have hB := pstarBandB_pos hC₁_pos hs i.1.1; dsimp only [curvOf]; positivity
            have h1 : (curvOf i * (3 * scaleOf i)) ^ 2 ≤ 1 := by nlinarith only [hBρ_all i, hnn]
            have hst := pstarUnitSturmConst_pos
            have heq : (curvOf i) ^ 2 * (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) =
                (curvOf i * (3 * scaleOf i)) ^ 2 * pstarUnitSturmConst := by ring
            rw [heq]; nlinarith only [h1, hst]
    have hsum : ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
        ∑ i : ι, ENNReal.ofReal pstarUnitSturmConst := by
      calc ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ
          ≤ ∫⁻ q in ⋃ i : ι, Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ :=
            lintegral_mono_set hsub_bad
        _ ≤ ∑' i : ι, ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ :=
            lintegral_iUnion_le _ _
        _ = ∑ i : ι, ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ := tsum_fintype _
        _ ≤ ∑ _i : ι, ENNReal.ofReal pstarUnitSturmConst := Finset.sum_le_sum fun i _ => hball_curv i
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold pstarLemmaDCurvSlope pstarLemmaDCurvConst
    exact (mul_le_mul_of_nonneg_right hcard_ι_log pstarUnitSturmConst_pos.le).trans_eq (by ring)
  -- Step 7: Logarithmic Dirichlet energy bound.
  obtain ⟨_, hψ_int, hψ_en⟩ := pstar_product_cutoff_energy_and_area g hη_sm hη_bd hmult
    pstarSingleBumpEnergyConst_pos.le hη_en
  have hψ_en_log : ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤
      pstarLemmaDEnergySlope C₁bar N_cov * Real.log (t / s) +
      pstarLemmaDEnergyConst C₁bar N_cov := by
    refine hψ_en.trans ?_
    unfold pstarLemmaDEnergySlope pstarLemmaDEnergyConst
    have hE := pstarSingleBumpEnergyConst_pos
    have hm_nn : (0 : ℝ) ≤ (pstarOverlapMultMax C₁bar N_cov : ℝ) := Nat.cast_nonneg _
    have h2 : (pstarOverlapMultMax C₁bar N_cov : ℝ) * (Fintype.card ι : ℝ) *
        pstarSingleBumpEnergyConst ≤
        (pstarOverlapMultMax C₁bar N_cov : ℝ) *
          ((2 * Real.log (t / s) + 2) * (pstarBandPackMax C₁bar N_cov : ℝ)) *
          pstarSingleBumpEnergyConst :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_ι_log hm_nn) hE.le
    exact h2.trans_eq (by ring)
  -- Step 8: Unconditional `½`-stability on `Ω_M` via `pstar_surface_lemma_D_half_stable`!
  have hm_not1 : ∀ (k : Fin (K + 1)) (m : M), m ∈ Ω_M → m ∉ VB1 k := by
    intro k m hmΩ h1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    obtain ⟨z1, hz1F, hdz1⟩ := hF1_cov k m h1
    have hfar : ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) < riemannianEDistOf g z1 m :=
      mem_iInter.mp hmΩ.2 ⟨k, ⟨z1, Finset.mem_union_left _ hz1F⟩⟩
    rw [riemannianEDistOf_comm] at hfar
    have hlt2 : riemannianEDistOf g m z1 < ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) :=
      hdz1.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρk])).mpr (by linarith only [hρk]))
    exact not_lt_of_ge hfar.le hlt2
  have hm_not2 : ∀ (k : Fin (K + 1)) (m : M), m ∈ Ω_M → m ∉ VB2 k := by
    intro k m hmΩ h2
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    obtain ⟨z2, hz2F, hdz2⟩ := hF2_cov k m h2
    have hfar : ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) < riemannianEDistOf g z2 m :=
      mem_iInter.mp hmΩ.2 ⟨k, ⟨z2, Finset.mem_union_right _ hz2F⟩⟩
    rw [riemannianEDistOf_comm] at hfar
    have hlt2 : riemannianEDistOf g m z2 < ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) :=
      hdz2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρk])).mpr (by linarith only [hρk]))
    exact not_lt_of_ge hfar.le hlt2
  refine ⟨ψ, Ω_M, pstarSmoothProductCutoff_smooth hη_sm, pstarSmoothProductCutoff_bounds hη_bd,
    hΩ_open, inter_subset_left, htsupp_sub, hArea_bad, hCurv_bad, hψ_int, hψ_en_log,
    fun f hfsm hfcomp hfsupp =>
      pstar_surface_lemma_D_half_stable g embedded smoothY isometric regular minimal conformalAtlas
        hM continuousN unit perpendicular y₀ hs ht hC₁ openSint hSint_sub hT_sub_Sint hΩ_open
        inter_subset_left hT_rad hproper_S hcurv_T hcurv_int G_band
        (fun k m hm hmΩ => by
          by_contra hnone; push Not at hnone
          exact hm_not1 k m hmΩ ⟨hm, hnone⟩)
        (fun k m hm hmΩ m_min hmS hmhb hmmin hK =>
          hm_not2 k m hmΩ ⟨hm, hm_not1 k m hmΩ, Or.inl ⟨m_min, hK, hmS, hmhb, hmmin⟩⟩)
        (fun k m hm hmΩ p₂ hp₂S τ hτ hp₂eq hfirst hK =>
          hm_not2 k m hmΩ ⟨hm, hm_not1 k m hmΩ, Or.inr ⟨p₂, hK, hp₂S, τ, hτ, hp₂eq, hfirst⟩⟩)
        hfsm hfcomp hfsupp⟩

end MainTheorem

end PStarSurfaceLemmaD
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_shellCount_bounds
#print axioms TwoAxisHelicoid.pstar_vb2_shell_card_le
#print axioms TwoAxisHelicoid.pstar_surface_lemma_D
