import TwoAxisHelicoid.TwoAxisSingularDiskPlane
import TwoAxisHelicoid.SublinearSeparationMultiscale
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.MinimalSurfaceReparametrization
import Mathlib.Topology.Compactness.Compact

/-!
# Track A2-3a: Orthogonal Frame Ultrafilter Compactness, Diagonalization & Sublinear Sheet Collapse

Zero-`TraceData`, pure-axiom infrastructure for extracting smooth limit graphs at nonzero
blowdown singular points:

1. `blowdown_orthogonal_frame_ultrafilter_limit`: any sequence of orthogonal linear equivalences
   `T : ℕ → ((Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))` converges along any ultrafilter `l : Ultrafilter ℕ`
   to an orthogonal linear equivalence `T_∞` (both pointwise and in operator norm).
2. `blowdown_diagonalize_atTop`: given `∀ k : ℕ, ∀ᶠ n in atTop, P k n`, produces `K : ℕ → ℕ`
   with `Tendsto K atTop atTop` and `∀ᶠ n in atTop, P (K n) n`.
3. `almostFlatMultigraph_consecutive_sheet_sep_le`: converts `sublinear_sep_multiscale_growth`
   (with `α = 1/2`) into an explicit `C * √(r * ρ₁)` separation bound on an `N₀`-valued
   `AlmostFlatMultigraph` over `(ρ₁, ρ₂)` with `ε ≤ 1/2`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Metric Filter Topology Function Matrix InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Ultrafilter Compactness of Orthogonal Linear Equivalences `O(3)` -/

private theorem fin3_dot_eq_eucl_inner (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = ⟪coordinateToEuclidean u, coordinateToEuclidean v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change u ⬝ᵥ v = star v ⬝ᵥ u
  simp only [star_trivial]
  exact dotProduct_comm u v

private theorem fin3_orth_coord_norm_le_one {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hT : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (j : Fin 3) :
    T (Pi.single j 1) ∈ closedBall (0 : Fin 3 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hdot : T (Pi.single j 1) ⬝ᵥ T (Pi.single j 1) = 1 := by
    rw [hT]; fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  have hsq : (T (Pi.single j 1) i) ^ 2 ≤ 1 := by
    have hsum : T (Pi.single j 1) 0 ^ 2 + T (Pi.single j 1) 1 ^ 2 + T (Pi.single j 1) 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (T (Pi.single j 1) 0), sq_nonneg (T (Pi.single j 1) 1),
      sq_nonneg (T (Pi.single j 1) 2)]
  rw [Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hsq)

/-- Any sequence of orthogonal linear equivalences on `Fin 3 → ℝ` converges along any ultrafilter
`l : Ultrafilter ℕ` to an orthogonal linear equivalence `T_lim` (both pointwise and in operator norm). -/
theorem blowdown_orthogonal_frame_ultrafilter_limit
    (T : ℕ → ((Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)))
    (horth : ∀ n u v, T n u ⬝ᵥ T n v = u ⬝ᵥ v)
    (l : Ultrafilter ℕ) :
    ∃ T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      (∀ v : Fin 3 → ℝ, Tendsto (fun n => T n v) (l : Filter ℕ) (𝓝 (T_lim v))) ∧
      Tendsto (fun n => (T n : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) (l : Filter ℕ)
        (𝓝 (T_lim : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) := by
  have hbasis : ∀ j : Fin 3, ∃ v : Fin 3 → ℝ,
      Tendsto (fun n => T n (Pi.single j 1)) (l : Filter ℕ) (𝓝 v) := fun j => by
    have hmem : ∀ᶠ n in (l : Filter ℕ), T n (Pi.single j 1) ∈ closedBall (0 : Fin 3 → ℝ) 1 :=
      Eventually.of_forall fun n => fin3_orth_coord_norm_le_one (horth n) j
    obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 1).ultrafilter_le_nhds'
      (l.map (fun n => T n (Pi.single j 1))) hmem
    exact ⟨v, hv⟩
  choose col hcol using hbasis
  let L_lin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ∑ j : Fin 3, x j • col j
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := L_lin.toContinuousLinearMap
  have hpt (v : Fin 3 → ℝ) : Tendsto (fun n => T n v) (l : Filter ℕ) (𝓝 (L v)) := by
    have hv_eq : v = ∑ j : Fin 3, v j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hTn : (fun n => T n v) = fun n => ∑ j : Fin 3, v j • T n (Pi.single j 1) := by
      funext n; conv_lhs => rw [hv_eq]
      rw [map_sum]; congr 1; ext j; rw [map_smul]
    rw [hTn]
    exact tendsto_finsetSum Finset.univ fun j _ => (hcol j).const_smul (v j)
  have hL_orth (u v : Fin 3 → ℝ) : L u ⬝ᵥ L v = u ⬝ᵥ v := by
    have h1 : Tendsto (fun n => T n u ⬝ᵥ T n v) (l : Filter ℕ) (𝓝 (L u ⬝ᵥ L v)) := by
      have h2 := Filter.Tendsto.inner (𝕜 := ℝ) ((coordinateToEuclidean.continuous.tendsto _).comp (hpt u))
        ((coordinateToEuclidean.continuous.tendsto _).comp (hpt v))
      simpa only [Function.comp_def, ← fin3_dot_eq_eucl_inner] using h2
    have hconst : (fun n => T n u ⬝ᵥ T n v) = fun _ => u ⬝ᵥ v := funext fun n => horth n u v
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hL_inj : Injective L := fun u v huv => by
    have h0 : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hd : (u - v) ⬝ᵥ (u - v) = 0 := by rw [← hL_orth, h0, zero_dotProduct]
    have hsub : u - v = 0 := dotProduct_self_eq_zero.mp hd
    exact sub_eq_zero.mp hsub
  have hL_bij : Bijective L :=
    ⟨hL_inj, LinearMap.surjective_of_injective (f := L.toLinearMap) hL_inj⟩
  let T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hT_op : Tendsto (fun n => (T n : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) (l : Filter ℕ)
      (𝓝 (T_lim : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ j : Fin 3, ∀ᶠ n in (l : Filter ℕ), ‖T n (Pi.single j 1) - col j‖ < ε / 4 := fun j => by
      have h1 := (Metric.tendsto_nhds.mp (hcol j)) (ε / 4) (by positivity)
      filter_upwards [h1] with n hn
      simpa only [dist_eq_norm] using hn
    filter_upwards [hev 0, hev 1, hev 2] with n h0 h1 h2
    rw [dist_eq_norm]
    have hle : ‖(T n : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) - (T_lim : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖ ≤ 3 * (ε / 4) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv_eq : v = ∑ j : Fin 3, v j • Pi.single j (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hdiff : ((T n : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) - (T_lim : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) v =
          ∑ j : Fin 3, v j • (T n (Pi.single j 1) - col j) := by
        change T n v - L v = _
        conv_lhs => rw [hv_eq]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        congr 1; ext j
        have hLj : L (Pi.single j (1 : ℝ)) = col j := by
          change ∑ k : Fin 3, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k • col k = col j
          simp [Pi.single_apply]
        rw [map_smul, map_smul, hLj, ← smul_sub]
      rw [hdiff]
      calc ‖∑ j : Fin 3, v j • (T n (Pi.single j 1) - col j)‖
          ≤ ∑ j : Fin 3, ‖v j • (T n (Pi.single j 1) - col j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, |v j| * ‖T n (Pi.single j 1) - col j‖ := by
            congr 1; ext j; rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin 3, ‖v‖ * (ε / 4) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
            · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
            · fin_cases j <;> [exact h0.le; exact h1.le; exact h2.le]
        _ = 3 * (ε / 4) * ‖v‖ := by simp; ring
    linarith
  exact ⟨T_lim, hL_orth, hpt, hT_op⟩

/-! ### Part 2: AtTop Diagonalization -/

/-- Diagonalize a countable family of `∀ᶠ n in atTop, P k n` properties into a single index
function `K : ℕ → ℕ` with `Tendsto K atTop atTop` and `∀ᶠ n in atTop, P (K n) n`. -/
theorem blowdown_diagonalize_atTop {P : ℕ → ℕ → Prop}
    (hP : ∀ k : ℕ, ∀ᶠ n in atTop, P k n) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∀ᶠ n in atTop, P (K n) n := by
  classical
  have hN_ex : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, P k n := fun k => Filter.eventually_atTop.mp (hP k)
  choose M hM using hN_ex
  -- Strictly increasing sequence `N k` with `M k ≤ N k`
  let N : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (M 0) (fun k prev => max (prev + 1) (M (k + 1)))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left (N k + 1) (M (k + 1)))
  have hM_le : ∀ k, M k ≤ N k := fun k => by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right (N k + 1) (M (k + 1))
  have hN_ge : ∀ k, k ≤ N k := hN_mono.id_le
  -- Define `K n` by simple recursion: increment by 1 whenever `N (K n + 1) ≤ n + 1`.
  let K : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
    (fun n prev => if N (prev + 1) ≤ n + 1 then prev + 1 else prev)
  have hK_step (n : ℕ) : K (n + 1) = if N (K n + 1) ≤ n + 1 then K n + 1 else K n := rfl
  have hK_le : ∀ n ≥ N 0, N (K n) ≤ n := by
    intro n hn
    induction n with
    | zero =>
        have hN0 : N 0 = 0 := Nat.eq_zero_of_le_zero hn
        change N 0 ≤ 0; omega
    | succ n ih =>
        rw [hK_step]
        split_ifs with h
        · exact h
        · rcases le_or_gt (N 0) n with hn0 | hn0
          · exact (ih hn0).trans (Nat.le_succ n)
          · have hKn0 : K n = 0 := by
              have hle : ∀ j ≤ n, K j = 0 := by
                intro j hj
                induction j with
                | zero => rfl
                | succ j ihj =>
                    rw [hK_step, ihj (by omega)]
                    have hN1 : N 0 < N 1 := hN_mono Nat.zero_lt_one
                    have hnot : ¬ N 1 ≤ j + 1 := by omega
                    simp [hnot]
              exact hle n le_rfl
            rw [hKn0]; exact hn
  have hK_ge : ∀ m, ∀ n ≥ N m, m ≤ K n := by
    intro m
    induction m with
    | zero => intro n _; exact Nat.zero_le _
    | succ m ihm =>
        intro n hn
        have hNm_lt : N m < N (m + 1) := hN_mono (Nat.lt_succ_self m)
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hm_le : m ≤ K n' := ihm n' (by omega)
        rw [hK_step]
        split_ifs with h
        · omega
        · rcases eq_or_lt_of_le hm_le with heq | hlt
          · exfalso; exact h (by rw [← heq]; exact hn)
          · omega
  refine ⟨K, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    exact fun m => ⟨N m, hK_ge m⟩
  · rw [Filter.eventually_atTop]
    exact ⟨N 0, fun n hn => hM (K n) n ((hM_le (K n)).trans (hK_le n hn))⟩

/-! ### Part 3: Sublinear Separation Bound for `AlmostFlatMultigraph` -/

set_option maxHeartbeats 600000 in
/-- Universal number of sheets `N_sep : ℕ` such that for any `AlmostFlatMultigraph` with `ε ≤ 1/2`,
`N ≥ N_sep`, and positive consecutive-sheet separation `u (w + 2πi) < u w` (or vice versa), the
separation decays at the square-root rate `≤ 4 * √(r / R) * |u(z₀ + 2πi) - u(z₀)|` across scales
`R ≤ r` inside the middle sheet. -/
theorem almostFlatMultigraph_sublinear_sqrt_sep :
    ∃ (N_sep : ℕ) (M_rad : ℝ), 24 ≤ N_sep ∧ 8 ≤ M_rad ∧
      ∀ {P : Type*} [TopologicalSpace P] {X : P → Fin 3 → ℝ} {κ : P → ℝ}
        {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → P} {u : ℂ → ℝ}
        {ρ₁ ρ₂ α : ℝ} {ε : ℝ},
        0 < ρ₁ → 0 < ε → ε ≤ 1 / 2 →
        AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N_sep ε →
        (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α (N_sep - 1),
          0 < sublinearSepSeparation u w) →
        ∀ (R r : ℝ), M_rad * ρ₁ ≤ R → R ≤ r → M_rad * r ≤ ρ₂ →
        ∀ θ ∈ Icc (α + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ))
                  (α + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) + 2 * Real.pi),
          sublinearSepSeparation u ((Real.log r : ℂ) + (θ : ℂ) * I) ≤
            4 * Real.sqrt (r / R) *
              sublinearSepSeparation u ((Real.log R : ℂ) +
                ((α + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ)) : ℂ) * I) := by
  obtain ⟨N_real, hN_gt10, hgrowth⟩ := sublinear_sep_multiscale_growth (α := (1 / 2 : ℝ)) (by norm_num)
  let m : ℕ := max 12 (Nat.ceil N_real + 3)
  let N_sep : ℕ := 2 * m + 4
  let M_rad : ℝ := Real.exp (N_real + 2)
  have hN_ge24 : 24 ≤ N_sep := by dsimp [N_sep, m]; omega
  have hM_rad_ge8 : 8 ≤ M_rad := by
    have h1 : (3 : ℝ) ≤ N_real + 2 := by linarith
    have h2 : (8 : ℝ) ≤ Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    exact h2.trans (Real.exp_le_exp.mpr h1)
  refine ⟨N_sep, M_rad, hN_ge24, hM_rad_ge8, ?_⟩
  intro P _ X κ T Ψ u ρ₁ ρ₂ α ε hρ₁ hε0 hεhalf hmg hpos R r hR_lo hRr hr_hi θ hθ
  have hM_rad_pos : 0 < M_rad := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_lo
  have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hRr
  -- Shift angle by `θ₀ := α + 2π * (N_sep / 2)` so `[θ₀, θ₀ + 2π]` becomes `[0, 2π]`
  let θ₀ : ℝ := α + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ)
  let u_sh : ℂ → ℝ := fun z => u (z + (θ₀ : ℂ) * I)
  have hshift_sep (z : ℂ) : sublinearSepSeparation u_sh z = sublinearSepSeparation u (z + (θ₀ : ℂ) * I) := by
    simp only [sublinearSepSeparation, u_sh]
    congr 1; congr 1; ring
  have hN_half : N_sep / 2 = m + 2 := by dsimp [N_sep]; omega
  have hm_ge : N_real + 2 < (m : ℝ) := by
    have h1 : N_real ≤ (Nat.ceil N_real : ℝ) := Nat.le_ceil N_real
    have h2 : (Nat.ceil N_real + 3 : ℕ) ≤ m := le_max_right _ _
    have h2' : ((Nat.ceil N_real : ℝ) + 3) ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  -- Choose `k : ℕ` so `2^k * R ≤ r < 2^(k+1) * R`
  let k : ℕ := Nat.floor (Real.log (r / R) / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_ge1 : 1 ≤ r / R := (one_le_div hR_pos).mpr hRr
  have hlog_nn : 0 ≤ Real.log (r / R) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have hk_le : (k : ℝ) ≤ Real.log (r / R) / Real.log 2 := Nat.floor_le hlog_nn
  have hk_lt : Real.log (r / R) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_le : (2 : ℝ) ^ k * R ≤ r := by
    have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (r / R) := by
      have := (le_div_iff₀ hlog2_pos).mp hk_le; linarith
    have h2 : Real.exp (Real.log 2 * (k : ℝ)) ≤ Real.exp (Real.log (r / R)) := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (div_pos hr_pos hR_pos), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at h2
    exact (le_div_iff₀ hR_pos).mp h2
  have hr_le_2k1 : r ≤ (2 : ℝ) ^ (k + 1) * R := by
    have h1 : Real.log (r / R) < Real.log 2 * ((k : ℝ) + 1) := by
      have := (div_lt_iff₀ hlog2_pos).mp hk_lt; linarith
    have h2 : Real.exp (Real.log (r / R)) ≤ Real.exp (Real.log 2 * ((k : ℝ) + 1)) :=
      (Real.exp_lt_exp.mpr h1).le
    rw [Real.exp_log (div_pos hr_pos hR_pos), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow] at h2
    exact (div_le_iff₀ hR_pos).mp h2
  -- Verify `sublinearSepGraphRegion (2^j * R) N_real` shifts into `almostFlatLogRegion ρ₁ ρ₂ α N_sep`
  have hshift_in (j : ℕ) (hj : j ≤ k) :
      (∀ z ∈ sublinearSepGraphRegion ((2 : ℝ) ^ j * R) N_real,
        z + (θ₀ : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N_sep) ∧
      (∀ z ∈ sublinearSepSheetRegion ((2 : ℝ) ^ j * R) N_real,
        z + (θ₀ : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α (N_sep - 1)) := by
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2j_le_2k : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
    have h2jR_pos : 0 < (2 : ℝ) ^ j * R := by positivity
    have h2jR_lo : M_rad * ρ₁ ≤ (2 : ℝ) ^ j * R := by nlinarith [hR_lo, h2j_ge1, hR_pos]
    have h2jR_hi : (2 : ℝ) ^ j * R ≤ r := (mul_le_mul_of_nonneg_right h2j_le_2k hR_pos.le).trans h2k_le
    have hlog_lo : Real.log ρ₁ + (N_real + 2) ≤ Real.log ((2 : ℝ) ^ j * R) := by
      have h1 := Real.log_le_log (by positivity) h2jR_lo
      rw [Real.log_mul hM_rad_pos.ne' hρ₁.ne', Real.log_exp] at h1
      linarith
    have hlog_hi : Real.log ((2 : ℝ) ^ j * R) + (N_real + 2) ≤ Real.log ρ₂ := by
      have h1 := Real.log_le_log (by positivity)
        ((mul_le_mul_of_nonneg_left h2jR_hi hM_rad_pos.le).trans hr_hi)
      rw [Real.log_mul hM_rad_pos.ne' h2jR_pos.ne', Real.log_exp] at h1
      linarith
    have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    constructor
    · intro z hz
      have hre_abs := abs_lt.mp hz.1
      have him_abs := abs_lt.mp hz.2
      have hre_lo : Real.log ρ₁ < z.re := by linarith
      have hre_hi : z.re < Real.log ρ₂ := by linarith
      have him_lo : α < (z + (θ₀ : ℂ) * I).im := by
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, θ₀, hN_half]
        push_cast; nlinarith [him_abs.1, hm_ge, Real.pi_pos, hpi_gt1]
      have him_hi : (z + (θ₀ : ℂ) * I).im < α + 2 * Real.pi * (N_sep : ℝ) := by
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, θ₀, hN_half]
        have hN_cast : (N_sep : ℝ) = 2 * (m : ℝ) + 4 := by dsimp [N_sep]; push_cast; ring
        rw [hN_cast]; push_cast; nlinarith [him_abs.2, hm_ge, Real.pi_pos, hpi_gt1]
      refine ⟨by simpa using hre_lo, by simpa using hre_hi, him_lo, him_hi⟩
    · intro z hz
      have hre_abs := abs_lt.mp hz.1
      have him_abs := abs_lt.mp hz.2
      have hre_lo : Real.log ρ₁ < z.re := by linarith
      have hre_hi : z.re < Real.log ρ₂ := by linarith
      have him_lo : α < (z + (θ₀ : ℂ) * I).im := by
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, θ₀, hN_half]
        push_cast; nlinarith [him_abs.1, hm_ge, Real.pi_pos, hpi_gt1]
      have him_hi : (z + (θ₀ : ℂ) * I).im < α + 2 * Real.pi * ((N_sep - 1 : ℕ) : ℝ) := by
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, θ₀, hN_half]
        have hN_cast : ((N_sep - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 := by
          have : N_sep - 1 = 2 * m + 3 := by omega
          rw [this]; push_cast; ring
        rw [hN_cast]; push_cast; nlinarith [him_abs.2, hm_ge, Real.pi_pos, hpi_gt1]
      refine ⟨by simpa using hre_lo, by simpa using hre_hi, him_lo, him_hi⟩
  -- Build shifted `SublinearSepMinimalGraph` on each dyadic scale `j ≤ k`
  have hsub_base := hmg.sublinearSep hε0.le hεhalf
  have hhyp : ∀ j : ℕ, j ≤ k →
      SublinearSepMinimalGraph u_sh (sublinearSepGraphRegion ((2 : ℝ) ^ j * R) N_real) ∧
        ∀ z ∈ sublinearSepSheetRegion ((2 : ℝ) ^ j * R) N_real, 0 < sublinearSepSeparation u_sh z := by
    intro j hj
    refine ⟨⟨?_, ?_, ?_⟩, fun z hz => by rw [hshift_sep]; exact hpos _ ((hshift_in j hj).2 z hz)⟩
    · intro z hz
      exact (hsub_base.smooth _ ((hshift_in j hj).1 z hz)).comp z (contDiffAt_id.add contDiffAt_const)
    · intro z hz
      -- Horizontal rotation by `-θ₀` is an orthogonal linear equivalence preserving `coordinateMeanCurvature = 0`!
      let Rot : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun v => ![Real.cos θ₀ * v 0 + Real.sin θ₀ * v 1,
                              -Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1, v 2]
          invFun := fun v => ![Real.cos θ₀ * v 0 - Real.sin θ₀ * v 1,
                               Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1, v 2]
          left_inv := fun v => by
            ext idx; fin_cases idx
            · simp; linear_combination v 0 * Real.cos_sq_add_sin_sq θ₀
            · simp; linear_combination v 1 * Real.cos_sq_add_sin_sq θ₀
            · simp
          right_inv := fun v => by
            ext idx; fin_cases idx
            · simp; linear_combination v 0 * Real.cos_sq_add_sin_sq θ₀
            · simp; linear_combination v 1 * Real.cos_sq_add_sin_sq θ₀
            · simp
          map_add' := fun x y => by ext idx; fin_cases idx <;> (simp; try ring)
          map_smul' := fun c x => by ext idx; fin_cases idx <;> (simp; try ring)
          continuous_toFun := by
            apply continuous_pi; intro idx; fin_cases idx
            · exact ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)))
            · exact ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)))
            · exact continuous_apply 2
          continuous_invFun := by
            apply continuous_pi; intro idx; fin_cases idx
            · exact ((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1)))
            · exact ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)))
            · exact continuous_apply 2 }
      have hRot_orth : ∀ x y : Fin 3 → ℝ, Rot x ⬝ᵥ Rot y = (1 : ℝ) * (x ⬝ᵥ y) := fun x y => by
        rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        dsimp [Rot]
        linear_combination (x 0 * y 0 + x 1 * y 1) * Real.cos_sq_add_sin_sq θ₀
      have hcomp : logarithmicGraph u_sh = (fun w => Rot (logarithmicGraph u (w + (θ₀ : ℂ) * I))) := by
        funext w; ext idx
        have hexp : Complex.exp (w + (θ₀ : ℂ) * I) = Complex.exp w * (Real.cos θ₀ + Real.sin θ₀ * I) := by
          rw [Complex.exp_add, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        fin_cases idx
        · dsimp [Rot, logarithmicGraph, u_sh]
          rw [hexp]
          simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            add_zero, sub_zero, zero_add]
          linear_combination -(Complex.exp w).re * Real.cos_sq_add_sin_sq θ₀
        · dsimp [Rot, logarithmicGraph, u_sh]
          rw [hexp]
          simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            add_zero, sub_zero, zero_add]
          linear_combination -(Complex.exp w).im * Real.cos_sq_add_sin_sq θ₀
        · rfl
      rw [hcomp]
      have hmin_rot : coordinateMeanCurvature (Rot ∘ logarithmicGraph u) (z + (θ₀ : ℂ) * I) = 0 :=
        coordinate_minimal_linear_similarity Rot hRot_orth (hsub_base.minimal _ ((hshift_in j hj).1 z hz))
      have hsm1 : ContDiffAt ℝ 2 (Rot ∘ logarithmicGraph u) (z + (θ₀ : ℂ) * I) :=
        Rot.contDiff.contDiffAt.comp _
          ((logarithmicGraph_contDiffAt (hsub_base.smooth _ ((hshift_in j hj).1 z hz))).of_le (by norm_num))
      have hsm2 : ContDiffAt ℝ 2 (fun w : ℂ => w + (θ₀ : ℂ) * I) z :=
        (contDiffAt_id (n := 2)).add contDiffAt_const
      simpa only [Function.comp_def] using
        minimal_surface_reparametrization (f := fun w : ℂ => w + (θ₀ : ℂ) * I) hsm1 hsm2 hmin_rot
    · intro z hz
      have hu_d := (hsub_base.smooth _ ((hshift_in j hj).1 z hz)).differentiableAt (by simp)
      have hadd : HasFDerivAt (fun w : ℂ => w + (θ₀ : ℂ) * I) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).add_const ((θ₀ : ℂ) * I)
      have hfd : fderiv ℝ u_sh z = fderiv ℝ u (z + (θ₀ : ℂ) * I) := by
        have h1 := (hu_d.hasFDerivAt.comp z hadd).fderiv
        simpa [u_sh, Function.comp_def] using h1
      rw [hfd]
      simpa using hsub_base.gradient _ ((hshift_in j hj).1 z hz)
  have hres := hgrowth R u_sh k hR_pos hhyp
    ((Real.log r : ℂ) + ((θ - θ₀ : ℝ) : ℂ) * I)
    (by simp; exact Real.log_le_log (by positivity) h2k_le)
    (by simp; exact Real.log_le_log hr_pos hr_le_2k1)
    (by simp; linarith [hθ.1])
    (by simp; linarith [hθ.2])
    (Real.log R : ℂ) (by simp) (by simp) (by simp; positivity)
  rw [hshift_sep, hshift_sep] at hres
  have harg1 : (Real.log r : ℂ) + ((θ - θ₀ : ℝ) : ℂ) * I + (θ₀ : ℂ) * I =
      (Real.log r : ℂ) + (θ : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [harg1] at hres
  have hpow_le : (2 : ℝ) ^ (((k : ℝ) + 2) * (1 / 2 : ℝ)) ≤ 4 * Real.sqrt (r / R) := by
    have h1 : ((k : ℝ) + 2) * (1 / 2 : ℝ) = (k : ℝ) / 2 + 1 := by ring
    rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2 : (2 : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ k) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [h2]
    have h3 : Real.sqrt ((2 : ℝ) ^ k) ≤ Real.sqrt (r / R) :=
      Real.sqrt_le_sqrt ((le_div_iff₀ hR_pos).mpr h2k_le)
    linarith [Real.sqrt_nonneg (r / R)]
  have hsep_nn : 0 ≤ sublinearSepSeparation u ((Real.log R : ℂ) + (θ₀ : ℂ) * I) := by
    have h0 := (hhyp 0 (Nat.zero_le k)).2 (Real.log R : ℂ)
      ⟨by simp; linarith, by simp; nlinarith [hN_gt10, Real.pi_pos]⟩
    rw [hshift_sep] at h0; exact h0.le
  have hfin := hres.trans (mul_le_mul_of_nonneg_right hpow_le hsep_nn)
  simpa only [θ₀, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using hfin

end TwoAxisHelicoid.Paper
