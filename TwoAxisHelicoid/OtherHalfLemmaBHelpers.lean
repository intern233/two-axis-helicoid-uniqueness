import TwoAxisHelicoid.OtherHalfLemmaBGrid
import TwoAxisHelicoid.TubeTrappedHandoff
import TwoAxisHelicoid.TubeTrappedTrap
import TwoAxisHelicoid.TubeLiftContinuation

/-!
# Lemma B Step 4: R1 Chain Ordering (`f6_walls_pinch_free_chain`)

Proves `otherHalf_lemmaB_r1_chain_order` and `otherHalf_lemmaB_r1_iter` on top of
`TwoAxisHelicoid.OtherHalfLemmaBGrid`: along any valid prefix of length `N ≥ K_turn`, consecutive turns
`f j` and `f (j + K_turn)` stay strictly ordered over `closedBall (z_grid j) (rG / 32)` by
`f6_walls_pinch_free_chain` (`TubeTrappedHandoff`) and `lift_eqOn_of_isPreconnected`
(`TubeLiftContinuation`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Private helper lemmas for the R1 chain inputs -/

private lemma otherHalf_lemmaB_r1_walls
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    (hKN : otherHalfLemmaBKTurn ρstar ≤ N) :
    let K_turn := otherHalfLemmaBKTurn ρstar
    let rG := otherHalfLemmaBRg ρstar
    let z_grid := otherHalfLemmaBZGrid ρstar φ₁ dir
    let u₁ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f (j + K_turn) z) 2
      else regularLocusCartesian Q (f j z) 2
    let u₃ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f j z) 2
      else regularLocusCartesian Q (f (j + K_turn) z) 2
    ∀ j ≤ N - K_turn, TrappedWalls Y (ball (z_grid j) rG) (u₁ j) (u₃ j) (1 / 1600) := by
  intro K_turn rG z_grid u₁ u₃ j hj
  have hjN : j ≤ N := by omega
  have hjKN : j + K_turn ≤ N := by omega
  have hz_turn : z_grid (j + K_turn) = z_grid j := otherHalfLemmaBZGrid_turn ctx.hdir ρstar φ₁ j
  have hU_eq : ball (z_grid (j + K_turn)) rG = ball (z_grid j) rG := by rw [hz_turn]
  have hf1 := (hPref.2.1 j hjN).2
  have hf2 := (hPref.2.1 (j + K_turn) hjKN).2
  let F_cart : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have hf_in_ball : ∀ k ≤ N, ∀ z ∈ ball (z_grid k) rG,
      (f k z).1 ∈ ball (0:ℂ) 1 ∧
      F_cart (f k z).1 = wallGraphPoint (fun w => regularLocusCartesian Q (f k w) 2) z := by
    intro k hk z hz
    have hpr := ((hPref.2.1 k hk).2.2 z hz).1
    have hz_b : (f k z).1 ∈ ball (0:ℂ) 1 := by rw [← ctx.hReg]; exact (f k z).2
    have hht : F_cart (f k z).1 2 =
        regularLocusCartesian Q (f k (spatialGraphProjection 0 1 (F_cart (f k z).1))) 2 := by
      change regularLocusCartesian Q (f k z) 2 =
        regularLocusCartesian Q (f k (spatialGraphProjection 0 1 (regularLocusCartesian Q (f k z)))) 2
      rw [hpr]
    refine ⟨hz_b, (eq_wallGraphPoint_of_height hht).trans (by rw [hpr])⟩
  have hcont_j : ContinuousOn (fun w => regularLocusCartesian Q (f j w) 2) (ball (z_grid j) rG) :=
    fun z hz =>
      ((continuous_apply (2 : Fin 3)).continuousAt.comp (hf1.2 z hz).2.2.1.continuousAt).continuousWithinAt
  have hcont_jK : ContinuousOn (fun w => regularLocusCartesian Q (f (j + K_turn) w) 2) (ball (z_grid j) rG) :=
    fun z hz =>
      ((continuous_apply (2 : Fin 3)).continuousAt.comp
        (hf2.2 z (hU_eq.symm ▸ hz)).2.2.1.continuousAt).continuousWithinAt
  have hlip_j : ∀ x ρ, closedBall x ρ ⊆ ball (z_grid j) rG → ∀ z ∈ closedBall x ρ,
      |regularLocusCartesian Q (f j z) 2 - regularLocusCartesian Q (f j x) 2| ≤
        (1 / 1600 : ℝ) * ‖z - x‖ := fun x ρ hcb z hz =>
    (hf1.2 x (hcb (mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hz))))).2.2.2.2.2 x ρ hcb z hz
  have hlip_jK : ∀ x ρ, closedBall x ρ ⊆ ball (z_grid j) rG → ∀ z ∈ closedBall x ρ,
      |regularLocusCartesian Q (f (j + K_turn) z) 2 - regularLocusCartesian Q (f (j + K_turn) x) 2| ≤
        (1 / 1600 : ℝ) * ‖z - x‖ := fun x ρ hcb z hz =>
    (hf2.2 x (hU_eq.symm ▸ hcb (mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hz))))).2.2.2.2.2
      x ρ (hU_eq.symm ▸ hcb) z hz
  refine TrappedWalls.of_disk_walls (F := F_cart) ctx.continuousY ctx.regular ctx.minimal isOpen_ball ?_ ?_ le_rfl ?_ ?_ ?_ ?_
  · dsimp only [u₁]; split_ifs; exact hcont_jK; exact hcont_j
  · dsimp only [u₃]; split_ifs; exact hcont_j; exact hcont_jK
  · intro x ρ hcb z hz
    dsimp only [u₁, u₃]; split_ifs
    · exact ⟨hlip_jK x ρ hcb z hz, hlip_j x ρ hcb z hz⟩
    · exact ⟨hlip_j x ρ hcb z hz, hlip_jK x ρ hcb z hz⟩
  · intro z hz
    dsimp only [u₁]; split_ifs
    · obtain ⟨hb, heq⟩ := hf_in_ball (j + K_turn) hjKN z (hU_eq.symm ▸ hz)
      exact ⟨(f (j + K_turn) z).1, hb, heq⟩
    · obtain ⟨hb, heq⟩ := hf_in_ball j hjN z hz
      exact ⟨(f j z).1, hb, heq⟩
  · intro z hz
    dsimp only [u₃]; split_ifs
    · obtain ⟨hb, heq⟩ := hf_in_ball j hjN z hz
      exact ⟨(f j z).1, hb, heq⟩
    · obtain ⟨hb, heq⟩ := hf_in_ball (j + K_turn) hjKN z (hU_eq.symm ▸ hz)
      exact ⟨(f (j + K_turn) z).1, hb, heq⟩
  · intro qm a ha heq
    exact ctx.avoidY a ha qm (by
      have := congrArg coordinateToEuclidean heq
      simpa only [F_cart, surfaceEuclidean_toCartesian] using this)

private lemma otherHalf_lemmaB_r1_scale
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    (hKN : otherHalfLemmaBKTurn ρstar ≤ N) :
    let K_turn := otherHalfLemmaBKTurn ρstar
    let rG := otherHalfLemmaBRg ρstar
    let z_grid := otherHalfLemmaBZGrid ρstar φ₁ dir
    let u₁ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f (j + K_turn) z) 2
      else regularLocusCartesian Q (f j z) 2
    let u₃ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f j z) 2
      else regularLocusCartesian Q (f (j + K_turn) z) 2
    ∀ j ≤ N - K_turn,
      TrappedScale Y (ball (z_grid j) rG) (u₁ j) (u₃ j) (closedBall (z_grid j) (rG / 32)) (fun _ => rG / 16) := by
  intro K_turn rG z_grid u₁ u₃ j hj
  have hrG_pos : 0 < rG := otherHalfLemmaBRg_pos ctx.hρ_pos
  have hjN : j ≤ N := by omega
  have hjKN : j + K_turn ≤ N := by omega
  have hz_turn : z_grid (j + K_turn) = z_grid j := otherHalfLemmaBZGrid_turn ctx.hdir ρstar φ₁ j
  have hU_eq : ball (z_grid (j + K_turn)) rG = ball (z_grid j) rG := by rw [hz_turn]
  refine ⟨continuousOn_const, fun _ _ => div_pos hrG_pos (by norm_num), fun y hy => ?_, fun y hy => ?_,
    fun y _ => ctx.properY _ (euclidean_closedBall_isCompact _ _)⟩
  · intro w hw
    have h1 : dist y (z_grid j) ≤ rG / 32 := mem_closedBall.mp hy
    have h2 : dist w y ≤ 8 * (rG / 16) := mem_closedBall.mp hw
    have h3 := dist_triangle w y (z_grid j)
    rw [mem_ball]; linarith
  · have hyU : y ∈ ball (z_grid j) rG := by rw [mem_ball]; linarith [mem_closedBall.mp hy]
    have hp1 := ((hPref.2.1 j hjN).2.2 y hyU).1
    have hp2 := ((hPref.2.1 (j + K_turn) hjKN).2.2 y (hU_eq.symm ▸ hyU)).1
    have hgap := otherHalf_lemmaB_vertical_gap_le ctx.hH_pos.le ctx.hV_unit ctx.hV_tilt
      (ctx.hSlab (f j y).1 (ctx.hReg ▸ (f j y).2))
      (ctx.hSlab (f (j + K_turn) y).1 (ctx.hReg ▸ (f (j + K_turn) y).2))
      (hp1.trans hp2.symm)
    have hH_rG : 4 * H ≤ (rG / 16) / 100 := by
      have h1 : otherHalfLemmaBHMax ρstar = rG / 10000 := rfl
      linarith [ctx.hH_le]
    dsimp only [u₁, u₃]
    split_ifs
    · exact hgap.trans hH_rG
    · rw [abs_sub_comm]; exact hgap.trans hH_rG

private lemma otherHalf_lemmaB_r1_base
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    (hKN : otherHalfLemmaBKTurn ρstar ≤ N) :
    let K_turn := otherHalfLemmaBKTurn ρstar
    let rG := otherHalfLemmaBRg ρstar
    let z_grid := otherHalfLemmaBZGrid ρstar φ₁ dir
    let u₁ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f (j + K_turn) z) 2
      else regularLocusCartesian Q (f j z) 2
    let u₃ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f j z) 2
      else regularLocusCartesian Q (f (j + K_turn) z) 2
    u₁ 0 (z_grid 0) < u₃ 0 (z_grid 0) ∧
      TrappedPresence Y (ball (z_grid 0) rG) (u₁ 0) (u₃ 0) (z_grid 0) (rG / 16) := by
  intro K_turn rG z_grid u₁ u₃
  let φ_grid := otherHalfLemmaBPhiGrid ρstar φ₁ dir
  have hrG_pos : 0 < rG := otherHalfLemmaBRg_pos ctx.hρ_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hρ_in_Icc : ρstar ∈ Icc r_in r_out :=
    ⟨by linarith [ctx.hr_in, ctx.hρ_pos], by linarith [ctx.hr_out, ctx.hρ_pos]⟩
  have hφ0_eq : φ_grid 0 = φ₁ + dir * Real.pi := by simp [φ_grid, otherHalfLemmaBPhiGrid]
  have hφK_eq : φ_grid K_turn = φ_grid 0 + dir * (2 * Real.pi) := by
    have h1 := otherHalfLemmaBPhiGrid_turn ρstar φ₁ dir 0
    rw [zero_add] at h1
    exact h1
  have hφ0_in : φ_grid 0 ∈ Ioo φ_a φ_b := by
    rw [hφ0_eq]
    rcases ctx.hdir with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [ctx.hφ₁_in.1, ctx.hφ₁_in.2]
  have hφK_in : φ_grid K_turn ∈ Ioo φ_a φ_b := by
    rw [hφK_eq, hφ0_eq]
    rcases ctx.hdir with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [ctx.hφ₁_in.1, ctx.hφ₁_in.2]
  have h0_band := ctx.hS.coord_subset k₁ ((hPref.2.1 0 (Nat.zero_le N)).1.2.1 hφ0_in).1
  have hK_band := ctx.hS.coord_subset k₁ ((hPref.2.1 K_turn hKN).1.2.1 hφK_in).1
  have hf0_eq : f 0 (z_grid 0) = p 0 := (hPref.2.1 0 (Nat.zero_le N)).2.1
  have hfK_eq : f K_turn (z_grid 0) = p K_turn := by
    have h0 : z_grid 0 = z_grid K_turn := by
      have h1 := otherHalfLemmaBZGrid_turn ctx.hdir ρstar φ₁ 0
      rw [zero_add] at h1
      exact h1.symm
    rw [h0]; exact (hPref.2.1 K_turn hKN).2.1
  have hmid_val : ∃ φ_sep ∈ Icc φ_a (φ_b + 2 * Real.pi),
      spatialGraphProjection 0 1 (otherHalfBandMap (ρstar, φ_sep, u (ρstar, φ_sep))) = z_grid 0 ∧
      u₁ 0 (z_grid 0) < u (ρstar, φ_sep) ∧ u (ρstar, φ_sep) < u₃ 0 (z_grid 0) := by
    rcases ctx.hdir with h1 | h1
    · refine ⟨(φ₁ + dir * Real.pi) + 2 * Real.pi,
          ⟨by linarith [hφ0_in.1, hφ0_eq, hpi_pos], by linarith [hφ0_in.2, hφ0_eq]⟩, ?_, ?_, ?_⟩
      · rw [spatialGraphProjection_otherHalfBandMap]
        dsimp [z_grid, otherHalfLemmaBZGrid, otherHalfLemmaBZArc, otherHalfLemmaBPhiGrid]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · dsimp only [u₁]; split_ifs
        rw [zero_add, hfK_eq]
        have hlt : (Q (p K_turn) : 𝔼) 2 < u (ρstar, φ_grid K_turn) := hK_band.2.2.2
        have heq : φ_grid K_turn = (φ₁ + dir * Real.pi) + 2 * Real.pi := by
          rw [hφK_eq, hφ0_eq, h1]; ring
        rwa [heq] at hlt
      · dsimp only [u₃]; split_ifs
        rw [hf0_eq]
        have hlt : u (ρstar, φ_grid 0 + 2 * Real.pi) < (Q (p 0) : 𝔼) 2 := h0_band.2.2.1
        rwa [hφ0_eq] at hlt
    · refine ⟨φ₁ + dir * Real.pi,
          ⟨by linarith [hφ0_in.1, hφ0_eq], by linarith [hφ0_in.2, hφ0_eq, hpi_pos]⟩, ?_, ?_, ?_⟩
      · rw [spatialGraphProjection_otherHalfBandMap]
        dsimp [z_grid, otherHalfLemmaBZGrid, otherHalfLemmaBZArc, otherHalfLemmaBPhiGrid]; simp
      · dsimp only [u₁]; split_ifs with hc
        · linarith
        · rw [hf0_eq]
          have hlt : (Q (p 0) : 𝔼) 2 < u (ρstar, φ_grid 0) := h0_band.2.2.2
          rwa [hφ0_eq] at hlt
      · dsimp only [u₃]; split_ifs with hc
        · linarith
        · rw [zero_add, hfK_eq]
          have hlt : u (ρstar, φ_grid K_turn + 2 * Real.pi) < (Q (p K_turn) : 𝔼) 2 := hK_band.2.2.1
          have heq : φ_grid K_turn + 2 * Real.pi = φ₁ + dir * Real.pi := by
            rw [hφK_eq, hφ0_eq, h1]; ring
          rwa [heq] at hlt
  obtain ⟨φ_sep, hφ_sep_mem, hsep_proj, hlo_sep, hhi_sep⟩ := hmid_val
  obtain ⟨qm, hqm⟩ := ctx.hU_on_Y (ρstar, φ_sep) ⟨hρ_in_Icc, hφ_sep_mem⟩
  refine ⟨hlo_sep.trans hhi_sep, qm, ?_, ?_⟩
  · refine ⟨by rw [hqm, hsep_proj]; exact mem_ball_self hrG_pos, ?_, ?_⟩
    · rw [hqm, hsep_proj]; exact hlo_sep
    · rw [hqm, hsep_proj]; exact hhi_sep
  · have hdiff : Y qm - wallMidpoint (u₁ 0) (u₃ 0) (z_grid 0) =
        ![0, 0, u (ρstar, φ_sep) - (u₁ 0 (z_grid 0) + u₃ 0 (z_grid 0)) / 2] := by
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        have := congrArg Complex.re hsep_proj
        rw [hqm]; simpa [spatialGraphProjection, wallMidpoint] using sub_eq_zero.mpr this
      · simp only [Pi.sub_apply]
        have := congrArg Complex.im hsep_proj
        rw [hqm]; simpa [spatialGraphProjection, wallMidpoint] using sub_eq_zero.mpr this
      · simp [hqm, wallMidpoint, otherHalfBandMap]
    have hnorm_eq : ‖coordinateToEuclidean (Y qm - wallMidpoint (u₁ 0) (u₃ 0) (z_grid 0))‖ =
        |u (ρstar, φ_sep) - (u₁ 0 (z_grid 0) + u₃ 0 (z_grid 0)) / 2| := by
      rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm_eq]
    have hthin0 := (otherHalf_lemmaB_r1_scale ctx hPref hKN 0 (Nat.zero_le _)).thin (z_grid 0)
      (mem_closedBall_self (by positivity))
    have habs_mid : |u (ρstar, φ_sep) - (u₁ 0 (z_grid 0) + u₃ 0 (z_grid 0)) / 2| ≤
        (u₃ 0 (z_grid 0) - u₁ 0 (z_grid 0)) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_eq : |u₃ 0 (z_grid 0) - u₁ 0 (z_grid 0)| = u₃ 0 (z_grid 0) - u₁ 0 (z_grid 0) :=
      abs_of_pos (sub_pos.mpr (hlo_sep.trans hhi_sep))
    linarith

private lemma otherHalf_lemmaB_r1_handoff
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    (hKN : otherHalfLemmaBKTurn ρstar ≤ N) :
    let K_turn := otherHalfLemmaBKTurn ρstar
    let rG := otherHalfLemmaBRg ρstar
    let z_grid := otherHalfLemmaBZGrid ρstar φ₁ dir
    let u₁ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f (j + K_turn) z) 2
      else regularLocusCartesian Q (f j z) 2
    let u₃ : ℕ → ℂ → ℝ := fun j z =>
      if dir = 1 then regularLocusCartesian Q (f j z) 2
      else regularLocusCartesian Q (f (j + K_turn) z) 2
    ∀ j < N - K_turn,
      z_grid (j + 1) ∈ closedBall (z_grid j) (rG / 32) ∧
      z_grid (j + 1) ∈ closedBall (z_grid (j + 1)) (rG / 32) ∧
      rG / 16 ≤ rG / 4 ∧ rG / 16 ≤ 2 * (rG / 16) ∧
      ∀ z ∈ ball (z_grid (j + 1)) (rG / 4),
        z ∈ ball (z_grid (j + 1)) rG ∧ u₁ j z = u₁ (j + 1) z ∧ u₃ j z = u₃ (j + 1) z := by
  intro K_turn rG z_grid u₁ u₃ j hj
  let Δφ := otherHalfLemmaBDPhi ρstar
  let φ_grid := otherHalfLemmaBPhiGrid ρstar φ₁ dir
  have hrG_pos : 0 < rG := otherHalfLemmaBRg_pos ctx.hρ_pos
  have hΔφ_pos : 0 < Δφ := otherHalfLemmaBDPhi_pos
  have hjN : j < N := by omega
  have hjKN : j + K_turn < N := by omega
  have hdist_k : ∀ k : ℕ, dist (z_grid (k + 1)) (z_grid k) ≤ rG / 32 := fun k => by
    rw [dist_eq_norm]
    have hrew : φ_grid (k + 1) = φ_grid k + dir * Δφ := by
      dsimp [φ_grid, otherHalfLemmaBPhiGrid, Δφ]; push_cast; ring
    change ‖otherHalfLemmaBZArc ρstar (φ_grid (k + 1)) - otherHalfLemmaBZArc ρstar (φ_grid k)‖ ≤ _
    rw [hrew]
    exact otherHalfLemmaBZArc_step_dist ctx.hρ_pos (φ_grid k) (dir * Δφ) (by
      rw [abs_mul, abs_of_pos hΔφ_pos]; rcases ctx.hdir with h1 | h1 <;> rw [h1] <;> simp [Δφ])
  refine ⟨mem_closedBall.mpr (hdist_k j), mem_closedBall_self (by positivity),
    by linarith, by linarith, fun z hz => ?_⟩
  have hball_sub_j1 : ball (z_grid (j + 1)) (rG / 4) ⊆ ball (z_grid (j + 1)) rG :=
    ball_subset_ball (by linarith)
  have hagree_fn : ∀ k < N, ∀ w ∈ ball (z_grid (k + 1)) (rG / 4), f k w = f (k + 1) w := by
    intro k hk w hw
    have hsubk : ball (z_grid (k + 1)) (rG / 4) ⊆ ball (z_grid k) rG := fun x hx => by
      rw [mem_ball] at hx ⊢; linarith [dist_triangle x (z_grid (k + 1)) (z_grid k), hdist_k k]
    have hsubk1 : ball (z_grid (k + 1)) (rG / 4) ⊆ ball (z_grid (k + 1)) rG :=
      ball_subset_ball (by linarith)
    have hfk := (hPref.2.1 k hk.le).2
    have hfk1 := (hPref.2.1 (k + 1) hk).2
    exact lift_eqOn_of_isPreconnected
      (π := fun y : barrierRegularLocus Q => spatialGraphProjection 0 1 (regularLocusCartesian Q y))
      (convex_ball (z_grid (k + 1)) (rG / 4)).isPreconnected
      (fun x hx => (hfk.2 x (hsubk hx)).2.1.continuousWithinAt)
      (fun x hx => (hfk1.2 x (hsubk1 hx)).2.1.continuousWithinAt)
      (fun x hx => (hfk.2 x (hsubk hx)).1.trans (hfk1.2 x (hsubk1 hx)).1.symm)
      (fun x hx => (hfk.2 x (hsubk hx)).2.2.2.2.1)
      (mem_ball_self (by positivity))
      ((hPref.2.2.1 k hk).symm.trans hfk1.1.symm) hw
  have heq_j : f j z = f (j + 1) z := hagree_fn j hjN z hz
  have heq_jK : f (j + K_turn) z = f (j + 1 + K_turn) z := by
    have hzt : z_grid (j + 1 + K_turn) = z_grid (j + 1) :=
      otherHalfLemmaBZGrid_turn ctx.hdir ρstar φ₁ (j + 1)
    have h1 : f (j + K_turn) z = f (j + K_turn + 1) z :=
      hagree_fn (j + K_turn) hjKN z
        (by rwa [show j + K_turn + 1 = j + 1 + K_turn by omega, hzt])
    rwa [show j + K_turn + 1 = j + 1 + K_turn by omega] at h1
  refine ⟨hball_sub_j1 hz, ?_, ?_⟩
  · dsimp only [u₁]; split_ifs <;> [rw [heq_jK]; rw [heq_j]]
  · dsimp only [u₃]; split_ifs <;> [rw [heq_j]; rw [heq_jK]]

/-! ### 2. Main Step-4 R1 chain ordering theorems -/

/-- **Step 4 (R1 chain ordering):** along any valid prefix of length `N ≥ K_turn`, consecutive
turns `f j` and `f (j + K_turn)` stay strictly ordered on `closedBall (z_grid j) (rG / 32)`. -/
theorem otherHalf_lemmaB_r1_chain_order
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    (hKN : otherHalfLemmaBKTurn ρstar ≤ N) :
    ∀ j ≤ N - otherHalfLemmaBKTurn ρstar,
      ∀ y ∈ closedBall (otherHalfLemmaBZGrid ρstar φ₁ dir j) (otherHalfLemmaBRg ρstar / 32),
        (dir = 1 →
          regularLocusCartesian Q (f (j + otherHalfLemmaBKTurn ρstar) y) 2 <
            regularLocusCartesian Q (f j y) 2) ∧
        (dir = -1 →
          regularLocusCartesian Q (f j y) 2 <
            regularLocusCartesian Q (f (j + otherHalfLemmaBKTurn ρstar) y) 2) := by
  let K_turn := otherHalfLemmaBKTurn ρstar
  let rG := otherHalfLemmaBRg ρstar
  let z_grid := otherHalfLemmaBZGrid ρstar φ₁ dir
  have hrG_pos : 0 < rG := otherHalfLemmaBRg_pos ctx.hρ_pos
  have hbase := otherHalf_lemmaB_r1_base ctx hPref hKN
  have hchain := f6_walls_pinch_free_chain
    (otherHalf_lemmaB_r1_walls ctx hPref hKN)
    (otherHalf_lemmaB_r1_scale ctx hPref hKN)
    (fun j _ => (convex_closedBall (z_grid j) (rG / 32)).isPreconnected)
    (mem_closedBall_self (by positivity)) hbase.1 hbase.2
    (fun j => z_grid (j + 1)) (fun _ => rG / 4)
    (otherHalf_lemmaB_r1_handoff ctx hPref hKN)
  intro j hj y hy
  have hord := (hchain j hj y hy).1
  constructor
  · intro h1; split_ifs at hord; exact hord
  · intro h1; split_ifs at hord with hc; linarith; exact hord

/-- Iterated R1 ordering over `k_step ≥ 1` full turns at any fractional angle `φ_grid j + dir * s`. -/
theorem otherHalf_lemmaB_r1_iter
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    {j k_step : ℕ} {s : ℝ} (hs : s ∈ Icc (0:ℝ) (otherHalfLemmaBDPhi ρstar))
    (hbound : j + k_step * otherHalfLemmaBKTurn ρstar ≤ N) (hk1 : 1 ≤ k_step) :
    let z_s := otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir j + dir * s)
    (dir = 1 → (Q (f (j + k_step * otherHalfLemmaBKTurn ρstar) z_s) : 𝔼) 2 < (Q (f j z_s) : 𝔼) 2) ∧
    (dir = -1 → (Q (f j z_s) : 𝔼) 2 < (Q (f (j + k_step * otherHalfLemmaBKTurn ρstar) z_s) : 𝔼) 2) := by
  intro z_s
  set K_turn := otherHalfLemmaBKTurn ρstar
  have hKN : K_turn ≤ N := by
    have : K_turn ≤ k_step * K_turn := Nat.le_mul_of_pos_left K_turn (by omega)
    omega
  have hz_in_V : ∀ i : ℕ,
      otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir (j + i * K_turn) + dir * s) ∈
        closedBall (otherHalfLemmaBZGrid ρstar φ₁ dir (j + i * K_turn)) (otherHalfLemmaBRg ρstar / 32) := by
    intro i; rw [mem_closedBall, dist_eq_norm]
    exact otherHalfLemmaBZArc_step_dist ctx.hρ_pos _ (dir * s) (by
      rw [abs_mul, abs_of_nonneg hs.1]
      rcases ctx.hdir with h1 | h1 <;> rw [h1] <;> simp [hs.2])
  have hz_per : ∀ i : ℕ,
      otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir (j + i * K_turn) + dir * s) = z_s := by
    intro i
    induction i with
    | zero => simp [z_s]
    | succ t iht =>
      have h1 : j + (t + 1) * K_turn = (j + t * K_turn) + K_turn := by ring
      rw [h1, otherHalfLemmaBPhiGrid_turn]
      have hadd : otherHalfLemmaBZArc ρstar
          (otherHalfLemmaBPhiGrid ρstar φ₁ dir (j + t * K_turn) + dir * (2 * Real.pi) + dir * s) =
          otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir (j + t * K_turn) + dir * s) := by
        unfold otherHalfLemmaBZArc; congr 1
        have hrew : ((otherHalfLemmaBPhiGrid ρstar φ₁ dir (j + t * K_turn) + dir * (2 * Real.pi) + dir * s : ℝ) : ℂ) * I =
            ((otherHalfLemmaBPhiGrid ρstar φ₁ dir (j + t * K_turn) + dir * s : ℝ) : ℂ) * I +
              (dir : ℂ) * ((2 * Real.pi : ℂ) * I) := by push_cast; ring
        rw [hrew, Complex.exp_add]
        rcases ctx.hdir with h1' | h1' <;> rw [h1']
        · simp [Complex.exp_two_pi_mul_I]
        · have : (((-1 : ℝ) : ℂ) * ((2 * ↑Real.pi : ℂ) * I)) = -((2 * Real.pi : ℂ) * I) := by push_cast; ring
          rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      rw [hadd, iht]
  have hind : ∀ t : ℕ, 1 ≤ t → j + t * K_turn ≤ N →
      (dir = 1 → (Q (f (j + t * K_turn) z_s) : 𝔼) 2 < (Q (f j z_s) : 𝔼) 2) ∧
      (dir = -1 → (Q (f j z_s) : 𝔼) 2 < (Q (f (j + t * K_turn) z_s) : 𝔼) 2) := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t' iht =>
      intro _ hbd
      have hstep_idx : j + t' * K_turn ≤ N - K_turn := by
        have : j + (t' + 1) * K_turn = (j + t' * K_turn) + K_turn := by ring
        omega
      have hR1 := otherHalf_lemmaB_r1_chain_order ctx hPref hKN (j + t' * K_turn) hstep_idx z_s
        (by rw [← hz_per t']; exact hz_in_V t')
      have hrew : j + (t' + 1) * K_turn = (j + t' * K_turn) + K_turn := by ring
      rw [hrew]
      by_cases ht0 : t' = 0
      · subst ht0
        rw [zero_mul, add_zero] at hR1 ⊢
        exact ⟨fun h1 => hR1.1 h1, fun h1 => hR1.2 h1⟩
      · have hprev := iht (by omega) (by omega)
        exact ⟨fun h1 => (hR1.1 h1).trans (hprev.1 h1), fun h1 => (hprev.2 h1).trans (hR1.2 h1)⟩
  exact hind k_step hk1 hbound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_lemmaB_r1_chain_order
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_r1_iter
