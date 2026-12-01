import TwoAxisHelicoid.CM1PushoffDisk
import TwoAxisHelicoid.CM1PropI016Core
import TwoAxisHelicoid.CM1SpacerIsometry

/-!
# CM I Proposition I.0.16 Spacer-Disk Assembly (P8 F6 Disk + Initial Multigraph + E-Trap + Escape)

Wires `CM1PushoffDisk`, `CM1PropI016Core`, and `CM1SpacerIsometry` into the complete P8 F6
spacer-disk package consumed by `CM1SpacerThmII021` (`cm1_spacer_thmII021_decreasing`):

1. `cm1_prop_I016_nba_and_sav_of_between_sheets`: deduces BOTH `hNBA` (nodal avoidance of the
   spanning height `cm1SpanningHeight u_g (6 * π) r_box ρ_plus`) AND `hSav_nodal` (nodal avoidance
   of the padded helical box `cm1BandClosedBoxE (r₁ / 3) (8 * r₂ / 3) (4 * π) ((2 * N₁ + 6) * π) u`)
   from the single unified between-sheets avoidance statement on `N_x = {m ∈ closure U | Y m 0 = x_P}`.
2. `cm1_prop_I016_spacer_disk_package`: given a transverse closed embedded minimal disk `U ⊆ M` in
   `ball 0 R_S`, a strictly decreasing `(N₁ + 6)`-valued `AlmostFlatMultigraph` `(Ψ_g, u_g)` in `U`
   with gradient `ε_g ≤ cm1PropI016WallGradMax ε_Γ` and `|u_g| ≤ M_u`, and between-sheets nodal
   avoidance at `x_P`, produces on the open submanifold `M_U := (⟨U, hUopen⟩ : TopologicalSpace.Opens M)`:
   * a `ctx : CM1SpacerDiskContext M_U` with `ctx.Rf = R_F`, `ctx.a_slab = (5 / 4) * x_P < r_E / 2`,
     `ctx.Y m = Y m.1`, proper over `ball 0 R_S`, and `Q(closedBall 0 1)` avoiding `U`;
   * an injective strictly decreasing `N₁`-valued `AlmostFlatMultigraph` `(Ψ_Γ, u_Γ)` on
     `barrierRegularLocus ctx.Q` over `(r₁, r₂) × (5 * π, 5 * π + 2 * π * N₁)` with gradient &
     curvature `≤ ε_Γ`, strictly sandwiched between consecutive sheets of `u_g`;
   * `CM1SpacerVerticalPresenceDec ctx u_Γ r₁ r_E (5 * π) N₁` (at `r_E = 2 * r₁`);
   * `∃ w_η ∈ almostFlatLogRegion r₁ r_E (5 * π) N₁, CM1SpacerEscape ctx r_E (Ψ_Γ w_η : ℂ)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Iterated strict decrease along `almostFlatLogRegion` -/

private lemma cm1_ug_strictAnti_steps
    {u_g : ℂ → ℝ} {r_in r_out α : ℝ} {N : ℕ} (hr_in : 0 < r_in)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α N →
      u_g (w + logarithmicGraphStep) < u_g w)
    {ρ θ : ℝ} (hρ_lo : r_in < ρ) (hρ_hi : ρ < r_out)
    (hθ_lo : α < θ) {k : ℕ} (hk : 1 ≤ k)
    (hθ_hi : θ + 2 * (k : ℝ) * Real.pi < α + 2 * Real.pi * (N : ℝ)) :
    u_g ((Real.log ρ : ℂ) + ((θ + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * I) <
      u_g ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
  have hρ_pos : 0 < ρ := hr_in.trans hρ_lo
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.cast_one, mul_one, zero_add] at hθ_hi ⊢
    let w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hw : w ∈ almostFlatLogRegion r_in r_out α N := by
      refine ⟨?_, ?_, by simp [w, hθ_lo], by simp [w]; linarith [Real.pi_pos]⟩
      · simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hr_in hρ_lo
      · simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hρ_pos hρ_hi
    have hw' : w + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by
      dsimp only [w, logarithmicGraphStep]; push_cast; ring
    have hw'_mem : w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α N := by
      rw [hw']
      refine ⟨?_, ?_, by simp; linarith [Real.pi_pos], by simp; linarith⟩
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hr_in hρ_lo
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hρ_pos hρ_hi
    have hstep := hdec w hw hw'_mem
    rwa [hw'] at hstep
  | succ m ih =>
    have hprev_hi : θ + 2 * ((m + 1 : ℕ) : ℝ) * Real.pi < α + 2 * Real.pi * (N : ℝ) := by
      have hc : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hc] at hθ_hi; nlinarith only [hθ_hi, Real.pi_pos]
    have h1 := ih (Nat.succ_pos m) hprev_hi
    let w : ℂ := (Real.log ρ : ℂ) + ((θ + 2 * ((m + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I
    have hw : w ∈ almostFlatLogRegion r_in r_out α N := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hr_in hρ_lo
      · simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hρ_pos hρ_hi
      · simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast; nlinarith only [hθ_lo, hm0, Real.pi_pos]
      · simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        exact hprev_hi
    have hw' : w + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((θ + 2 * ((m + 1 + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I := by
      dsimp only [w, logarithmicGraphStep]; push_cast; ring
    have hw'_mem : w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α N := by
      rw [hw']
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hr_in hρ_lo
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hρ_pos hρ_hi
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast; nlinarith only [hθ_lo, hm0, Real.pi_pos]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        exact hθ_hi
    have hstep := hdec w hw hw'_mem
    rw [hw'] at hstep
    exact hstep.trans h1

/-! ### 2. Unified `hNBA` + `hSav_nodal` discharge from between-sheets avoidance -/

/-- **Unified `hNBA` + `hSav_nodal` discharge**:
if no point `q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b` with
`‖Π(Y q)‖ < r_out` lies strictly between sheet `1` (`2π + arg`) and sheet `N₁ + 5`
(`2(N₁ + 5)π + arg`) of `u_g`, then BOTH:
1. `hNBA` (avoidance of `cm1SpanningHeight u_g (6 * π) r_box ρ_plus`), and
2. `hSav_nodal` (disjointness from `cm1BandClosedBoxE (r₁ / 3) (8 * r₂ / 3) (4 * π) ((2 * N₁ + 6) * π) u`)
hold automatically! -/
theorem cm1_prop_I016_nba_and_sav_of_between_sheets
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {U : Set M}
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out : ℝ} {N₁ : ℕ}
    (hN₁ : 1 ≤ N₁) (hr_in : 0 < r_in)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    {r_box x_P ρ_plus r₁ r₂ H η : ℝ}
    (hr_box : r_in < r_box) (hx_P : r_box < x_P)
    (hρ_out : ρ_plus < r_out)
    (hr₁_in : r_in < r₁ / 3) (hr₂_out : 8 * r₂ / 3 < r_out)
    (hNBA_between :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
        ‖spatialGraphProjection 0 1 (Y q)‖ < r_out →
        let ρ_q := ‖spatialGraphProjection 0 1 (Y q)‖
        let α_q := Complex.arg (spatialGraphProjection 0 1 (Y q))
        ¬ (u_g ((Real.log ρ_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) < Y q 2 ∧
           Y q 2 < u_g ((Real.log ρ_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I))) :
    let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
    let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
    let N_x := {m ∈ closure U | Y m 0 = x_P}
    let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
    (∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
      ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ρ_plus → |Y q 2| ≤ H + η →
      Y q 2 ≠ cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 (Y q))) ∧
    Disjoint (cm1BandClosedBoxE (r₁ / 3) (8 * r₂ / 3)
        (5 * Real.pi - Real.pi) (5 * Real.pi + 2 * Real.pi * (N₁ : ℝ) + Real.pi) u)
      ((coordinateToEuclidean ∘ Y) '' (connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b)) := by
  intro y_t y_b N_x u
  have hxP_pos : 0 < x_P := by linarith
  have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
  have hN15_cast : ((N₁ + 5 : ℕ) : ℝ) = (N₁ : ℝ) + 5 := by push_cast; ring
  -- Helper: any `q ∈ C_{y_t} ∪ C_{y_b}` has `Y q 0 = x_P > 0`, `x_P ≤ ‖Π(Y q)‖`, and `|arg(Π(Y q))| < π / 2`.
  have hq_props : ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
      Y q 0 = x_P ∧ x_P ≤ ‖spatialGraphProjection 0 1 (Y q)‖ ∧
      |Complex.arg (spatialGraphProjection 0 1 (Y q))| < Real.pi / 2 := by
    intro q hq
    have hq_Nx : q ∈ N_x := by
      rcases hq with h | h
      · exact connectedComponentIn_subset N_x y_t h
      · exact connectedComponentIn_subset N_x y_b h
    have hre : (spatialGraphProjection 0 1 (Y q)).re = x_P := hq_Nx.2
    have hle : x_P ≤ ‖spatialGraphProjection 0 1 (Y q)‖ := by
      rw [← hre]; exact Complex.re_le_norm _
    have hnorm_pos : 0 < ‖spatialGraphProjection 0 1 (Y q)‖ := hxP_pos.trans_le hle
    have hcos_pos : 0 < Real.cos (Complex.arg (spatialGraphProjection 0 1 (Y q))) := by
      rw [Complex.cos_arg (norm_pos_iff.mp hnorm_pos), hre]; exact div_pos hxP_pos hnorm_pos
    have harg_abs : |Complex.arg (spatialGraphProjection 0 1 (Y q))| < Real.pi / 2 := by
      have hgt := Complex.neg_pi_lt_arg (spatialGraphProjection 0 1 (Y q))
      have hle_pi := Complex.arg_le_pi (spatialGraphProjection 0 1 (Y q))
      rw [abs_lt]; constructor
      · by_contra hle'; push Not at hle'
        have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -Complex.arg (spatialGraphProjection 0 1 (Y q)))
          (by linarith) (by linarith)
        rw [Real.cos_neg] at hc; linarith
      · by_contra hge'; push Not at hge'
        have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hge' (by linarith [Real.pi_pos])
        linarith
    exact ⟨hq_Nx.2, hle, harg_abs⟩
  constructor
  · -- Part 1: `hNBA` (spanning height sits strictly between sheet `1` and sheet `N₁ + 5`).
    intro q hq hρ_le _ hEq
    obtain ⟨_, hxP_le, harg_abs⟩ := hq_props q hq
    set wq := spatialGraphProjection 0 1 (Y q)
    set ρ_q := ‖wq‖
    set α_q := Complex.arg wq
    have hρ_lo : r_in < ρ_q := by linarith
    have hρ_hi : ρ_q < r_out := lt_of_le_of_lt hρ_le hρ_out
    have hα_lo : -(Real.pi / 2) < α_q := (abs_lt.mp harg_abs).1
    have hα_hi : α_q < Real.pi / 2 := (abs_lt.mp harg_abs).2
    have hN1_real : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
    -- Compare `2π + α_q < 6π + α_q < 8π + α_q < 2(N₁ + 5)π + α_q`.
    have h_hi1 : u_g ((Real.log ρ_q : ℂ) + ((6 * Real.pi + α_q : ℝ) : ℂ) * I) <
        u_g ((Real.log ρ_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I) := by
      have h := cm1_ug_strictAnti_steps hr_in hdec hρ_lo hρ_hi (θ := 2 * Real.pi + α_q)
        (by linarith only [hα_lo, Real.pi_pos]) (k := 2) (by omega)
        (by rw [hN1_cast]; push_cast; nlinarith only [hα_hi, hN1_real, Real.pi_pos])
      convert h using 2; push_cast; ring
    have h_hi2 : u_g ((Real.log ρ_q : ℂ) + ((6 * Real.pi + 2 * Real.pi + α_q : ℝ) : ℂ) * I) <
        u_g ((Real.log ρ_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I) := by
      have h := cm1_ug_strictAnti_steps hr_in hdec hρ_lo hρ_hi (θ := 2 * Real.pi + α_q)
        (by linarith only [hα_lo, Real.pi_pos]) (k := 3) (by omega)
        (by rw [hN1_cast]; push_cast; nlinarith only [hα_hi, hN1_real, Real.pi_pos])
      convert h using 2; push_cast; ring
    have h_lo1 : u_g ((Real.log ρ_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) <
        u_g ((Real.log ρ_q : ℂ) + ((6 * Real.pi + α_q : ℝ) : ℂ) * I) := by
      have h := cm1_ug_strictAnti_steps hr_in hdec hρ_lo hρ_hi (θ := 6 * Real.pi + α_q)
        (by linarith only [hα_lo, Real.pi_pos]) (k := N₁ + 2) (by omega)
        (by rw [hN1_cast]; push_cast; nlinarith only [hα_hi, Real.pi_pos])
      convert h using 2; rw [hN15_cast]; push_cast; ring
    have h_lo2 : u_g ((Real.log ρ_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) <
        u_g ((Real.log ρ_q : ℂ) + ((6 * Real.pi + 2 * Real.pi + α_q : ℝ) : ℂ) * I) := by
      have h := cm1_ug_strictAnti_steps hr_in hdec hρ_lo hρ_hi (θ := 6 * Real.pi + 2 * Real.pi + α_q)
        (by linarith only [hα_lo, Real.pi_pos]) (k := N₁ + 1) (by omega)
        (by rw [hN1_cast]; push_cast; nlinarith only [hα_hi, Real.pi_pos])
      convert h using 2; rw [hN15_cast]; push_cast; ring
    have hbet := cm1SpanningHeight_strict_between (by linarith only [hr_in, hr_box] : 0 < r_box)
      (by linarith only [hx_P, hxP_le] : r_box ≤ ρ_q) hρ_le h_lo1 h_lo2 h_hi1 h_hi2
    rw [← hEq] at hbet
    exact hNBA_between q hq hρ_hi hbet
  · -- Part 2: `hSav_nodal` (points in `S_av ∩ N_x` have `φ = 2kπ + α_q` with `2 ≤ k ≤ N₁ + 3`).
    rw [Set.disjoint_left]
    rintro _ ⟨⟨r_q, φ_q, t_q⟩, ⟨hr_mem, hφ_mem, hbot_le, htop_le⟩, rfl⟩ ⟨q, hq, hEqE⟩
    have hYq : Y q = otherHalfBandMap (r_q, φ_q, t_q) := by
      have h1 := congrArg surfaceCartesianEquiv hEqE
      dsimp only [Function.comp_apply] at h1
      rw [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at h1
      exact h1
    obtain ⟨_, _, harg_abs⟩ := hq_props q hq
    have hr_lo : r_in < r_q := lt_of_lt_of_le hr₁_in hr_mem.1
    have hr_hi : r_q < r_out := lt_of_le_of_lt hr_mem.2 hr₂_out
    have hr_pos : 0 < r_q := hr_in.trans hr_lo
    set wq := spatialGraphProjection 0 1 (Y q)
    set α_q := Complex.arg wq
    have hnorm_wq : ‖wq‖ = r_q := by
      dsimp only [wq]; rw [hYq]; exact norm_spatialGraphProjection_otherHalfBandMap hr_pos.le
    have hexp_eq : Complex.exp ((φ_q : ℂ) * I) = Complex.exp ((α_q : ℂ) * I) := by
      have hpol := Complex.norm_mul_exp_arg_mul_I wq
      have hmap : wq = (r_q : ℂ) * Complex.exp ((φ_q : ℂ) * I) := by
        dsimp only [wq]; rw [hYq]; exact spatialGraphProjection_otherHalfBandMap (r_q, φ_q, t_q)
      rw [hnorm_wq] at hpol
      have hmul : (r_q : ℂ) * Complex.exp ((φ_q : ℂ) * I) = (r_q : ℂ) * Complex.exp ((α_q : ℂ) * I) :=
        hmap.symm.trans hpol.symm
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hmul
    obtain ⟨k_int, hk_eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hφ_eq : φ_q = 2 * (k_int : ℝ) * Real.pi + α_q := by
      have him := congrArg Complex.im hk_eq
      simp at him
      linarith only [him]
    have hα_lo : -(Real.pi / 2) < α_q := (abs_lt.mp harg_abs).1
    have hα_hi : α_q < Real.pi / 2 := (abs_lt.mp harg_abs).2
    have hk_ge2 : (2 : ℤ) ≤ k_int := by
      by_contra hlt; push Not at hlt
      have hle1 : (k_int : ℝ) ≤ 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have h1 : 4 * Real.pi ≤ φ_q := by linarith only [hφ_mem.1]
      nlinarith only [h1, hφ_eq, hle1, hα_hi, Real.pi_pos]
    have hk_le : k_int ≤ (N₁ + 3 : ℕ) := by
      by_contra hgt; push Not at hgt
      have hge : ((N₁ + 4 : ℕ) : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hcast : ((N₁ + 4 : ℕ) : ℝ) = (N₁ : ℝ) + 4 := by push_cast; ring
      have h1 : φ_q ≤ 2 * Real.pi * (N₁ : ℝ) + 6 * Real.pi := by linarith only [hφ_mem.2]
      nlinarith only [h1, hφ_eq, hge, hcast, hα_lo, Real.pi_pos]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by norm_num) hk_ge2)
    have hk_nat_lo : 2 ≤ k := by omega
    have hk_nat_hi : k ≤ N₁ + 3 := by omega
    have hφ_eq_nat : φ_q = 2 * (k : ℝ) * Real.pi + α_q := by simpa using hφ_eq
    have htop_lt : u (r_q, φ_q) < u_g ((Real.log r_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I) := by
      have h := cm1_ug_strictAnti_steps hr_in hdec hr_lo hr_hi (θ := 2 * Real.pi + α_q)
        (by linarith only [hα_lo, Real.pi_pos]) (k := k - 1) (by omega)
        (by
          have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hkr : (k : ℝ) ≤ (N₁ : ℝ) + 3 := by exact_mod_cast hk_nat_hi
          rw [hc, hN1_cast]; nlinarith only [hkr, hα_hi, Real.pi_pos])
      dsimp only [u]; convert h using 2
      have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hφ_eq_nat, hc]; push_cast; ring
    have hbot_gt : u_g ((Real.log r_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) <
        u (r_q, φ_q + 2 * Real.pi) := by
      have h := cm1_ug_strictAnti_steps hr_in hdec hr_lo hr_hi
        (θ := φ_q + 2 * Real.pi)
        (by
          have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nat_lo
          rw [hφ_eq_nat]; nlinarith only [hkr, hα_lo, Real.pi_pos])
        (k := N₁ + 4 - k) (by omega)
        (by
          have hc : ((N₁ + 4 - k : ℕ) : ℝ) = (N₁ : ℝ) + 4 - (k : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hφ_eq_nat, hc, hN1_cast]; nlinarith only [hα_hi, Real.pi_pos])
      dsimp only [u]; convert h using 2
      have hc : ((N₁ + 4 - k : ℕ) : ℝ) = (N₁ : ℝ) + 4 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hφ_eq_nat, hc, hN15_cast]; push_cast; ring
    have hYq2 : Y q 2 = t_q := by rw [hYq]; rfl
    exact hNBA_between q hq (hnorm_wq.symm ▸ hr_hi)
      ⟨by rw [hnorm_wq, hYq2]; exact hbot_gt.trans_le hbot_le,
       by rw [hnorm_wq, hYq2]; exact htop_le.trans_lt htop_lt⟩

/-! ### 3. Full P8 F6 spacer-disk + initial-multigraph + E-trap + escape package -/

/-- **CM I Proposition I.0.16 P8 Spacer-Disk Package.**
Assembles the full unconditionally immersed F6 Morrey disk `ctx : CM1SpacerDiskContext M_U`,
injective strictly decreasing `N₁`-valued initial multigraph `(Ψ_Γ, u_Γ)` over `(r₁, r₂) × (5π, 5π + 2π N₁)`,
decreasing E-trap vertical spacer presence `CM1SpacerVerticalPresenceDec` over `(r₁, 2 * r₁)`,
and escape path `CM1SpacerEscape` at `w_η ∈ almostFlatLogRegion r₁ (2 * r₁) (5 * π) N₁`, ready to
plug directly into `CM1SpacerThmII021.cm1_spacer_thmII021_decreasing`. -/
theorem cm1_prop_I016_spacer_disk_package
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_S : ℝ} (hR_S : 0 < R_S)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_S → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R_S))
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_S)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out ε_g ε_Γ M_u : ℝ} {N₁ : ℕ}
    (hN₁ : 1 ≤ N₁) (hr_in : 0 < r_in) (hMu : 0 < M_u)
    (hε_Γ : 0 < ε_Γ) (hε_g_pos : 0 < ε_g) (hε_g_le : ε_g ≤ cm1PropI016WallGradMax ε_Γ)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    (hu_bdd : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), |u_g w| ≤ M_u)
    {r_box x_P r₁ r₂ R_F : ℝ}
    (hr_box : r_in < r_box) (hx_P : r_box < x_P) (hxP_r1 : x_P < r₁ / 3)
    (hr₁₂ : 2 * r₁ < r₂) (hr₂_out : 8 * r₂ / 3 < r_out)
    (hR_F_pos : 0 < R_F) (hR_F_lt : R_F < R_S)
    (hR_F_box : (8 * r₂ / 3) ^ 2 + (3 * M_u) ^ 2 < R_F ^ 2)
    (hNBA_between :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
        ‖spatialGraphProjection 0 1 (Y q)‖ < r_out →
        let ρ_q := ‖spatialGraphProjection 0 1 (Y q)‖
        let α_q := Complex.arg (spatialGraphProjection 0 1 (Y q))
        ¬ (u_g ((Real.log ρ_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) < Y q 2 ∧
           Y q 2 < u_g ((Real.log ρ_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I))) :
    let M_U : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    ∃ (ctx : CM1SpacerDiskContext M_U)
      (Ψ_Γ : ℂ → barrierRegularLocus ctx.Q) (u_Γ : ℂ → ℝ),
      ctx.Y = (fun m : M_U => Y m.1) ∧
      ctx.Rf = R_F ∧
      ctx.a_slab < r₁ ∧
      AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_Γ u_Γ r₁ r₂ (5 * Real.pi) N₁ ε_Γ ∧
      InjOn (regularLocusCartesian ctx.Q ∘ Ψ_Γ) (almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁) ∧
      InjOn Ψ_Γ (almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁) ∧
      (∀ w ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁,
        u_g (w + logarithmicGraphStep) < u_Γ w ∧ u_Γ w < u_g w) ∧
      (∀ w ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁,
        w + logarithmicGraphStep ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁ →
        u_Γ (w + logarithmicGraphStep) < u_Γ w) ∧
      CM1SpacerVerticalPresenceDec ctx u_Γ r₁ (2 * r₁) (5 * Real.pi) N₁ ∧
      (∃ w_η ∈ almostFlatLogRegion r₁ (2 * r₁) (5 * Real.pi) N₁,
        CM1SpacerEscape ctx (2 * r₁) (Ψ_Γ w_η : ℂ)) := by
  intro M_U
  -- Derived radial & height constants.
  have hr₁_pos : 0 < r₁ := by linarith only [hr_in, hr_box, hx_P, hxP_r1]
  have hr₁_lt_r₂ : r₁ < r₂ := by linarith only [hr₁₂, hr₁_pos]
  have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
  have hN1_real : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  let ρ : ℝ := (3 / 2 : ℝ) * r₁
  let ρ_plus : ℝ := (7 / 4 : ℝ) * r₁
  let r₀_II : ℝ := 2 * r₁
  let H : ℝ := (5 / 2 : ℝ) * M_u
  let η : ℝ := M_u / 2
  let a_slab : ℝ := (5 / 4 : ℝ) * x_P
  let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let r_in' : ℝ := (r_in + r₁ / 3) / 2
  let r_out' : ℝ := (8 * r₂ / 3 + r_out) / 2
  let φ_a : ℝ := 3 * Real.pi
  let φ_b : ℝ := (2 * (N₁ : ℝ) + 7) * Real.pi
  have hr_in_r1 : r_in < r₁ / 3 := by linarith only [hr_box, hx_P, hxP_r1]
  have hrin'_lo : r_in < r_in' := by dsimp [r_in']; linarith only [hr_in_r1]
  have hrin'_hi : r_in' < r₁ / 3 := by dsimp [r_in']; linarith only [hr_in_r1]
  have hrout'_lo : 8 * r₂ / 3 < r_out' := by dsimp [r_out']; linarith only [hr₂_out]
  have hrout'_hi : r_out' < r_out := by dsimp [r_out']; linarith only [hr₂_out]
  have hρ_lt_out : ρ_plus < r_out := by dsimp [ρ_plus]; linarith only [hr₁₂, hr₂_out, hr₁_pos]
  have hr0II_lt_out : r₀_II < r_out := by dsimp [r₀_II]; linarith only [hr₁₂, hr₂_out, hr₁_pos]
  have hrin'_lt_rout' : r_in' < r_out' := by linarith only [hrin'_hi, hrout'_lo, hr₁₂, hr₁_pos]
  -- Build `OtherHalfBand r_in' r_out' φ_a φ_b u` on the shrunken closed strip inside `almostFlatLogRegion`.
  have hstrip_in_reg : ∀ x ∈ Icc r_in' r_out' ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
    intro x hx
    have hx1_pos : 0 < x.1 := hr_in.trans (hrin'_lo.trans_le hx.1.1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hr_in (hrin'_lo.trans_le hx.1.1)
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hx1_pos (hx.1.2.trans_lt hrout'_hi)
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      dsimp [φ_a] at hx; linarith only [hx.2.1, Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      rw [hN1_cast]; dsimp [φ_b] at hx; nlinarith only [hx.2.2, Real.pi_pos]
  have hB : OtherHalfBand r_in' r_out' φ_a φ_b u := by
    refine ⟨hr_in.trans hrin'_lo, hrin'_lt_rout', by dsimp [φ_a, φ_b]; nlinarith only [hN1_real, Real.pi_pos], ?_, ?_⟩
    · intro x hx
      have hsm := hmg.smooth _ (hstrip_in_reg x hx)
      have hx1_pos : 0 < x.1 := hr_in.trans (hrin'_lo.trans_le hx.1.1)
      have harg_cont : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x :=
        ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx1_pos.ne')).comp
          continuous_fst.continuousAt).add
          ((Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul continuousAt_const)
      exact (ContinuousAt.comp (g := u_g) (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I)
        hsm.continuousAt harg_cont).continuousWithinAt
    · intro r hr φ hφ
      have hw1 := hstrip_in_reg (r, φ) ⟨hr, ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩⟩
      have hw2 := hstrip_in_reg (r, φ + 2 * Real.pi) ⟨hr, ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩⟩
      have hstep : (Real.log r : ℂ) + (φ : ℂ) * I + logarithmicGraphStep =
          (Real.log r : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        dsimp [logarithmicGraphStep]; push_cast; ring
      have hd := hdec _ hw1 (hstep.symm ▸ hw2)
      rwa [hstep] at hd
  -- Padded helical box `S_av` to avoid by `γU`.
  let S_av : Set 𝔼 := cm1BandClosedBoxE (r₁ / 3) (8 * r₂ / 3)
    (5 * Real.pi - Real.pi) (5 * Real.pi + 2 * Real.pi * (N₁ : ℝ) + Real.pi) u
  have hSav_closed : IsClosed S_av := by
    have hcomp := cm1BandClosedBox_isCompact (r_lo := r₁ / 3) (r_hi := 8 * r₂ / 3)
      (φ_lo := 5 * Real.pi - Real.pi) (φ_hi := 5 * Real.pi + 2 * Real.pi * (N₁ : ℝ) + Real.pi)
      hB hrin'_hi.le hrout'_lo.le
      (by dsimp [φ_a]; linarith only [Real.pi_pos]) (by dsimp [φ_b]; linarith only [Real.pi_pos])
    exact (hcomp.image (coordinateToEuclidean.continuous.comp otherHalfBandMap_continuous)).isClosed
  have hSav_ball : ∀ y ∈ S_av, ‖y‖ < R_F := by
    rintro _ ⟨⟨r_q, φ_q, t_q⟩, ⟨hr_mem, hφ_mem, hbot_le, htop_le⟩, rfl⟩
    have hr_pos : 0 < r_q := hr_in.trans (hr_in_r1.trans_le hr_mem.1)
    have ht_abs : |t_q| ≤ M_u := by
      have hw_top := hstrip_in_reg (r_q, φ_q)
        ⟨⟨hrin'_hi.le.trans hr_mem.1, hr_mem.2.trans hrout'_lo.le⟩,
         ⟨by dsimp [φ_a]; linarith only [hφ_mem.1, Real.pi_pos],
          by dsimp [φ_b]; linarith only [hφ_mem.2, Real.pi_pos]⟩⟩
      have hw_bot := hstrip_in_reg (r_q, φ_q + 2 * Real.pi)
        ⟨⟨hrin'_hi.le.trans hr_mem.1, hr_mem.2.trans hrout'_lo.le⟩,
         ⟨by dsimp [φ_a]; linarith only [hφ_mem.1, Real.pi_pos],
          by dsimp [φ_b]; linarith only [hφ_mem.2, Real.pi_pos]⟩⟩
      have hb1 := abs_le.mp (hu_bdd _ hw_top)
      have hb2 := abs_le.mp (hu_bdd _ hw_bot)
      exact abs_le.mpr ⟨by linarith only [hb2.1, hbot_le], by linarith only [hb1.2, htop_le]⟩
    have hsq : ‖coordinateToEuclidean (otherHalfBandMap (r_q, φ_q, t_q))‖ ^ 2 < R_F ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (r_q * Real.cos φ_q) ^ 2 + (r_q * Real.sin φ_q) ^ 2 + t_q ^ 2 < R_F ^ 2
      have hcs : (r_q * Real.cos φ_q) ^ 2 + (r_q * Real.sin φ_q) ^ 2 = r_q ^ 2 := by
        linear_combination r_q ^ 2 * Real.cos_sq_add_sin_sq φ_q
      rw [hcs]
      have h1 : r_q ^ 2 ≤ (8 * r₂ / 3) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_mem.2 2
      have h2 : t_q ^ 2 ≤ M_u ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
      nlinarith only [h1, h2, hR_F_box, hMu]
    change ‖coordinateToEuclidean (otherHalfBandMap (r_q, φ_q, t_q))‖ < R_F
    nlinarith only [hsq, hR_F_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (r_q, φ_q, t_q)))]
  have hSav_Kin : Disjoint S_av ((coordinateToEuclidean ∘ Y) '' cm1PushoffInnerStrip Ψ_g r_box x_P N₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨r_q, φ_q, t_q⟩, ⟨hr_mem, -, -, -⟩, rfl⟩ ⟨m, hm_in, hEqE⟩
    have hYm : Y m = otherHalfBandMap (r_q, φ_q, t_q) := by
      have h1 := congrArg surfaceCartesianEquiv hEqE
      dsimp only [Function.comp_apply] at h1
      rw [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at h1
      exact h1
    obtain ⟨w, hw, rfl⟩ := hm_in
    have hw_bounds : Real.log r_box ≤ w.re ∧ w.re ≤ Real.log x_P ∧
        2 * Real.pi ≤ w.im ∧ w.im ≤ 2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi := by
      rcases hw with (⟨s, hs, rfl⟩ | ⟨φ, hφ, rfl⟩) | ⟨s, hs, rfl⟩
      · refine ⟨by simp; exact Real.log_le_log (hr_in.trans hr_box) hs.1,
          by simp; exact Real.log_le_log (hr_in.trans (hr_box.trans_le hs.1)) hs.2,
          by simp, by simp; nlinarith only [hN1_real, Real.pi_pos]⟩
      · refine ⟨by simp, by simp; exact Real.log_le_log (hr_in.trans hr_box) hx_P.le,
          by simp; exact hφ.1, by simpa using hφ.2⟩
      · refine ⟨by simp; exact Real.log_le_log (hr_in.trans hr_box) hs.1,
          by simp; exact Real.log_le_log (hr_in.trans (hr_box.trans_le hs.1)) hs.2,
          by simp; nlinarith only [hN1_real, Real.pi_pos], by simp⟩
    have hw_reg : w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
      refine ⟨(Real.log_lt_log hr_in hr_box).trans_le hw_bounds.1,
        hw_bounds.2.1.trans_lt (Real.log_lt_log (by linarith only [hr_in, hr_box, hx_P])
          (by linarith only [hxP_r1, hr₁₂, hr₂_out, hr₁_pos])),
        by linarith only [hw_bounds.2.2.1, Real.pi_pos],
        by rw [hN1_cast]; have h1 : ((N₁ + 5 : ℕ) : ℝ) = (N₁ : ℝ) + 5 := by push_cast; ring
           rw [h1] at hw_bounds; nlinarith only [hw_bounds.2.2.2, Real.pi_pos]⟩
    have hproj_m : ‖spatialGraphProjection 0 1 (Y (Ψ_g w))‖ = Real.exp w.re := by
      have hgr : Y (Ψ_g w) = logarithmicGraph u_g w := by simpa using hmg.graph w hw_reg
      rw [hgr]; change ‖Complex.exp w‖ = Real.exp w.re; exact Complex.norm_exp w
    have hproj_q : ‖spatialGraphProjection 0 1 (Y (Ψ_g w))‖ = r_q := by
      rw [hYm]; exact norm_spatialGraphProjection_otherHalfBandMap (hr_in.trans (hr_in_r1.trans_le hr_mem.1)).le
    have hexp_le : Real.exp w.re ≤ x_P := by
      calc Real.exp w.re ≤ Real.exp (Real.log x_P) := Real.exp_le_exp.mpr hw_bounds.2.1
        _ = x_P := Real.exp_log (by linarith only [hr_in, hr_box, hx_P])
    linarith only [hproj_m, hproj_q, hexp_le, hxP_r1, hr_mem.1]
  obtain ⟨hNBA, hSav_nodal⟩ := cm1_prop_I016_nba_and_sav_of_between_sheets hN₁ hr_in hdec
    hr_box hx_P hρ_lt_out hr_in_r1 hr₂_out hNBA_between
  -- 1. Build the disk-isolated F6 Morrey push-off disk with `Near`, channel hit `c`, and escape path!
  have hRF_box_II : r₀_II ^ 2 + (H + η) ^ 2 < R_F ^ 2 := by
    have h1 : r₀_II ≤ 8 * r₂ / 3 := by dsimp [r₀_II]; linarith only [hr₁₂, hr₁_pos]
    have h2 : H + η = 3 * M_u := by dsimp [H, η]; ring
    rw [h2]; nlinarith only [h1, hR_F_box, hr₁_pos]
  obtain ⟨S_disk, Ω, ℓ, hℓ_pos, h, γU, q, Q, hγ_sm, hq, hQ, hcore, hharm, hReg,
      hQ_ball, hQ_avoid_U, hγ_notSav,
      Near, c, τ_end, hNear_sub, hNear_conn, hNear_slab, hFar_big, hc_ball, hnorm_Fc, harg_Ioo,
      hsand_lo, hsand_hi, hτ_Near, hjoin_c, _⟩ :=
    cm1_pushoff_disk_with_escape_and_channel embedded regular minimal hR_S transverse
      hUopen hUdisk hUmaps hUfr hN₁ hr_in hMu hmg hΨ_U hdec hu_bdd
      (ρ := ρ) (ρ_plus := ρ_plus) (r₀_II := r₀_II) (H := H) (η := η) (a_slab := a_slab)
      hr_box hx_P (by dsimp [ρ]; linarith only [hxP_r1, hr₁_pos])
      (by dsimp [ρ, ρ_plus]; linarith only [hr₁_pos])
      (by dsimp [ρ_plus, r₀_II]; linarith only [hr₁_pos]) hr0II_lt_out hR_F_pos hR_F_lt
      (by dsimp [H]; linarith only [hMu]) (by dsimp [η]; linarith only [hMu])
      (by dsimp [a_slab]; linarith only [hr_in, hr_box, hx_P])
      hRF_box_II hNBA hSav_closed hSav_ball hSav_Kin hSav_nodal
  -- 2. Lift the initial `N₁`-valued `AlmostFlatMultigraph` `(Ψ_Γ, u_Γ)` on `barrierRegularLocus Q`!
  let cstar : barrierRegularLocus Q := ⟨c, by change c ∈ (barrierRegularLocus Q : Set ℂ); rw [hReg]; exact hc_ball⟩
  set α_c := Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q c : 𝔼)))
  let q_star : ℝ × ℝ × ℝ := (ρ, 6 * Real.pi + α_c, surfaceCartesianEquiv (Q c : 𝔼) 2)
  have hqstar_mem : q_star ∈ otherHalfBandCoordSet r_in' r_out' φ_a φ_b u := by
    refine ⟨⟨by dsimp [q_star, ρ]; linarith only [hrin'_hi, hr₁_pos],
        by dsimp [q_star, ρ]; linarith only [hrout'_lo, hr₁₂, hr₁_pos]⟩,
      ⟨by dsimp [q_star, φ_a]; linarith only [harg_Ioo.1, Real.pi_pos],
       by dsimp [q_star, φ_b]; nlinarith only [hN1_real, harg_Ioo.2, Real.pi_pos]⟩,
      ?_, ?_⟩
    · dsimp only [q_star, u]
      have h8 : (6 * Real.pi + α_c + 2 * Real.pi : ℝ) = 8 * Real.pi + α_c := by ring
      rw [h8]; exact hsand_lo
    · exact hsand_hi
  have hqstar_eq : (Q cstar : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_star) := by
    have hcart : surfaceCartesianEquiv (Q c : 𝔼) = otherHalfBandMap q_star := by
      have hpol := Complex.norm_mul_exp_arg_mul_I (spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q c : 𝔼)))
      rw [hnorm_Fc] at hpol
      have h6 : Complex.exp (((6 * Real.pi + α_c : ℝ) : ℂ) * I) = Complex.exp ((α_c : ℂ) * I) := by
        have h1 : ((6 * Real.pi + α_c : ℝ) : ℂ) * I =
            (α_c : ℂ) * I + ((3 : ℕ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      have hexp : spatialGraphProjection 0 1 (otherHalfBandMap q_star) =
          spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q c : 𝔼)) := by
        rw [spatialGraphProjection_otherHalfBandMap]; dsimp only [q_star]; rw [h6]; exact hpol
      ext i; fin_cases i
      · exact (congrArg Complex.re hexp).symm
      · exact (congrArg Complex.im hexp).symm
      · rfl
    change (Q c : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_star)
    rw [← hcart, surfaceEuclidean_toCartesian]
  have havoid_band : ∀ z ∈ ball (0 : ℂ) 1,
      ∀ x ∈ Icc r_in' r_out' ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)) := by
    intro z hz x hx
    let w : ℂ := (Real.log x.1 : ℂ) + (x.2 : ℂ) * I
    have hw_reg := hstrip_in_reg x hx
    have hY_eq : Y (Ψ_g w) = otherHalfBandMap (x.1, x.2, u x) := by
      have hgr : Y (Ψ_g w) = logarithmicGraph u_g w := by simpa using hmg.graph w hw_reg
      have hx1_pos : 0 < x.1 := hr_in.trans (hrin'_lo.trans_le hx.1.1)
      have hexp : Complex.exp w = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
        dsimp only [w]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx1_pos]
      rw [hgr]; ext i; fin_cases i
      · exact congrArg Complex.re (hexp.trans (spatialGraphProjection_otherHalfBandMap (x.1, x.2, u x)).symm)
      · exact congrArg Complex.im (hexp.trans (spatialGraphProjection_otherHalfBandMap (x.1, x.2, u x)).symm)
      · rfl
    rw [← hY_eq]
    exact hQ_avoid_U z (ball_subset_closedBall hz) (Ψ_g w) (hΨ_U w hw_reg)
  have hrout'_pos : 0 < r_out' := (hr_in.trans hrin'_lo).trans hrin'_lt_rout'
  obtain ⟨Ψ_Γ, u_Γ, hmg_Γ, hinjX_Γ, hinjΨ_Γ, hΨ_start, hsand_Γ⟩ :=
    cm1_prop_I016_initial_multigraph (u_log := u_g) h.smooth h.positive h.mem_positive h.flat hγ_sm hq hQ
      hcore hharm hReg hB hε_Γ hε_g_pos hε_g_le
      (fun r' _ φ' _ => by dsimp only [u]; congr 1; apply Complex.ext <;> simp)
      (fun w h1 h2 h3 h4 => by
        refine hmg.smooth w ⟨(Real.log_lt_log hr_in hrin'_lo).trans h1,
          h2.trans (Real.log_lt_log hrout'_pos hrout'_hi),
          by dsimp [φ_a] at h3; linarith only [h3, Real.pi_pos],
          by rw [hN1_cast]; dsimp [φ_b] at h4; linarith only [h4, Real.pi_pos]⟩)
      (fun w h1 h2 h3 h4 => by
        refine hmg.gradient w ⟨(Real.log_lt_log hr_in hrin'_lo).trans h1,
          h2.trans (Real.log_lt_log hrout'_pos hrout'_hi),
          by dsimp [φ_a] at h3; linarith only [h3, Real.pi_pos],
          by rw [hN1_cast]; dsimp [φ_b] at h4; linarith only [h4, Real.pi_pos]⟩)
      havoid_band hr₁_pos hr₁_lt_r₂ hrin'_hi hrout'_lo
      (by dsimp [φ_a]; linarith only [Real.pi_pos]) (by dsimp [φ_b]; linarith only [Real.pi_pos])
      hγ_notSav hqstar_mem hqstar_eq
      ⟨by dsimp [q_star, ρ]; linarith only [hr₁_pos], by dsimp [q_star, ρ]; linarith only [hr₁₂, hr₁_pos]⟩
      ⟨by dsimp [q_star]; linarith only [harg_Ioo.1, Real.pi_pos],
       by dsimp [q_star]; nlinarith only [hN1_real, harg_Ioo.2, Real.pi_pos]⟩
  -- 3. Build `ctx : CM1SpacerDiskContext M_U` with `properY` over `ball 0 R_S`!
  have hMU_chart_germ : ∀ (y : M_U) (z : ℂ), z ∈ (chartAt ℂ y).target →
      z ∈ (chartAt ℂ y.1).target ∧
      ((fun m : M_U => Y m.1) ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 z] (Y ∘ (chartAt ℂ y.1).symm) := by
    intro y z hz
    have hze : z ∈ ((chartAt ℂ y.1).subtypeRestr (s := M_U) ⟨y⟩).target := by
      rwa [← TopologicalSpace.Opens.chartAt_eq]
    have hz1 : z ∈ (chartAt ℂ y.1).target :=
      (chartAt ℂ y.1).subtypeRestr_target_subset ⟨y⟩ hze
    refine ⟨hz1, ?_⟩
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds hz] with w hw
    have hwe : w ∈ ((chartAt ℂ y.1).subtypeRestr (s := M_U) ⟨y⟩).target := by
      rwa [← TopologicalSpace.Opens.chartAt_eq]
    change Y ((chartAt ℂ y).symm w).1 = Y ((chartAt ℂ y.1).symm w)
    congr 1
    rw [TopologicalSpace.Opens.chartAt_eq]
    exact (chartAt ℂ y.1).subtypeRestr_symm_apply ⟨y⟩ hwe
  have hMU_properY : ∀ K : Set (Fin 3 → ℝ), IsCompact K →
      K ⊆ {P : Fin 3 → ℝ | ‖coordinateToEuclidean P‖ < R_S} →
      IsCompact ((fun m : M_U => Y m.1) ⁻¹' K) := by
    intro K hK_comp hK_sub
    obtain ⟨D_U, _⟩ := hUdisk
    have hclU_comp : IsCompact (closure U) := by
      have hcb : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
        isCompact_iff_isCompact_univ.mp (isCompact_closedBall 0 1)
      have himg : IsCompact (Subtype.val '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1)))) :=
        (hcb.image D_U.continuous).image continuous_subtype_val
      have hEq : Subtype.val '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1))) = closure U := by
        ext m; constructor
        · rintro ⟨⟨_, hm⟩, _, rfl⟩; exact hm
        · intro hm
          exact ⟨⟨m, hm⟩, ⟨D_U.symm ⟨m, hm⟩, mem_univ _, D_U.apply_symm_apply ⟨m, hm⟩⟩, rfl⟩
      rwa [hEq] at himg
    have hpre_comp : IsCompact (closure U ∩ Y ⁻¹' K) :=
      hclU_comp.inter_right (hK_comp.isClosed.preimage embedded.continuous)
    have hEq_img : (Subtype.val : M_U → M) '' ((fun m : M_U => Y m.1) ⁻¹' K) =
        closure U ∩ Y ⁻¹' K := by
      ext m; constructor
      · rintro ⟨⟨m, hmU⟩, hmK, rfl⟩; exact ⟨subset_closure hmU, hmK⟩
      · rintro ⟨hm_cl, hmK⟩
        have hmU : m ∈ U := by
          by_contra hm_notU
          have hm_fr : m ∈ frontier U := ⟨hm_cl, by rwa [hUopen.interior_eq]⟩
          have hnorm_eq : ‖coordinateToEuclidean (Y m)‖ = R_S :=
            mem_sphere_zero_iff_norm.mp (hUfr m hm_fr)
          have hnorm_lt : ‖coordinateToEuclidean (Y m)‖ < R_S := hK_sub hmK
          linarith only [hnorm_eq, hnorm_lt]
        exact ⟨⟨m, hmU⟩, hmK, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hEq_img.symm ▸ hpre_comp)
  let ctx : CM1SpacerDiskContext M_U :=
    { δ := tubeBarrier Ω S_disk (0 : 𝔼) R_S (3 * ℓ)
      hδ := h.smooth
      U := h.positive
      hU := h.mem_positive
      flat := h.flat
      γU := γU
      hγ := hγ_sm
      q := q
      hq := hq
      Q := Q
      hQ := hQ
      hReg := hReg
      core := hcore
      harmonic := hharm
      Y := fun m : M_U => Y m.1
      continuousY := embedded.continuous.comp continuous_subtype_val
      regularY := fun y z hz => by
        obtain ⟨hz1, hgerm⟩ := hMU_chart_germ y z hz
        obtain ⟨hsm, hinj⟩ := regular y.1 z hz1
        exact ⟨hsm.congr_of_eventuallyEq hgerm, by rw [hgerm.fderiv_eq]; exact hinj⟩
      minimalY := fun y => by
        have hzy : (chartAt ℂ y) y ∈ (chartAt ℂ y).target :=
          (chartAt ℂ y).map_source (mem_chart_source ℂ y)
        obtain ⟨_, hgerm⟩ := hMU_chart_germ y ((chartAt ℂ y) y) hzy
        have hval : (chartAt ℂ y) y = (chartAt ℂ y.1) y.1 := rfl
        rw [coordinateMeanCurvature_congr hgerm, hval]
        exact minimal y.1
      O := {P : Fin 3 → ℝ | ‖coordinateToEuclidean P‖ < R_S}
      properY := hMU_properY
      avoid := fun y a ha hEq => by
        have h1 : (Q a : 𝔼) = coordinateToEuclidean (Y y.1) := by
          rw [← hEq, surfaceEuclidean_toCartesian]
        exact hQ_avoid_U a (ball_subset_closedBall ha) y.1 y.2 h1
      Near := Near
      nearSub := hNear_sub
      connNear := hNear_conn
      a_slab := a_slab
      Rf := R_F
      hRf_pos := hR_F_pos
      nearSlab := hNear_slab
      farBig := hFar_big
      roomO := fun P hP => lt_trans hP hR_F_lt }
  -- 4. Translate sandwich, strict decrease, vertical presence, and escape to `ctx`!
  have hsand_ug : ∀ w ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁,
      u_g (w + logarithmicGraphStep) < u_Γ w ∧ u_Γ w < u_g w := by
    intro w hw
    have h1 := hsand_Γ w hw
    have hw_eq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have hw_step : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I =
        w + logarithmicGraphStep := by
      rw [Real.log_exp]; dsimp [logarithmicGraphStep]
      apply Complex.ext <;> simp
    dsimp only [u] at h1
    rwa [hw_eq, hw_step] at h1
  have hdec_Γ : ∀ w ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁ →
      u_Γ (w + logarithmicGraphStep) < u_Γ w := fun w hw hw' =>
    (hsand_ug (w + logarithmicGraphStep) hw').2.trans (hsand_ug w hw).1
  have hpres_dec : CM1SpacerVerticalPresenceDec ctx u_Γ r₁ (2 * r₁) (5 * Real.pi) N₁ := by
    intro w hw hw'
    have hsub : almostFlatLogRegion r₁ (2 * r₁) (5 * Real.pi) N₁ ⊆
        almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁ := fun z hz =>
      ⟨hz.1, hz.2.1.trans (Real.log_lt_log (by linarith only [hr₁_pos]) hr₁₂), hz.2.2.1, hz.2.2.2⟩
    have hw2 := hsub hw
    have hw2' := hsub hw'
    have hw_g : w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
      refine ⟨(Real.log_lt_log hr_in (show r_in < r₁ by linarith only [hr_in_r1, hr₁_pos])).trans hw2'.1,
        hw2'.2.1.trans (Real.log_lt_log (hr₁_pos.trans hr₁_lt_r₂)
          (show r₂ < r_out by linarith only [hr₂_out, hr₁_pos, hr₁₂])),
        by linarith only [hw2'.2.2.1, Real.pi_pos],
        by rw [hN1_cast]; linarith only [hw2'.2.2.2, Real.pi_pos]⟩
    have hgr : Y (Ψ_g (w + logarithmicGraphStep)) = logarithmicGraph u_g (w + logarithmicGraphStep) := by
      simpa using hmg.graph _ hw_g
    have hY2 : ctx.Y ⟨Ψ_g (w + logarithmicGraphStep), hΨ_U _ hw_g⟩ 2 = u_g (w + logarithmicGraphStep) := by
      change Y (Ψ_g (w + logarithmicGraphStep)) 2 = _
      rw [hgr]; rfl
    refine ⟨⟨Ψ_g (w + logarithmicGraphStep), hΨ_U _ hw_g⟩, ?_,
      hY2.symm ▸ (hsand_ug _ hw2').2, hY2.symm ▸ (hsand_ug _ hw2).1⟩
    change spatialGraphProjection 0 1 (Y (Ψ_g (w + logarithmicGraphStep))) = Complex.exp w
    rw [hgr]; change Complex.exp (w + logarithmicGraphStep) = Complex.exp w
    dsimp [logarithmicGraphStep]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- 5. Build `CM1SpacerEscape ctx (2 * r₁) (Ψ_Γ w_η : ℂ)` at `w_η = ⟨log ρ, 6π + α_c⟩`!
  let w_η : ℂ := ⟨Real.log ρ, 6 * Real.pi + α_c⟩
  have hw_η_mem : w_η ∈ almostFlatLogRegion r₁ (2 * r₁) (5 * Real.pi) N₁ := by
    refine ⟨Real.log_lt_log hr₁_pos (by dsimp [ρ]; linarith only [hr₁_pos]),
      Real.log_lt_log (by dsimp [ρ]; linarith only [hr₁_pos]) (by dsimp [ρ]; linarith only [hr₁_pos]),
      by dsimp [w_η]; linarith only [harg_Ioo.1, Real.pi_pos],
      by dsimp [w_η]; nlinarith only [hN1_real, harg_Ioo.2, Real.pi_pos]⟩
  have hesc_η : CM1SpacerEscape ctx (2 * r₁) (Ψ_Γ w_η : ℂ) := by
    have hΨ_eq : (Ψ_Γ w_η : ℂ) = c := congrArg Subtype.val hΨ_start
    rw [hΨ_eq]
    obtain ⟨γ_j, hγ_j⟩ := hjoin_c
    refine ⟨range γ_j,
      Set.image_univ ▸ isConnected_univ.isPreconnected.image γ_j γ_j.continuous.continuousOn,
      ⟨0, γ_j.source⟩, ⟨complexCircleTraversal τ_end, ⟨1, γ_j.target⟩, (complexCircleTraversal τ_end).2⟩,
      fun z hz => by obtain ⟨t, rfl⟩ := hz; exact (hγ_j t).1,
      fun z ⟨⟨t, hzt⟩, hzs⟩ => ?_,
      fun z hz => by obtain ⟨t, rfl⟩ := hz; exact (hγ_j t).2.1.le⟩
    rw [← hzt] at hzs ⊢
    by_contra hnotNear
    have hbig := hFar_big (γ_j t) hzs hnotNear
    have hsq : ‖(Q (γ_j t) : 𝔼)‖ ^ 2 < R_F ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hp : (surfaceCartesianEquiv (Q (γ_j t) : 𝔼) 0) ^ 2 +
          (surfaceCartesianEquiv (Q (γ_j t) : 𝔼) 1) ^ 2 =
          ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (γ_j t) : 𝔼))‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
      have h1 : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (γ_j t) : 𝔼))‖ ^ 2 ≤ r₀_II ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hγ_j t).2.1.le 2
      have h2 : (surfaceCartesianEquiv (Q (γ_j t) : 𝔼) 2) ^ 2 ≤ (H + η) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ_j t).2.2.le 2
      change (surfaceCartesianEquiv (Q (γ_j t) : 𝔼) 0) ^ 2 +
        (surfaceCartesianEquiv (Q (γ_j t) : 𝔼) 1) ^ 2 +
        (surfaceCartesianEquiv (Q (γ_j t) : 𝔼) 2) ^ 2 < R_F ^ 2
      nlinarith only [hp, h1, h2, hRF_box_II]
    nlinarith only [hbig, hsq, hR_F_pos]
  exact ⟨ctx, Ψ_Γ, u_Γ, rfl, rfl, by change a_slab < r₁; dsimp [a_slab]; linarith only [hxP_r1, hr₁_pos],
    hmg_Γ, hinjX_Γ, hinjΨ_Γ, hsand_ug, hdec_Γ, hpres_dec, ⟨w_η, hw_η_mem, hesc_η⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_prop_I016_nba_and_sav_of_between_sheets
#print axioms TwoAxisHelicoid.cm1_prop_I016_spacer_disk_package
