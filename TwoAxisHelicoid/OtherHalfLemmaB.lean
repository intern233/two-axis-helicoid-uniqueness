import TwoAxisHelicoid.OtherHalfLemmaBSpiral
import TwoAxisHelicoid.JordanLevelArcs

/-!
# Node D5 (Lemma B): Complete E-free, unconditional-`T_I` slab contradiction

Assembles Lemma B of `cm3-case-i-and-ii13b.md` §1.3 by combining:
* `jordan_level_unit_disk_joins_arcs` (`JordanLevelArcs`) on `f(z) = ‖Π(Q z)‖` at level `ρ*`;
* connectedness of `K` separating the two open sub-band traps `F₁ ⊂ R_{k₁}` and `F₂ ⊂ R_{k₂}`
  (`k₁ ≠ k₂`), producing an interior boundary point `z₀ ∈ K ∩ ball 0 1` mapping into `R_{k₁}`
  at band angle `φ₁ ± π`;
* `otherHalf_lemmaB_spiral_contradiction` (`OtherHalfLemmaBSpiral`), which uses R1
  (`f6_walls_pinch_free_chain`), first-entry contradiction against `E₁`, and `LocallyInjectiveAt`
  compactness to rule out BOTH `φ₁ + π` and `φ₁ - π`.

Zero E-self, zero `T_I` assumption, zero embeddedness assumption on `Γ` or `Σ`, and full X23
tilted-slab + X24 intrinsic-ball support.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Open sub-band trap `F_k = {y ∈ R_k | |φ - φ_k| < π}` used in Lemma B Step 3. -/
def otherHalfLemmaBTrap {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ)
    (g : Fin m → ℝ × ℝ → ℝ) (k : Fin (m + 1)) (φ_k : ℝ) : Set 𝔼 :=
  coordinateToEuclidean ''
    (otherHalfBandMap ''
      {p ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k | |p.2.1 - φ_k| < Real.pi})

theorem otherHalfLemmaBTrap_isOpen {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (k : Fin (m + 1)) (φ_k : ℝ) :
    IsOpen (otherHalfLemmaBTrap r_in r_out φ_a φ_b u g k φ_k) := by
  have hEq : otherHalfLemmaBTrap r_in r_out φ_a φ_b u g k φ_k =
      (coordinateToEuclidean '' otherHalfSubBand r_in r_out φ_a φ_b u g k) ∩
        (coordinateToEuclidean ''
          (otherHalfBandMap '' {p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u |
            |p.2.1 - φ_k| < Real.pi})) := by
    ext y
    constructor
    · rintro ⟨P, ⟨p, ⟨hpk, hpφ⟩, rfl⟩, rfl⟩
      exact ⟨⟨otherHalfBandMap p, ⟨p, hpk, rfl⟩, rfl⟩,
        ⟨otherHalfBandMap p, ⟨p, ⟨hS.coord_subset k hpk, hpφ⟩, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨P₁, ⟨p₁, hp₁, rfl⟩, hE₁⟩, ⟨P₂, ⟨p₂, ⟨hp₂b, hp₂φ⟩, rfl⟩, hE₂⟩⟩
      have hPeq : otherHalfBandMap p₁ = otherHalfBandMap p₂ := by
        have := hE₁.trans hE₂.symm
        simpa only [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv this
      have hp_eq : p₁ = p₂ := hS.band.map_injOn (hS.coord_subset k hp₁) hp₂b hPeq
      subst hp_eq
      exact ⟨otherHalfBandMap p₁, ⟨p₁, ⟨hp₁, hp₂φ⟩, rfl⟩, hE₁⟩
  rw [hEq]
  have h1 : IsOpen (coordinateToEuclidean '' otherHalfSubBand r_in r_out φ_a φ_b u g k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _
      (hS.subBand_isOpen k)
  have h2 : IsOpen (coordinateToEuclidean ''
      (otherHalfBandMap '' {p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u |
        |p.2.1 - φ_k| < Real.pi})) := by
    have hU : IsOpen {p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u | |p.2.1 - φ_k| < Real.pi} :=
      hS.band.coordSet_isOpen.inter
        (isOpen_lt (((continuous_fst.comp continuous_snd).sub continuous_const).abs) continuous_const)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _
      (hS.band.map_isOpen_image hU (fun _ h => h.1))
  exact h1.inter h2

theorem otherHalfLemmaBSubWedge_subset_trap {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {g : Fin m → ℝ × ℝ → ℝ} (k : Fin (m + 1)) (ρstar φ_k : ℝ) :
    otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k ρstar φ_k ⊆
      otherHalfLemmaBTrap r_in r_out φ_a φ_b u g k φ_k := by
  rintro y ⟨P, ⟨p, ⟨hpk, -, hpφ⟩, rfl⟩, rfl⟩
  exact ⟨otherHalfBandMap p, ⟨p, ⟨hpk, by linarith [Real.pi_pos]⟩, rfl⟩, rfl⟩

/-- **Node D5 — Lemma B (`cm3-case-i-and-ii13b.md` §1.3, E-free, X23 tilted-slab, unconditional `T_I`).**
An unconditionally immersed F6 Morrey disk `Q` avoiding the minimal surface `(M, Y)` inside a
thin tilted slab `|⟪V_s, P - c_s⟫| ≤ H` cannot have boundary alternating between `{‖Π‖ < ρ*}`
and `{‖Π‖ > ρ*}` across two transition arcs lying in distinct sub-bands `R_{k₁}` and `R_{k₂}`
(`k₁ ≠ k₂`). -/
theorem otherHalf_lemmaB
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (properY : ∀ K : Set (Fin 3 → ℝ), IsCompact K → IsCompact (Y ⁻¹' K))
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (hU_on_Y : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q_m : M, Y q_m = otherHalfBandMap (x.1, x.2, u x))
    (hG_on_Y : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q_m : M, Y q_m = otherHalfBandMap (x.1, x.2, g l x))
    (avoidY : ∀ z ∈ ball (0:ℂ) 1, ∀ q_m : M, (Q z : 𝔼) ≠ coordinateToEuclidean (Y q_m))
    {k₁ k₂ : Fin (m + 1)} (hk_ne : k₁ ≠ k₂)
    {ρstar φ₁ φ₂ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi)
    (hφ₂_in : φ_a + 4 * Real.pi ≤ φ₂ ∧ φ₂ ≤ φ_b - 4 * Real.pi)
    (hγ_cover : ∀ θ : loopCircle,
      ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
      9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂)
    {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₀ + 1)
    (hbelow : ∀ t ∈ Ioo t₁ t₂, ‖otherHalfStep2Proj (Q (complexCircleTraversal t) : 𝔼)‖ < ρstar)
    (habove : ∀ t ∈ Ioo t₃ (t₀ + 1), ρstar < ‖otherHalfStep2Proj (Q (complexCircleTraversal t) : 𝔼)‖)
    (harc₁ : ∀ t ∈ Icc t₀ t₁,
      (Q (complexCircleTraversal t) : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁)
    (harc₂ : ∀ t ∈ Icc t₂ t₃,
      (Q (complexCircleTraversal t) : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂)
    {V_s c_s : SurfaceEuclideanSpace} {H : ℝ} (hH_pos : 0 < H)
    (hH_le : H ≤ otherHalfLemmaBHMax ρstar)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hSlab : ∀ z ∈ ball (0:ℂ) 1, |⟪V_s, (Q z : 𝔼) - c_s⟫| ≤ H) :
    False := by
  have hQ_cont : ContinuousOn (fun z : ℂ => (Q z : 𝔼)) (closedBall (0:ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    exact ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
  have hf_cont : ContinuousOn (fun z : ℂ => ‖otherHalfStep2Proj (Q z : 𝔼)‖) (closedBall (0:ℂ) 1) :=
    (otherHalfStep2Proj.continuous.comp_continuousOn hQ_cont).norm
  -- Boundary characterization on `sphere 0 1` at level `ρ*`: every point of `{‖Π(Q w)‖ = ρ*} ∩ ∂D` lies in `W₁ ∪ W₂`.
  have hbd_rho : ∀ w ∈ sphere (0:ℂ) 1, ‖otherHalfStep2Proj (Q w : 𝔼)‖ = ρstar →
      (Q w : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (Q w : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂ := by
    intro w hw hnorm
    -- Represent `w = complexCircleTraversal t` for some `t ∈ [t₀, t₀ + 1)`.
    have hw_norm : ‖w‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw
    let α : ℝ := Complex.arg w / (2 * Real.pi)
    let t : ℝ := t₀ + Int.fract (α - t₀)
    have ht_lo : t₀ ≤ t := by dsimp [t]; linarith [Int.fract_nonneg (α - t₀)]
    have ht_hi : t < t₀ + 1 := by dsimp [t]; linarith [Int.fract_lt_one (α - t₀)]
    have hw_eq : (complexCircleTraversal t : ℂ) = w := by
      have harg_eq : 2 * Real.pi * t = Complex.arg w - (⌊α - t₀⌋ : ℝ) * (2 * Real.pi) := by
        dsimp [t, α]; rw [Int.fract]; field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]; ring
      change circleMap 0 1 (2 * Real.pi * t) = w
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul, harg_eq]
      have h1 : Complex.exp (((Complex.arg w - (⌊α - t₀⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) =
          Complex.exp ((Complex.arg w : ℂ) * I) := by
        push_cast; rw [sub_mul, Complex.exp_sub, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, div_one]
      rw [h1]
      have hpol := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul] at hpol
      exact hpol
    rw [← hw_eq] at hnorm ⊢
    by_cases h1 : t ≤ t₁
    · exact Or.inl (harc₁ t ⟨ht_lo, h1⟩)
    · push Not at h1
      by_cases h2 : t < t₂
      · exact False.elim (ne_of_lt (hbelow t ⟨h1, h2⟩) hnorm)
      · push Not at h2
        by_cases h3 : t ≤ t₃
        · exact Or.inr (harc₂ t ⟨h2, h3⟩)
        · push Not at h3
          exact False.elim (ne_of_gt (habove t ⟨h3, ht_hi⟩) hnorm)
  -- Step 3: `jordan_level_unit_disk_joins_arcs` produces compact connected `K ⊆ closedBall 0 1`
  -- on `{‖Π ∘ Q‖ = ρ*}` meeting `A₁` (inside `W₁ ⊆ F₁`) and `A₂` (inside `W₂ ⊆ F₂`).
  obtain ⟨K, hK_sub, hK_comp, hK_conn, hK_lvl, hK_A1, hK_A2⟩ :=
    jordan_level_unit_disk_joins_arcs hf_cont h₀₁ h₁₂ h₂₃ h₃₄ hbelow habove
  let F₁ : Set 𝔼 := otherHalfLemmaBTrap r_in r_out φ_a φ_b u g k₁ φ₁
  let F₂ : Set 𝔼 := otherHalfLemmaBTrap r_in r_out φ_a φ_b u g k₂ φ₂
  have hF₁_open : IsOpen F₁ := otherHalfLemmaBTrap_isOpen hS k₁ φ₁
  have hF₂_open : IsOpen F₂ := otherHalfLemmaBTrap_isOpen hS k₂ φ₂
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    rintro y ⟨P₁, ⟨p₁, ⟨hp₁, -⟩, rfl⟩, rfl⟩ ⟨P₂, ⟨p₂, ⟨hp₂, -⟩, rfl⟩, hEq⟩
    have hPeq : otherHalfBandMap p₂ = otherHalfBandMap p₁ := by
      simpa only [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv hEq
    exact Set.disjoint_left.mp (hS.subBand_disjoint hk_ne)
      ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hPeq⟩
  let U₁ : Set ℂ := {z ∈ closedBall (0:ℂ) 1 | (Q z : 𝔼) ∈ F₁}
  have hKU1_ne : (K ∩ U₁).Nonempty := by
    obtain ⟨z, hzK, t, ht, rfl⟩ := hK_A1
    exact ⟨complexCircleTraversal t, hzK, hK_sub hzK,
      otherHalfLemmaBSubWedge_subset_trap k₁ ρstar φ₁ (harc₁ t ht)⟩
  have hKU1c_ne : (K \ U₁).Nonempty := by
    obtain ⟨z, hzK, t, ht, rfl⟩ := hK_A2
    refine ⟨complexCircleTraversal t, hzK, fun hU => ?_⟩
    exact Set.disjoint_left.mp hF_disj hU.2
      (otherHalfLemmaBSubWedge_subset_trap k₂ ρstar φ₂ (harc₂ t ht))
  -- Connectedness of `K` produces a boundary point `z₀ ∈ K ∩ (closure (K ∩ U₁) \ U₁)`!
  have hbd_ne : (K ∩ (closure (K ∩ U₁) \ U₁)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    -- `K ∩ U₁` is open in `closedBall 0 1` via continuity of `Q` on `closedBall 0 1`.
    have hU1_rel_open : ∃ O₁ : Set ℂ, IsOpen O₁ ∧ O₁ ∩ closedBall (0:ℂ) 1 = U₁ := by
      have hcont_sub : Continuous (fun z : closedBall (0:ℂ) 1 => (Q z.1 : 𝔼)) :=
        continuousOn_iff_continuous_domRestrict.mp hQ_cont
      have hopen_sub : IsOpen ((fun z : closedBall (0:ℂ) 1 => (Q z.1 : 𝔼)) ⁻¹' F₁) :=
        hF₁_open.preimage hcont_sub
      rw [isOpen_induced_iff] at hopen_sub
      obtain ⟨O₁, hO₁_open, hO₁_eq⟩ := hopen_sub
      refine ⟨O₁, hO₁_open, ?_⟩
      ext z
      constructor
      · rintro ⟨hzO, hzB⟩
        have hmem : (⟨z, hzB⟩ : closedBall (0:ℂ) 1) ∈ Subtype.val ⁻¹' O₁ := hzO
        rw [hO₁_eq] at hmem
        exact ⟨hzB, hmem⟩
      · rintro ⟨hzB, hzF⟩
        have hmem : (⟨z, hzB⟩ : closedBall (0:ℂ) 1) ∈ (fun w : closedBall (0:ℂ) 1 => (Q w.1 : 𝔼)) ⁻¹' F₁ := hzF
        rw [← hO₁_eq] at hmem
        exact ⟨hmem, hzB⟩
    obtain ⟨O₁, hO₁_open, hO₁_eq⟩ := hU1_rel_open
    let O₂ : Set ℂ := (closure (K ∩ U₁))ᶜ
    have hO₂_open : IsOpen O₂ := isClosed_closure.isOpen_compl
    have hcover : K ⊆ O₁ ∪ O₂ := by
      intro z hzK
      by_cases hzU : z ∈ U₁
      · left; exact (hO₁_eq.symm ▸ hzU).1
      · right; intro hzcl
        have hmem : z ∈ K ∩ (closure (K ∩ U₁) \ U₁) := ⟨hzK, hzcl, hzU⟩
        rw [hempty] at hmem; exact hmem
    have h1_ne : (K ∩ O₁).Nonempty := by
      obtain ⟨z, hzK, hzU⟩ := hKU1_ne
      exact ⟨z, hzK, (hO₁_eq.symm ▸ hzU).1⟩
    have h2_ne : (K ∩ O₂).Nonempty := by
      obtain ⟨z, hzK, hzU⟩ := hKU1c_ne
      refine ⟨z, hzK, fun hzcl => ?_⟩
      have hmem : z ∈ K ∩ (closure (K ∩ U₁) \ U₁) := ⟨hzK, hzcl, hzU⟩
      rw [hempty] at hmem; exact hmem
    obtain ⟨z, hzK, hzO1, hzO2⟩ := hK_conn.isPreconnected O₁ O₂ hO₁_open hO₂_open hcover h1_ne h2_ne
    have hzU : z ∈ U₁ := hO₁_eq ▸ ⟨hzO1, hK_sub hzK⟩
    exact hzO2 (subset_closure ⟨hzK, hzU⟩)
  obtain ⟨z₀, hz₀K, hz₀_cl, hz₀_notU1⟩ := hbd_ne
  -- Sequence `z_seq n ∈ K ∩ U₁` converging to `z₀`.
  obtain ⟨z_seq, hz_seq_mem, hz_seq_tend⟩ := mem_closure_iff_seq_limit.mp hz₀_cl
  have hQ_seq_tend : Tendsto (fun n => (Q (z_seq n) : 𝔼)) atTop (𝓝 (Q z₀ : 𝔼)) :=
    (hQ_cont z₀ (hK_sub hz₀K)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_seq_tend
        (Filter.Eventually.of_forall fun n => hK_sub (hz_seq_mem n).1))
  have hz₀_notF1 : (Q z₀ : 𝔼) ∉ F₁ := fun h => hz₀_notU1 ⟨hK_sub hz₀K, h⟩
  have hz₀_notF2 : (Q z₀ : 𝔼) ∉ F₂ := by
    intro h2
    obtain ⟨n, hn⟩ := (hQ_seq_tend.eventually (hF₂_open.mem_nhds h2)).exists
    exact Set.disjoint_left.mp hF_disj (hz_seq_mem n).2.2 hn
  -- Since `Q z₀ ∉ F₁ ∪ F₂ ⊇ W₁ ∪ W₂`, `z₀` lies in the open unit disk `ball 0 1`!
  have hz₀_ball : z₀ ∈ ball (0:ℂ) 1 := by
    have hle : ‖z₀‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK_sub hz₀K
    rw [mem_ball, dist_zero_right]
    refine lt_of_le_of_ne hle fun hsp => ?_
    have hsp' : z₀ ∈ sphere (0:ℂ) 1 := by rwa [mem_sphere, dist_zero_right]
    rcases hbd_rho z₀ hsp' (hK_lvl z₀ hz₀K) with hW1 | hW2
    · exact hz₀_notF1 (otherHalfLemmaBSubWedge_subset_trap k₁ ρstar φ₁ hW1)
    · exact hz₀_notF2 (otherHalfLemmaBSubWedge_subset_trap k₂ ρstar φ₂ hW2)
  -- Extract band coordinates `(ρ*, φ_n, t_n)` for `Q (z_seq n) ∈ F₁` and pass to a subsequence `φ_n → φ_lim`.
  have hq_ex : ∀ n : ℕ, ∃ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁,
      |q_c.2.1 - φ₁| < Real.pi ∧
      (Q (z_seq n) : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) := fun n => by
    obtain ⟨P, ⟨q_c, ⟨hqc, hφ⟩, rfl⟩, hEq⟩ := (hz_seq_mem n).2.2
    exact ⟨q_c, hqc, hφ, hEq.symm⟩
  choose q_seq hq_seq hq_φ hq_map using hq_ex
  have hq_r : ∀ n : ℕ, (q_seq n).1 = ρstar := fun n => by
    have h1 := hK_lvl (z_seq n) (hz_seq_mem n).1
    have h2 : otherHalfStep2Proj (Q (z_seq n) : 𝔼) =
        ((q_seq n).1 : ℂ) * Complex.exp (((q_seq n).2.1 : ℂ) * I) := by
      rw [hq_map n]
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap _))) = _
      rw [surfaceCartesian_toEuclidean, spatialGraphProjection_otherHalfBandMap]
    rw [h2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hS.band.r_in_pos.trans (hq_seq n).1.1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    exact h1
  obtain ⟨φ_lim, hφ_lim_Icc, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_Icc (a := φ₁ - Real.pi) (b := φ₁ + Real.pi)).tendsto_subseq
      (x := fun n => (q_seq n).2.1)
      (fun n => ⟨by linarith [(abs_lt.mp (hq_φ n)).1], by linarith [(abs_lt.mp (hq_φ n)).2]⟩)
  have hQ_sub_tend : Tendsto (fun n => (Q (z_seq (ψ n)) : 𝔼)) atTop (𝓝 (Q z₀ : 𝔼)) :=
    hQ_seq_tend.comp hψ_mono.tendsto_atTop
  have ht_tend : Tendsto (fun n => (q_seq (ψ n)).2.2) atTop (𝓝 ((Q z₀ : 𝔼) 2)) := by
    have h1 := ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto _).comp hQ_sub_tend
    have hEq : (fun n => (Q (z_seq (ψ n)) : 𝔼) 2) = fun n => (q_seq (ψ n)).2.2 := by
      funext n; rw [hq_map (ψ n)]; rfl
    have h2 : Tendsto (fun n => (Q (z_seq (ψ n)) : 𝔼) 2) atTop (𝓝 ((Q z₀ : 𝔼) 2)) := h1
    rwa [hEq] at h2
  have hz₀_map : (Q z₀ : 𝔼) = coordinateToEuclidean (otherHalfBandMap (ρstar, φ_lim, (Q z₀ : 𝔼) 2)) := by
    have htriple : Tendsto (fun n => q_seq (ψ n)) atTop (𝓝 (ρstar, φ_lim, (Q z₀ : 𝔼) 2)) := by
      have hr_t : Tendsto (fun n => (q_seq (ψ n)).1) atTop (𝓝 ρstar) := by
        simp only [hq_r]; exact tendsto_const_nhds
      exact hr_t.prodMk_nhds (hψ_tend.prodMk_nhds ht_tend)
    have hmap_t := (coordinateToEuclidean.continuous.comp otherHalfBandMap_continuous).continuousAt.tendsto.comp htriple
    have hEq : (fun n => (Q (z_seq (ψ n)) : 𝔼)) = fun n => coordinateToEuclidean (otherHalfBandMap (q_seq (ψ n))) := by
      funext n; exact hq_map (ψ n)
    rw [hEq] at hQ_sub_tend
    exact tendsto_nhds_unique hQ_sub_tend hmap_t
  have hρ_in : ρstar ∈ Ioo r_in r_out := ⟨by linarith, by linarith⟩
  have hφ_in : φ_lim ∈ Ioo φ_a φ_b :=
    ⟨by linarith [hφ_lim_Icc.1, hφ₁_in.1, Real.pi_pos], by linarith [hφ_lim_Icc.2, hφ₁_in.2, Real.pi_pos]⟩
  obtain ⟨hcLow, hcHi⟩ := otherHalfSubBand_walls_continuousOn hS k₁
  have hpair_t : Tendsto (fun n => (ρstar, (q_seq (ψ n)).2.1)) atTop
      (𝓝[otherHalfBandStrip r_in r_out φ_a φ_b] (ρstar, φ_lim)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds hψ_tend)
      (Filter.Eventually.of_forall fun n => ⟨hρ_in, (hq_seq (ψ n)).2.1⟩)
  have hlow_le : otherHalfSubBandLower u g k₁ (ρstar, φ_lim) ≤ (Q z₀ : 𝔼) 2 :=
    le_of_tendsto_of_tendsto ((hcLow _ ⟨hρ_in, hφ_in⟩).tendsto.comp hpair_t) ht_tend
      (Filter.Eventually.of_forall fun n => by
        have h1 := (hq_seq (ψ n)).2.2.1; rw [hq_r (ψ n)] at h1; exact h1.le)
  have hhi_le : (Q z₀ : 𝔼) 2 ≤ otherHalfSubBandUpper u g k₁ (ρstar, φ_lim) :=
    le_of_tendsto_of_tendsto ht_tend ((hcHi _ ⟨hρ_in, hφ_in⟩).tendsto.comp hpair_t)
      (Filter.Eventually.of_forall fun n => by
        have h1 := (hq_seq (ψ n)).2.2.2; rw [hq_r (ψ n)] at h1; exact h1.le)
  have hlow_lt : otherHalfSubBandLower u g k₁ (ρstar, φ_lim) < (Q z₀ : 𝔼) 2 := by
    refine lt_of_le_of_ne hlow_le fun heq => ?_
    unfold otherHalfSubBandLower at heq
    split_ifs at heq with hkm
    · obtain ⟨qm, hqm⟩ := hG_on_Y ⟨k₁.1, hkm⟩ (ρstar, φ_lim) ⟨hρ_in, hφ_in⟩
      exact avoidY z₀ hz₀_ball qm (by rw [hz₀_map, ← heq, hqm])
    · obtain ⟨qm, hqm⟩ := hU_on_Y (ρstar, φ_lim + 2 * Real.pi)
        ⟨⟨hρ_in.1.le, hρ_in.2.le⟩, ⟨by linarith [hφ_in.1, Real.pi_pos], by linarith [hφ_in.2]⟩⟩
      apply avoidY z₀ hz₀_ball qm
      rw [hz₀_map, ← heq, hqm]
      congr 1; ext i; fin_cases i
      · change ρstar * Real.cos φ_lim = ρstar * Real.cos (φ_lim + 2 * Real.pi); rw [Real.cos_add_two_pi]
      · change ρstar * Real.sin φ_lim = ρstar * Real.sin (φ_lim + 2 * Real.pi); rw [Real.sin_add_two_pi]
      · rfl
  have hhi_lt : (Q z₀ : 𝔼) 2 < otherHalfSubBandUpper u g k₁ (ρstar, φ_lim) := by
    refine lt_of_le_of_ne hhi_le fun heq => ?_
    unfold otherHalfSubBandUpper at heq
    split_ifs at heq with hk0
    · obtain ⟨qm, hqm⟩ := hU_on_Y (ρstar, φ_lim)
        ⟨⟨hρ_in.1.le, hρ_in.2.le⟩, ⟨hφ_in.1.le, by linarith [hφ_in.2, Real.pi_pos]⟩⟩
      exact avoidY z₀ hz₀_ball qm (by rw [hz₀_map, heq, hqm])
    · obtain ⟨qm, hqm⟩ := hG_on_Y ⟨k₁.1 - 1, by omega⟩ (ρstar, φ_lim) ⟨hρ_in, hφ_in⟩
      exact avoidY z₀ hz₀_ball qm (by rw [hz₀_map, heq, hqm])
  have hz₀_sub : (ρstar, φ_lim, (Q z₀ : 𝔼) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁ :=
    ⟨hρ_in, hφ_in, hlow_lt, hhi_lt⟩
  -- Since `Q z₀ ∉ F₁`, `|φ_lim - φ₁| = π`, so `φ_lim = φ₁ + 1 * π` or `φ_lim = φ₁ + (-1) * π`!
  have hφ_eq_pm : φ_lim = φ₁ + (1 : ℝ) * Real.pi ∨ φ_lim = φ₁ + (-1 : ℝ) * Real.pi := by
    have hge : Real.pi ≤ |φ_lim - φ₁| := by
      by_contra hlt; push Not at hlt
      exact hz₀_notF1 ⟨otherHalfBandMap (ρstar, φ_lim, (Q z₀ : 𝔼) 2),
        ⟨(ρstar, φ_lim, (Q z₀ : 𝔼) 2), ⟨hz₀_sub, hlt⟩, rfl⟩, hz₀_map.symm⟩
    have hle : |φ_lim - φ₁| ≤ Real.pi := abs_le.mpr ⟨by linarith [hφ_lim_Icc.1], by linarith [hφ_lim_Icc.2]⟩
    have habs : |φ_lim - φ₁| = Real.pi := le_antisymm hle hge
    rcases abs_eq Real.pi_pos.le |>.mp habs with hpos | hneg
    · left; linarith
    · right; linarith
  let p₀ : barrierRegularLocus Q :=
    ⟨z₀, show z₀ ∈ (barrierRegularLocus Q : Set ℂ) by rw [hReg]; exact hz₀_ball⟩
  rcases hφ_eq_pm with hdir1 | hdirm1
  · rw [hdir1] at hz₀_sub hz₀_map
    exact otherHalf_lemmaB_spiral_contradiction continuousY properY regular minimal flat hγ hq hQ
      core harmonic hReg hS hU_on_Y hG_on_Y avoidY hk_ne hρ_pos hr_in hr_out hφ₁_in hφ₂_in
      hγ_cover hbd_rho hH_pos hH_le hV_unit hV_tilt hSlab (Or.inl rfl) p₀ hz₀_sub hz₀_map
  · rw [hdirm1] at hz₀_sub hz₀_map
    exact otherHalf_lemmaB_spiral_contradiction continuousY properY regular minimal flat hγ hq hQ
      core harmonic hReg hS hU_on_Y hG_on_Y avoidY hk_ne hρ_pos hr_in hr_out hφ₁_in hφ₂_in
      hγ_cover hbd_rho hH_pos hH_le hV_unit hV_tilt hSlab (Or.inr rfl) p₀ hz₀_sub hz₀_map

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalfLemmaBTrap_isOpen
#print axioms TwoAxisHelicoid.otherHalf_lemmaB
