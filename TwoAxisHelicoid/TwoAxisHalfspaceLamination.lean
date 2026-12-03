import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
import TwoAxisHelicoid.TwoFamilyMinimalContact
import TwoAxisHelicoid.ScaledCatenoidMinimal
import TwoAxisHelicoid.HarmonicLocalMaximum

/-!
# Track A2-5b: Hoffman–Meeks Halfspace Lamination Theorem for Blowdown Regular Atlases

This module proves the full **Hoffman–Meeks Halfspace Theorem** for any nonempty closed
leaf-saturated regular subset `F ⊆ L \ S` of a blowdown regular atlas `A : BlowdownRegularAtlas`
lying in a closed halfspace `{y : E3 | c₀ ≤ ⟪y, n₀⟫}` (zero `TraceData`, pure standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **`exists_orthogonal_frame_sending_normal_to_e3`**:
   explicit construction of an orthogonal linear equivalence `T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)`
   with `T.symm ![0, 0, 1] = n₀.ofLp` and `∀ y : E3, T y.ofLp 2 = ⟪y, n₀⟫`.
2. **`leaf_height_const_of_ge_and_attained`**:
   harmonic strong minimum principle along any blowdown regular leaf `A.leaf p₀`: if
   `∀ y ∈ A.leaf p₀, h₀ ≤ ⟪y, n₀⟫` and `⟪p₀, n₀⟫ = h₀`, then `A.leaf p₀` lies in `{⟪y, n₀⟫ = h₀}`
   and every tangent plane along `A.leaf p₀` is orthogonal to `n₀`.
3. **`closed_regular_subset_halfspace_contains_plane`** &
   **`closed_regular_subset_upper_halfspace_contains_plane`**:
   every nonempty closed leaf-saturated subset `F ⊆ L \ S` contained in a closed halfspace
   `{y | c₀ ≤ ⟪y, n₀⟫}` (resp. `{y | ⟪y, n₀⟫ ≤ c₀}`) contains an **entire** flat blowdown plane
   `IsFlatBlowdownPlane A n₀ h₀` with `{y | ⟪y, n₀⟫ = h₀} ⊆ F`.
   - Case 1 (infimum height `h₀` attained in `F`): strong minimum principle + open-and-closed
     continuation on the affine plane `{⟪y, n₀⟫ = h₀}`.
   - Case 2 (`h₀` strictly unattained on `F`): vertical translation family of downward truncated
     catenoids `G(h, z) = h₀ • n₀ + T⁻¹(![0, 0, h] + t₀ • standardCatenoid z)` + first-contact
     rigidity (`two_minimal_families_first_contact`) + continuation on the connected open strip
     `(-U₀, 0) × ℝ` reaching the `F`-free neck ball `ball (h₀ • n₀) (2 * ε₀)` → contradiction!
4. **`closed_regular_subset_two_axis_halfspace_normal`**:
   for a normalized two-axis surface (`x1Axis ∪ x3Axis ⊆ range s.position`), any nonempty closed
   leaf-saturated regular subset `F ⊆ L \ S` contained in `{y | c₀ ≤ ⟪y, n₀⟫}` with `0 < c₀`
   forces `n₀ = ±e₁ ∨ n₀ = ±e₃`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "E3" => SurfaceEuclideanSpace

/-! ### Part 1: Explicit Orthogonal Frame Sending Any Unit Normal `n₀` to `e₃` -/

private lemma inner_eq_dot_e3 (x y : E3) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dot_e3 (x : E3) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot_e3]

private lemma cross_orth_left (a b : Fin 3 → ℝ) : crossProduct a b ⬝ᵥ a = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp [crossProduct]
  ring

private lemma cross_orth_right (a b : Fin 3 → ℝ) : crossProduct a b ⬝ᵥ b = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp [crossProduct]
  ring

private lemma cross_norm_sq (a b : Fin 3 → ℝ) :
    crossProduct a b ⬝ᵥ crossProduct a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  rw [dotProduct, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [crossProduct]
  ring

/-- Given any unit vector `n₀ : E3`, construct an explicit orthogonal equivalence
`T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)` with `T.symm ![0, 0, 1] = n₀.ofLp` and
`∀ y : E3, T y.ofLp 2 = ⟪y, n₀⟫`. -/
theorem exists_orthogonal_frame_sending_normal_to_e3 {n₀ : E3} (hn₀ : ‖n₀‖ = 1) :
    ∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      (∀ u v : Fin 3 → ℝ, T u ⬝ᵥ T v = u ⬝ᵥ v) ∧
      T.symm ![0, 0, 1] = n₀.ofLp ∧
      ∀ y : E3, T y.ofLp 2 = ⟪y, n₀⟫ := by
  have hn₀_dot : n₀.ofLp ⬝ᵥ n₀.ofLp = 1 := by
    rw [← norm_sq_eq_dot_e3, hn₀, one_pow]
  have hn₀_sq : (n₀.ofLp 0) ^ 2 + (n₀.ofLp 1) ^ 2 + (n₀.ofLp 2) ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn₀_dot
  let w : E3 := if |n₀.ofLp 0| ≤ 1 / 2 then coordinateToEuclidean ![1, 0, 0]
    else coordinateToEuclidean ![0, 1, 0]
  have hw_unit : ‖w‖ = 1 := by
    dsimp only [w]
    split_ifs
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_sq_eq_dot_e3]; norm_num [dotProduct, Fin.sum_univ_three]
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_sq_eq_dot_e3]; norm_num [dotProduct, Fin.sum_univ_three]
  have hw_dot_lt : ⟪w, n₀⟫ ^ 2 < 1 := by
    dsimp only [w]
    split_ifs with h0
    · have hinner : ⟪coordinateToEuclidean ![1, 0, 0], n₀⟫ = n₀.ofLp 0 := by
        rw [inner_eq_dot_e3]; simp [dotProduct, Fin.sum_univ_three]
      rw [hinner, ← sq_abs]
      nlinarith [abs_nonneg (n₀.ofLp 0)]
    · have hinner : ⟪coordinateToEuclidean ![0, 1, 0], n₀⟫ = n₀.ofLp 1 := by
        rw [inner_eq_dot_e3]; simp [dotProduct, Fin.sum_univ_three]
      rw [hinner]
      push Not at h0
      have h0sq : (1 / 4 : ℝ) < (n₀.ofLp 0) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (n₀.ofLp 0)]
      nlinarith [sq_nonneg (n₀.ofLp 2)]
  let u₁ : E3 := w - ⟪w, n₀⟫ • n₀
  have hu₁_orth : ⟪u₁, n₀⟫ = 0 := by
    dsimp only [u₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one, sub_self]
  have hu₁_norm_sq : ‖u₁‖ ^ 2 = 1 - ⟪w, n₀⟫ ^ 2 := by
    dsimp only [u₁]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_unit, hn₀,
      real_inner_comm n₀ w]
    ring
  have hu₁_pos : 0 < ‖u₁‖ := by
    have hpos : 0 < ‖u₁‖ ^ 2 := by linarith
    exact norm_pos_iff.mpr fun h0 => by rw [h0, norm_zero, zero_pow two_ne_zero] at hpos; linarith
  let b₀ : E3 := ‖u₁‖⁻¹ • u₁
  let b₁ : E3 := coordinateToEuclidean (crossProduct n₀.ofLp b₀.ofLp)
  let b₂ : E3 := n₀
  have hb₀_dot : b₀.ofLp ⬝ᵥ b₀.ofLp = 1 := by
    rw [← norm_sq_eq_dot_e3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₁_pos),
      inv_mul_cancel₀ hu₁_pos.ne', one_pow]
  have hb₀_b₂ : b₀.ofLp ⬝ᵥ b₂.ofLp = 0 := by
    rw [← inner_eq_dot_e3]; dsimp only [b₀, b₂]
    rw [real_inner_smul_left, hu₁_orth, mul_zero]
  have hb₁_b₂ : b₁.ofLp ⬝ᵥ b₂.ofLp = 0 := cross_orth_left n₀.ofLp b₀.ofLp
  have hb₁_b₀ : b₁.ofLp ⬝ᵥ b₀.ofLp = 0 := cross_orth_right n₀.ofLp b₀.ofLp
  have hb₁_dot : b₁.ofLp ⬝ᵥ b₁.ofLp = 1 := by
    change crossProduct n₀.ofLp b₀.ofLp ⬝ᵥ crossProduct n₀.ofLp b₀.ofLp = 1
    rw [cross_norm_sq, hn₀_dot, hb₀_dot, dotProduct_comm n₀.ofLp b₀.ofLp, hb₀_b₂]
    norm_num
  have hb₂_dot : b₂.ofLp ⬝ᵥ b₂.ofLp = 1 := hn₀_dot
  -- Build the matrix `M` whose rows are `b₀, b₁, b₂` (`M * Mᵀ = 1`, hence `Mᵀ * M = 1`)!
  let rows : Fin 3 → Fin 3 → ℝ := ![b₀.ofLp, b₁.ofLp, b₂.ofLp]
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => rows i j
  have hMMt : M * Mᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (rows i) ⬝ᵥ (rows j) = if i = j then 1 else 0
    fin_cases i <;> fin_cases j <;> dsimp [rows]
    · exact hb₀_dot
    · rw [dotProduct_comm]; exact hb₁_b₀
    · exact hb₀_b₂
    · exact hb₁_b₀
    · exact hb₁_dot
    · exact hb₁_b₂
    · rw [dotProduct_comm]; exact hb₀_b₂
    · rw [dotProduct_comm]; exact hb₁_b₂
    · exact hb₂_dot
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin M
  let g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin Mᵀ
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext; intro v
    change M.mulVec (Mᵀ.mulVec v) = v
    rw [Matrix.mulVec_mulVec, hMMt, Matrix.one_mulVec]
  have hsurj : Surjective f :=
    Function.RightInverse.surjective (fun v => congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => L v) hfg)
  have hinj : Injective f := LinearMap.injective_iff_surjective.mpr hsurj
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext; intro v
    apply hinj
    have h1 := congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => L (f v)) hfg
    exact h1
  let T_lin : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap f g hfg hgf
  let T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := T_lin.toContinuousLinearEquiv
  refine ⟨T, ?_, ?_, ?_⟩
  · intro u v
    change M.mulVec u ⬝ᵥ M.mulVec v = u ⬝ᵥ v
    have hgf_u : Mᵀ.mulVec (M.mulVec u) = u :=
      congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => L u) hgf
    have htrans : (M.mulVec u) ⬝ᵥ (M.mulVec v) = (Mᵀ.mulVec (M.mulVec u)) ⬝ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [htrans, hgf_u]
  · change Mᵀ.mulVec ![0, 0, 1] = n₀.ofLp
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
    simp [M, rows, b₂]
  · intro y
    change M.mulVec y.ofLp 2 = ⟪y, n₀⟫
    rw [inner_eq_dot_e3, dotProduct_comm]
    simp [M, rows, Matrix.mulVec, dotProduct, Fin.sum_univ_three, b₂]

/-! ### Part 2: Harmonic Strong Minimum Principle Along a Regular Blowdown Leaf -/

private lemma patch_height_harmonic {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {L : Set E3} {u : E3} (P : ActualRegularLimitPatch s a l L u) (n₀ : E3)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 4096)) :
    HarmonicAt (fun z => ⟪coordinateToEuclidean (P.position z), n₀⟫) w := by
  let Llin : (Fin 3 → ℝ) →L[ℝ] ℝ := (innerSL ℝ n₀).comp coordinateToEuclidean.toContinuousLinearMap
  have heq : (fun z => ⟪coordinateToEuclidean (P.position z), n₀⟫) = fun z => Llin (P.position z) := by
    funext z
    change ⟪coordinateToEuclidean (P.position z), n₀⟫ = ⟪n₀, coordinateToEuclidean (P.position z)⟫
    exact real_inner_comm _ _
  rw [heq]
  exact (P.harmonic w hw).comp_CLM Llin

/-- **Strong Minimum Principle Along a Blowdown Regular Leaf**:
if `p₀ ∈ L \ S`, `∀ y ∈ A.leaf p₀, h₀ ≤ ⟪y, n₀⟫`, and `⟪p₀, n₀⟫ = h₀`, then the entire leaf
`A.leaf p₀` lies in the affine plane `{y : E3 | ⟪y, n₀⟫ = h₀}` and has every tangent plane
orthogonal to `n₀`. -/
theorem leaf_height_const_of_ge_and_attained {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) {p₀ : E3} (hp₀ : p₀ ∈ L \ S)
    {n₀ : E3} {h₀ : ℝ}
    (hge : ∀ y ∈ A.leaf p₀, h₀ ≤ ⟪y, n₀⟫) (hatt : ⟪p₀, n₀⟫ = h₀) :
    (∀ y ∈ A.leaf p₀, ⟪y, n₀⟫ = h₀) ∧
    (∀ y ∈ A.leaf p₀, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0) := by
  -- Step 1: Show `⟪y, n₀⟫ = h₀` propagates across every `directStep` (both directions)!
  have hstep_prop : ∀ u v : E3, A.directStep u v → u ∈ A.leaf p₀ →
      (⟪u, n₀⟫ = h₀ ↔ ⟪v, n₀⟫ = h₀) := by
    intro u v hds hu_leaf
    obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, ζ, hζ_ball, hPζ⟩ := hds
    let P := A.patches u hu_reg
    let φ : ℂ → ℝ := fun z => ⟪coordinateToEuclidean (P.position z), n₀⟫
    have hball_in_leaf : ∀ z ∈ ball (0 : ℂ) r, coordinateToEuclidean (P.position z) ∈ A.leaf p₀ := by
      intro z hz
      exact Relation.EqvGen.trans p₀ u _ hu_leaf
        (Relation.EqvGen.rel _ _ ⟨hu_reg, hreg_ball z hz, r, hr_pos, hr_le, hreg_ball, z, hz, rfl⟩)
    have hball_ge : ∀ z ∈ ball (0 : ℂ) r, h₀ ≤ φ z := fun z hz => hge _ (hball_in_leaf z hz)
    have hball_cont : ContinuousOn φ (ball (0 : ℂ) r) := by
      intro z hz
      exact ((innerSL ℝ n₀).continuous.comp coordinateToEuclidean.continuous).continuousAt.comp
        (P.analytic z (ball_subset_ball hr_le hz)).continuousAt |>.congr
        (Eventually.of_forall fun w => by change ⟪n₀, coordinateToEuclidean (P.position w)⟫ = _; exact real_inner_comm _ _)
        |>.continuousWithinAt
    have hconst_of_mem : ∀ z₀ ∈ ball (0 : ℂ) r, φ z₀ = h₀ → ∀ z ∈ ball (0 : ℂ) r, φ z = h₀ := by
      intro z₀ hz₀ hφ0
      let Z₁ : Set ℂ := {z ∈ ball (0 : ℂ) r | φ z = h₀}
      let Z₂ : Set ℂ := {z ∈ ball (0 : ℂ) r | φ z ≠ h₀}
      have hZ₁_open : IsOpen Z₁ := by
        rw [isOpen_iff_mem_nhds]
        intro w ⟨hw_ball, hw_eq⟩
        have hharm : HarmonicAt (fun z => -φ z) w :=
          (patch_height_harmonic P n₀ (ball_subset_ball hr_le hw_ball)).neg
        have hmax : IsLocalMax (fun z => -φ z) w := by
          filter_upwards [isOpen_ball.mem_nhds hw_ball] with z hz
          change -φ z ≤ -φ w
          rw [hw_eq]; exact neg_le_neg (hball_ge z hz)
        have hconst := harmonic_eventually_constant_at_local_max hharm hmax
        filter_upwards [isOpen_ball.mem_nhds hw_ball, hconst] with z hz hneg
        exact ⟨hz, by linarith [show -φ z = -φ w from hneg]⟩
      have hZ₂_open : IsOpen Z₂ := by
        rw [isOpen_iff_mem_nhds]
        intro w ⟨hw_ball, hw_ne⟩
        have hcont_at : ContinuousAt φ w := hball_cont.continuousAt (isOpen_ball.mem_nhds hw_ball)
        have hne_ev : ∀ᶠ z in 𝓝 w, φ z ≠ h₀ := hcont_at.eventually_ne hw_ne
        filter_upwards [isOpen_ball.mem_nhds hw_ball, hne_ev] with z hz hne
        exact ⟨hz, hne⟩
      intro z hz
      by_contra hne
      have hsub : ball (0 : ℂ) r ⊆ Z₁ ∪ Z₂ := fun w hw => by
        by_cases h : φ w = h₀
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      have hne₁ : (ball (0 : ℂ) r ∩ Z₁).Nonempty := ⟨z₀, hz₀, hz₀, hφ0⟩
      have hne₂ : (ball (0 : ℂ) r ∩ Z₂).Nonempty := ⟨z, hz, hz, hne⟩
      obtain ⟨w, _, hw₁, hw₂⟩ := (convex_ball (0 : ℂ) r).isPreconnected Z₁ Z₂ hZ₁_open hZ₂_open hsub hne₁ hne₂
      exact hw₂.2 hw₁.2
    have hφ_zero : φ 0 = ⟪u, n₀⟫ := by dsimp only [φ]; rw [P.center]
    have hφ_zeta : φ ζ = ⟪v, n₀⟫ := by dsimp only [φ]; rw [hPζ]
    constructor
    · intro hu
      rw [← hφ_zeta]
      exact hconst_of_mem 0 (mem_ball_self hr_pos) (hφ_zero.trans hu) ζ hζ_ball
    · intro hv
      rw [← hφ_zero]
      exact hconst_of_mem ζ hζ_ball (hφ_zeta.trans hv) 0 (mem_ball_self hr_pos)
  -- Step 2: Induct along `A.leafRel`!
  have hrel_iff : ∀ u v, A.leafRel u v → u ∈ A.leaf p₀ → (⟪u, n₀⟫ = h₀ ↔ ⟪v, n₀⟫ = h₀) := by
    intro u v huv
    induction huv with
    | rel u v hds => exact hstep_prop u v hds
    | refl u => intro _; exact Iff.rfl
    | symm u v huv ih =>
      intro hv
      have hu : u ∈ A.leaf p₀ := Relation.EqvGen.trans p₀ v u hv (Relation.EqvGen.symm _ _ huv)
      exact (ih hu).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu
      have hv : v ∈ A.leaf p₀ := Relation.EqvGen.trans p₀ u v hu huv
      exact (ih1 hu).trans (ih2 hv)
  have hconst_leaf : ∀ y ∈ A.leaf p₀, ⟪y, n₀⟫ = h₀ := fun y hy =>
    (hrel_iff p₀ y hy (A.mem_leaf_self p₀)).mp hatt
  refine ⟨hconst_leaf, ?_⟩
  -- Step 3: Differentiate the constant height along each regular patch `A.patches y hy`!
  intro y hy v hv
  have hy_reg : y ∈ L \ S := A.leaf_subset_regular hp₀ hy
  obtain ⟨r, hr_pos, hr_le, _, hleaf_ball⟩ :=
    A.leaf_contains_patch_nbhd hy_reg (A.mem_leaf_self y) (A.patches y hy_reg)
  let P := A.patches y hy_reg
  let Llin : (Fin 3 → ℝ) →L[ℝ] ℝ := (innerSL ℝ n₀).comp coordinateToEuclidean.toContinuousLinearMap
  have hφ_const : (fun z => Llin (P.position z)) =ᶠ[𝓝 (0 : ℂ)] fun _ => h₀ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr_pos] with z hz
    change ⟪n₀, coordinateToEuclidean (P.position z)⟫ = h₀
    rw [real_inner_comm]
    exact hconst_leaf _ (Relation.EqvGen.trans p₀ y _ hy (hleaf_ball z hz).1)
  have hfd0 : fderiv ℝ (fun z => Llin (P.position z)) 0 = 0 := by
    rw [hφ_const.fderiv_eq, fderiv_const_apply]
  have hfd_comp : fderiv ℝ (fun z => Llin (P.position z)) 0 =
      Llin.comp (fderiv ℝ P.position 0) :=
    (Llin.hasFDerivAt.comp 0
      (P.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))).differentiableAt.hasFDerivAt).fderiv
  have hv_ran : v ∈ (fderiv ℝ P.position 0).range := by
    rwa [A.tangentPlane_eq_of_patch hy_reg P (mem_ball_self (by norm_num)) P.center]
  obtain ⟨dir, rfl⟩ := hv_ran
  have hzero := congrArg (fun M : ℂ →L[ℝ] ℝ => M dir) (hfd_comp.symm.trans hfd0)
  change ⟪n₀, coordinateToEuclidean (fderiv ℝ P.position 0 dir)⟫ = 0 at hzero
  rwa [real_inner_comm] at hzero

/-! ### Part 3: Auxiliary Estimates for the Downward Catenoid Barrier -/

private lemma cosh_gt_quarter_sq {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 < Real.cosh u := by
  have hexp_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hneg_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [Real.cosh_eq]
  linarith

private lemma standardCatenoid_periodic_im (z : ℂ) (k : ℤ) :
    standardCatenoid (z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I) = standardCatenoid z := by
  rw [standardCatenoid_coordinates, standardCatenoid_coordinates]
  have hre : (z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I).re = z.re := by simp
  have him : (z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I).im = z.im + (k : ℝ) * (2 * Real.pi) := by simp
  rw [hre, him, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma exists_angle_in_Icc_two_pi (x y : ℝ) (_hpos : 0 < x ^ 2 + y ^ 2) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (x ^ 2 + y ^ 2) * Real.cos θ = x ∧
      Real.sqrt (x ^ 2 + y ^ 2) * Real.sin θ = y := by
  let w : ℂ := ⟨x, y⟩
  have hnorm : ‖w‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [w, sq]
  let θ₀ : ℝ := Complex.arg w
  have hcos₀ : ‖w‖ * Real.cos θ₀ = x := Complex.norm_mul_cos_arg w
  have hsin₀ : ‖w‖ * Real.sin θ₀ = y := Complex.norm_mul_sin_arg w
  have harg_b := Complex.neg_pi_lt_arg w
  have harg_u := Complex.arg_le_pi w
  by_cases h0 : 0 ≤ θ₀
  · refine ⟨θ₀, ⟨h0, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · rwa [← hnorm]
    · rwa [← hnorm]
  · push Not at h0
    refine ⟨θ₀ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi, ← hnorm]; exact hcos₀
    · rw [Real.sin_add_two_pi, ← hnorm]; exact hsin₀

private lemma affine_plane_isPreconnected (n₀ : E3) (h₀ : ℝ) :
    IsPreconnected {y : E3 | ⟪y, n₀⟫ = h₀} := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  change ⟪a • x + b • y, n₀⟫ = h₀
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
  calc a * h₀ + b * h₀ = (a + b) * h₀ := by ring
    _ = 1 * h₀ := by rw [hab]
    _ = h₀ := one_mul h₀

/-! ### Part 4: Hoffman–Meeks Halfspace Lamination Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Hoffman–Meeks Halfspace Lamination Theorem**:
if `F ⊆ L \ S` is nonempty, closed in `ℝ³`, leaf-saturated (`∀ y ∈ F, A.leaf y ⊆ F`), and
contained in a closed halfspace `{y : E3 | c₀ ≤ ⟪y, n₀⟫}` (`‖n₀‖ = 1`), then `F` contains an
**entire** flat blowdown plane `{y : E3 | ⟪y, n₀⟫ = h₀}` (`c₀ ≤ h₀`) with
`IsFlatBlowdownPlane A n₀ h₀`. -/
theorem closed_regular_subset_halfspace_contains_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_sub : F ⊆ L \ S) (hF_closed : IsClosed F)
    (hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hF_half : ∀ y ∈ F, c₀ ≤ ⟪y, n₀⟫) :
    ∃ h₀ : ℝ, c₀ ≤ h₀ ∧ IsFlatBlowdownPlane A n₀ h₀ ∧ {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ F := by
  let H_set : Set ℝ := (fun y : E3 => ⟪y, n₀⟫) '' F
  have hH_ne : H_set.Nonempty := hF_ne.image _
  have hH_bdd : BddBelow H_set := ⟨c₀, by rintro _ ⟨y, hy, rfl⟩; exact hF_half y hy⟩
  let h₀ : ℝ := sInf H_set
  have hc₀_le : c₀ ≤ h₀ := le_csInf hH_ne (by rintro _ ⟨y, hy, rfl⟩; exact hF_half y hy)
  have hF_ge : ∀ y ∈ F, h₀ ≤ ⟪y, n₀⟫ := fun y hy => csInf_le hH_bdd ⟨y, hy, rfl⟩
  -- Split on whether the infimum height `h₀` is attained on `F`!
  by_cases hatt : ∃ p₀ ∈ F, ⟪p₀, n₀⟫ = h₀
  · -- **Case 1**: `h₀` is attained at `p₀ ∈ F`!
    obtain ⟨p₀, hp₀_F, hp₀_h⟩ := hatt
    have hp₀_reg : p₀ ∈ L \ S := hF_sub hp₀_F
    obtain ⟨hleaf_plane, hleaf_tan⟩ :=
      leaf_height_const_of_ge_and_attained A hp₀_reg (fun y hy => hF_ge y (hF_sat p₀ hp₀_F hy)) hp₀_h
    -- Show `A.leaf p₀ = {y : E3 | ⟪y, n₀⟫ = h₀}` by connectedness of the affine plane!
    let P_h : Set E3 := {y : E3 | ⟪y, n₀⟫ = h₀}
    have hP_conn : IsPreconnected P_h := affine_plane_isPreconnected n₀ h₀
    have hleaf_sub_P : A.leaf p₀ ⊆ P_h := hleaf_plane
    have hleaf_open_P : ∃ U : Set E3, IsOpen U ∧ A.leaf p₀ = U ∩ P_h := by
      have hopen := A.leaf_open_in_plane_of_constant_normal hp₀_reg hn₀ hleaf_tan
      rw [hp₀_h] at hopen
      exact hopen
    -- Show `A.leaf p₀` is ALSO relatively closed in `P_h` (so `P_h \ A.leaf p₀` is relatively open)!
    have hleaf_closed_in_P : ∀ q ∈ P_h, q ∈ closure (A.leaf p₀) → q ∈ A.leaf p₀ := by
      intro q hq_P hq_cl
      have hq_F : q ∈ F := hF_closed.closure_subset (closure_mono (hF_sat p₀ hp₀_F) hq_cl)
      have hq_reg : q ∈ L \ S := hF_sub hq_F
      obtain ⟨_, hq_tan⟩ :=
        leaf_height_const_of_ge_and_attained A hq_reg (fun y hy => hF_ge y (hF_sat q hq_F hy)) hq_P
      obtain ⟨Uq, hUq_open, hUq_eq⟩ := A.leaf_open_in_plane_of_constant_normal hq_reg hn₀ hq_tan
      have hq_Uq : q ∈ Uq := by
        have hq_mem : q ∈ Uq ∩ {y : E3 | ⟪y, n₀⟫ = ⟪q, n₀⟫} := hUq_eq ▸ A.mem_leaf_self q
        exact hq_mem.1
      obtain ⟨w, hw_Uq, hw_leaf⟩ := mem_closure_iff.mp hq_cl Uq hUq_open hq_Uq
      have hw_Pq : w ∈ {y : E3 | ⟪y, n₀⟫ = ⟪q, n₀⟫} := by
        change ⟪w, n₀⟫ = ⟪q, n₀⟫
        rw [hleaf_plane w hw_leaf, hq_P]
      have hw_leaf_q : w ∈ A.leaf q := hUq_eq.symm ▸ ⟨hw_Uq, hw_Pq⟩
      exact Relation.EqvGen.trans p₀ w q hw_leaf (Relation.EqvGen.symm _ _ hw_leaf_q)
    have hP_sub_leaf : P_h ⊆ A.leaf p₀ := by
      obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := hleaf_open_P
      let U₂ : Set E3 := (closure (A.leaf p₀))ᶜ
      have hU₂_open : IsOpen U₂ := isClosed_closure.isOpen_compl
      intro q hq_P
      by_contra hnot
      have hq_U₂ : q ∈ U₂ := fun hcl => hnot (hleaf_closed_in_P q hq_P hcl)
      have hsub_union : P_h ⊆ U₁ ∪ U₂ := fun y hy => by
        by_cases hy_in : y ∈ A.leaf p₀
        · exact Or.inl (hU₁_eq ▸ hy_in).1
        · exact Or.inr fun hcl => hy_in (hleaf_closed_in_P y hy hcl)
      have hne₁ : (P_h ∩ U₁).Nonempty := ⟨p₀, hp₀_h, (hU₁_eq ▸ A.mem_leaf_self p₀).1⟩
      have hne₂ : (P_h ∩ U₂).Nonempty := ⟨q, hq_P, hq_U₂⟩
      obtain ⟨w, hw_P, hw_U₁, hw_U₂⟩ := hP_conn U₁ U₂ hU₁_open hU₂_open hsub_union hne₁ hne₂
      have hw_leaf : w ∈ A.leaf p₀ := hU₁_eq.symm ▸ ⟨hw_U₁, hw_P⟩
      exact hw_U₂ (subset_closure hw_leaf)
    have hP_sub_F : P_h ⊆ F := hP_sub_leaf.trans (hF_sat p₀ hp₀_F)
    refine ⟨h₀, hc₀_le, ⟨hn₀, hP_sub_F.trans (hF_sub.trans Set.sdiff_subset), ⟨p₀, hp₀_reg, hp₀_h⟩, ?_⟩, hP_sub_F⟩
    intro y _ hy_P z hz v hv
    have hy_leaf : y ∈ A.leaf p₀ := hP_sub_leaf hy_P
    have hz_leaf : z ∈ A.leaf p₀ := Relation.EqvGen.trans p₀ y z hy_leaf hz
    exact hleaf_tan z hz_leaf v hv
  · -- **Case 2**: `h₀` is strictly unattained on `F` (`∀ y ∈ F, h₀ < ⟪y, n₀⟫`) → contradiction via catenoid barrier!
    exfalso
    have hF_gt : ∀ y ∈ F, h₀ < ⟪y, n₀⟫ := fun y hy =>
      lt_of_le_of_ne (hF_ge y hy) (fun heq => hatt ⟨y, hy, heq.symm⟩)
    obtain ⟨T, hT_orth, hT_e3, hT_proj⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
    have hT_symm_orth (u v : Fin 3 → ℝ) : T.symm u ⬝ᵥ T.symm v = u ⬝ᵥ v := by
      have h1 := hT_orth (T.symm u) (T.symm v)
      rw [T.apply_symm_apply, T.apply_symm_apply] at h1; exact h1.symm
    have hT_symm_norm_sq (v : Fin 3 → ℝ) :
        ‖coordinateToEuclidean (T.symm v)‖ ^ 2 = v ⬝ᵥ v := by
      rw [norm_sq_eq_dot_e3]; exact hT_symm_orth v v
    -- Base point `O₀ := h₀ • n₀` lies on `{⟪y, n₀⟫ = h₀}`, hence outside closed set `F`!
    let O₀ : E3 := h₀ • n₀
    have hO₀_h : ⟪O₀, n₀⟫ = h₀ := by
      dsimp only [O₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]
    have hO₀_notF : O₀ ∉ F := fun h => (hF_gt O₀ h).ne' hO₀_h
    obtain ⟨r_free, hr_free_pos, hr_free_disj⟩ :=
      Metric.mem_nhds_iff.mp (hF_closed.isOpen_compl.mem_nhds hO₀_notF)
    let ε₀ : ℝ := r_free / 2
    have hε₀_pos : 0 < ε₀ := half_pos hr_free_pos
    have hball_disj : ∀ y ∈ ball O₀ (2 * ε₀), y ∉ F := fun y hy =>
      hr_free_disj (by rw [mem_ball] at hy ⊢; dsimp [ε₀] at hy; linarith)
    -- Pick `p₁ ∈ F` with `h₀ < ⟪p₁, n₀⟫ < h₀ + ε₀ / 4`!
    have hlt_inf : h₀ < h₀ + ε₀ / 4 := by linarith
    obtain ⟨_, ⟨p₁, hp₁_F, rfl⟩, hp₁_lt⟩ := exists_lt_of_csInf_lt hH_ne hlt_inf
    have hp₁_gt : h₀ < ⟪p₁, n₀⟫ := hF_gt p₁ hp₁_F
    let v₁ : Fin 3 → ℝ := T (p₁.ofLp - O₀.ofLp)
    have hv₁_2 : v₁ 2 = ⟪p₁, n₀⟫ - h₀ := by
      change T (p₁ - O₀).ofLp 2 = ⟪p₁, n₀⟫ - h₀
      rw [hT_proj, inner_sub_left, hO₀_h]
    have hv₁_2_pos : 0 < v₁ 2 := by linarith
    have hv₁_2_lt : v₁ 2 < ε₀ / 4 := by linarith
    have hv₁_norm_ge : 2 * ε₀ ≤ ‖p₁ - O₀‖ := by
      by_contra hlt
      push Not at hlt
      exact hball_disj p₁ (by rwa [mem_ball, dist_eq_norm]) hp₁_F
    have hv₁_dot : (v₁ 0) ^ 2 + (v₁ 1) ^ 2 + (v₁ 2) ^ 2 = ‖p₁ - O₀‖ ^ 2 := by
      have h1 : v₁ ⬝ᵥ v₁ = (p₁.ofLp - O₀.ofLp) ⬝ᵥ (p₁.ofLp - O₀.ofLp) := hT_orth _ _
      rw [norm_sq_eq_dot_e3]
      simpa [dotProduct, Fin.sum_univ_three, sq] using h1
    let R₁ : ℝ := Real.sqrt ((v₁ 0) ^ 2 + (v₁ 1) ^ 2)
    have hR₁_sq_gt : ε₀ ^ 2 < (v₁ 0) ^ 2 + (v₁ 1) ^ 2 := by
      have hsq : (2 * ε₀) ^ 2 ≤ ‖p₁ - O₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hv₁_norm_ge 2
      have h2sq : (v₁ 2) ^ 2 < (ε₀ / 4) ^ 2 :=
        pow_lt_pow_left₀ hv₁_2_lt hv₁_2_pos.le two_ne_zero
      nlinarith
    have hR₁_pos : 0 < R₁ := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hε₀_pos])
    have hR₁_gt : ε₀ < R₁ := by
      rw [← Real.sqrt_sq hε₀_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hR₁_sq_gt
    -- Choose `u₁ > 0` large and set `t₀ := R₁ / Real.cosh u₁` (zero `arcosh` needed!)!
    let u₁ : ℝ := max 2 (8 * R₁ / ε₀) + 1
    have hu₁_ge2 : 2 < u₁ := by dsimp [u₁]; linarith [le_max_left (2 : ℝ) (8 * R₁ / ε₀)]
    have hu₁_pos : 0 < u₁ := by linarith
    have hu₁_big : 8 * R₁ / ε₀ < u₁ := by dsimp [u₁]; linarith [le_max_right (2 : ℝ) (8 * R₁ / ε₀)]
    let t₀ : ℝ := R₁ / Real.cosh u₁
    have hcosh_pos : 0 < Real.cosh u₁ := Real.cosh_pos u₁
    have ht₀_pos : 0 < t₀ := div_pos hR₁_pos hcosh_pos
    have ht₀_cosh : t₀ * Real.cosh u₁ = R₁ := div_mul_cancel₀ R₁ hcosh_pos.ne'
    have ht₀_u₁_lt : t₀ * u₁ < ε₀ / 2 := by
      have hcs : u₁ ^ 2 / 4 < Real.cosh u₁ := cosh_gt_quarter_sq hu₁_pos.le
      have hmul1 : t₀ * u₁ = R₁ * u₁ / Real.cosh u₁ := by dsimp [t₀]; ring
      rw [hmul1, div_lt_iff₀ hcosh_pos]
      have hR1 : 8 * R₁ < u₁ * ε₀ := (div_lt_iff₀ hε₀_pos).mp hu₁_big
      nlinarith [mul_lt_mul_of_pos_right hR1 hu₁_pos]
    have ht₀_lt : t₀ < ε₀ / 2 := by nlinarith [ht₀_pos, hu₁_ge2, ht₀_u₁_lt]
    let U₀ : ℝ := ε₀ / t₀
    have hU₀_pos : 0 < U₀ := div_pos hε₀_pos ht₀_pos
    have hu₁_lt_U₀ : u₁ < U₀ := by
      dsimp [U₀]; rw [lt_div_iff₀ ht₀_pos]; linarith
    -- Define the downward catenoid family `G(h, z)` and its Euclidean image `G_E(h, z)`!
    let G : ℝ × ℂ → Fin 3 → ℝ := fun p =>
      O₀.ofLp + T.symm (![0, 0, p.1] + t₀ • standardCatenoid p.2)
    let G_E : ℝ × ℂ → E3 := fun p => coordinateToEuclidean (G p)
    have hG_height (h : ℝ) (z : ℂ) : ⟪G_E (h, z), n₀⟫ = h₀ + h + t₀ * z.re := by
      have h1 : ⟪G_E (h, z), n₀⟫ = T (G (h, z)) 2 := (hT_proj (G_E (h, z))).symm
      rw [h1]
      have hTG : T (G (h, z)) = T O₀.ofLp + (![0, 0, h] + t₀ • standardCatenoid z) := by
        dsimp only [G]; rw [map_add, T.apply_symm_apply]
      rw [hTG]
      have hTO : T O₀.ofLp 2 = h₀ := (hT_proj O₀).trans hO₀_h
      have hcat2 : standardCatenoid z 2 = z.re := (standardCatenoid_radius_height z).2
      change T O₀.ofLp 2 + (h + t₀ * standardCatenoid z 2) = h₀ + h + t₀ * z.re
      rw [hTO, hcat2]; ring
    have hG_dist_neck (h : ℝ) (z : ℂ) (hz : z.re = 0) :
        ‖G_E (h, z) - O₀‖ ^ 2 = t₀ ^ 2 + h ^ 2 := by
      have hsub : G_E (h, z) - O₀ = coordinateToEuclidean (T.symm (![0, 0, h] + t₀ • standardCatenoid z)) := by
        ext i; simp [G_E, G]
      rw [hsub, hT_symm_norm_sq]
      obtain ⟨hr_sq, hh_eq⟩ := standardCatenoid_radius_height z
      rw [hz, Real.cosh_zero, one_pow] at hr_sq
      rw [hz] at hh_eq
      rw [dotProduct, Fin.sum_univ_three]
      change (0 + t₀ * standardCatenoid z 0) * (0 + t₀ * standardCatenoid z 0) +
        (0 + t₀ * standardCatenoid z 1) * (0 + t₀ * standardCatenoid z 1) +
        (h + t₀ * standardCatenoid z 2) * (h + t₀ * standardCatenoid z 2) = t₀ ^ 2 + h ^ 2
      rw [hh_eq]
      nlinarith
    have hG_periodic (h : ℝ) (z : ℂ) (k : ℤ) :
        G_E (h, z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I) = G_E (h, z) := by
      dsimp only [G_E, G]
      rw [standardCatenoid_periodic_im]
    -- Compact rectangle `K = [-U₀, 0] × [0, 2π]`!
    let K : Set ℂ := {z : ℂ | z.re ∈ Icc (-U₀) 0 ∧ z.im ∈ Icc 0 (2 * Real.pi)}
    have hK_comp : IsCompact K := by
      have h1 : IsCompact (Icc (-U₀) 0 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        isCompact_Icc.prod isCompact_Icc
      have heq : K = Complex.equivRealProdCLM.symm '' (Icc (-U₀) 0 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        ext z; constructor
        · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by simpa using ha, by simpa using hb⟩
      rw [heq]
      exact h1.image Complex.equivRealProdCLM.symm.continuous
    -- Property (a): `h = 0` avoids `F`, and `z.re = -U₀` avoids `F` for all `h ∈ [0, ε₀]`!
    have hdisj_h0 : ∀ z ∈ K, G_E (0, z) ∉ F := fun z hz hmem => by
      have hgt := hF_gt _ hmem
      rw [hG_height] at hgt
      have hre : z.re ≤ 0 := hz.1.2
      nlinarith
    have hdisj_outer : ∀ h ∈ Icc (0 : ℝ) ε₀, ∀ z : ℂ, z.re = -U₀ → G_E (h, z) ∉ F := by
      intro h hh z hz hmem
      have hgt := hF_gt _ hmem
      rw [hG_height, hz] at hgt
      have htU : t₀ * (-U₀) = -ε₀ := by
        dsimp [U₀]; field_simp [ht₀_pos.ne']
      linarith [hh.2]
    -- Property (b): inner boundary `z.re = 0` avoids `F` for all `h ∈ [0, ε₀]`!
    have hdisj_inner : ∀ h ∈ Icc (0 : ℝ) ε₀, ∀ z : ℂ, z.re = 0 → G_E (h, z) ∉ F := by
      intro h hh z hz hmem
      apply hball_disj (G_E (h, z)) _ hmem
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖G_E (h, z) - O₀‖ ^ 2 < (2 * ε₀) ^ 2 := by
        rw [hG_dist_neck h z hz]
        have h1 : t₀ ^ 2 < (ε₀ / 2) ^ 2 := pow_lt_pow_left₀ ht₀_lt ht₀_pos.le two_ne_zero
        have h2 : h ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hh.1 hh.2 2
        nlinarith
      nlinarith [norm_nonneg (G_E (h, z) - O₀)]
    -- Property (c): hits `p₁ ∈ F` at some `h_star ∈ (0, ε₀)` and `z_star ∈ K`!
    obtain ⟨θ₁, hθ₁_mem, hθ₁_cos, hθ₁_sin⟩ :=
      exists_angle_in_Icc_two_pi (v₁ 0) (v₁ 1) (by nlinarith [sq_pos_of_pos hε₀_pos])
    let z_star : ℂ := ⟨-u₁, θ₁⟩
    let h_star : ℝ := v₁ 2 + t₀ * u₁
    have hz_star_K : z_star ∈ K := ⟨⟨by linarith, by linarith⟩, hθ₁_mem⟩
    have hh_star_mem : h_star ∈ Icc (0 : ℝ) ε₀ := ⟨by positivity, by linarith⟩
    have hG_star : G_E (h_star, z_star) = p₁ := by
      have hvec : ![0, 0, h_star] + t₀ • standardCatenoid z_star = v₁ := by
        rw [standardCatenoid_coordinates]
        ext idx
        fin_cases idx
        · change 0 + t₀ * (Real.cosh (-u₁) * Real.cos θ₁) = v₁ 0
          rw [zero_add, Real.cosh_neg, ← mul_assoc, ht₀_cosh]
          exact hθ₁_cos
        · change 0 + t₀ * (Real.cosh (-u₁) * Real.sin θ₁) = v₁ 1
          rw [zero_add, Real.cosh_neg, ← mul_assoc, ht₀_cosh]
          exact hθ₁_sin
        · change h_star + t₀ * (-u₁) = v₁ 2
          dsimp [h_star]; ring
      ext i
      change (O₀.ofLp + T.symm (![0, 0, h_star] + t₀ • standardCatenoid z_star)) i = p₁.ofLp i
      rw [hvec]
      change (O₀.ofLp + T.symm (T (p₁.ofLp - O₀.ofLp))) i = p₁.ofLp i
      rw [T.symm_apply_apply]
      simp
    -- Property (d): Minimal hitting height `h_min ∈ (0, ε₀]` is attained at an interior point `z_min`!
    have hG_E_cont : Continuous G_E := by
      have hcat_cont : Continuous standardCatenoid :=
        continuous_iff_continuousAt.mpr fun z => (standardCatenoid_regular_minimal.1 z (mem_univ _)).continuousAt
      have hvec_cont : Continuous (fun p : ℝ × ℂ => ![0, 0, p.1] + t₀ • standardCatenoid p.2) := by
        refine Continuous.add ?_ ((hcat_cont.comp continuous_snd).const_smul t₀)
        refine continuous_pi fun j => ?_
        fin_cases j <;> simp [continuous_const, continuous_fst]
      exact coordinateToEuclidean.continuous.comp
        (continuous_const.add (T.symm.continuous.comp hvec_cont))
    let S_pair : Set (ℝ × ℂ) := (Icc (0 : ℝ) ε₀ ×ˢ K) ∩ G_E ⁻¹' F
    have hS_pair_comp : IsCompact S_pair :=
      (isCompact_Icc.prod hK_comp).inter_right (hF_closed.preimage hG_E_cont)
    let H_hit : Set ℝ := Prod.fst '' S_pair
    have hH_hit_comp : IsCompact H_hit := hS_pair_comp.image continuous_fst
    have hH_hit_ne : H_hit.Nonempty := ⟨h_star, ⟨(h_star, z_star), ⟨⟨hh_star_mem, hz_star_K⟩, by change G_E (h_star, z_star) ∈ F; rwa [hG_star]⟩, rfl⟩⟩
    let h_min : ℝ := sInf H_hit
    have hh_min_mem : h_min ∈ H_hit := hH_hit_comp.isClosed.csInf_mem hH_hit_ne hH_hit_comp.bddBelow
    obtain ⟨⟨h_m, z_min⟩, ⟨⟨hh_m_Icc, hz_min_K⟩, hz_min_F⟩, hh_m_eq⟩ := hh_min_mem
    dsimp only at hh_m_eq
    have hh_min_pos : 0 < h_m := lt_of_le_of_ne hh_m_Icc.1 fun h0 =>
      hdisj_h0 z_min hz_min_K (by simpa [← h0] using hz_min_F)
    have hz_min_re_gt : -U₀ < z_min.re := lt_of_le_of_ne hz_min_K.1.1 fun heq =>
      hdisj_outer h_m hh_m_Icc z_min heq.symm hz_min_F
    have hz_min_re_lt : z_min.re < 0 := lt_of_le_of_ne hz_min_K.1.2 fun heq =>
      hdisj_inner h_m hh_m_Icc z_min heq hz_min_F
    -- For ANY `s ∈ [0, h_m)` and ANY `w` in the open strip `Ω = (-U₀, 0) × ℝ`, `G_E (s, w) ∉ F`!
    let Ω : Set ℂ := {w : ℂ | -U₀ < w.re ∧ w.re < 0}
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hΩ_conn : IsPreconnected Ω := by
      apply Convex.isPreconnected
      intro x hx y hy a b ha hb hab
      change -U₀ < (a • x + b • y).re ∧ (a • x + b • y).re < 0
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      constructor
      · have h1 : a * (-U₀) + b * (-U₀) = -U₀ := by linear_combination -U₀ * hab
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.1]
        · nlinarith [hx.1, hy.1]
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.2]
        · nlinarith [hx.2, hy.2]
    have hstrip_disj : ∀ s : ℝ, 0 ≤ s → s < h_m → ∀ w ∈ Ω, G_E (s, w) ∉ F := by
      intro s hs0 hs_lt w hw hmem
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      let k : ℤ := ⌊w.im / (2 * Real.pi)⌋
      let w' : ℂ := w + ((-(k : ℝ)) * (2 * Real.pi) : ℂ) * I
      have hw'_re : w'.re = w.re := by simp [w']
      have hw'_im : w'.im = w.im - (k : ℝ) * (2 * Real.pi) := by simp [w']; ring
      have hw'_K : w' ∈ K := by
        refine ⟨⟨by linarith [hw'_re, hw.1], by linarith [hw'_re, hw.2]⟩, ?_⟩
        rw [hw'_im]
        have hfl1 : (k : ℝ) ≤ w.im / (2 * Real.pi) := Int.floor_le _
        have hfl2 : w.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 := (le_div_iff₀ h2pi_pos).mp hfl1
        have h2 := (div_lt_iff₀ h2pi_pos).mp hfl2
        exact ⟨by linarith, by linarith⟩
      have hG_eq : G_E (s, w') = G_E (s, w) := by
        simpa [w'] using hG_periodic s w (-k)
      have hs_Icc : s ∈ Icc (0 : ℝ) ε₀ := ⟨hs0, le_trans hs_lt.le hh_m_Icc.2⟩
      have hs_hit : s ∈ H_hit := ⟨(s, w'), ⟨⟨hs_Icc, hw'_K⟩, by change G_E (s, w') ∈ F; rwa [hG_eq]⟩, rfl⟩
      have hle : h_m ≤ s := hh_m_eq.symm ▸ csInf_le hH_hit_comp.bddBelow hs_hit
      exact hle.not_gt hs_lt
    -- Analytic / harmonic / conformal / immersion data for `G`!
    have hG_analytic (s : ℝ) (w : ℂ) : AnalyticAt ℝ G (s, w) := by
      let L_s : (ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (![0, 0, 1] : Fin 3 → ℝ)
      have hL_eq : (fun p : ℝ × ℂ => ![0, 0, p.1]) = fun p => L_s p := by
        funext p; ext j; fin_cases j <;> simp [L_s]
      have hcat_an : AnalyticAt ℝ (fun p : ℝ × ℂ => t₀ • standardCatenoid p.2) (s, w) := by
        have h1 : AnalyticAt ℝ (standardCatenoid ∘ fun p : ℝ × ℂ => p.2) (s, w) :=
          (standardCatenoid_regular_minimal.1 w (mem_univ _)).comp
            (x := (s, w)) (g := standardCatenoid) (f := fun p : ℝ × ℂ => p.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (s, w))
        let M_smul : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := t₀ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
        exact (M_smul.analyticAt _).comp h1
      have hsum_an : AnalyticAt ℝ (fun p : ℝ × ℂ => ![0, 0, p.1] + t₀ • standardCatenoid p.2) (s, w) := by
        have hsum_eq : (fun p : ℝ × ℂ => ![0, 0, p.1] + t₀ • standardCatenoid p.2) =
            fun p => L_s p + t₀ • standardCatenoid p.2 :=
          funext fun p => congrArg (· + t₀ • standardCatenoid p.2) (congrFun hL_eq p)
        rw [hsum_eq]; exact (L_s.analyticAt (s, w)).add hcat_an
      exact analyticAt_const.add ((T.symm.toContinuousLinearMap.analyticAt _).comp hsum_an)
    have hG_slice_data (s : ℝ) (w : ℂ) :
        (∀ j, HarmonicAt (fun u => G (s, u) j) w) ∧
        ConformalCoordinateDerivatives (fun u => G (s, u)) w ∧
        Injective (fderiv ℝ (fun u => G (s, u)) w) := by
      obtain ⟨hcat_h, hcat_c, hcat_i⟩ := scaled_catenoid_minimal_data ht₀_pos.ne' w
      have hslice_eq : (fun u : ℂ => G (s, u)) =
          fun u => (O₀.ofLp + T.symm ![0, 0, s]) + T.symm (t₀ • standardCatenoid u) := by
        funext u; dsimp only [G]; rw [map_add, add_assoc]
      have hcat_diff : DifferentiableAt ℝ (fun u : ℂ => t₀ • standardCatenoid u) w :=
        ((standardCatenoid_regular_minimal.1 w (mem_univ _)).differentiableAt).const_smul t₀
      have hfd_eq : fderiv ℝ (fun u => G (s, u)) w =
          T.symm.toContinuousLinearMap.comp (fderiv ℝ (fun u => t₀ • standardCatenoid u) w) := by
        rw [hslice_eq]
        exact ((T.symm.toContinuousLinearMap.hasFDerivAt.comp w hcat_diff.hasFDerivAt).const_add _).fderiv
      refine ⟨fun j => ?_, ?_, ?_⟩
      · have hslice_j : (fun u : ℂ => G (s, u) j) =
            fun u => (O₀.ofLp + T.symm ![0, 0, s]) j + (T.symm (t₀ • standardCatenoid u)) j :=
          funext fun u => congrFun (congrFun hslice_eq u) j
        rw [hslice_j]
        let L_j : (Fin 3 → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj j).comp T.symm.toContinuousLinearMap
        have hcomp : HarmonicAt (fun u => L_j (t₀ • standardCatenoid u)) w := hcat_h.comp_CLM L_j
        convert (harmonicAt_const (c := (O₀.ofLp + T.symm ![0, 0, s]) j)).add hcomp using 1
        funext u; rfl
      · have hdiff_G : DifferentiableAt ℝ (fun u => G (s, u)) w := by
          rw [hslice_eq]; exact (T.symm.toContinuousLinearMap.differentiableAt.comp w hcat_diff).const_add _
        have horig := (conformalCoordinateDerivatives_iff_dot hcat_diff).mp hcat_c
        apply (conformalCoordinateDerivatives_iff_dot hdiff_G).mpr
        rw [hfd_eq]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hT_symm_orth]
        exact horig
      · rw [hfd_eq]
        exact T.symm.injective.comp hcat_i
    -- Open-and-closed continuation of `Z := {w ∈ Ω | G_E (h_m, w) ∈ F}` on connected strip `Ω`!
    let Z : Set ℂ := {w ∈ Ω | G_E (h_m, w) ∈ F}
    have hZ_open : IsOpen Z := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw_Ω, hw_F⟩
      let q : E3 := G_E (h_m, w)
      have hq_reg : q ∈ L \ S := hF_sub hw_F
      let P := A.patches q hq_reg
      obtain ⟨r_p, hr_p_pos, hr_p_le, _, hP_leaf⟩ :=
        A.leaf_contains_patch_nbhd hq_reg (A.mem_leaf_self q) P
      have hP_in_F : ∀ u ∈ ball (0 : ℂ) r_p, coordinateToEuclidean (P.position u) ∈ F :=
        fun u hu => hF_sat q hw_F (hP_leaf u hu).1
      have hmeet : G (h_m, w) = P.position 0 := by
        have h1 := congrArg surfaceCartesianEquiv P.center.symm
        simpa only [q, G_E, surfaceCartesian_toEuclidean] using h1
      have hGb_an : AnalyticAt ℝ (fun p : ℝ × ℂ => P.position p.2) (h_m, 0) :=
        (P.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))).comp
          (x := (h_m, 0)) (g := P.position) (f := fun p : ℝ × ℂ => p.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (h_m, 0))
      have hP_hc : ∀ᶠ u in 𝓝 (0 : ℂ),
          (∀ j, HarmonicAt (fun v => P.position v j) u) ∧ ConformalCoordinateDerivatives P.position u := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4096)] with u hu
        exact ⟨fun j => (P.harmonic u hu).comp_CLM (ContinuousLinearMap.proj j), P.conformal u hu⟩
      have hsep : ∃ᶠ s in 𝓝 h_m, ∀ w' ∈ Ω, ∀ u ∈ ball (0 : ℂ) r_p, G (s, w') ≠ P.position u := by
        have hfreq : ∃ᶠ s in 𝓝 h_m, s < h_m ∧ 0 < s :=
          (frequently_lt_nhds h_m).and_eventually (isOpen_Ioi.mem_nhds hh_min_pos)
        refine hfreq.mono ?_
        rintro s ⟨hs_lt, hs_pos⟩ w' hw' u hu heq
        have hE : G_E (s, w') = coordinateToEuclidean (P.position u) :=
          congrArg coordinateToEuclidean heq
        exact hstrip_disj s hs_pos.le hs_lt w' hw' (hE.symm ▸ hP_in_F u hu)
      have hcoinc := two_minimal_families_first_contact
        (F := G) (G := fun p : ℝ × ℂ => P.position p.2) (t := h_m) (a := w) (b := 0)
        hmeet (hG_analytic h_m w) hGb_an
        (Eventually.of_forall fun u => ⟨(hG_slice_data h_m u).1, (hG_slice_data h_m u).2.1⟩)
        hP_hc (hG_slice_data h_m w).2.2 (P.regular 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096)))
        (hΩ_open.mem_nhds hw_Ω) (ball_mem_nhds 0 hr_p_pos) hsep
      filter_upwards [hΩ_open.mem_nhds hw_Ω, hcoinc] with w' hw'_Ω ⟨u, hu, heq⟩
      refine ⟨hw'_Ω, ?_⟩
      have hE : G_E (h_m, w') = coordinateToEuclidean (P.position u) :=
        congrArg coordinateToEuclidean heq.symm
      rw [hE]
      exact hP_in_F u hu
    have hZ_compl_open : IsOpen {w ∈ Ω | G_E (h_m, w) ∉ F} :=
      hΩ_open.inter ((hF_closed.isOpen_compl).preimage (hG_E_cont.comp (continuous_const.prodMk continuous_id)))
    have hΩ_sub_Z : Ω ⊆ Z := by
      intro w hw_Ω
      by_contra hnot
      have hsub : Ω ⊆ Z ∪ {u ∈ Ω | G_E (h_m, u) ∉ F} := fun u hu => by
        by_cases h : G_E (h_m, u) ∈ F
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      have hne₁ : (Ω ∩ Z).Nonempty := ⟨z_min, ⟨hz_min_re_gt, hz_min_re_lt⟩, ⟨hz_min_re_gt, hz_min_re_lt⟩, hz_min_F⟩
      have hne₂ : (Ω ∩ {u ∈ Ω | G_E (h_m, u) ∉ F}).Nonempty :=
        ⟨w, hw_Ω, hw_Ω, fun hmem => hnot ⟨hw_Ω, hmem⟩⟩
      obtain ⟨u, _, hu₁, hu₂⟩ := hΩ_conn Z {u ∈ Ω | G_E (h_m, u) ∉ F} hZ_open hZ_compl_open hsub hne₁ hne₂
      exact hu₂.2 hu₁.2
    -- Take the limit along `(-(U₀ / (k + 2)) : ℂ) → 0` to reach the neck `z.re = 0` inside `F`!
    let seq : ℕ → ℂ := fun k => ((-(U₀ / ((k : ℝ) + 2)) : ℝ) : ℂ)
    have hseq_mem : ∀ k : ℕ, G_E (h_m, seq k) ∈ F := fun k => by
      have hre : (seq k).re = -(U₀ / ((k : ℝ) + 2)) := Complex.ofReal_re _
      have hlt : U₀ / ((k : ℝ) + 2) < U₀ := by
        rw [div_lt_iff₀ (by positivity)]
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hpos : 0 < U₀ / ((k : ℝ) + 2) := by positivity
      exact (hΩ_sub_Z ⟨by linarith [hre, hlt], by linarith [hre, hpos]⟩).2
    have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hr : Tendsto (fun k : ℕ => -(U₀ / ((k : ℝ) + 2))) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [neg_zero] using (tendsto_const_nhds.div_atTop h1).neg
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have hG_tendsto : Tendsto (fun k : ℕ => G_E (h_m, seq k)) atTop (𝓝 (G_E (h_m, 0))) :=
      (hG_E_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hseq_tendsto
    have h0_in_F : G_E (h_m, 0) ∈ F :=
      hF_closed.mem_of_tendsto hG_tendsto (Eventually.of_forall hseq_mem)
    exact hdisj_inner h_m hh_m_Icc 0 rfl h0_in_F

/-- Symmetric upper-halfspace version: any nonempty closed leaf-saturated regular subset
`F ⊆ L \ S` contained in `{y : E3 | ⟪y, n₀⟫ ≤ c₀}` contains a flat blowdown plane
`IsFlatBlowdownPlane A n₀ h₀` (`h₀ ≤ c₀`) with `{y | ⟪y, n₀⟫ = h₀} ⊆ F`. -/
theorem closed_regular_subset_upper_halfspace_contains_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_sub : F ⊆ L \ S) (hF_closed : IsClosed F)
    (hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hF_half : ∀ y ∈ F, ⟪y, n₀⟫ ≤ c₀) :
    ∃ h₀ : ℝ, h₀ ≤ c₀ ∧ IsFlatBlowdownPlane A n₀ h₀ ∧ {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ F := by
  have hneg_unit : ‖-n₀‖ = 1 := by rw [norm_neg]; exact hn₀
  have hneg_half : ∀ y ∈ F, -c₀ ≤ ⟪y, -n₀⟫ := fun y hy => by
    rw [inner_neg_right]; exact neg_le_neg (hF_half y hy)
  obtain ⟨h', hh'_ge, hflat', hsub'⟩ :=
    closed_regular_subset_halfspace_contains_plane A hF_ne hF_sub hF_closed hF_sat hneg_unit hneg_half
  refine ⟨-h', by linarith, ⟨hn₀, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    exact hflat'.2.1 (by change ⟪y, -n₀⟫ = h'; rw [inner_neg_right]; linarith [show ⟪y, n₀⟫ = -h' from hy])
  · obtain ⟨y, hyR, hyP⟩ := hflat'.2.2.1
    exact ⟨y, hyR, by rw [inner_neg_right] at hyP; linarith⟩
  · intro y hyR hyP z hz v hv
    have hyP' : ⟪y, -n₀⟫ = h' := by rw [inner_neg_right]; linarith
    have h0 := hflat'.2.2.2 y hyR hyP' z hz v hv
    rw [inner_neg_right] at h0; linarith
  · intro y hy
    exact hsub' (by change ⟪y, -n₀⟫ = h'; rw [inner_neg_right]; linarith [show ⟪y, n₀⟫ = -h' from hy])

/-- **Two-Axis Halfspace Normal Rigidity**:
for a normalized two-axis surface (`x1Axis ∪ x3Axis ⊆ range s.position`) with `S` avoiding
`x2Axis \ {0}`, any nonempty closed leaf-saturated regular subset `F ⊆ L \ S` contained in a
halfspace `{y | c₀ ≤ ⟪y, n₀⟫}` with `0 < c₀` forces `n₀ ∈ {±e₁, ±e₃}`. -/
theorem closed_regular_subset_two_axis_halfspace_normal
    (cm : OneSidedEmbeddedMinimalDiskEstimate)
    {s : PaperSurface} (hx1 : ∀ t : ℝ, ![t, 0, 0] ∈ range s.position)
    (hx3 : ∀ t : ℝ, ![0, 0, t] ∈ range s.position)
    {a : ℕ → ℝ} (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop, ∃ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hno_x2 : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_sub : F ⊆ L \ S) (hF_closed : IsClosed F)
    (hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hF_half : ∀ y ∈ F, c₀ ≤ ⟪y, n₀⟫) :
    (n₀ = coordinateToEuclidean ![1, 0, 0] ∨ n₀ = -coordinateToEuclidean ![1, 0, 0]) ∨
    (n₀ = coordinateToEuclidean ![0, 0, 1] ∨ n₀ = -coordinateToEuclidean ![0, 0, 1]) := by
  obtain ⟨h₀, hc₀_le, hflat, _⟩ :=
    closed_regular_subset_halfspace_contains_plane A hF_ne hF_sub hF_closed hF_sat hn₀ hF_half
  rcases flat_plane_nonzero_normal_x1_or_x3 cm s hx1 hx3 a shrinks hfiner A blowup regular hits outside
      hno_x2 (lt_of_lt_of_le hc₀ hc₀_le).ne' hflat with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end TwoAxisHelicoid.Paper
