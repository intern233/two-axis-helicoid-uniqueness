import TwoAxisHelicoid.OtherHalfPropII13
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.HalfSpaceOtherHalfThm14

/-!
# Half-Space Theorem 1.4 Upper-Side Corollary & Complete CM IV Prop II.1.3(a)+(b)

1. `halfSpace_otherHalf_thm14_upper`: 180° x-axis rotation `R_x(x₀, x₁, x₂) = (x₀, -x₁, -x₂)`
   reduces the upper half-space `⟪V_s, X q - c_s⟫ ≤ 0` (`σ_s = -1`) directly to
   `halfSpace_otherHalf_thm14` while preserving strict sheet decrease `u'(ρ, ψ + 2π) < u'(ρ, ψ)`
   and upward normal sign `0 < N_V' 2`!
2. `halfSpace_otherHalf_propII13_complete`: full CM IV Proposition II.1.3(a)+(b) under a pure
   one-sided half-space (`0 ≤ ⟪V_s, X - c_s⟫` OR `⟪V_s, X - c_s⟫ ≤ 0`) — zero global upper slab!
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold Matrix

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. 180° x-axis rotation `R_x(x₀, x₁, x₂) = (x₀, -x₁, -x₂)` -/

private def halfSpaceRotX : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0, -v 1, -v 2]
      invFun := fun v => ![v 0, -v 1, -v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

private lemma halfSpaceRotX_orth (a b : Fin 3 → ℝ) :
    halfSpaceRotX a ⬝ᵥ halfSpaceRotX b = a ⬝ᵥ b := by
  simp only [halfSpaceRotX, dotProduct, Fin.sum_univ_three,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma halfSpaceRotX_apply_band (ρ φ z : ℝ) :
    halfSpaceRotX (otherHalfBandMap (ρ, φ, z)) = otherHalfBandMap (ρ, -φ, -z) := by
  ext i; fin_cases i <;>
    simp [halfSpaceRotX, otherHalfBandMap, Real.cos_neg, Real.sin_neg]

private lemma halfSpaceRotX_eucl_norm (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (halfSpaceRotX v)‖ = ‖coordinateToEuclidean v‖ := by
  have hsq : ‖coordinateToEuclidean (halfSpaceRotX v)‖ ^ 2 = ‖coordinateToEuclidean v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, coordinateToEuclidean_apply, halfSpaceRotX,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma halfSpaceRotX_eucl_inner (u v : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean (halfSpaceRotX u), coordinateToEuclidean (halfSpaceRotX v)⟫ =
      ⟪coordinateToEuclidean u, coordinateToEuclidean v⟫ := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, coordinateToEuclidean_apply,
    coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]
  exact halfSpaceRotX_orth v u

/-! ### 2. Upper-side Half-Space Theorem 1.4 (`⟪V_s, X - c_s⟫ ≤ 0`) -/

set_option maxHeartbeats 600000 in
theorem halfSpace_otherHalf_thm14_upper
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (hpath : ∀ a b : M, Joined a b)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {m : ℕ} (hm_pos : 1 ≤ m) {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {ρstar : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : otherHalfCs * r_in ≤ ρstar / 4)
    (hr_out : 2 * ρstar ≤ r_out)
    (hφ_span : φ_a + 10 * Real.pi ≤ φ_b)
    (hG_2val : OtherHalfTwoValuedGraph r_in ((φ_a + φ_b) / 2 - Real.pi) u)
    (away : ∀ q ∈ frontier V, 4 * ρstar < dist (coordinateToEuclidean (Y q)) 0)
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hG_in_V : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x))
    (hE1_cover : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
      ∃ l : Fin m, ∃ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        Y q = otherHalfBandMap (x.1, x.2, g l x))
    {N_V : M → 𝔼} (hNV_cont : ContinuousOn N_V V)
    (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    (hNV_up_U : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x) → 0 < N_V q 2)
    (hNV_ne_G : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x) → N_V q 2 ≠ 0)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab M_u : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_upper : ∀ q ∈ V, ⟪V_s, coordinateToEuclidean (Y q) - c_s⟫ ≤ 0)
    (hMu_nn : 0 ≤ M_u) (hMu_H : M_u ≤ H_slab / 4)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4)
    (hCs_H : otherHalfCs * r_in ≤ H_slab / 4)
    (hu_bound : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi), |u x| ≤ M_u)
    (hu_lip_r : ∀ φ ∈ Icc φ_a (φ_b + 2 * Real.pi), ∀ ρ₁ ∈ Icc r_in r_out, ∀ ρ₂ ∈ Icc r_in r_out,
      |u (ρ₁, φ) - u (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|)
    (hg_lip_r_a : ∀ l : Fin m, ∀ ρ₁ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8),
      ∀ ρ₂ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8),
      |g l (ρ₁, φ_a + Real.pi / 4) - g l (ρ₂, φ_a + Real.pi / 4)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|) :
    m = 1 ∧ ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g ⟨0, by omega⟩ x) → N_V q 2 < 0 := by
  let R := halfSpaceRotX
  let Y' : M → Fin 3 → ℝ := fun q => R (Y q)
  have hY'_emb : IsClosedEmbedding Y' := R.toHomeomorph.isClosedEmbedding.comp embedded
  have hY'_reg : ∀ q : M, RegularImmersionChart Y' (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := regular q z hz
    refine ⟨R.contDiff.contDiffAt.comp z hsm, ?_⟩
    have hfd : fderiv ℝ (Y' ∘ (chartAt ℂ q).symm) z =
        R.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (R.hasFDerivAt.comp z (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]; exact R.injective.comp hinj
  have hY'_min : ∀ q : M, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hrew : Y' ∘ (chartAt ℂ q).symm = fun w => 0 + R ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w; simp [Y']
    rw [hrew]; exact coordinate_minimal_orthogonal_affine R halfSpaceRotX_orth 0 (minimal q)
  let φ_a' : ℝ := -φ_b - 2 * Real.pi
  let φ_b' : ℝ := -φ_a - 2 * Real.pi
  let u' : ℝ × ℝ → ℝ := fun x => -u (x.1, -x.2)
  let rev : Fin m → Fin m := fun l => ⟨m - 1 - l.1, by omega⟩
  let g' : Fin m → ℝ × ℝ → ℝ := fun l x => -g (rev l) (x.1, -x.2 - 2 * Real.pi)
  have hB' : OtherHalfBand r_in r_out φ_a' φ_b' u' :=
    { r_in_pos := hS.band.r_in_pos
      radii := hS.band.radii
      angles := by dsimp [φ_a', φ_b']; linarith [hS.band.angles]
      continuousU :=
        (hS.band.continuousU.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
          fun x hx => ⟨hx.1, ⟨by dsimp [φ_b'] at hx; change φ_a ≤ -x.2; linarith [hx.2.2],
            by dsimp [φ_a'] at hx; change -x.2 ≤ φ_b + 2 * Real.pi; linarith [hx.2.1]⟩⟩).neg
      strictSep := fun ρ hρ ψ hψ => by
        dsimp [u']
        have h1 := hS.band.strictSep ρ hρ (-ψ - 2 * Real.pi)
          ⟨by dsimp [φ_b'] at hψ; linarith [hψ.2], by dsimp [φ_a'] at hψ; linarith [hψ.1]⟩
        have heq : -ψ - 2 * Real.pi + 2 * Real.pi = -ψ := by ring
        rw [heq] at h1
        have heq2 : -(ψ + 2 * Real.pi) = -ψ - 2 * Real.pi := by ring
        rw [heq2]; linarith }
  have hS' : OtherHalfOrderedSheets r_in r_out φ_a' φ_b' u' g' :=
    { band := hB'
      continuousG := fun l =>
        ((hS.continuousG (rev l)).comp (continuous_fst.prodMk (continuous_snd.neg.sub continuous_const)).continuousOn
          fun x hx => ⟨hx.1, ⟨by dsimp [φ_b'] at hx; change φ_a < -x.2 - 2 * Real.pi; linarith [hx.2.2],
            by dsimp [φ_a'] at hx; change -x.2 - 2 * Real.pi < φ_b; linarith [hx.2.1]⟩⟩).neg
      between := fun l x hx => by
        have hx0 : (x.1, -x.2 - 2 * Real.pi) ∈ otherHalfBandStrip r_in r_out φ_a φ_b :=
          ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩
        have hb := hS.between (rev l) _ hx0
        have heq1 : -x.2 - 2 * Real.pi + 2 * Real.pi = -x.2 := by ring
        have heq2 : -(x.2 + 2 * Real.pi) = -x.2 - 2 * Real.pi := by ring
        rw [heq1] at hb; dsimp [u', g']; rw [heq2]; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ordered := fun i j hij x hx => by
        have hx0 : (x.1, -x.2 - 2 * Real.pi) ∈ otherHalfBandStrip r_in r_out φ_a φ_b :=
          ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩
        have hlt : rev j < rev i := by change m - 1 - j.1 < m - 1 - i.1; omega
        have ho := hS.ordered (rev j) (rev i) hlt _ hx0
        dsimp [g']; linarith }
  have hG_2val' : OtherHalfTwoValuedGraph r_in ((φ_a' + φ_b') / 2 - Real.pi) u' :=
    { r₀_pos := hG_2val.r₀_pos
      continuousU :=
        (hG_2val.continuousU.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
          fun x hx => ⟨hx.1, ⟨by dsimp [φ_a', φ_b'] at hx; change (φ_a + φ_b) / 2 - Real.pi ≤ -x.2; linarith [hx.2.2],
            by dsimp [φ_a', φ_b'] at hx; change -x.2 ≤ (φ_a + φ_b) / 2 - Real.pi + 4 * Real.pi; linarith [hx.2.1]⟩⟩).neg
      coneBound := fun ρ hρ ψ hψ => by
        dsimp [u']; rw [abs_neg]
        exact hG_2val.coneBound ρ hρ (-ψ)
          ⟨by dsimp [φ_a', φ_b'] at hψ; linarith [hψ.2], by dsimp [φ_a', φ_b'] at hψ; linarith [hψ.1]⟩
      oscBound := fun ρ₁ hρ₁ ψ₁ hψ₁ ρ₂ hρ₂ ψ₂ hψ₂ => by
        dsimp [u']
        rw [show -u (ρ₁, -ψ₁) - -u (ρ₂, -ψ₂) = -(u (ρ₁, -ψ₁) - u (ρ₂, -ψ₂)) by ring, abs_neg]
        exact hG_2val.oscBound ρ₁ hρ₁ (-ψ₁)
          ⟨by dsimp [φ_a', φ_b'] at hψ₁; linarith [hψ₁.2], by dsimp [φ_a', φ_b'] at hψ₁; linarith [hψ₁.1]⟩
          ρ₂ hρ₂ (-ψ₂)
          ⟨by dsimp [φ_a', φ_b'] at hψ₂; linarith [hψ₂.2], by dsimp [φ_a', φ_b'] at hψ₂; linarith [hψ₂.1]⟩
      strictSep := fun ρ hρ ψ hψ => by
        dsimp [u']
        have h1 := hG_2val.strictSep ρ hρ (-ψ - 2 * Real.pi)
          ⟨by dsimp [φ_a', φ_b'] at hψ; linarith [hψ.2], by dsimp [φ_a', φ_b'] at hψ; linarith [hψ.1]⟩
        have heq1 : -ψ - 2 * Real.pi + 2 * Real.pi = -ψ := by ring
        have heq2 : -(ψ + 2 * Real.pi) = -ψ - 2 * Real.pi := by ring
        rw [heq1] at h1; rw [heq2]; linarith }
  let N_V' : M → 𝔼 := fun q => coordinateToEuclidean (-R (surfaceCartesianEquiv (N_V q)))
  have hcoord_neg : ∀ v : Fin 3 → ℝ, coordinateToEuclidean (-v) = -coordinateToEuclidean v := fun _ => rfl
  have hcoord_sub : ∀ u v : Fin 3 → ℝ, coordinateToEuclidean (u - v) =
      coordinateToEuclidean u - coordinateToEuclidean v := fun _ _ => rfl
  have hNV'_2 : ∀ q, N_V' q 2 = N_V q 2 := fun q => by
    change (-R (surfaceCartesianEquiv (N_V q))) 2 = N_V q 2
    simp [R, halfSpaceRotX, surfaceCartesianEquiv]
  have hNV'_cont : ContinuousOn N_V' V :=
    (coordinateToEuclidean.continuous.comp (R.continuous.neg.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)).comp_continuousOn hNV_cont
  have hNV'_unit : ∀ q ∈ V, TubeUnitNormalAt Y' q (N_V' q) := fun q hq => by
    obtain ⟨hn1, d, hd_reg, hq_src, hd_orth⟩ := hNV_unit q hq
    refine ⟨?_, d, ?_, hq_src, ?_⟩
    · dsimp only [N_V']; rw [hcoord_neg, norm_neg, halfSpaceRotX_eucl_norm, surfaceEuclidean_toCartesian]; exact hn1
    · intro z hz
      obtain ⟨hsm, hinj⟩ := hd_reg z hz
      refine ⟨R.contDiff.contDiffAt.comp z hsm, ?_⟩
      have hfd : fderiv ℝ (Y' ∘ d.symm) z = R.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ d.symm) z) :=
        (R.hasFDerivAt.comp z (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hfd]; exact R.injective.comp hinj
    · intro v
      have hsm := (hd_reg (d q) (d.map_source hq_src)).1
      have hfd : fderiv ℝ (coordinateToEuclidean ∘ Y' ∘ d.symm) (d q) v =
          coordinateToEuclidean (R (fderiv ℝ (Y ∘ d.symm) (d q) v)) := by
        have h1 := ((coordinateToEuclidean.toContinuousLinearMap.comp R.toContinuousLinearMap).hasFDerivAt.comp (d q)
          (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
        simpa [Function.comp_def, Y'] using congrArg (fun L => L v) h1
      have hfd0 : fderiv ℝ (coordinateToEuclidean ∘ Y ∘ d.symm) (d q) v =
          coordinateToEuclidean (fderiv ℝ (Y ∘ d.symm) (d q) v) := by
        have h1 := (coordinateToEuclidean.hasFDerivAt.comp (d q)
          (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
        simpa [Function.comp_def] using congrArg (fun L => L v) h1
      rw [hfd]; dsimp only [N_V']
      rw [hcoord_neg, inner_neg_left, halfSpaceRotX_eucl_inner, surfaceEuclidean_toCartesian, ← hfd0,
        hd_orth v, neg_zero]
  let V_s' : 𝔼 := coordinateToEuclidean (-R (surfaceCartesianEquiv V_s))
  let c_s' : 𝔼 := coordinateToEuclidean (R (surfaceCartesianEquiv c_s))
  have hVs'_unit : ‖V_s'‖ = 1 := by
    dsimp only [V_s']; rw [hcoord_neg, norm_neg, halfSpaceRotX_eucl_norm, surfaceEuclidean_toCartesian]; exact hV_unit
  have hVs'_tilt : ‖verticalUnit - V_s'‖ = ‖verticalUnit - V_s‖ := by
    have h1 : verticalUnit - V_s' = coordinateToEuclidean (R (surfaceCartesianEquiv (V_s - verticalUnit))) := by
      ext i; fin_cases i <;>
        simp [V_s', R, halfSpaceRotX, verticalUnit, surfaceCartesianEquiv]
    rw [h1, halfSpaceRotX_eucl_norm, surfaceEuclidean_toCartesian, norm_sub_rev]
  have hVs'_inner : ∀ x : 𝔼, ⟪V_s', coordinateToEuclidean (R (surfaceCartesianEquiv x)) - c_s'⟫ =
      -⟪V_s, x - c_s⟫ := fun x => by
    dsimp only [V_s', c_s']
    rw [← hcoord_sub, ← map_sub R, hcoord_neg, inner_neg_left, halfSpaceRotX_eucl_inner,
      hcoord_sub, surfaceEuclidean_toCartesian, surfaceEuclidean_toCartesian, surfaceEuclidean_toCartesian]
  have hVs'_cs : |⟪V_s', c_s'⟫| = |⟪V_s, c_s⟫| := by
    dsimp only [V_s', c_s']
    rw [hcoord_neg, inner_neg_left, halfSpaceRotX_eucl_inner,
      surfaceEuclidean_toCartesian, surfaceEuclidean_toCartesian, abs_neg]
  have hband_sub2pi : ∀ (ρ φ z : ℝ), otherHalfBandMap (ρ, φ - 2 * Real.pi, z) = otherHalfBandMap (ρ, φ, z) :=
    fun ρ φ z => by
      ext i; fin_cases i <;> simp [otherHalfBandMap, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  obtain ⟨hm1, hneg'⟩ := halfSpace_otherHalf_thm14 hY'_emb hpath hY'_reg hY'_min openV H hH hm_pos hS'
    hρ_pos hr_in hr_out (by dsimp [φ_a', φ_b']; linarith [hφ_span]) hG_2val'
    (fun q hq => by
      change 4 * ρstar < dist (coordinateToEuclidean (R (Y q))) 0
      rw [dist_zero_right, halfSpaceRotX_eucl_norm]; simpa [dist_zero_right] using away q hq)
    (fun x hx => by
      have hx0 : (x.1, -x.2) ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
        ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩
      obtain ⟨q, hqV, hYq⟩ := hU_in_V _ hx0
      refine ⟨q, hqV, ?_⟩
      dsimp [Y', u']; rw [hYq, halfSpaceRotX_apply_band, neg_neg])
    (fun l x hx => by
      have hx0 : (x.1, -x.2 - 2 * Real.pi) ∈ otherHalfBandStrip r_in r_out φ_a φ_b :=
        ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩
      obtain ⟨q, hqV, hYq⟩ := hG_in_V (rev l) _ hx0
      refine ⟨q, hqV, ?_⟩
      dsimp [Y', g']; rw [hYq, halfSpaceRotX_apply_band]
      have h1 : -(-x.2 - 2 * Real.pi) = x.2 + 2 * Real.pi := by ring
      rw [h1]; ext i; fin_cases i <;> simp [otherHalfBandMap, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun q hqV hqE' => by
      obtain ⟨⟨ρ, ψ, z⟩, ⟨hρ, hψ, hlo, hhi⟩, hEq⟩ := hqE'
      have hYq : Y q = otherHalfBandMap (ρ, -ψ - 2 * Real.pi, -z) := by
        have h1 := congrArg R hEq
        have hRR : R (Y' q) = Y q := R.symm_apply_apply (Y q)
        dsimp [Y'] at hRR; rw [hRR] at h1
        rw [← h1, halfSpaceRotX_apply_band, hband_sub2pi]
      have hqE : Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u := by
        refine ⟨(ρ, -ψ - 2 * Real.pi, -z), ⟨hρ,
          ⟨by dsimp [φ_b'] at hψ; linarith [hψ.2], by dsimp [φ_a'] at hψ; linarith [hψ.1]⟩,
          ?_, ?_⟩, hYq.symm⟩
        · dsimp [u'] at hhi
          have heq1 : -ψ - 2 * Real.pi + 2 * Real.pi = -ψ := by ring
          rw [heq1]; linarith
        · dsimp [u'] at hlo
          have heq2 : -(ψ + 2 * Real.pi) = -ψ - 2 * Real.pi := by ring
          rw [heq2] at hlo; linarith
      obtain ⟨l₀, x₀, hx₀, hYqG⟩ := hE1_cover q hqV hqE
      refine ⟨rev l₀, (x₀.1, -x₀.2 - 2 * Real.pi),
        ⟨hx₀.1, ⟨by dsimp [φ_a'] ; linarith [hx₀.2.2], by dsimp [φ_b']; linarith [hx₀.2.1]⟩⟩, ?_⟩
      have hrev2 : rev (rev l₀) = l₀ := Fin.ext (by dsimp [rev]; omega)
      dsimp [Y', g']; rw [hrev2, hYqG, halfSpaceRotX_apply_band]
      have h1 : -(-x₀.2 - 2 * Real.pi) - 2 * Real.pi = x₀.2 := by ring
      rw [h1, hband_sub2pi])
    hNV'_cont hNV'_unit
    (fun x hx q hqV hYq' => by
      rw [hNV'_2]
      have hx0 : (x.1, -x.2) ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
        ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩
      have hYq : Y q = otherHalfBandMap (x.1, -x.2, u (x.1, -x.2)) := by
        have h1 := congrArg R hYq'
        have hRR : R (Y' q) = Y q := R.symm_apply_apply (Y q)
        rw [hRR, halfSpaceRotX_apply_band] at h1; dsimp [u'] at h1; simpa using h1
      exact hNV_up_U _ hx0 q hqV hYq)
    (fun l x hx q hqV hYq' => by
      rw [hNV'_2]
      have hx0 : (x.1, -x.2 - 2 * Real.pi) ∈ otherHalfBandStrip r_in r_out φ_a φ_b :=
        ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩
      have hYq : Y q = otherHalfBandMap (x.1, -x.2 - 2 * Real.pi, g (rev l) (x.1, -x.2 - 2 * Real.pi)) := by
        have h1 := congrArg R hYq'
        have hRR : R (Y' q) = Y q := R.symm_apply_apply (Y q)
        rw [hRR, halfSpaceRotX_apply_band] at h1; dsimp [g'] at h1
        rw [neg_neg] at h1; rw [h1, hband_sub2pi]
      exact hNV_ne_G (rev l) _ hx0 q hqV hYq)
    hH_pos hH_le hVs'_unit (hVs'_tilt.symm ▸ hV_tilt)
    (fun q hqV => by
      have h1 := hVs'_inner (coordinateToEuclidean (Y q))
      rw [surfaceCartesian_toEuclidean] at h1
      change 0 ≤ ⟪V_s', coordinateToEuclidean (R (Y q)) - c_s'⟫
      rw [h1]; linarith [hV_upper q hqV])
    hMu_nn hMu_H (hVs'_cs.symm ▸ hcs_H) (hVs'_tilt.symm ▸ hTilt_H) hCs_H
    (fun x hx => by
      dsimp [u']; rw [abs_neg]
      exact hu_bound (x.1, -x.2)
        ⟨hx.1, ⟨by dsimp [φ_b'] at hx; linarith [hx.2.2], by dsimp [φ_a'] at hx; linarith [hx.2.1]⟩⟩)
    (fun ψ hψ ρ₁ hρ₁ ρ₂ hρ₂ => by
      dsimp [u']; rw [show -u (ρ₁, -ψ) - -u (ρ₂, -ψ) = -(u (ρ₁, -ψ) - u (ρ₂, -ψ)) by ring, abs_neg]
      exact hu_lip_r (-ψ) ⟨by dsimp [φ_b'] at hψ; linarith [hψ.2], by dsimp [φ_a'] at hψ; linarith [hψ.1]⟩ ρ₁ hρ₁ ρ₂ hρ₂)
    (fun l ρ₁ hρ₁ ρ₂ hρ₂ => by
      dsimp [g']; rw [show -(g (rev l) (ρ₁, -(φ_b' - Real.pi / 4) - 2 * Real.pi)) -
          -(g (rev l) (ρ₂, -(φ_b' - Real.pi / 4) - 2 * Real.pi)) =
        -(g (rev l) (ρ₁, φ_a + Real.pi / 4) - g (rev l) (ρ₂, φ_a + Real.pi / 4)) by
          have : -(φ_b' - Real.pi / 4) - 2 * Real.pi = φ_a + Real.pi / 4 := by dsimp [φ_b']; ring
          rw [this]; ring, abs_neg]
      exact hg_lip_r_a (rev l) ρ₁ hρ₁ ρ₂ hρ₂)
  refine ⟨hm1, fun x hx q hqV hYq => ?_⟩
  have hx' : (x.1, -x.2 - 2 * Real.pi) ∈ otherHalfBandStrip r_in r_out φ_a' φ_b' :=
    ⟨hx.1, ⟨by dsimp [φ_a']; linarith [hx.2.2], by dsimp [φ_b']; linarith [hx.2.1]⟩⟩
  have hrev0 : rev ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp [rev]; omega)
  have hYq' : Y' q = otherHalfBandMap (x.1, -x.2 - 2 * Real.pi, g' ⟨0, by omega⟩ (x.1, -x.2 - 2 * Real.pi)) := by
    dsimp [Y', g']; rw [hrev0, hYq, halfSpaceRotX_apply_band]
    have h1 : -(-x.2 - 2 * Real.pi) - 2 * Real.pi = x.2 := by ring
    rw [h1, hband_sub2pi]
  have hlt := hneg' (x.1, -x.2 - 2 * Real.pi) hx' q hqV hYq'
  rwa [hNV'_2] at hlt

/-! ### 3. Full Half-Space CM IV Proposition II.1.3(a)+(b) -/

theorem halfSpace_otherHalf_propII13_complete
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (hpath : ∀ a b : M, Joined a b)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {r_in r_in' r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hr_le : r_in ≤ r_in')
    {ρstar : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in' : otherHalfCs * r_in' ≤ ρstar / 4)
    (hr_out : 2 * ρstar ≤ r_out)
    (hφ_span : φ_a + 10 * Real.pi ≤ φ_b)
    (hG_2val : OtherHalfTwoValuedGraph r_in' ((φ_a + φ_b) / 2 - Real.pi) u)
    (away : ∀ q ∈ frontier V, 4 * ρstar < dist (coordinateToEuclidean (Y q)) 0)
    (hFr_away : ∀ q ∈ frontier V, ∀ t ∈ Icc (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2 + 2 * Real.pi))
        (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2)),
      Y q ≠ otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t))
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hLoc : OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u)
    {N_V : M → 𝔼} (hNV_cont : ContinuousOn N_V V)
    (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    (hNV_up_U : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x) → 0 < N_V q 2)
    (hNV_ne_E1 : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u → N_V q 2 ≠ 0)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab M_u : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_half : (∀ q ∈ V, 0 ≤ ⟪V_s, coordinateToEuclidean (Y q) - c_s⟫) ∨
               (∀ q ∈ V, ⟪V_s, coordinateToEuclidean (Y q) - c_s⟫ ≤ 0))
    (hMu_nn : 0 ≤ M_u) (hMu_H : M_u ≤ H_slab / 4)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4)
    (hCs_H : otherHalfCs * r_in' ≤ H_slab / 4)
    (hu_bound : ∀ x ∈ Icc r_in' r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi), |u x| ≤ M_u)
    (hu_lip_r : ∀ φ ∈ Icc φ_a (φ_b + 2 * Real.pi), ∀ ρ₁ ∈ Icc r_in' r_out, ∀ ρ₂ ∈ Icc r_in' r_out,
      |u (ρ₁, φ) - u (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|)
    (hLipG : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) →
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) →
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g x)) →
      ∀ φ ∈ ({φ_b - Real.pi / 4, φ_a + Real.pi / 4} : Set ℝ),
        ∀ ρ₁ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8), ∀ ρ₂ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8),
        |g (ρ₁, φ) - g (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|)
    (hNonempty : (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V).Nonempty) :
    IsConnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) ∧
    ∃ g : ℝ × ℝ → ℝ,
      ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
      otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V =
        otherHalfStripGraph r_in r_out φ_a φ_b g ∧
      Disjoint (otherHalfStripGraph r_in r_out φ_a φ_b g)
        ((fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, u x)) ''
          (Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi))) ∧
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g x) → N_V q 2 < 0) := by
  classical
  have hU_on_V : ∀ x ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      ∃ m ∈ V, Y m = otherHalfBandMap (x.1, x.2, u x) ∧
        LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) m := by
    intro x hx
    have hxIcc : x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    obtain ⟨m, hmV, hYm⟩ := hU_in_V x hxIcc
    exact ⟨m, hmV, hYm, otherHalf_locallyInjectiveAt_of_nonvertical_normal (hNV_unit m hmV)
      (hNV_up_U x hxIcc m hmV hYm).ne'⟩
  obtain ⟨_, m, g_arr, hS_full, hUnion_eq⟩ := otherHalf_propII13a embedded hB hU_on_V hLoc hFr_away
  have hm_pos : 1 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm0 : m = 0 := by omega
    obtain ⟨P, hP⟩ := hNonempty
    rw [hUnion_eq] at hP
    obtain ⟨i, _⟩ := mem_iUnion.mp hP
    exact Nat.not_lt_zero i.1 (hm0 ▸ i.2)
  have hStrip_sub : otherHalfBandStrip r_in' r_out φ_a φ_b ⊆ otherHalfBandStrip r_in r_out φ_a φ_b :=
    fun x hx => ⟨⟨hr_le.trans_lt hx.1.1, hx.1.2⟩, hx.2⟩
  have hDomU_sub : Icc r_in' r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) ⊆
      Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
    fun x hx => ⟨⟨hr_le.trans hx.1.1, hx.1.2⟩, hx.2⟩
  have hr_in'_pos : 0 < r_in' := hB.r_in_pos.trans_le hr_le
  have hr_in'_lt : r_in' < r_out := by
    have hCs := otherHalfCs_gt_two
    nlinarith only [hCs, hr_in'_pos, hr_in', hr_out, hρ_pos]
  have hB' : OtherHalfBand r_in' r_out φ_a φ_b u :=
    ⟨hr_in'_pos, hr_in'_lt, hB.angles, hB.continuousU.mono hDomU_sub,
      fun ρ hρ φ hφ => hB.strictSep ρ ⟨hr_le.trans hρ.1, hρ.2⟩ φ hφ⟩
  have hS' : OtherHalfOrderedSheets r_in' r_out φ_a φ_b u g_arr :=
    ⟨hB', fun l => (hS_full.continuousG l).mono hStrip_sub,
      fun l x hx => hS_full.between l x (hStrip_sub hx),
      fun i j hij x hx => hS_full.ordered i j hij x (hStrip_sub hx)⟩
  have hG_in_V_full : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g_arr l x) := fun l x hx => by
    have hmem : otherHalfBandMap (x.1, x.2, g_arr l x) ∈
        otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V := by
      rw [hUnion_eq]; exact mem_iUnion.mpr ⟨l, ⟨x, hx, rfl⟩⟩
    obtain ⟨q, hqV, hYq⟩ := hmem.2
    exact ⟨q, hqV, hYq⟩
  have hE1_cover' : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in' r_out φ_a φ_b u →
      ∃ l : Fin m, ∃ x ∈ otherHalfBandStrip r_in' r_out φ_a φ_b,
        Y q = otherHalfBandMap (x.1, x.2, g_arr l x) := fun q hqV hqE' => by
    obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpEq⟩ := hqE'
    have hmem : Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V :=
      ⟨⟨p, ⟨⟨hr_le.trans_lt hp1.1, hp1.2⟩, hp2, hp3, hp4⟩, hpEq⟩, ⟨q, hqV, rfl⟩⟩
    rw [hUnion_eq] at hmem
    obtain ⟨l, x, hxS, hxEq⟩ := mem_iUnion.mp hmem
    have hp_c : p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨⟨hr_le.trans_lt hp1.1, hp1.2⟩, hp2, hp3, hp4⟩
    have hx_c : (x.1, x.2, g_arr l x) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨hxS.1, hxS.2, (hS_full.between l x hxS).1, (hS_full.between l x hxS).2⟩
    have heq_c := hB.map_injOn hx_c hp_c (hxEq.trans hpEq.symm)
    have hx1 : x.1 = p.1 := congrArg Prod.fst heq_c
    exact ⟨l, x, ⟨by rw [hx1]; exact hp1, hxS.2⟩, hxEq.symm⟩
  have hNV_ne_G_full : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g_arr l x) → N_V q 2 ≠ 0 := fun l x hx q hqV hYq =>
    hNV_ne_E1 q hqV ⟨(x.1, x.2, g_arr l x), ⟨hx.1, hx.2, (hS_full.between l x hx).1, (hS_full.between l x hx).2⟩, hYq.symm⟩
  have hthm14 : m = 1 ∧ ∀ x ∈ otherHalfBandStrip r_in' r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g_arr ⟨0, by omega⟩ x) → N_V q 2 < 0 := by
    rcases hV_half with hlo | hhi
    · exact halfSpace_otherHalf_thm14 embedded hpath regular minimal openV H hH hm_pos hS'
        hρ_pos hr_in' hr_out hφ_span hG_2val away
        (fun x hx => hU_in_V x (hDomU_sub hx))
        (fun l x hx => hG_in_V_full l x (hStrip_sub hx)) hE1_cover'
        hNV_cont hNV_unit
        (fun x hx => hNV_up_U x (hDomU_sub hx))
        (fun l x hx => hNV_ne_G_full l x (hStrip_sub hx))
        hH_pos hH_le hV_unit hV_tilt hlo hMu_nn hMu_H hcs_H hTilt_H hCs_H hu_bound hu_lip_r
        (fun l => hLipG (g_arr l) (hS_full.continuousG l) (hS_full.between l) (hG_in_V_full l)
          (φ_b - Real.pi / 4) (by simp))
    · exact halfSpace_otherHalf_thm14_upper embedded hpath regular minimal openV H hH hm_pos hS'
        hρ_pos hr_in' hr_out hφ_span hG_2val away
        (fun x hx => hU_in_V x (hDomU_sub hx))
        (fun l x hx => hG_in_V_full l x (hStrip_sub hx)) hE1_cover'
        hNV_cont hNV_unit
        (fun x hx => hNV_up_U x (hDomU_sub hx))
        (fun l x hx => hNV_ne_G_full l x (hStrip_sub hx))
        hH_pos hH_le hV_unit hV_tilt hhi hMu_nn hMu_H hcs_H hTilt_H hCs_H hu_bound hu_lip_r
        (fun l => hLipG (g_arr l) (hS_full.continuousG l) (hS_full.between l) (hG_in_V_full l)
          (φ_a + Real.pi / 4) (by simp))
  obtain ⟨hm1, hneg'⟩ := hthm14
  -- Finish identically to `otherHalf_propII13_complete` via Lemma A!
  let i0 : Fin m := ⟨0, by omega⟩
  let g : ℝ × ℝ → ℝ := g_arr i0
  have hEq_single : otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V =
      otherHalfStripGraph r_in r_out φ_a φ_b g := by
    rw [hUnion_eq]
    ext P; constructor
    · intro hP; obtain ⟨i, hi⟩ := mem_iUnion.mp hP
      have hi0 : i = i0 := Fin.ext (by omega); rwa [hi0] at hi
    · intro hP; exact mem_iUnion.mpr ⟨i0, hP⟩
  have hPreconn : IsPreconnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := by
    rw [hEq_single]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (otherHalfBandMap_continuous.comp_continuousOn
        (continuousOn_fst.prodMk (continuousOn_snd.prodMk (hS_full.continuousG i0))))
  have hConn : IsConnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := ⟨hNonempty, hPreconn⟩
  have hDisj : Disjoint (otherHalfStripGraph r_in r_out φ_a φ_b g)
      ((fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, u x)) ''
        (Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hproj := congrArg (spatialGraphProjection 0 1) hEq
    rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj
    have hrx : 0 < x.1 := hB.r_in_pos.trans hx.1.1
    have hry : 0 < y.1 := hB.r_in_pos.trans hy.1.1
    have hnorm := congrArg norm hproj
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrx.le, Real.norm_of_nonneg hry.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    have hexp : Complex.exp ((y.2 : ℂ) * I) = Complex.exp ((x.2 : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hry.ne') (by simpa [hnorm] using hproj)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : y.2 - x.2 = (k : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hk
      simp [Complex.mul_im, Complex.mul_re] at h1
      linarith
    have hu_eq : u y = g x := congrArg (fun p : Fin 3 → ℝ => p 2) hEq
    have hbet := hS_full.between i0 x hx
    have hdecrN : ∀ (n : ℕ) (ρ φ : ℝ), ρ ∈ Icc r_in r_out →
        φ_a ≤ φ → φ + (n : ℝ) * (2 * Real.pi) ≤ φ_b + 2 * Real.pi →
        u (ρ, φ + (n : ℝ) * (2 * Real.pi)) ≤ u (ρ, φ) := fun n => by
      induction n with
      | zero => intro ρ φ _ _ _; simp
      | succ n ih =>
        intro ρ φ hρ hlo hhi
        have hrew : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
          push_cast; ring
        have hstep := hB.strictSep ρ hρ (φ + (n : ℝ) * (2 * Real.pi))
          ⟨by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n], by linarith⟩
        have hprev := ih ρ φ hρ hlo (by linarith [Real.pi_pos])
        rw [hrew]; linarith
    by_cases hk0 : k ≤ 0
    · let n : ℕ := (-k).toNat
      have hn : (n : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      have hx2 : x.2 = y.2 + (n : ℝ) * (2 * Real.pi) := by rw [hn]; linarith
      have hle := hdecrN n x.1 y.2 ⟨hx.1.1.le, hx.1.2.le⟩ hy.2.1.le (by rw [← hx2]; linarith [hx.2.2, Real.pi_pos])
      have hy_eq : y = (x.1, y.2) := Prod.ext hnorm rfl
      rw [← hx2] at hle; rw [← hy_eq, hu_eq] at hle; linarith [hbet.2]
    · let n : ℕ := (k - 1).toNat
      have hn : (n : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k - 1)
      have hy2 : y.2 = (x.2 + 2 * Real.pi) + (n : ℝ) * (2 * Real.pi) := by rw [hn]; linarith
      have hle := hdecrN n x.1 (x.2 + 2 * Real.pi) ⟨hx.1.1.le, hx.1.2.le⟩
        (by linarith [hx.2.1, Real.pi_pos]) (by rw [← hy2]; exact hy.2.2.le)
      have hy_eq : y = (x.1, x.2 + 2 * Real.pi + (n : ℝ) * (2 * Real.pi)) := Prod.ext hnorm hy2
      rw [← hy_eq, hu_eq] at hle; linarith [hbet.1]
  let instNE : Nonempty M := by obtain ⟨_, _, q, _, _⟩ := hNonempty; exact ⟨q⟩
  let ν : (Fin 3 → ℝ) → ℝ := fun P => N_V (invFun Y P) 2
  have hinv_spec : ∀ P ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V,
      invFun Y P ∈ V ∧ Y (invFun Y P) = P := fun P ⟨_, q, hqV, hYq⟩ => by
    have heq : invFun Y P = q := by rw [← hYq]; exact leftInverse_invFun embedded.injective q
    rw [heq]; exact ⟨hqV, hYq⟩
  have hν_cont : ContinuousOn ν (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := by
    have hinv_cont : ContinuousOn (invFun Y) (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous (Y ∘ fun P : ↥(otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) => invFun Y P.1) := by
        have heq : (Y ∘ fun P : ↥(otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) => invFun Y P.1) =
            Subtype.val := funext fun P => (hinv_spec P.1 P.2).2
        rw [heq]; exact continuous_subtype_val
      exact embedded.isEmbedding.continuous_iff.mpr hcomp
    exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      (hNV_cont.comp hinv_cont fun P hP => (hinv_spec P hP).1)
  have hNonempty' : (otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ Y '' V).Nonempty := by
    let x' : ℝ × ℝ := ((r_in' + r_out) / 2, (φ_a + φ_b) / 2)
    have hx' : x' ∈ otherHalfBandStrip r_in' r_out φ_a φ_b :=
      ⟨⟨by dsimp [x']; linarith, by dsimp [x']; linarith⟩,
       ⟨by dsimp [x']; linarith [hB.angles], by dsimp [x']; linarith [hB.angles]⟩⟩
    obtain ⟨q, hqV, hYq⟩ := hG_in_V_full i0 x' (hStrip_sub hx')
    exact ⟨Y q, ⟨(x'.1, x'.2, g x'), ⟨hx'.1, hx'.2, (hS'.between i0 x' hx').1, (hS'.between i0 x' hx').2⟩, hYq.symm⟩,
      ⟨q, hqV, rfl⟩⟩
  have hν_neg' : ∀ P ∈ otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ Y '' V, ν P < 0 := by
    intro P ⟨hPE', q, hqV, hYq⟩
    obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpEq⟩ := hPE'
    have hPE : P ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V :=
      ⟨⟨p, ⟨⟨hr_le.trans_lt hp1.1, hp1.2⟩, hp2, hp3, hp4⟩, hpEq⟩, ⟨q, hqV, hYq⟩⟩
    rw [hEq_single] at hPE
    obtain ⟨x, hxS, hPx⟩ := hPE
    have hp_c : p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨⟨hr_le.trans_lt hp1.1, hp1.2⟩, hp2, hp3, hp4⟩
    have hx_c : (x.1, x.2, g x) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨hxS.1, hxS.2, (hS_full.between i0 x hxS).1, (hS_full.between i0 x hxS).2⟩
    have hx1 : x.1 = p.1 := congrArg Prod.fst (hB.map_injOn hx_c hp_c (hPx.trans hpEq.symm))
    have hxS' : x ∈ otherHalfBandStrip r_in' r_out φ_a φ_b := ⟨by rw [hx1]; exact hp1, hxS.2⟩
    have hinv_q : invFun Y P = q := by rw [← hYq]; exact leftInverse_invFun embedded.injective q
    change N_V (invFun Y P) 2 < 0
    rw [hinv_q]; exact hneg' x hxS' q hqV (hYq.trans hPx.symm)
  have hν_neg_all := otherHalf_lemmaA_orientation_transfer hr_le hPreconn hNonempty' hν_cont
    (fun P hP => hNV_ne_E1 (invFun Y P) (hinv_spec P hP).1 (by rw [(hinv_spec P hP).2]; exact hP.1))
    hν_neg'
  refine ⟨hConn, g, hS_full.continuousG i0, hS_full.between i0, hEq_single, hDisj, fun x hx q hqV hYq => ?_⟩
  have hP_mem : Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V :=
    ⟨⟨(x.1, x.2, g x), ⟨hx.1, hx.2, (hS_full.between i0 x hx).1, (hS_full.between i0 x hx).2⟩, hYq.symm⟩,
      ⟨q, hqV, rfl⟩⟩
  have hlt := hν_neg_all (Y q) hP_mem
  have hinv_q : invFun Y (Y q) = q := leftInverse_invFun embedded.injective q
  change N_V (invFun Y (Y q)) 2 < 0 at hlt
  rwa [hinv_q] at hlt

end TwoAxisHelicoid
