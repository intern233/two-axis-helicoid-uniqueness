import TwoAxisHelicoid.OtherHalfThinGraph
import TwoAxisHelicoid.OtherHalfFootTransverse

/-!
# Node D6 (Part 2): "Cut the axis" contradiction for CM IV Lemma II.1.1

Proves `otherHalf_flat_graph_cuts_two_valued`: an unconditionally immersed F6 barrier disk `Q`
avoiding the 2-valued graph `Sd` and passing through a point `p_hit ∈ E₀` far from `∂Q`
yields a contradiction (Case 1: tilted `V₀^⊥`-graph cuts `Sd` by IVT; Case 2: nearly horizontal
graph over `closedBall 0 (3 r₀)` contradicts `u_bot < v < u_top` by connectedness).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff RealInnerProductSpace Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Orthogonal decomposition helper -/

private lemma otherHalf_orth_decomp {V : SurfaceEuclideanSpace} (hV : ‖V‖ = 1) (w : 𝔼) :
    w = ((normalReferencePlane V).orthogonalProjectionOnto w : 𝔼) + ⟪w, V⟫ • V := by
  rw [normalReferencePlane_projection hV, fixedNormalProjection_apply]
  exact (sub_add_cancel w (⟪w, V⟫ • V)).symm

/-! ### 2. Case 1 (`‖Π V₀‖ ≥ 1/200`): tilted graph cuts `Sd` by IVT -/

set_option maxHeartbeats 600000 in
private theorem otherHalf_flat_graph_cuts_case1
    {δb : 𝔼 → ℝ} {hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ} (hG : OtherHalfTwoValuedGraph r₀ θ₀ u)
    (avoidSd : ∀ z ∈ ball (0:ℂ) 1, (Q z : 𝔼) ∉ otherHalfTwoValuedImage r₀ θ₀ u)
    (p_hit : barrierRegularLocus Q)
    {ph : ℝ × ℝ × ℝ}
    (hρh : ph.1 ∈ Ioo r₀ (2 * r₀)) (hφh : ph.2.1 ∈ Ioo θ₀ (θ₀ + 2 * Real.pi))
    (hlo_h : u (ph.1, ph.2.1 + 2 * Real.pi) < ph.2.2) (hhi_h : ph.2.2 < u (ph.1, ph.2.1))
    (hQp_map : (Q p_hit : 𝔼) = coordinateToEuclidean (otherHalfBandMap ph))
    (hcomp : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p_hit x ≤
        ENNReal.ofReal (2 * (10 ^ 13 * universalStableCurvatureConstant * r₀))})
    {V₀ : SurfaceEuclideanSpace} (hV₀_unit : ‖V₀‖ = 1)
    (hV₀_tilt : ChartTilt (regularLocusCartesian Q) V₀ 0 p_hit)
    (htilted : (1 : ℝ) / 200 ≤ ‖otherHalfHorizProj V₀‖) :
    False := by
  let R_curv : ℝ := 10 ^ 13 * universalStableCurvatureConstant * r₀
  have hC1 : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hr₀_pos : 0 < r₀ := hG.r₀_pos
  have hR_pos : 0 < R_curv := by dsimp [R_curv]; positivity
  let z_h : ℂ := otherHalfHorizProj (Q p_hit : 𝔼)
  have hz_h_eq : z_h = (ph.1 : ℂ) * Complex.exp ((ph.2.1 : ℂ) * I) := by
    dsimp [z_h]; rw [hQp_map]; exact otherHalfHorizProj_bandMap ph
  have hz_h_norm : ‖z_h‖ = ph.1 := by
    rw [hz_h_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG.r₀_pos.trans hρh.1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let ρ₁ : ℝ := 1 / (6 * 10 ^ 10)
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; norm_num
  have hρ₁_le : ρ₁ ≤ 1 / 4096 := by dsimp [ρ₁]; norm_num
  have htilt₁ : (0 : ℝ) * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ₁)) ≤ 1 / 2 := by
    dsimp [ρ₁]; norm_num
  obtain ⟨f, hf0, -, -, hfprop⟩ := barrier_regular_intrinsic_tilted_graph_component hδ U hU flat hγ
    hq hQ core harmonic p_hit hR_pos hcomp hV₀_unit le_rfl hV₀_tilt hρ₁_pos hρ₁_le htilt₁
  let rG : ℝ := R_curv / universalStableCurvatureConstant * (ρ₁ / 16)
  have hrG_ge : 10 * r₀ < rG := by
    dsimp [rG, R_curv, ρ₁]
    have hCne : universalStableCurvatureConstant ≠ 0 := by linarith
    field_simp [hCne]
    linarith [hG.r₀_pos]
  have hslope_le : 2 * ((0 : ℝ) * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ₁))) ≤
      1 / 20000 := by dsimp [ρ₁]; norm_num
  have hgraph_dev : ∀ u ∈ ball (0 : normalReferencePlane V₀) rG,
      |⟪(Q (f u) : 𝔼) - (Q p_hit : 𝔼), V₀⟫| ≤ (1 / 20000) * ‖u‖ := by
    intro u hu
    let g : ℝ → ℝ := fun t => ⟪(Q (f (t • u)) : 𝔼) - (Q p_hit : 𝔼), V₀⟫
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, t • u ∈ ball (0 : normalReferencePlane V₀) rG := fun t ht => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      have hu' : ‖u‖ < rG := mem_ball_zero_iff.mp hu
      have h1 : t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
      linarith
    have hgd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g
        ⟪fderiv ℝ (fun w => (Q (f w) : 𝔼)) (t • u) u, V₀⟫ t := by
      intro t ht
      have hcd := ((hfprop (t • u) (hmem t ht)).2.2.2.1).differentiableAt (by simp)
      have hlin : HasDerivAt (fun s : ℝ => s • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      have hcomp := (hcd.hasFDerivAt.sub_const (Q p_hit : 𝔼)).comp_hasDerivAt t hlin
      have hfin := ((innerSL ℝ V₀).hasFDerivAt.comp_hasDerivAt t hcomp)
      have hEq_g : (⇑(innerSL ℝ V₀) ∘ (fun x => (Q (f x) : 𝔼) - (Q p_hit : 𝔼)) ∘ fun s : ℝ => s • u) = g := by
        funext s; change ⟪V₀, _⟫ = ⟪_, V₀⟫; exact real_inner_comm _ _
      change HasDerivAt _ ⟪V₀, fderiv ℝ (fun w => (Q (f w) : 𝔼)) (t • u) u⟫ t at hfin
      rw [hEq_g, real_inner_comm] at hfin
      exact hfin
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t => ⟪fderiv ℝ (fun w => (Q (f w) : 𝔼)) (t • u) u, V₀⟫)
      (s := Icc (0:ℝ) 1) (C := (1 / 20000) * ‖u‖)
      (fun t ht => (hgd t ht).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact ((hfprop (t • u) (hmem t ht)).2.2.2.2.2 u).trans
          (mul_le_mul_of_nonneg_right hslope_le (norm_nonneg u)))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hg0 : g 0 = 0 := by dsimp [g]; rw [zero_smul, hf0, sub_self, inner_zero_left]
    have hg1 : g 1 = ⟪(Q (f u) : 𝔼) - (Q p_hit : 𝔼), V₀⟫ := by dsimp [g]; rw [one_smul]
    rw [hg1, hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
    exact hmvt
  have hdecomp : ∀ u ∈ ball (0 : normalReferencePlane V₀) rG,
      (Q (f u) : 𝔼) - (Q p_hit : 𝔼) = (u : 𝔼) + ⟪(Q (f u) : 𝔼) - (Q p_hit : 𝔼), V₀⟫ • V₀ := by
    intro u hu
    have hproj := (hfprop u hu).2.1
    have hpr_eq : ((normalReferencePlane V₀).orthogonalProjectionOnto
        ((Q (f u) : 𝔼) - (Q p_hit : 𝔼)) : 𝔼) = (u : 𝔼) :=
      congrArg Subtype.val hproj
    rw [← hpr_eq]
    exact otherHalf_orth_decomp hV₀_unit _
  -- Construct unit horizontal `e_hor ∈ V₀^⊥` and unit steepest `e_s ∈ V₀^⊥`.
  let vh : ℝ := ‖otherHalfHorizProj V₀‖
  have hvh_pos : 0 < vh := lt_of_lt_of_le (by norm_num) htilted
  let e_hor_raw : 𝔼 := coordinateToEuclidean ![-V₀ 1, V₀ 0, 0]
  have he_hor_norm : ‖e_hor_raw‖ = vh := by
    have hsq : ‖e_hor_raw‖ ^ 2 = vh ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (-V₀ 1) ^ 2 + (V₀ 0) ^ 2 + 0 ^ 2 = V₀ 0 * V₀ 0 + V₀ 1 * V₀ 1
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hvh_pos.le).mp hsq
  let e_hor_E : 𝔼 := vh⁻¹ • e_hor_raw
  have he_hor_mem : e_hor_E ∈ normalReferencePlane V₀ := by
    rw [normalReferencePlane_mem, real_inner_smul_left]
    have h0 : ⟪e_hor_raw, V₀⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      change V₀ 0 * (-V₀ 1) + V₀ 1 * V₀ 0 + V₀ 2 * 0 = 0
      ring
    rw [h0, mul_zero]
  let e_hor : normalReferencePlane V₀ := ⟨e_hor_E, he_hor_mem⟩
  have he_hor_unit : ‖e_hor‖ = 1 := by
    change ‖e_hor_E‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvh_pos.le), he_hor_norm,
      inv_mul_cancel₀ hvh_pos.ne']
  have he_hor_proj_norm : ‖otherHalfHorizProj e_hor_E‖ = 1 := by
    have hsq : ‖otherHalfHorizProj e_hor_E‖ ^ 2 = ‖e_hor_E‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have h2 : e_hor_E 2 = 0 := by simp [e_hor_E, e_hor_raw]
      change e_hor_E 0 * e_hor_E 0 + e_hor_E 1 * e_hor_E 1 =
        e_hor_E 0 ^ 2 + e_hor_E 1 ^ 2 + e_hor_E 2 ^ 2
      rw [h2]; ring
    have h1 : ‖e_hor_E‖ = 1 := he_hor_unit
    rw [h1, one_pow] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have he_hor_z : e_hor_E 2 = 0 := by simp [e_hor_E, e_hor_raw]
  let w_s : 𝔼 := verticalUnit - ⟪verticalUnit, V₀⟫ • V₀
  have hw_s_mem : w_s ∈ normalReferencePlane V₀ := by
    rw [normalReferencePlane_mem,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hV₀_unit, one_pow,
      mul_one, sub_self]
  have hV₀_vert_inner : ⟪verticalUnit, V₀⟫ = V₀ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [verticalUnit]
  have hvh_sq : vh ^ 2 + (V₀ 2) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hV₀_unit
    rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h ⊢
    change V₀ 0 * V₀ 0 + V₀ 1 * V₀ 1 + (V₀ 2) ^ 2 = 1
    linarith [show V₀ 0 * V₀ 0 = V₀ 0 ^ 2 by ring, show V₀ 1 * V₀ 1 = V₀ 1 ^ 2 by ring]
  have hw_s_norm : ‖w_s‖ = vh := by
    have hsq1 : ‖w_s‖ ^ 2 = 1 - (V₀ 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [w_s]
      have hV₀_v2 : ⟪V₀, verticalUnit⟫ = V₀ 2 := (real_inner_comm _ _).trans hV₀_vert_inner
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, otherHalf_verticalUnit_norm, real_inner_self_eq_norm_sq, hV₀_unit,
        hV₀_vert_inner, hV₀_v2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg w_s) hvh_pos.le).mp (by linarith)
  let e_s : normalReferencePlane V₀ := ⟨vh⁻¹ • w_s, Submodule.smul_mem _ _ hw_s_mem⟩
  have he_s_unit : ‖e_s‖ = 1 := by
    change ‖vh⁻¹ • w_s‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvh_pos.le), hw_s_norm,
      inv_mul_cancel₀ hvh_pos.ne']
  have he_s_z : (e_s : 𝔼) 2 = vh := by
    change (vh⁻¹ • w_s) 2 = vh
    have h1 : (w_s) 2 = vh ^ 2 := by
      dsimp only [w_s]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hV₀_vert_inner]
      have hv2 : verticalUnit 2 = 1 := by change (!₂[(0:ℝ), 0, 1] : 𝔼) 2 = 1; simp
      rw [hv2]; linarith
    simp only [PiLp.smul_apply, smul_eq_mul, h1]
    field_simp [hvh_pos.ne']
  -- Find `s₀ ∈ [0, 4 * r₀]` with `‖z_h + s₀ • Π(e_hor)‖ = 2 * r₀` via IVT.
  let g_rad : ℝ → ℝ := fun s => ‖z_h + (s : ℂ) * otherHalfHorizProj e_hor_E‖
  have hg_rad_cont : ContinuousOn g_rad (Icc 0 (4 * r₀)) :=
    (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)).norm.continuousOn
  have hg0 : g_rad 0 < 2 * r₀ := by
    dsimp [g_rad]; simp only [zero_mul, add_zero, hz_h_norm]; exact hρh.2
  have hg4 : 2 * r₀ < g_rad (4 * r₀) := by
    dsimp [g_rad]
    have htri := norm_sub_norm_le (((4 * r₀ : ℝ) : ℂ) * otherHalfHorizProj e_hor_E) (-z_h)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 4 * r₀), he_hor_proj_norm, mul_one, hz_h_norm] at htri
    have hph2 : ph.1 < 2 * r₀ := hρh.2
    linarith
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 4 * r₀)
    hg_rad_cont ⟨hg0.le, hg4.le⟩
  let z_mid : ℂ := z_h + (s₀ : ℂ) * otherHalfHorizProj e_hor_E
  have hz_mid_norm : ‖z_mid‖ = 2 * r₀ := hs₀_eq
  let θ_base : ℝ := θ₀ + Real.pi / 2
  let θ_mid : ℝ := θ_base + 2 * Real.pi * Int.fract ((Complex.arg z_mid - θ_base) / (2 * Real.pi))
  have hθ_mid_mem : θ_mid ∈ Ico (θ₀ + Real.pi / 2) (θ₀ + 5 * Real.pi / 2) := by
    have h0 := Int.fract_nonneg ((Complex.arg z_mid - θ_base) / (2 * Real.pi))
    have h1 := Int.fract_lt_one ((Complex.arg z_mid - θ_base) / (2 * Real.pi))
    have hmul0 : 0 ≤ 2 * Real.pi * Int.fract ((Complex.arg z_mid - θ_base) / (2 * Real.pi)) :=
      mul_nonneg (by positivity) h0
    have hmul1 : 2 * Real.pi * Int.fract ((Complex.arg z_mid - θ_base) / (2 * Real.pi)) < 2 * Real.pi := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 2 * Real.pi)
      linarith
    constructor <;> dsimp [θ_mid, θ_base] <;> linarith
  have hz_mid_polar : z_mid = ((2 * r₀ : ℝ) : ℂ) * Complex.exp ((θ_mid : ℂ) * I) := by
    set α := (Complex.arg z_mid - θ_base) / (2 * Real.pi)
    have hangle : Complex.arg z_mid = θ_mid + (⌊α⌋ : ℝ) * (2 * Real.pi) := by
      dsimp [θ_mid]; rw [Int.fract]; field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]; ring
    have h1 := Complex.norm_mul_exp_arg_mul_I z_mid
    rw [hz_mid_norm, hangle] at h1
    have h2 : Complex.exp (((θ_mid + (⌊α⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) =
        Complex.exp ((θ_mid : ℂ) * I) := by
      push_cast; rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2] at h1
    exact h1.symm
  -- Curve `t ↦ Q(f(s₀ • e_hor + t • e_s))` on `[-r₀/4, r₀/4]`.
  let u_curve : ℝ → normalReferencePlane V₀ := fun t => s₀ • e_hor + t • e_s
  have hu_norm_le : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4), ‖u_curve t‖ ≤ 5 * r₀ := by
    intro t ht
    have h1 := norm_add_le (s₀ • e_hor) (t • e_s)
    rw [norm_smul, Real.norm_of_nonneg hs₀_mem.1, he_hor_unit, mul_one,
      norm_smul, Real.norm_eq_abs, he_s_unit, mul_one] at h1
    have habs : |t| ≤ r₀ / 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [hs₀_mem.2, hG.r₀_pos]
  have hu_in_ball : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4), u_curve t ∈ ball (0 : normalReferencePlane V₀) rG := fun t ht => by
    rw [mem_ball_zero_iff]; linarith [hu_norm_le t ht, hrG_ge, hG.r₀_pos]
  let γ_c : ℝ → 𝔼 := fun t => (Q (f (u_curve t)) : 𝔼)
  have hγ_c_cont : ContinuousOn γ_c (Icc (-r₀ / 4) (r₀ / 4)) := by
    intro t ht
    have hcd := (hfprop (u_curve t) (hu_in_ball t ht)).2.2.2.1.continuousAt
    have huc : Continuous u_curve := continuous_const.add (continuous_id.smul continuous_const)
    exact (ContinuousAt.comp (g := fun w => (Q (f w) : 𝔼)) (f := u_curve) hcd huc.continuousAt).continuousWithinAt
  have hproj_close : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4),
      ‖otherHalfHorizProj (γ_c t) - z_mid‖ < 0.3 * r₀ := by
    intro t ht
    have hdec := hdecomp (u_curve t) (hu_in_ball t ht)
    have hdiff : otherHalfHorizProj (γ_c t) - z_mid =
        (t : ℂ) * otherHalfHorizProj (e_s : 𝔼) +
        (⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ : ℂ) * otherHalfHorizProj V₀ := by
      have hp : otherHalfHorizProj (γ_c t) - otherHalfHorizProj (Q p_hit : 𝔼) =
          otherHalfHorizProj ((u_curve t : 𝔼)) +
          otherHalfHorizProj (⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ • V₀) := by
        have h1 := congrArg otherHalfHorizProj hdec
        rw [map_sub, map_add] at h1
        exact h1
      have hu_p : otherHalfHorizProj ((u_curve t : 𝔼)) =
          (s₀ : ℂ) * otherHalfHorizProj e_hor_E + (t : ℂ) * otherHalfHorizProj (e_s : 𝔼) := by
        change otherHalfHorizProj (s₀ • e_hor_E + t • (e_s : 𝔼)) = _
        have h1 : otherHalfHorizProj (s₀ • e_hor_E) = (s₀ : ℂ) * otherHalfHorizProj e_hor_E := by
          rw [map_smul, Complex.real_smul]
        have h2 : otherHalfHorizProj (t • (e_s : 𝔼)) = (t : ℂ) * otherHalfHorizProj (e_s : 𝔼) := by
          rw [map_smul, Complex.real_smul]
        rw [map_add, h1, h2]
      have hVsm : otherHalfHorizProj (⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ • V₀) =
          (⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ : ℂ) * otherHalfHorizProj V₀ := by
        rw [map_smul, Complex.real_smul]
      rw [hu_p, hVsm] at hp
      have hz_mid_def : z_mid = otherHalfHorizProj (Q p_hit : 𝔼) + (s₀ : ℂ) * otherHalfHorizProj e_hor_E := rfl
      rw [hz_mid_def]
      linear_combination hp
    rw [hdiff]
    have h1 := norm_add_le ((t : ℂ) * otherHalfHorizProj (e_s : 𝔼))
      ((⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ : ℂ) * otherHalfHorizProj V₀)
    have h2 : ‖(t : ℂ) * otherHalfHorizProj (e_s : 𝔼)‖ ≤ r₀ / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hes : ‖otherHalfHorizProj (e_s : 𝔼)‖ ≤ 1 :=
        (otherHalfHorizProj_norm_le (e_s : 𝔼)).trans (by change ‖e_s‖ ≤ 1; rw [he_s_unit])
      have habs : |t| ≤ r₀ / 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (mul_le_mul habs hes (norm_nonneg _) (by linarith [hG.r₀_pos])).trans (by linarith)
    have h3 : ‖(⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ : ℂ) * otherHalfHorizProj V₀‖ ≤ r₀ / 4000 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hv : ‖otherHalfHorizProj V₀‖ ≤ 1 := (otherHalfHorizProj_norm_le V₀).trans hV₀_unit.le
      have hd : |⟪γ_c t - (Q p_hit : 𝔼), V₀⟫| ≤ r₀ / 4000 :=
        (hgraph_dev (u_curve t) (hu_in_ball t ht)).trans (by
          have := mul_le_mul_of_nonneg_left (hu_norm_le t ht) (by norm_num : (0:ℝ) ≤ 1 / 20000)
          linarith)
      exact (mul_le_mul hd hv (norm_nonneg _) (by linarith [hG.r₀_pos])).trans (by linarith)
    linarith [hG.r₀_pos]
  let φ_c : ℝ → ℝ := fun t => θ_mid + Complex.arg (otherHalfHorizProj (γ_c t) *
    Complex.exp (-(θ_mid : ℂ) * I))
  have hrot_re_pos : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4),
      0 < (otherHalfHorizProj (γ_c t) * Complex.exp (-(θ_mid : ℂ) * I)).re := by
    intro t ht
    have hrot_mid : z_mid * Complex.exp (-(θ_mid : ℂ) * I) = ((2 * r₀ : ℝ) : ℂ) := by
      rw [hz_mid_polar, mul_assoc, ← Complex.exp_add]
      have h0 : (θ_mid : ℂ) * I + -(θ_mid : ℂ) * I = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    have hnorm_diff : ‖otherHalfHorizProj (γ_c t) * Complex.exp (-(θ_mid : ℂ) * I) - ((2 * r₀ : ℝ) : ℂ)‖ <
        0.3 * r₀ := by
      rw [← hrot_mid, ← sub_mul, norm_mul]
      have hneg : -(θ_mid : ℂ) * I = ((-θ_mid : ℝ) : ℂ) * I := by push_cast; ring
      rw [hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hproj_close t ht
    have hre_le := Complex.abs_re_le_norm
      (otherHalfHorizProj (γ_c t) * Complex.exp (-(θ_mid : ℂ) * I) - ((2 * r₀ : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at hre_le
    have := (abs_lt.mp (hre_le.trans_lt hnorm_diff)).1
    linarith [hG.r₀_pos]
  have hφ_c_mem : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4), φ_c t ∈ Icc θ₀ (θ₀ + 4 * Real.pi) := by
    intro t ht
    have harg_lt : |Complex.arg (otherHalfHorizProj (γ_c t) * Complex.exp (-(θ_mid : ℂ) * I))| <
        Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hrot_re_pos t ht))
    have ha := abs_lt.mp harg_lt
    constructor <;> dsimp [φ_c] <;> linarith [hθ_mid_mem.1, hθ_mid_mem.2, Real.pi_pos]
  have hρ_c_mem : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4), ‖otherHalfHorizProj (γ_c t)‖ ∈ Icc r₀ (3 * r₀) := by
    intro t ht
    have hcl := hproj_close t ht
    have h1 := norm_sub_norm_le (otherHalfHorizProj (γ_c t)) z_mid
    have h2 := norm_sub_norm_le z_mid (otherHalfHorizProj (γ_c t))
    rw [norm_sub_rev] at h2
    rw [hz_mid_norm] at h1 h2
    constructor <;> linarith [hG.r₀_pos]
  have hpolar_c : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4),
      otherHalfHorizProj (γ_c t) =
        (‖otherHalfHorizProj (γ_c t)‖ : ℂ) * Complex.exp ((φ_c t : ℂ) * I) := by
    intro t ht
    set z := otherHalfHorizProj (γ_c t)
    set w := z * Complex.exp (-(θ_mid : ℂ) * I)
    have hneg : -(θ_mid : ℂ) * I = ((-θ_mid : ℝ) : ℂ) * I := by push_cast; ring
    have hw_norm : ‖w‖ = ‖z‖ := by
      simp only [w, hneg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmul : ((θ_mid + Complex.arg w : ℝ) : ℂ) * I =
        (θ_mid : ℂ) * I + (Complex.arg w : ℂ) * I := by push_cast; ring
    change z = (‖z‖ : ℂ) * Complex.exp (((θ_mid + Complex.arg w : ℝ) : ℂ) * I)
    rw [hmul, Complex.exp_add, mul_left_comm, ← hw_norm, Complex.norm_mul_exp_arg_mul_I]
    simp only [w]
    rw [mul_left_comm, ← Complex.exp_add]
    have h0 : (θ_mid : ℂ) * I + -(θ_mid : ℂ) * I = 0 := by ring
    rw [h0, Complex.exp_zero, mul_one]
  let H_fn : ℝ → ℝ := fun t => γ_c t 2 - u (‖otherHalfHorizProj (γ_c t)‖, φ_c t)
  have hH_cont : ContinuousOn H_fn (Icc (-r₀ / 4) (r₀ / 4)) := by
    have hφc_cont : ContinuousOn φ_c (Icc (-r₀ / 4) (r₀ / 4)) := by
      intro t ht
      have hrot_c : ContinuousWithinAt (fun s => otherHalfHorizProj (γ_c s) *
          Complex.exp (-(θ_mid : ℂ) * I)) (Icc (-r₀ / 4) (r₀ / 4)) t :=
        ((otherHalfHorizProj.continuous.comp_continuousOn hγ_c_cont) t ht).mul continuousWithinAt_const
      have hslit : otherHalfHorizProj (γ_c t) * Complex.exp (-(θ_mid : ℂ) * I) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (hrot_re_pos t ht))
      exact continuousWithinAt_const.add
        ((Complex.continuousAt_arg hslit).comp_continuousWithinAt
          (f := fun s => otherHalfHorizProj (γ_c s) * Complex.exp (-(θ_mid : ℂ) * I)) hrot_c)
    have hht_cont : ContinuousOn (fun t => γ_c t 2) (Icc (-r₀ / 4) (r₀ / 4)) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hγ_c_cont
    have hu_cont : ContinuousOn (fun t => u (‖otherHalfHorizProj (γ_c t)‖, φ_c t))
        (Icc (-r₀ / 4) (r₀ / 4)) :=
      hG.continuousU.comp
        (((otherHalfHorizProj.continuous.comp_continuousOn hγ_c_cont).norm).prodMk hφc_cont)
        (fun t ht => ⟨hρ_c_mem t ht, hφ_c_mem t ht⟩)
    exact hht_cont.sub hu_cont
  have hosc_hit : ∀ ρ ∈ Icc r₀ (3 * r₀), ∀ φ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
      |u (ρ, φ) - (Q p_hit : 𝔼) 2| ≤ 40 * otherHalfEpsS * r₀ := by
    intro ρ hρ φ hφ
    have h1 := abs_le.mp (hG.oscBound ρ hρ φ hφ ph.1 ⟨hρh.1.le, by linarith [hρh.2, hG.r₀_pos]⟩
      ph.2.1 ⟨hφh.1.le, by linarith [hφh.2, Real.pi_pos]⟩)
    have h2 := abs_le.mp (hG.oscBound ρ hρ φ hφ ph.1 ⟨hρh.1.le, by linarith [hρh.2, hG.r₀_pos]⟩
      (ph.2.1 + 2 * Real.pi) ⟨by linarith [hφh.1, Real.pi_pos], by linarith [hφh.2]⟩)
    have hp_ht : (Q p_hit : 𝔼) 2 = ph.2.2 := by rw [hQp_map]; rfl
    rw [hp_ht]
    exact abs_le.mpr ⟨by linarith [h1.1, hhi_h], by linarith [h2.2, hlo_h]⟩
  have hht_diff : ∀ t ∈ Icc (-r₀ / 4) (r₀ / 4),
      γ_c t 2 - (Q p_hit : 𝔼) 2 = t * vh + ⟪γ_c t - (Q p_hit : 𝔼), V₀⟫ * V₀ 2 := by
    intro t ht
    have hdec := congrArg (fun x : 𝔼 => x 2) (hdecomp (u_curve t) (hu_in_ball t ht))
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hdec
    have hu2 : (u_curve t : 𝔼) 2 = t * vh := by
      change (s₀ • e_hor_E + t • (e_s : 𝔼)) 2 = t * vh
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_hor_z, mul_zero, zero_add, he_s_z]
    rw [hu2] at hdec
    exact hdec
  have hV₀_2_le : |V₀ 2| ≤ 1 := by
    have h := PiLp.norm_apply_le V₀ (2 : Fin 3)
    rwa [hV₀_unit, Real.norm_eq_abs] at h
  have hH_neg : H_fn (-r₀ / 4) < 0 := by
    have hmem : -r₀ / 4 ∈ Icc (-r₀ / 4) (r₀ / 4) := ⟨le_rfl, by linarith [hG.r₀_pos]⟩
    have hd := hht_diff (-r₀ / 4) hmem
    have hdev : |⟪γ_c (-r₀ / 4) - (Q p_hit : 𝔼), V₀⟫| ≤ r₀ / 4000 :=
      (hgraph_dev (u_curve (-r₀ / 4)) (hu_in_ball (-r₀ / 4) hmem)).trans (by
        have := mul_le_mul_of_nonneg_left (hu_norm_le (-r₀ / 4) hmem) (by norm_num : (0:ℝ) ≤ 1 / 20000)
        linarith)
    have hprod : |⟪γ_c (-r₀ / 4) - (Q p_hit : 𝔼), V₀⟫ * V₀ 2| ≤ r₀ / 4000 := by
      rw [abs_mul]
      exact (mul_le_mul hdev hV₀_2_le (abs_nonneg _) (by linarith [hG.r₀_pos])).trans (by linarith)
    have hosc := (abs_le.mp (hosc_hit _ (hρ_c_mem _ hmem) _ (hφ_c_mem _ hmem))).1
    have hprod_u := (abs_le.mp hprod).2
    have hε : 40 * otherHalfEpsS * r₀ = r₀ / 2500 := by unfold otherHalfEpsS; ring
    have hrvh : r₀ / 800 ≤ (r₀ / 4) * vh := by
      have := mul_le_mul_of_nonneg_left htilted (by linarith [hG.r₀_pos] : (0 : ℝ) ≤ r₀ / 4)
      linarith
    have hneg_mul : (-r₀ / 4) * vh = -((r₀ / 4) * vh) := by ring
    dsimp [H_fn]
    linarith [hG.r₀_pos]
  have hH_pos : 0 < H_fn (r₀ / 4) := by
    have hmem : r₀ / 4 ∈ Icc (-r₀ / 4) (r₀ / 4) := ⟨by linarith [hG.r₀_pos], le_rfl⟩
    have hd := hht_diff (r₀ / 4) hmem
    have hdev : |⟪γ_c (r₀ / 4) - (Q p_hit : 𝔼), V₀⟫| ≤ r₀ / 4000 :=
      (hgraph_dev (u_curve (r₀ / 4)) (hu_in_ball (r₀ / 4) hmem)).trans (by
        have := mul_le_mul_of_nonneg_left (hu_norm_le (r₀ / 4) hmem) (by norm_num : (0:ℝ) ≤ 1 / 20000)
        linarith)
    have hprod : |⟪γ_c (r₀ / 4) - (Q p_hit : 𝔼), V₀⟫ * V₀ 2| ≤ r₀ / 4000 := by
      rw [abs_mul]
      exact (mul_le_mul hdev hV₀_2_le (abs_nonneg _) (by linarith [hG.r₀_pos])).trans (by linarith)
    have hosc := (abs_le.mp (hosc_hit _ (hρ_c_mem _ hmem) _ (hφ_c_mem _ hmem))).2
    have hprod_l := (abs_le.mp hprod).1
    have hε : 40 * otherHalfEpsS * r₀ = r₀ / 2500 := by unfold otherHalfEpsS; ring
    have hrvh : r₀ / 800 ≤ (r₀ / 4) * vh := by
      have := mul_le_mul_of_nonneg_left htilted (by linarith [hG.r₀_pos] : (0 : ℝ) ≤ r₀ / 4)
      linarith
    dsimp [H_fn]
    linarith [hG.r₀_pos]
  obtain ⟨t_s, ht_s, hHt_s⟩ := intermediate_value_Icc (by linarith [hG.r₀_pos])
    hH_cont ⟨hH_neg.le, hH_pos.le⟩
  have hht_eq : γ_c t_s 2 = u (‖otherHalfHorizProj (γ_c t_s)‖, φ_c t_s) := sub_eq_zero.mp hHt_s
  have hEq_band : γ_c t_s = coordinateToEuclidean
      (otherHalfBandMap (‖otherHalfHorizProj (γ_c t_s)‖, φ_c t_s,
        u (‖otherHalfHorizProj (γ_c t_s)‖, φ_c t_s))) := by
    rw [← hht_eq]
    exact otherHalf_eq_bandMap_of_proj (hpolar_c t_s ht_s)
  have hmem_Sd : γ_c t_s ∈ otherHalfTwoValuedImage r₀ θ₀ u := by
    rw [hEq_band]
    exact ⟨(‖otherHalfHorizProj (γ_c t_s)‖, φ_c t_s), ⟨hρ_c_mem t_s ht_s, hφ_c_mem t_s ht_s⟩, rfl⟩
  have hz_ball : (f (u_curve t_s)).1 ∈ ball (0:ℂ) 1 := by
    rw [← hReg]; exact (f (u_curve t_s)).2
  exact avoidSd (f (u_curve t_s)).1 hz_ball hmem_Sd

/-! ### 3. Case 2 (`‖Π V₀‖ < 1/200`): nearly horizontal graph over `closedBall 0 (3 r₀)` -/

set_option maxHeartbeats 600000 in
private theorem otherHalf_flat_graph_cuts_case2
    {δb : 𝔼 → ℝ} {hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ} (hG : OtherHalfTwoValuedGraph r₀ θ₀ u)
    (avoidSd : ∀ z ∈ ball (0:ℂ) 1, (Q z : 𝔼) ∉ otherHalfTwoValuedImage r₀ θ₀ u)
    (p_hit : barrierRegularLocus Q)
    {ph : ℝ × ℝ × ℝ}
    (hρh : ph.1 ∈ Ioo r₀ (2 * r₀)) (hφh : ph.2.1 ∈ Ioo θ₀ (θ₀ + 2 * Real.pi))
    (hlo_h : u (ph.1, ph.2.1 + 2 * Real.pi) < ph.2.2) (hhi_h : ph.2.2 < u (ph.1, ph.2.1))
    (hQp_map : (Q p_hit : 𝔼) = coordinateToEuclidean (otherHalfBandMap ph))
    (hcomp : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p_hit x ≤
        ENNReal.ofReal (2 * (10 ^ 13 * universalStableCurvatureConstant * r₀))})
    {V₀ : SurfaceEuclideanSpace} (hV₀_unit : ‖V₀‖ = 1) (hV₀_nonneg : 0 ≤ V₀ 2)
    (hV₀_tilt : ChartTilt (regularLocusCartesian Q) V₀ 0 p_hit)
    (hflat : ‖otherHalfHorizProj V₀‖ < (1 : ℝ) / 200) :
    False := by
  let R_curv : ℝ := 10 ^ 13 * universalStableCurvatureConstant * r₀
  have hC1 : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hr₀_pos : 0 < r₀ := hG.r₀_pos
  have hR_pos : 0 < R_curv := by dsimp [R_curv]; positivity
  let z_h : ℂ := otherHalfHorizProj (Q p_hit : 𝔼)
  have hz_h_eq : z_h = (ph.1 : ℂ) * Complex.exp ((ph.2.1 : ℂ) * I) := by
    dsimp [z_h]; rw [hQp_map]; exact otherHalfHorizProj_bandMap ph
  have hz_h_norm : ‖z_h‖ = ph.1 := by
    rw [hz_h_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG.r₀_pos.trans hρh.1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdist_V : ‖verticalUnit - V₀‖ ≤ 1 / 100 := by
    have hsq1 : ‖otherHalfHorizProj V₀‖ ^ 2 + (V₀ 2) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hV₀_unit
      rw [one_pow, EuclideanSpace.norm_sq_eq] at h
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h ⊢
      change V₀ 0 * V₀ 0 + V₀ 1 * V₀ 1 + (V₀ 2) ^ 2 = 1
      linarith [show V₀ 0 * V₀ 0 = V₀ 0 ^ 2 by ring, show V₀ 1 * V₀ 1 = V₀ 1 ^ 2 by ring]
    have hsq_diff : ‖verticalUnit - V₀‖ ^ 2 = 2 * (1 - V₀ 2) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, otherHalf_verticalUnit_norm, real_inner_self_eq_norm_sq, hV₀_unit,
        real_inner_comm V₀ verticalUnit]
      have hvi : ⟪V₀, verticalUnit⟫ = V₀ 2 := by
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [verticalUnit]
      rw [hvi]; ring
    have h1m : 1 - V₀ 2 ≤ ‖otherHalfHorizProj V₀‖ ^ 2 := by
      have hprod : (1 - V₀ 2) * (1 + V₀ 2) = ‖otherHalfHorizProj V₀‖ ^ 2 := by
        linear_combination -hsq1
      have hle : 1 - V₀ 2 ≤ (1 - V₀ 2) * (1 + V₀ 2) := by
        have hnn : 0 ≤ 1 - V₀ 2 := by
          have : (V₀ 2) ^ 2 ≤ 1 := by linarith [sq_nonneg ‖otherHalfHorizProj V₀‖]
          have : V₀ 2 ≤ 1 := (sq_le_sq₀ hV₀_nonneg zero_le_one).mp (by simpa using this)
          linarith
        have h1le : 1 ≤ 1 + V₀ 2 := by linarith
        have := mul_le_mul_of_nonneg_left h1le hnn
        linarith
      linarith
    have hsq_h : ‖otherHalfHorizProj V₀‖ ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hflat.le 2
    have hlt : ‖verticalUnit - V₀‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hlt
  have hvert_tilt : ChartTilt (regularLocusCartesian Q) verticalUnit (1 / 100) p_hit := by
    have h := chartTilt_of_unit_perturb (V₂ := verticalUnit) hV₀_tilt
    intro w
    exact (h w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  let ρ₂ : ℝ := 1 / (2 * 10 ^ 7)
  have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; norm_num
  have hρ₂_le : ρ₂ ≤ 1 / 4096 := by dsimp [ρ₂]; norm_num
  have htilt₂ : (1 / 100 : ℝ) * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ₂)) ≤ 1 / 2 := by
    dsimp [ρ₂]; norm_num
  obtain ⟨f, hf0, -, -, hfprop⟩ := barrier_regular_intrinsic_tilted_graph_component hδ U hU flat hγ
    hq hQ core harmonic p_hit hR_pos hcomp otherHalf_verticalUnit_norm (by norm_num) hvert_tilt
    hρ₂_pos hρ₂_le htilt₂
  let rG : ℝ := R_curv / universalStableCurvatureConstant * (ρ₂ / 16)
  have hrG_ge : 10 * r₀ < rG := by
    dsimp [rG, R_curv, ρ₂]
    have hCne : universalStableCurvatureConstant ≠ 0 := by linarith
    field_simp [hCne]
    linarith [hG.r₀_pos]
  let emb : ℂ → normalReferencePlane verticalUnit := fun z =>
    ⟨coordinateToEuclidean ![z.re, z.im, 0], by
      rw [normalReferencePlane, Submodule.mem_orthogonal_singleton_iff_inner_right,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [verticalUnit]⟩
  have hemb_cont : Continuous emb := by
    refine Continuous.subtype_mk (coordinateToEuclidean.continuous.comp ?_) _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  have hemb_norm : ∀ z : ℂ, ‖emb z‖ = ‖z‖ := fun z => by
    have hsq : ‖emb z‖ ^ 2 = ‖z‖ ^ 2 := by
      change ‖coordinateToEuclidean ![z.re, z.im, 0]‖ ^ 2 = ‖z‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change z.re ^ 2 + z.im ^ 2 + 0 ^ 2 = z.re * z.re + z.im * z.im
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hemb_proj : ∀ z : ℂ, otherHalfHorizProj (emb z : 𝔼) = z := fun z => by
    apply Complex.ext <;> simp [emb, otherHalfHorizProj, spatialGraphProjection, surfaceCartesianEquiv]
  have hsub_ball : ∀ z ∈ closedBall (0:ℂ) (3 * r₀),
      emb (z - z_h) ∈ ball (0 : normalReferencePlane verticalUnit) rG := by
    intro z hz
    rw [mem_ball_zero_iff, hemb_norm]
    have h1 : ‖z‖ ≤ 3 * r₀ := mem_closedBall_zero_iff.mp hz
    have h2 := norm_sub_le z z_h
    rw [hz_h_norm] at h2
    have hph2 : ph.1 < 2 * r₀ := hρh.2
    linarith [hph2, hrG_ge]
  let v_gr : ℂ → ℝ := fun z => (Q (f (emb (z - z_h))) : 𝔼) 2
  have hv_proj : ∀ z ∈ closedBall (0:ℂ) (3 * r₀),
      otherHalfHorizProj (Q (f (emb (z - z_h))) : 𝔼) = z := by
    intro z hz
    have hpr := (hfprop (emb (z - z_h)) (hsub_ball z hz)).2.1
    have hpr_eq : ((normalReferencePlane verticalUnit).orthogonalProjectionOnto
        ((Q (f (emb (z - z_h))) : 𝔼) - (Q p_hit : 𝔼)) : 𝔼) = (emb (z - z_h) : 𝔼) :=
      congrArg Subtype.val hpr
    have hsub_eq : (Q (f (emb (z - z_h))) : 𝔼) - (Q p_hit : 𝔼) =
        (emb (z - z_h) : 𝔼) + ⟪(Q (f (emb (z - z_h))) : 𝔼) - (Q p_hit : 𝔼), verticalUnit⟫ • verticalUnit := by
      rw [← hpr_eq]
      exact otherHalf_orth_decomp otherHalf_verticalUnit_norm _
    have hmap := congrArg otherHalfHorizProj hsub_eq
    rw [map_sub, map_add, map_smul, otherHalfHorizProj_verticalUnit, smul_zero, add_zero, hemb_proj] at hmap
    change otherHalfHorizProj (Q (f (emb (z - z_h))) : 𝔼) - z_h = z - z_h at hmap
    linear_combination hmap
  let R_rec : Set (ℝ × ℝ) := Icc r₀ (3 * r₀) ×ˢ Icc θ₀ (θ₀ + 4 * Real.pi)
  let diff_fn : ℝ × ℝ → ℝ := fun x => v_gr ((x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)) - u x
  have hdiff_cont : ContinuousOn diff_fn R_rec := by
    have hpol : Continuous (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hv_cont : ContinuousOn v_gr (closedBall (0:ℂ) (3 * r₀)) := by
      intro z hz
      have h1 := (hfprop (emb (z - z_h)) (hsub_ball z hz)).2.2.2.1.continuousAt
      have h2 : Continuous (fun w : ℂ => emb (w - z_h)) := hemb_cont.comp (continuous_id.sub continuous_const)
      have h3 := ContinuousAt.comp (g := fun u => (Q (f u) : 𝔼)) (f := fun w => emb (w - z_h))
        h1 h2.continuousAt
      exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp h3).continuousWithinAt
    have hmaps : MapsTo (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)) R_rec
        (closedBall (0:ℂ) (3 * r₀)) := fun x hx => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hG.r₀_pos.le.trans hx.1.1), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hx.1.2
    exact (hv_cont.comp hpol.continuousOn hmaps).sub hG.continuousU
  have hdiff_ne : ∀ x ∈ R_rec, diff_fn x ≠ 0 := by
    intro x hx h0
    have hv_eq : v_gr ((x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)) = u x := sub_eq_zero.mp h0
    have hz_mem : (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) ∈ closedBall (0:ℂ) (3 * r₀) := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hG.r₀_pos.le.trans hx.1.1), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hx.1.2
    let q_pt := f (emb ((x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) - z_h))
    have hEq : (Q q_pt.1 : 𝔼) = coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)) := by
      rw [← hv_eq]
      exact otherHalf_eq_bandMap_of_proj (hv_proj _ hz_mem)
    have hz_ball : q_pt.1 ∈ ball (0:ℂ) 1 := by rw [← hReg]; exact q_pt.2
    exact avoidSd q_pt.1 hz_ball (hEq ▸ ⟨x, hx, rfl⟩)
  have hv_zh : v_gr z_h = ph.2.2 := by
    dsimp [v_gr]
    have h0 : emb (z_h - z_h) = 0 := by
      rw [sub_self]
      apply Subtype.ext
      change coordinateToEuclidean ![(0:ℝ), 0, 0] = 0
      ext i; fin_cases i <;> simp
    rw [h0, hf0, hQp_map]; rfl
  have hx_top : (ph.1, ph.2.1) ∈ R_rec :=
    ⟨⟨hρh.1.le, by linarith [hρh.2, hG.r₀_pos]⟩, ⟨hφh.1.le, by linarith [hφh.2, Real.pi_pos]⟩⟩
  have hx_bot : (ph.1, ph.2.1 + 2 * Real.pi) ∈ R_rec :=
    ⟨⟨hρh.1.le, by linarith [hρh.2, hG.r₀_pos]⟩, ⟨by linarith [hφh.1, Real.pi_pos], by linarith [hφh.2]⟩⟩
  have hneg : diff_fn (ph.1, ph.2.1) < 0 := by
    dsimp [diff_fn]; rw [← hz_h_eq, hv_zh]; linarith
  have hpos : 0 < diff_fn (ph.1, ph.2.1 + 2 * Real.pi) := by
    dsimp [diff_fn]
    have hper : (ph.1 : ℂ) * Complex.exp (((ph.2.1 + 2 * Real.pi : ℝ) : ℂ) * I) = z_h := by
      rw [hz_h_eq]; congr 1
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hper, hv_zh]; linarith
  have hRconn : IsPreconnected R_rec := isPreconnected_Icc.prod isPreconnected_Icc
  obtain ⟨x_0, hx_0, h0⟩ := (hRconn.image diff_fn hdiff_cont).Icc_subset
    ⟨_, hx_top, rfl⟩ ⟨_, hx_bot, rfl⟩ ⟨hneg.le, hpos.le⟩
  exact hdiff_ne x_0 hx_0 h0

/-! ### 4. Main "cut the axis" theorem -/

/-- **Cut-the-axis contradiction:** an unconditionally immersed F6 barrier disk `Q` avoiding the
2-valued graph `Sd`, passing through a point `p_hit ∈ E₀` at extrinsic distance `> 2 * R_curv`
from `∂Q`, cannot exist (`False`). -/
theorem otherHalf_flat_graph_cuts_two_valued
    {δb : 𝔼 → ℝ} {hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ} (hG : OtherHalfTwoValuedGraph r₀ θ₀ u)
    (avoidSd : ∀ z ∈ ball (0:ℂ) 1, (Q z : 𝔼) ∉ otherHalfTwoValuedImage r₀ θ₀ u)
    {z_hit : ℂ} (hz_hit : z_hit ∈ ball (0:ℂ) 1)
    (hHit_E0 : (Q z_hit : 𝔼) ∈ otherHalfInnerE0 r₀ θ₀ u)
    (hFar : ∀ θ : loopCircle,
      2 * (10 ^ 13 * universalStableCurvatureConstant * r₀) < dist (Q z_hit : 𝔼) (γU θ : 𝔼)) :
    False := by
  let instPreconn : PreconnectedSpace (barrierRegularLocus Q) :=
    isPreconnected_iff_preconnectedSpace.mp (by rw [hReg]; exact (convex_ball (0:ℂ) 1).isPreconnected)
  let p_hit : barrierRegularLocus Q := ⟨z_hit, show z_hit ∈ (barrierRegularLocus Q : Set ℂ) by rw [hReg]; exact hz_hit⟩
  have hC1 : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hr₀_pos : 0 < r₀ := hG.r₀_pos
  have hcomp : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p_hit x ≤
        ENNReal.ofReal (2 * (10 ^ 13 * universalStableCurvatureConstant * r₀))} :=
    barrier_regular_intrinsic_ball_isCompact_of_extrinsic_dist hq hQ hReg p_hit
      (by positivity) (fun θ => hFar θ)
  rcases hHit_E0 with ⟨Qh, ⟨ph, ⟨hρh, hφh, hlo_h, hhi_h⟩, hQh_eq⟩, hQp_eq⟩
  have hQp_map : (Q p_hit : 𝔼) = coordinateToEuclidean (otherHalfBandMap ph) := by
    change (Q z_hit : 𝔼) = _
    rw [← hQp_eq, ← hQh_eq]
  obtain ⟨_, _, regL, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  let ψ_h : ℂ → Fin 3 → ℝ := regularLocusCartesian Q ∘ (chartAt ℂ p_hit).symm
  have hψ_inj : Injective (fderiv ℝ ψ_h ((chartAt ℂ p_hit) p_hit)) :=
    (regL p_hit _ ((chartAt ℂ p_hit).map_source (mem_chart_source ℂ p_hit))).2
  let V_raw : 𝔼 := euclideanUnitChartNormal ψ_h ((chartAt ℂ p_hit) p_hit)
  let V₀ : 𝔼 := if 0 ≤ V_raw 2 then V_raw else -V_raw
  have hV₀_unit : ‖V₀‖ = 1 := by
    have h1 := euclideanUnitChartNormal_unit hψ_inj
    dsimp [V₀, V_raw]; split_ifs <;> simp [h1]
  have hV₀_nonneg : 0 ≤ V₀ 2 := by
    dsimp [V₀]; split_ifs with h
    · exact h
    · simp only [PiLp.neg_apply]; linarith
  have hV₀_tilt : ChartTilt (regularLocusCartesian Q) V₀ 0 p_hit := by
    intro w
    have hort : ⟪coordinateToEuclidean (fderiv ℝ ψ_h ((chartAt ℂ p_hit) p_hit) w), V_raw⟫ = 0 :=
      (chartEuclideanTangent_iff_unitNormal (F := regularLocusCartesian Q) (e := chartAt ℂ p_hit)
        hψ_inj _).mp ⟨w, rfl⟩
    have h0 : ⟪coordinateToEuclidean (fderiv ℝ ψ_h ((chartAt ℂ p_hit) p_hit) w), V₀⟫ = 0 := by
      dsimp only [V₀]
      split_ifs
      · exact hort
      · rw [inner_neg_right, hort, neg_zero]
    rw [h0, abs_zero, zero_mul]
  by_cases htilted : (1 : ℝ) / 200 ≤ ‖otherHalfHorizProj V₀‖
  · exact otherHalf_flat_graph_cuts_case1 flat hγ hq hQ core harmonic hReg hG avoidSd p_hit
      hρh hφh hlo_h hhi_h hQp_map hcomp hV₀_unit hV₀_tilt htilted
  · push Not at htilted
    exact otherHalf_flat_graph_cuts_case2 flat hγ hq hQ core harmonic hReg hG avoidSd p_hit
      hρh hφh hlo_h hhi_h hQp_map hcomp hV₀_unit hV₀_nonneg hV₀_tilt htilted

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_flat_graph_cuts_two_valued
