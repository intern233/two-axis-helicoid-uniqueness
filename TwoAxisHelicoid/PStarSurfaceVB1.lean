import TwoAxisHelicoid.PStarSurfaceHalfBall

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section PStarSurfaceVB1
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- **Lemma 3.1 (Upper-ball disjointness for `VB^(1)`):**
If `p, p' ∈ S_cl` are `8 ρ₁`-intrinsically separated and both upper half-balls miss `X '' S_cl`, then
the Euclidean balls `ball (X p + (ρ₁ / 8) • N p) (ρ₁ / 16)` and
`ball (X p' + (ρ₁ / 8) • N p') (ρ₁ / 16)` are disjoint! -/
theorem pstar_vb1_upper_balls_disjoint
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {S_cl : Set M} {p p' : M} {B : ℝ} (hBpos : 0 < B)
    (hpS : p ∈ S_cl) (hp'S : p' ∈ S_cl)
    (Gp : UniformTangentGraph Y N p B (pstarPackSheetR1 B))
    (Gp' : UniformTangentGraph Y N p' B (pstarPackSheetR1 B))
    (hsep : ENNReal.ofReal (8 * pstarPackRho B) ≤ riemannianEDistOf g p p')
    (hfree : ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∉ pstarUpperHalfBall Gp (pstarPackRho B))
    (hfree' : ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∉ pstarUpperHalfBall Gp' (pstarPackRho B)) :
    Disjoint
      (ball (coordinateToEuclidean (Y p) + (pstarPackRho B / 8) • N p) (pstarPackRho B / 16))
      (ball (coordinateToEuclidean (Y p') + (pstarPackRho B / 8) • N p') (pstarPackRho B / 16)) := by
  let R₁ := pstarPackSheetR1 B
  let r := pstarPackSheetR B
  let τ := pstarPackTau B
  let ρ₁ := pstarPackRho B
  have hr_pos : 0 < r := by dsimp [r, pstarPackSheetR]; positivity
  have hτ_pos : 0 < τ := by dsimp [τ, pstarPackTau]; positivity
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁, pstarPackRho]; positivity
  have hrR : r ≤ R₁ := by
    dsimp [r, R₁, pstarPackSheetR, pstarPackSheetR1]
    exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
  rw [Set.disjoint_left]
  intro x hx hx'
  set c := coordinateToEuclidean (Y p) + (ρ₁ / 8) • N p
  set c' := coordinateToEuclidean (Y p') + (ρ₁ / 8) • N p'
  have hcc : ‖c' - c‖ < ρ₁ / 8 := by
    have h1 := mem_ball.mp hx
    have h2 := mem_ball.mp hx'
    calc ‖c' - c‖ = dist c' c := (dist_eq_norm _ _).symm
      _ ≤ dist c' x + dist x c := dist_triangle _ _ _
      _ < ρ₁ / 16 + ρ₁ / 16 := by rw [dist_comm] at h2; linarith only [h1, h2]
      _ = ρ₁ / 8 := by ring
  have hdiff : coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p) =
      (c' - c) + (ρ₁ / 8) • (N p - N p') := by
    dsimp [c, c']; rw [smul_sub]; abel
  have hclose_half : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ < ρ₁ / 2 := by
    rw [hdiff]
    calc ‖(c' - c) + (ρ₁ / 8) • (N p - N p')‖
        ≤ ‖c' - c‖ + ‖(ρ₁ / 8) • (N p - N p')‖ := norm_add_le _ _
      _ = ‖c' - c‖ + (ρ₁ / 8) * ‖N p - N p'‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith only [hρ₁_pos])]
      _ ≤ ‖c' - c‖ + (ρ₁ / 8) * (‖N p‖ + ‖N p'‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by linarith only [hρ₁_pos] : (0 : ℝ) ≤ ρ₁ / 8))
      _ < ρ₁ / 8 + (ρ₁ / 8) * (1 + 1) := by rw [unit p, unit p']; linarith only [hcc]
      _ = 3 / 8 * ρ₁ := by ring
      _ < ρ₁ / 2 := by linarith only [hρ₁_pos]
  -- Disjointness of `Gp.restrict r` and `Gp'.restrict r`.
  have hfits : 4 * r + ρ₁ < R₁ := by
    dsimp [r, ρ₁, R₁, pstarPackSheetR, pstarPackRho, pstarPackSheetR1]
    have h1 : (4 * (1 / 200) + 5 / 10000000000 : ℝ) < 1 / 40 := by norm_num
    have hdiv := div_lt_div_of_pos_right h1 hBpos
    linarith only [hdiv, show (4 * (1 / 200) + 5 / 10000000000 : ℝ) / B =
      4 * ((1 / 200) / B) + (5 / 10000000000) / B by ring]
  have hdisj : ∀ a ∈ ball (0 : normalReferencePlane (N p)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N p')) r,
        (Gp.restrict hrR).parameter a ≠ (Gp'.restrict hrR).parameter b := by
    rcases uniformTangentGraph_same_sheet_or_disjoint Gp (Gp'.restrict hrR) embedded regular
      (unit p) hr_pos (by linarith only [hclose_half, hρ₁_pos]) hfits with hdisjFull | ⟨a, ha, hap⟩
    · exact fun a ha b hb => hdisjFull a (ball_subset_ball hrR ha) b hb
    · exfalso
      have ha_norm : ‖a‖ < ρ₁ / 2 := by
        have hproj := Gp.projection a ha
        rw [hap] at hproj
        rw [← hproj]
        exact ((normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _).trans_lt hclose_half
      have hdg := cm2_uniformTangentGraph_riemannianEDist_le g embedded smoothY isometric regular Gp ha
      rw [hap] at hdg
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * ‖a‖)).mp (hsep.trans hdg)
      linarith only [ha_norm, hreal, hρ₁_pos]
  -- Nearby normals agree up to sign `σ ∈ {+1, -1}` within `δ = 1 / 500`.
  have hρτ : ρ₁ ≤ τ := by
    dsimp [ρ₁, τ, pstarPackRho, pstarPackTau]
    exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
  have hBτ : 8 * B * τ ≤ 1 := by
    dsimp [τ, pstarPackTau]
    have h1 : 8 * B * ((1 / 200000) / B) = 8 / 200000 := by field_simp [hBpos.ne']
    linarith only [h1]
  have hroom : 4 * τ < r := by
    dsimp [τ, r, pstarPackTau, pstarPackSheetR]
    have h1 : (4 * (1 / 200000) : ℝ) < 1 / 200 := by norm_num
    have hdiv := div_lt_div_of_pos_right h1 hBpos
    linarith only [hdiv, show (4 * (1 / 200000) : ℝ) / B = 4 * ((1 / 200000) / B) by ring]
  have hδ₁ : 4 * B * ρ₁ ≤ 1 / 500 := by
    dsimp [ρ₁, pstarPackRho]
    have h1 : 4 * B * ((5 / 10000000000 : ℝ) / B) = 20 / 10000000000 := by field_simp [hBpos.ne']; ring
    linarith only [h1]
  have hδ₂ : 2 * ((ρ₁ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
    have hsimp : (ρ₁ + 10 * (8 * B) * τ ^ 2) / τ = 5 / 10000 := by
      dsimp [ρ₁, τ, pstarPackRho, pstarPackTau]
      field_simp [hBpos.ne']; norm_num
    rw [hsimp]; norm_num
  obtain ⟨σ, hσ, hσN⟩ := nearby_normals_sign Gp (Gp'.restrict hrR) embedded regular perpendicular
    unit hBpos.le hr_pos hrR (by linarith only [hclose_half, hρ₁_pos]) hfits hτ_pos hρτ hBτ hroom
    hδ₁ hδ₂ (by norm_num)
  rcases hσ with rfl | rfl
  · -- Case `σ = +1` (`‖N p' - N p‖ ≤ 1 / 500`): `p'` lies strictly below `G_p`, so `p` lies strictly above `G_{p'}`!
    rw [one_smul] at hσN
    have hsmall : 200 * B * r ≤ 1 := by
      dsimp [r, pstarPackSheetR]
      have h1 : 200 * B * ((1 / 200) / B) = 1 := by field_simp [hBpos.ne']
      linarith only [h1]
    have h60ρ : 60 * ρ₁ ≤ r := by
      dsimp [ρ₁, r, pstarPackRho, pstarPackSheetR]
      have h1 : 60 * (5 / 10000000000 : ℝ) ≤ 1 / 200 := by norm_num
      have hdiv := div_le_div_of_nonneg_right h1 hBpos.le
      linarith only [hdiv, show 60 * ((5 / 10000000000 : ℝ) / B) = (60 * (5 / 10000000000)) / B by ring]
    -- Since `p' ∉ B⁺(p, ρ₁)` and `‖X p' - X p‖ < ρ₁`, `⟪X p' - X p, N p⟫ ≤ pstarSheetHeight Gp (X p')`.
    have hle_p : ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ ≤
        pstarSheetHeight Gp (coordinateToEuclidean (Y p')) := by
      by_contra hgt; push Not at hgt
      exact hfree p' hp'S ⟨by linarith only [hclose_half, hρ₁_pos], hgt⟩
    -- Strict inequality: equality would put `p'` on `G_p` at parameter `< ρ₁/2`, contradicting `hdisj`.
    set a' : normalReferencePlane (N p) :=
      (normalReferencePlane (N p)).orthogonalProjectionOnto
        (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))
    have ha'_ball : a' ∈ ball (0 : normalReferencePlane (N p)) r := by
      rw [mem_ball_zero_iff]
      have hn := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))
      linarith only [hn, hclose_half, h60ρ, hρ₁_pos]
    have hlt_p : ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ <
        pstarSheetHeight Gp (coordinateToEuclidean (Y p')) := by
      refine lt_of_le_of_ne hle_p fun heq => ?_
      have hXg : coordinateToEuclidean (Y (Gp.parameter a')) = coordinateToEuclidean (Y p') := by
        have h1 := Gp.graph a' (ball_subset_ball hrR ha'_ball)
        have h2 := pstar_normal_decomp (unit p)
          (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))
        have h3 : coordinateToEuclidean (Y p') = coordinateToEuclidean (Y p) +
            (a' : SurfaceEuclideanSpace) +
            ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ • N p := by
          have := congrArg (coordinateToEuclidean (Y p) + ·) h2
          simpa [a', add_assoc] using this
        rw [h3, h1]
        have heq' : ⟪coordinateToEuclidean (Y (Gp.parameter a')) - coordinateToEuclidean (Y p), N p⟫ =
            ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ := heq.symm
        rw [heq']
      have hp_eq : Gp.parameter a' = p' := embedded.injective (pstarPack_toEuclidean_injective hXg)
      exact hdisj a' ha'_ball 0 (mem_ball_self hr_pos) (by rw [show (Gp'.restrict hrR).parameter 0 = p' from Gp'.center]; exact hp_eq)
    -- Apply IVT along `t ↦ X (Gp.parameter (t • a'))` to `φ(t) = ⟪· - X p', N p'⟫ - pstarSheetHeight Gp' (·)`.
    let φ : ℝ → ℝ := fun t =>
      ⟪coordinateToEuclidean (Y (Gp.parameter (t • a'))) - coordinateToEuclidean (Y p'), N p'⟫ -
        pstarSheetHeight Gp' (coordinateToEuclidean (Y (Gp.parameter (t • a'))))
    have ht_ball : ∀ t ∈ Icc (0 : ℝ) 1, t • a' ∈ ball (0 : normalReferencePlane (N p)) r := by
      intro t ht
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp ha'_ball)
    have hX_in_r : ∀ t ∈ Icc (0 : ℝ) 1,
        coordinateToEuclidean (Y (Gp.parameter (t • a'))) ∈ ball (coordinateToEuclidean (Y p')) r := by
      intro t ht
      rw [mem_ball, dist_eq_norm]
      have htr := Gp.travel (t • a') (ball_subset_ball hrR (ht_ball t ht))
      rw [dist_eq_norm] at htr
      have ha_le : ‖t • a'‖ ≤ ρ₁ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        have hn := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le
          (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hn.trans hclose_half.le)
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (coordinateToEuclidean (Y (Gp.parameter (t • a'))))
        (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y p'))
      rw [norm_sub_rev (coordinateToEuclidean (Y p))] at htri
      linarith only [htri, htr, ha_le, hclose_half, h60ρ, hρ₁_pos]
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
      have hcurve : ContinuousOn (fun t : ℝ => coordinateToEuclidean (Y (Gp.parameter (t • a')))) (Icc 0 1) :=
        (coordinateToEuclidean.continuous.comp embedded.continuous).comp_continuousOn
          (Gp.continuous.comp (continuous_id.smul continuous_const).continuousOn
            (fun t ht => ball_subset_ball hrR (ht_ball t ht)))
      exact ((hcurve.sub continuousOn_const).inner continuousOn_const).sub
        ((pstarSheetHeight_continuousOn Gp' embedded).comp hcurve
          (fun t ht => ball_subset_ball hrR (hX_in_r t ht)))
    have hφ_ne : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0 := by
      intro t ht h0
      have heq := sub_eq_zero.mp h0
      set b : normalReferencePlane (N p') :=
        (normalReferencePlane (N p')).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (Gp.parameter (t • a'))) - coordinateToEuclidean (Y p'))
      have hb_ball : b ∈ ball (0 : normalReferencePlane (N p')) r := by
        rw [mem_ball_zero_iff]
        have h1 := mem_ball.mp (hX_in_r t ht); rw [dist_eq_norm] at h1
        exact ((normalReferencePlane (N p')).norm_orthogonalProjectionOnto_apply_le _).trans_lt h1
      have hXeq : coordinateToEuclidean (Y (Gp'.parameter b)) =
          coordinateToEuclidean (Y (Gp.parameter (t • a'))) := by
        have h1 := Gp'.graph b (ball_subset_ball hrR hb_ball)
        have h2 := pstar_normal_decomp (unit p')
          (coordinateToEuclidean (Y (Gp.parameter (t • a'))) - coordinateToEuclidean (Y p'))
        have h3 : coordinateToEuclidean (Y (Gp.parameter (t • a'))) = coordinateToEuclidean (Y p') +
            (b : SurfaceEuclideanSpace) +
            ⟪coordinateToEuclidean (Y (Gp.parameter (t • a'))) - coordinateToEuclidean (Y p'), N p'⟫ • N p' := by
          have := congrArg (coordinateToEuclidean (Y p') + ·) h2
          simpa [b, add_assoc] using this
        rw [h3, h1]
        have heq' : ⟪coordinateToEuclidean (Y (Gp'.parameter b)) - coordinateToEuclidean (Y p'), N p'⟫ =
            ⟪coordinateToEuclidean (Y (Gp.parameter (t • a'))) - coordinateToEuclidean (Y p'), N p'⟫ := heq.symm
        rw [heq']
      have hpeq : Gp.parameter (t • a') = Gp'.parameter b :=
        embedded.injective (pstarPack_toEuclidean_injective hXeq.symm)
      exact hdisj (t • a') (ht_ball t ht) b hb_ball hpeq
    -- Evaluate `φ 1 > 0`!
    have hφ1_pos : 0 < φ 1 := by
      set Δ : ℝ := pstarSheetHeight Gp (coordinateToEuclidean (Y p')) -
        ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫
      have hΔ_pos : 0 < Δ := sub_pos.mpr hlt_p
      have h1diff : coordinateToEuclidean (Y (Gp.parameter ((1 : ℝ) • a'))) -
          coordinateToEuclidean (Y p') = Δ • N p := by
        rw [one_smul]
        have h1 := Gp.graph a' (ball_subset_ball hrR ha'_ball)
        have h2 := pstar_normal_decomp (unit p)
          (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))
        have h3 : coordinateToEuclidean (Y p') = coordinateToEuclidean (Y p) +
            (a' : SurfaceEuclideanSpace) +
            ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ • N p := by
          have := congrArg (coordinateToEuclidean (Y p) + ·) h2
          simpa [a', add_assoc] using this
        rw [h1, h3]
        change (coordinateToEuclidean (Y p) + (a' : SurfaceEuclideanSpace) +
            pstarSheetHeight Gp (coordinateToEuclidean (Y p')) • N p) -
          (coordinateToEuclidean (Y p) + (a' : SurfaceEuclideanSpace) +
            ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ • N p) = Δ • N p
        rw [sub_smul]; abel
      have hdot : 9 / 10 ≤ ⟪N p, N p'⟫ := by
        have h1 : |⟪N p' - N p, N p⟫| ≤ 1 / 500 := by
          calc |⟪N p' - N p, N p⟫| ≤ ‖N p' - N p‖ * ‖N p‖ := abs_real_inner_le_norm _ _
            _ = ‖N p' - N p‖ := by rw [unit p, mul_one]
            _ ≤ 1 / 500 := hσN
        rw [inner_sub_left, real_inner_self_eq_norm_sq, unit p, one_pow, real_inner_comm] at h1
        linarith only [(abs_le.mp h1).1]
      have hproj_norm : ‖(normalReferencePlane (N p')).orthogonalProjectionOnto (Δ • N p)‖ ≤
          (1 / 500) * Δ := by
        have hPN2 : (normalReferencePlane (N p')).orthogonalProjectionOnto (N p') = 0 := by
          apply Subtype.ext
          rw [upperRegion_projection_eq (unit p'), real_inner_self_eq_norm_sq, unit p']; simp
        have heq : (normalReferencePlane (N p')).orthogonalProjectionOnto (Δ • N p) =
            Δ • (normalReferencePlane (N p')).orthogonalProjectionOnto (N p - N p') := by
          rw [map_smul, map_sub, hPN2, sub_zero]
        rw [heq, norm_smul, Real.norm_of_nonneg hΔ_pos.le]
        have hle := (normalReferencePlane (N p')).norm_orthogonalProjectionOnto_apply_le (N p - N p')
        rw [norm_sub_rev] at hle
        exact (mul_le_mul_of_nonneg_left (hle.trans hσN) hΔ_pos.le).trans_eq (mul_comm _ _)
      have hh_bd : |pstarSheetHeight Gp' (coordinateToEuclidean (Y (Gp.parameter ((1 : ℝ) • a'))))| ≤
          (1 / 10) * Δ := by
        unfold pstarSheetHeight
        rw [h1diff]
        set u := (normalReferencePlane (N p')).orthogonalProjectionOnto (Δ • N p)
        have hu_ball : u ∈ ball (0 : normalReferencePlane (N p')) R₁ := by
          have h1 := mem_ball.mp (hX_in_r 1 ⟨zero_le_one, le_rfl⟩)
          rw [dist_eq_norm, h1diff] at h1
          rw [mem_ball_zero_iff]
          exact ((normalReferencePlane (N p')).norm_orthogonalProjectionOnto_apply_le _).trans_lt
            (lt_of_lt_of_le h1 hrR)
        have hb := Gp'.height_bound embedded regular perpendicular hBpos.le hu_ball
        have hu_r : ‖u‖ ≤ r := by
          have h1 := mem_ball.mp (hX_in_r 1 ⟨zero_le_one, le_rfl⟩)
          rw [dist_eq_norm, h1diff] at h1
          exact ((normalReferencePlane (N p')).norm_orthogonalProjectionOnto_apply_le _).trans h1.le
        have h8 : 8 * B * ‖u‖ ^ 2 ≤ (1 / 25) * ‖u‖ := by
          have hbr : 8 * B * r ≤ 1 / 25 := by linarith only [hsmall]
          have hbu : 8 * B * ‖u‖ ≤ 8 * B * r := mul_le_mul_of_nonneg_left hu_r (by positivity)
          nlinarith only [hbr, hbu, norm_nonneg u]
        exact hb.trans (h8.trans (by linarith only [hproj_norm, hΔ_pos]))
      dsimp only [φ]
      rw [h1diff, real_inner_smul_left]
      have h1 : (9 / 10) * Δ ≤ Δ * ⟪N p, N p'⟫ := by nlinarith only [hdot, hΔ_pos]
      have h2 := (abs_le.mp hh_bd).2
      linarith only [h1, h2, hΔ_pos]
    -- Hence `φ 0 > 0` by IVT, i.e., `X p ∈ pstarUpperHalfBall Gp' ρ₁`, contradicting `hfree'`!
    have hφ0_pos : 0 < φ 0 := by
      by_contra hle; push Not at hle
      obtain ⟨tStar, htStar, hzero⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hle, hφ1_pos.le⟩
      exact hφ_ne tStar htStar hzero
    have hφ0_eq : φ 0 = ⟪coordinateToEuclidean (Y p) - coordinateToEuclidean (Y p'), N p'⟫ -
        pstarSheetHeight Gp' (coordinateToEuclidean (Y p)) := by
      simp [φ, Gp.center]
    rw [hφ0_eq] at hφ0_pos
    refine hfree' p hpS ⟨?_, by linarith only [hφ0_pos]⟩
    rw [norm_sub_rev]
    linarith only [hclose_half, hρ₁_pos]
  · -- Case `σ = -1` (`‖N p' + N p‖ ≤ 1 / 500`): `X p' ∈ pstarUpperHalfBall Gp ρ₁` directly!
    rw [neg_one_smul, sub_neg_eq_add] at hσN
    have hinner_neg : ⟪N p', N p⟫ ≤ -(1 - 1 / 500) := by
      have h1 : |⟪N p' + N p, N p⟫| ≤ 1 / 500 := by
        calc |⟪N p' + N p, N p⟫| ≤ ‖N p' + N p‖ * ‖N p‖ := abs_real_inner_le_norm _ _
          _ = ‖N p' + N p‖ := by rw [unit p, mul_one]
          _ ≤ 1 / 500 := hσN
      rw [inner_add_left, real_inner_self_eq_norm_sq, unit p, one_pow] at h1
      linarith only [(abs_le.mp h1).2]
    have hdot_big : ρ₁ / 10 < ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), N p⟫ := by
      rw [hdiff, inner_add_left, real_inner_smul_left]
      have hnp : ⟪N p - N p', N p⟫ = 1 - ⟪N p', N p⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, unit p, one_pow]
      rw [hnp]
      have hcc_ip : |⟪c' - c, N p⟫| < ρ₁ / 8 := by
        calc |⟪c' - c, N p⟫| ≤ ‖c' - c‖ * ‖N p‖ := abs_real_inner_le_norm _ _
          _ = ‖c' - c‖ := by rw [unit p, mul_one]
          _ < ρ₁ / 8 := hcc
      nlinarith only [(abs_le.mp hcc_ip.le).1, hinner_neg, hρ₁_pos]
    have hsh_small : |pstarSheetHeight Gp (coordinateToEuclidean (Y p'))| ≤ ρ₁ / 100 := by
      unfold pstarSheetHeight
      set a' := (normalReferencePlane (N p)).orthogonalProjectionOnto
        (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))
      have ha_norm : ‖a'‖ ≤ ρ₁ / 2 :=
        ((normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _).trans hclose_half.le
      have ha_ball : a' ∈ ball (0 : normalReferencePlane (N p)) R₁ := by
        rw [mem_ball_zero_iff]
        dsimp [ρ₁, R₁, pstarPackRho, pstarPackSheetR1] at ha_norm ⊢
        have h1 : (5 / 10000000000 : ℝ) / 2 < 1 / 40 := by norm_num
        have hdiv := div_lt_div_of_pos_right h1 hBpos
        linarith only [ha_norm, hdiv, show ((5 / 10000000000 : ℝ) / 2) / B = (5 / 10000000000 / B) / 2 by ring]
      have hb := Gp.height_bound embedded regular perpendicular hBpos.le ha_ball
      have hBr : 8 * B * (ρ₁ / 2) ≤ 1 / 50 := by
        dsimp [ρ₁, pstarPackRho]
        have h1 : 8 * B * ((5 / 10000000000 : ℝ) / B / 2) = 20 / 10000000000 := by
          field_simp [hBpos.ne']; ring
        linarith only [h1]
      have hsq : ‖a'‖ ^ 2 ≤ (ρ₁ / 2) * (ρ₁ / 2) := by nlinarith only [ha_norm, norm_nonneg a', hρ₁_pos]
      exact hb.trans (by nlinarith only [hsq, hBr, hBpos, hρ₁_pos])
    refine hfree p' hp'S ⟨by linarith only [hclose_half, hρ₁_pos], ?_⟩
    linarith only [hdot_big, (abs_le.mp hsh_small).2, hρ₁_pos]

/-- **Lemma 3.1 (Shell packing of `VB^(1)`):**
any finite `8 ρ₁`-intrinsically-separated subset `F ⊆ S_cl` of `VB^(1)` inside `ball (X y) R`
satisfies `(F.card : ℝ) * (ρ₁ / 16) ^ 3 ≤ (R + ρ₁) ^ 3`. -/
theorem pstar_vb1_shell_packing
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {S_cl : Set M} {c₀ : SurfaceEuclideanSpace} {R B : ℝ} (hR : 0 < R) (hBpos : 0 < B)
    (F : Finset M) (hFS : (F : Set M) ⊆ S_cl)
    (hG : ∀ p ∈ F, UniformTangentGraph Y N p B (pstarPackSheetR1 B))
    (hinside : ∀ p ∈ F, dist (coordinateToEuclidean (Y p)) c₀ ≤ R)
    (hsep : ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ →
      ENNReal.ofReal (8 * pstarPackRho B) ≤ riemannianEDistOf g p₁ p₂)
    (hfree : ∀ p (hp : p ∈ F), ∀ m ∈ S_cl,
      coordinateToEuclidean (Y m) ∉ pstarUpperHalfBall (hG p hp) (pstarPackRho B)) :
    (F.card : ℝ) * (pstarPackRho B / 16) ^ 3 ≤ (R + pstarPackRho B) ^ 3 := by
  classical
  set ρ₁ := pstarPackRho B
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁, pstarPackRho]; positivity
  let center : M → SurfaceEuclideanSpace := fun p =>
    (coordinateToEuclidean (Y p) + (ρ₁ / 8) • N p) - c₀
  have hdisjM : ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ →
      Disjoint (ball (center p₁) (ρ₁ / 16)) (ball (center p₂) (ρ₁ / 16)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hd := pstar_vb1_upper_balls_disjoint g embedded smoothY isometric regular unit
      perpendicular hBpos (hFS hp₁) (hFS hp₂) (hG p₁ hp₁) (hG p₂ hp₂) (hsep p₁ hp₁ p₂ hp₂ hne)
      (hfree p₁ hp₁) (hfree p₂ hp₂)
    rw [Set.disjoint_left] at hd ⊢
    intro x hx₁ hx₂
    refine @hd (x + c₀) ?_ ?_
    · rw [mem_ball, dist_eq_norm] at hx₁ ⊢
      have heq : (x + c₀) - (coordinateToEuclidean (Y p₁) + (ρ₁ / 8) • N p₁) = x - center p₁ := by
        dsimp only [center]; abel
      rwa [heq]
    · rw [mem_ball, dist_eq_norm] at hx₂ ⊢
      have heq : (x + c₀) - (coordinateToEuclidean (Y p₂) + (ρ₁ / 8) • N p₂) = x - center p₂ := by
        dsimp only [center]; abel
      rwa [heq]
  have hinj : InjOn center (F : Set M) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hd := hdisjM p₁ hp₁ p₂ hp₂ hne
    exact Set.disjoint_left.mp hd (mem_ball_self (by positivity)) (heq ▸ mem_ball_self (by positivity))
  have hcard : (F.image center).card = F.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  refine disjoint_balls_card_le (by positivity) (by positivity) ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hc₂
    exact hdisjM p₁ hp₁ p₂ hp₂ fun h => hne (congrArg center h)
  · intro c hc x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hx
    have hcp : ‖center p‖ ≤ R + ρ₁ / 8 := by
      dsimp only [center]
      have heq : coordinateToEuclidean (Y p) + (ρ₁ / 8) • N p - c₀ =
          (coordinateToEuclidean (Y p) - c₀) + (ρ₁ / 8) • N p := by abel
      rw [heq]
      calc ‖(coordinateToEuclidean (Y p) - c₀) + (ρ₁ / 8) • N p‖
          ≤ ‖coordinateToEuclidean (Y p) - c₀‖ + ‖(ρ₁ / 8) • N p‖ := norm_add_le _ _
        _ = dist (coordinateToEuclidean (Y p)) c₀ + (ρ₁ / 8) := by
            rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (by positivity), unit p, mul_one]
        _ ≤ R + ρ₁ / 8 := add_le_add (hinside p hp) le_rfl
    have htri := norm_add_le (x - center p) (center p)
    rw [sub_add_cancel] at htri
    linarith only [htri, hx, hcp, hρ₁_pos]

end PStarSurfaceVB1
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_vb1_upper_balls_disjoint
#print axioms TwoAxisHelicoid.pstar_vb1_shell_packing
