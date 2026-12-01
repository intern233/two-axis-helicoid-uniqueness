import TwoAxisHelicoid.PStarSurfaceHalfBall

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section PStarSurfaceScreening
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private lemma pstar_sort_fin3 {f : Fin 3 → ℝ} (hne : ∀ i j : Fin 3, i ≠ j → f i ≠ f j) :
    ∃ perm : Equiv.Perm (Fin 3), ∀ i j : Fin 3, i < j → f (perm i) < f (perm j) := by
  have h01 := lt_or_gt_of_ne (hne 0 1 (by decide))
  have h02 := lt_or_gt_of_ne (hne 0 2 (by decide))
  have h12 := lt_or_gt_of_ne (hne 1 2 (by decide))
  rcases h01 with h01 | h10 <;> rcases h02 with h02 | h20 <;> rcases h12 with h12 | h21
  · exact ⟨Equiv.refl _, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  · exact ⟨Equiv.swap 1 2, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]⟩
  · exact absurd (lt_trans h01 h12) (not_lt.mpr h20.le)
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 1, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]⟩
  · exact absurd (lt_trans h10 h02) (not_lt.mpr h21.le)
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]⟩

set_option maxHeartbeats 800000 in
/-- **Lemma 3.2 (Unified `VB^(2a) ∪ VB^(2b)` Slab Screening):**
For any preconnected target patch `P_E ⊆ ball c₀ (10 ρ₁)` disjoint from all sheets `G_x` (`x ∈ J`),
if `J` is `16 ρ₁`-intrinsically-separated inside `ball c₀ (4 ρ₁)` and every `x ∈ J` has a target
`q_x ∈ P_E` that is EITHER a half-ball minimizer in `pstarUpperHalfBall G_x ρ₁` (Type 2a) OR the
first positive normal-ray hit in `Ioo 0 (4 ρ₁)` (Type 2b), then **`J.card ≤ 2`**. -/
theorem pstar_vb2_slab_screening_le_two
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
    {S_cl : Set M} {c₀ : SurfaceEuclideanSpace} {B : ℝ} (hBpos : 0 < B)
    {P_E : Set SurfaceEuclideanSpace} (hP_conn : IsPreconnected P_E)
    (hP_ball : ∀ q ∈ P_E, ‖q - c₀‖ < 10 * pstarPackRho B)
    (J : Finset M)
    (hG : ∀ x ∈ J, UniformTangentGraph Y N x B (pstarPackSheetR1 B))
    (hG_in_S : ∀ x (hx : x ∈ J), ∀ b ∈ ball (0 : normalReferencePlane (N x)) (pstarPackSheetR B),
      (hG x hx).parameter b ∈ S_cl)
    (hG_disj_P : ∀ x (hx : x ∈ J), ∀ b ∈ ball (0 : normalReferencePlane (N x)) (pstarPackSheetR B),
      coordinateToEuclidean (Y ((hG x hx).parameter b)) ∉ P_E)
    (hJ_ball : ∀ x ∈ J, ‖coordinateToEuclidean (Y x) - c₀‖ < 4 * pstarPackRho B)
    (hJ_sep : ∀ x₁ ∈ J, ∀ x₂ ∈ J, x₁ ≠ x₂ →
      ENNReal.ofReal (16 * pstarPackRho B) ≤ riemannianEDistOf g x₁ x₂)
    (htarget : ∀ x (hx : x ∈ J), ∃ q ∈ P_E,
      (q ∈ pstarUpperHalfBall (hG x hx) (pstarPackRho B) ∧
        ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall (hG x hx) (pstarPackRho B) →
          ‖q - coordinateToEuclidean (Y x)‖ ≤
            ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y x)‖) ∨
      (∃ t ∈ Ioo 0 (4 * pstarPackRho B),
        q = coordinateToEuclidean (Y x) + t • N x ∧
        ∀ s ∈ Ioo 0 t, ∀ m ∈ S_cl,
          coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y x) + s • N x)) :
    J.card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  -- Pick 3 distinct points `a0, a1, a2 ∈ J`.
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ J.card by omega)
  let e3 : Fin 3 ≃ S3 := (Fintype.equivFinOfCardEq (by simp [hS3_card])).symm
  let x : Fin 3 → M := fun i => (e3 i).1
  have hxJ : ∀ i : Fin 3, x i ∈ J := fun i => hS3_sub (e3 i).2
  have hx_inj : Injective x := fun i j h => e3.injective (Subtype.ext h)
  let R₁ := pstarPackSheetR1 B
  let r := pstarPackSheetR B
  let ρ₁ := pstarPackRho B
  have hr_pos : 0 < r := by dsimp [r, pstarPackSheetR]; positivity
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁, pstarPackRho]; positivity
  have hrR : r ≤ R₁ := by
    dsimp [r, R₁, pstarPackSheetR, pstarPackSheetR1]
    exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
  have hsmall : 200 * B * r ≤ 1 := by
    dsimp [r, pstarPackSheetR]
    have h1 : 200 * B * ((1 / 200) / B) = 1 := by field_simp [hBpos.ne']
    linarith only [h1]
  have h60_8ρ : 60 * (8 * ρ₁) ≤ r := by
    dsimp [ρ₁, r, pstarPackRho, pstarPackSheetR]
    have h1 : 60 * (8 * (5 / 10000000000 : ℝ)) ≤ 1 / 200 := by norm_num
    have hdiv := div_le_div_of_nonneg_right h1 hBpos.le
    linarith only [hdiv, show 60 * (8 * ((5 / 10000000000 : ℝ) / B)) =
      (60 * (8 * (5 / 10000000000))) / B by ring]
  have hfits8 : 4 * r + 8 * ρ₁ < R₁ := by
    dsimp [r, ρ₁, R₁, pstarPackSheetR, pstarPackRho, pstarPackSheetR1]
    have h1 : (4 * (1 / 200) + 8 * (5 / 10000000000) : ℝ) < 1 / 40 := by norm_num
    have hdiv := div_lt_div_of_pos_right h1 hBpos
    linarith only [hdiv, show (4 * (1 / 200) + 8 * (5 / 10000000000) : ℝ) / B =
      4 * ((1 / 200) / B) + 8 * ((5 / 10000000000) / B) by ring]
  have hclose_pair : ∀ i j : Fin 3,
      ‖coordinateToEuclidean (Y (x j)) - coordinateToEuclidean (Y (x i))‖ < 8 * ρ₁ := by
    intro i j
    have htri := norm_sub_le_norm_sub_add_norm_sub (coordinateToEuclidean (Y (x j))) c₀
      (coordinateToEuclidean (Y (x i)))
    rw [norm_sub_rev c₀] at htri
    linarith only [htri, hJ_ball (x i) (hxJ i), hJ_ball (x j) (hxJ j)]
  -- Pairwise disjointness of the `r`-sheets `Gr i := (hG (x i) (hxJ i)).restrict hrR`.
  let Gr : ∀ i : Fin 3, UniformTangentGraph Y N (x i) B r :=
    fun i => (hG (x i) (hxJ i)).restrict hrR
  have hdisj : ∀ i j : Fin 3, i ≠ j →
      ∀ a ∈ ball (0 : normalReferencePlane (N (x i))) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N (x j))) r,
        (Gr i).parameter a ≠ (Gr j).parameter b := by
    intro i j hij
    have hne : x i ≠ x j := fun h => hij (hx_inj h)
    rcases uniformTangentGraph_same_sheet_or_disjoint (hG (x i) (hxJ i)) (Gr j) embedded regular
      (unit (x i)) hr_pos (hclose_pair i j).le hfits8 with hdisjFull | ⟨a, ha, hap⟩
    · exact fun a ha b hb => hdisjFull a (ball_subset_ball hrR ha) b hb
    · exfalso
      have ha_norm : ‖a‖ < 8 * ρ₁ := by
        have hproj := (hG (x i) (hxJ i)).projection a ha
        rw [hap] at hproj
        rw [← hproj]
        exact ((normalReferencePlane (N (x i))).norm_orthogonalProjectionOnto_apply_le _).trans_lt
          (hclose_pair i j)
      have hdg := cm2_uniformTangentGraph_riemannianEDist_le g embedded smoothY isometric regular
        (hG (x i) (hxJ i)) ha
      rw [hap] at hdg
      have hsep := hJ_sep (x i) (hxJ i) (x j) (hxJ j) hne
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * ‖a‖)).mp (hsep.trans hdg)
      linarith only [ha_norm, hreal]
  -- Represent all 3 sheets as smooth graphs `w_raw : Fin 3 → ℂ → ℝ` over `T_{x 0}` on `D = ball 0 (r / 6)`.
  set x0 : M := x 0
  set D : Set ℂ := ball (0 : ℂ) (r / 6)
  have hsep01 := uniformTangentGraph_same_surface_sheet_separation (Gr 0) (Gr 1) embedded regular
    minimal perpendicular (unit x0) (unit (x 1)) hBpos.le hr_pos hsmall
    (hdisj 0 1 (by decide)) h60_8ρ (hclose_pair 0 1).le
  have hsep02 := uniformTangentGraph_same_surface_sheet_separation (Gr 0) (Gr 2) embedded regular
    minimal perpendicular (unit x0) (unit (x 2)) hBpos.le hr_pos hsmall
    (hdisj 0 2 (by decide)) h60_8ρ (hclose_pair 0 2).le
  obtain ⟨u0, u1, hsh01, hu0_0, hu1_0, _, _⟩ := hsep01
  obtain ⟨u0', u2, hsh02, _, hu2_0, _, _⟩ := hsep02
  let w_raw : Fin 3 → ℂ → ℝ := ![u0, u1, u2]
  have hw_cont : ∀ i : Fin 3, ContinuousOn (w_raw i) D := by
    intro i z hz
    fin_cases i
    · exact ((hsh01 z hz).2.2.1.continuousAt).continuousWithinAt
    · exact ((hsh01 z hz).2.2.2.1.continuousAt).continuousWithinAt
    · exact ((hsh02 z hz).2.2.2.1.continuousAt).continuousWithinAt
  have hw_graph : ∀ i : Fin 3, ∀ z ∈ D, ∃ b ∈ ball (0 : normalReferencePlane (N (x i))) r,
      coordinateToEuclidean (Y ((Gr i).parameter b)) =
        coordinateToEuclidean (Y x0) +
          (normalReferencePlaneCoordinates (unit x0) z : SurfaceEuclideanSpace) +
          w_raw i z • N x0 := by
    intro i z hz
    fin_cases i
    · refine ⟨normalReferencePlaneCoordinates (unit x0) z, ?_, (hsh01 z hz).1⟩
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      linarith only [mem_ball_zero_iff.mp hz, hr_pos]
    · exact (hsh01 z hz).2.1
    · exact (hsh02 z hz).2.1
  -- Pairwise distinctness of `w_raw i z ≠ w_raw j z` on `D`.
  have hw_ne : ∀ i j : Fin 3, i ≠ j → ∀ z ∈ D, w_raw i z ≠ w_raw j z := by
    intro i j hij z hz heq
    obtain ⟨bi, hbi, hXi⟩ := hw_graph i z hz
    obtain ⟨bj, hbj, hXj⟩ := hw_graph j z hz
    have hXeq : coordinateToEuclidean (Y ((Gr i).parameter bi)) =
        coordinateToEuclidean (Y ((Gr j).parameter bj)) := by
      rw [hXi, hXj, heq]
    exact hdisj i j hij bi hbi bj hbj (embedded.injective (pstarPack_toEuclidean_injective hXeq))
  -- Constant sign on connected `D`, so sorting at `0` orders `w_raw` everywhere on `D`.
  have hw_order_pair : ∀ i j : Fin 3, w_raw i 0 < w_raw j 0 → ∀ z ∈ D, w_raw i z < w_raw j z := by
    intro i j h0lt z hz
    have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ h0lt
    by_contra hge; push Not at hge
    have hgt : w_raw j z < w_raw i z := lt_of_le_of_ne hge (hw_ne i j hij z hz).symm
    let φ : ℂ → ℝ := fun w => w_raw j w - w_raw i w
    have hφ_cont : ContinuousOn φ D := (hw_cont j).sub (hw_cont i)
    have hconn : IsPreconnected (φ '' D) := (convex_ball (0 : ℂ) (r / 6)).isPreconnected.image φ hφ_cont
    have h0mem : (0 : ℝ) ∈ φ '' D := hconn.Icc_subset
      ⟨z, hz, rfl⟩ ⟨0, mem_ball_self (by positivity), rfl⟩
      ⟨by dsimp [φ]; linarith only [hgt], by dsimp [φ]; linarith only [h0lt]⟩
    obtain ⟨w, hwD, hw0⟩ := h0mem
    exact hw_ne i j hij w hwD (sub_eq_zero.mp hw0).symm
  -- Find a permutation `perm : Equiv.Perm (Fin 3)` sorting `i ↦ w_raw i 0`.
  obtain ⟨perm, hperm⟩ := pstar_sort_fin3 (f := fun i => w_raw i 0)
    (fun i j hij => hw_ne i j hij 0 (mem_ball_self (by positivity)))
  let v : Fin 3 → ℂ → ℝ := fun k => w_raw (perm k)
  have hv_cont : ∀ k : Fin 3, ContinuousOn (v k) D := fun k => hw_cont (perm k)
  have hv_ord : ∀ i j : Fin 3, i < j → ∀ z ∈ D, v i z < v j z :=
    fun i j hij z hz => hw_order_pair (perm i) (perm j) (hperm i j hij) z hz
  -- Project `SurfaceEuclideanSpace` to `ℂ × ℝ` via the `T_{x0}` frame.
  let Φ0 : SurfaceEuclideanSpace → ℂ × ℝ := fun q =>
    ((normalReferencePlaneCoordinates (unit x0)).symm
      ((normalReferencePlane (N x0)).orthogonalProjectionOnto (q - coordinateToEuclidean (Y x0))),
     ⟪q - coordinateToEuclidean (Y x0), N x0⟫)
  let Ψ0 : ℂ × ℝ → SurfaceEuclideanSpace := fun p =>
    coordinateToEuclidean (Y x0) +
      (normalReferencePlaneCoordinates (unit x0) p.1 : SurfaceEuclideanSpace) + p.2 • N x0
  have hΨ0_Φ0 : ∀ q : SurfaceEuclideanSpace, Ψ0 (Φ0 q) = q := fun q => by
    dsimp [Ψ0, Φ0]
    rw [(normalReferencePlaneCoordinates (unit x0)).apply_symm_apply]
    have hdecomp := pstar_normal_decomp (unit x0) (q - coordinateToEuclidean (Y x0))
    have := congrArg (coordinateToEuclidean (Y x0) + ·) hdecomp
    simpa [add_assoc] using this.symm
  have hΦ0_Ψ0 : ∀ p : ℂ × ℝ, Φ0 (Ψ0 p) = p := fun p => by
    ext
    · dsimp only [Φ0, Ψ0]
      have hsub : (coordinateToEuclidean (Y x0) +
          (normalReferencePlaneCoordinates (unit x0) p.1 : SurfaceEuclideanSpace) + p.2 • N x0) -
          coordinateToEuclidean (Y x0) =
          (normalReferencePlaneCoordinates (unit x0) p.1 : SurfaceEuclideanSpace) + p.2 • N x0 := by abel
      have hPN : (normalReferencePlane (N x0)).orthogonalProjectionOnto (N x0) = 0 := by
        apply Subtype.ext
        rw [upperRegion_projection_eq (unit x0), real_inner_self_eq_norm_sq, unit x0]; simp
      rw [hsub, map_add, map_smul, hPN, smul_zero, add_zero]
      have hmem := (normalReferencePlaneCoordinates (unit x0) p.1).property
      rw [(normalReferencePlane (N x0)).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]
      exact (normalReferencePlaneCoordinates (unit x0)).symm_apply_apply p.1
    · dsimp only [Φ0, Ψ0]
      have hsub : (coordinateToEuclidean (Y x0) +
          (normalReferencePlaneCoordinates (unit x0) p.1 : SurfaceEuclideanSpace) + p.2 • N x0) -
          coordinateToEuclidean (Y x0) =
          (normalReferencePlaneCoordinates (unit x0) p.1 : SurfaceEuclideanSpace) + p.2 • N x0 := by abel
      have horth : ⟪(normalReferencePlaneCoordinates (unit x0) p.1 : SurfaceEuclideanSpace), N x0⟫ = 0 :=
        (normalReferencePlane_mem (N x0) _).mp (normalReferencePlaneCoordinates (unit x0) p.1).property
      rw [hsub, inner_add_left, horth, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, unit x0, one_pow, mul_one]
  have hΦ0_cont : Continuous Φ0 :=
    ((normalReferencePlaneCoordinates (unit x0)).symm.continuous.comp
      ((normalReferencePlane (N x0)).orthogonalProjectionOnto.continuous.comp
        (continuous_id.sub continuous_const))).prodMk
      ((continuous_id.sub continuous_const).inner continuous_const)
  have hΨ0_cont : Continuous Ψ0 :=
    (continuous_const.add (continuous_subtype_val.comp
      ((normalReferencePlaneCoordinates (unit x0)).continuous.comp continuous_fst))).add
      (continuous_snd.smul continuous_const)
  let P : Set (ℂ × ℝ) := Φ0 '' P_E
  have hP_sub : ∀ p ∈ P, p.1 ∈ D := by
    rintro _ ⟨q, hqP, rfl⟩
    rw [mem_ball_zero_iff]
    have h1 : ‖(Φ0 q).1‖ ≤ ‖q - coordinateToEuclidean (Y x0)‖ := by
      dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
      exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
    have h2 : ‖q - coordinateToEuclidean (Y x0)‖ < 14 * ρ₁ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub q c₀ (coordinateToEuclidean (Y x0))
      rw [norm_sub_rev c₀] at htri
      linarith only [htri, hP_ball q hqP, hJ_ball x0 (hxJ 0)]
    linarith only [h1, h2, h60_8ρ, hρ₁_pos]
  have hP_preconn : IsPreconnected P := hP_conn.image Φ0 hΦ0_cont.continuousOn
  have hP_disj : ∀ k : Fin 3, ∀ p ∈ P, p.2 ≠ v k p.1 := by
    rintro k _ ⟨q, hqP, rfl⟩ heq
    have hzD := hP_sub (Φ0 q) ⟨q, hqP, rfl⟩
    obtain ⟨b, hb, hXb⟩ := hw_graph (perm k) (Φ0 q).1 hzD
    have hq_eq : coordinateToEuclidean (Y ((Gr (perm k)).parameter b)) = q := by
      calc coordinateToEuclidean (Y ((Gr (perm k)).parameter b))
          = Ψ0 ((Φ0 q).1, v k (Φ0 q).1) := hXb
        _ = Ψ0 (Φ0 q) := by rw [← heq]
        _ = q := hΨ0_Φ0 q
    exact hG_disj_P (x (perm k)) (hxJ (perm k)) b hb (hq_eq.symm ▸ hqP)
  -- Helper: any `q = X ((Gr i).parameter b)` (`b ∈ ball 0 r`) with `(Φ0 q).1 ∈ D` satisfies `(Φ0 q).2 = w_raw i (Φ0 q).1`.
  have hheight_unique : ∀ i : Fin 3, ∀ b ∈ ball (0 : normalReferencePlane (N (x i))) r,
      (Φ0 (coordinateToEuclidean (Y ((Gr i).parameter b)))).1 ∈ D →
      (Φ0 (coordinateToEuclidean (Y ((Gr i).parameter b)))).2 =
        w_raw i (Φ0 (coordinateToEuclidean (Y ((Gr i).parameter b)))).1 := by
    intro i b hb hzD
    set q := coordinateToEuclidean (Y ((Gr i).parameter b))
    obtain ⟨b', hb', hXb'⟩ := hw_graph i (Φ0 q).1 hzD
    have hq'_eq : (Φ0 (coordinateToEuclidean (Y ((Gr i).parameter b')))).1 = (Φ0 q).1 := by
      have h := congrArg Prod.fst (hΦ0_Ψ0 ((Φ0 q).1, w_raw i (Φ0 q).1))
      simpa [Ψ0, hXb'] using h
    have hsame_proj : (normalReferencePlane (N x0)).orthogonalProjectionOnto
        (coordinateToEuclidean (Y ((Gr i).parameter b')) - coordinateToEuclidean (Y x0)) =
      (normalReferencePlane (N x0)).orthogonalProjectionOnto
        (q - coordinateToEuclidean (Y x0)) := by
      exact (normalReferencePlaneCoordinates (unit x0)).symm.injective hq'_eq
    have hpeq : (Gr i).parameter b' = (Gr i).parameter b := by
      by_cases hi0 : i = 0
      · subst hi0
        have hb'1 : b' = (normalReferencePlane (N x0)).orthogonalProjectionOnto
            (coordinateToEuclidean (Y ((Gr 0).parameter b')) - coordinateToEuclidean (Y x0)) :=
          ((Gr 0).projection b' hb').symm
        have hb1 : b = (normalReferencePlane (N x0)).orthogonalProjectionOnto
            (q - coordinateToEuclidean (Y x0)) := ((Gr 0).projection b hb).symm
        rw [hb'1, hsame_proj, ← hb1]
      · exact pstar_sheet_proj_injective (Gr 0) (Gr i) embedded regular perpendicular
          (unit x0) (unit (x i)) hBpos.le hr_pos hsmall (hdisj 0 i (Ne.symm hi0))
          h60_8ρ (hclose_pair 0 i).le hb' hb hsame_proj
    have h2 := congrArg Prod.snd (hΦ0_Ψ0 ((Φ0 q).1, w_raw i (Φ0 q).1))
    dsimp only at h2
    have hXb'' : Ψ0 ((Φ0 q).1, w_raw i (Φ0 q).1) = q := by
      dsimp only [Ψ0]; rw [← hXb', hpeq]
    rw [hXb''] at h2
    exact h2
  -- Apply `pstar_slab_screening_at_most_two` to get `3 ≤ 2`!
  have hm_le2 : 3 ≤ 2 := by
    refine pstar_slab_screening_at_most_two (convex_ball (0 : ℂ) (r / 6)) hv_cont hv_ord
      hP_sub hP_preconn hP_disj fun k => ?_
    set ik : Fin 3 := perm k
    set Xk := coordinateToEuclidean (Y (x ik))
    have hzk_D : (Φ0 Xk).1 ∈ D := by
      rw [mem_ball_zero_iff]
      have h1 : ‖(Φ0 Xk).1‖ ≤ ‖Xk - coordinateToEuclidean (Y x0)‖ := by
        dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
        exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
      linarith only [h1, hclose_pair 0 ik, h60_8ρ, hρ₁_pos]
    have hvk_eq : (Φ0 Xk).2 = v k (Φ0 Xk).1 := by
      have h0 : (Gr ik).parameter 0 = x ik := (hG (x ik) (hxJ ik)).center
      have h := hheight_unique ik 0 (mem_ball_self hr_pos) (by simpa [h0, Xk] using hzk_D)
      simpa [h0, Xk, v, ik] using h
    obtain ⟨q_k, hqkP, hqk_cases⟩ := htarget (x ik) (hxJ ik)
    refine ⟨(Φ0 Xk).1, hzk_D, Φ0 q_k, ⟨q_k, hqkP, rfl⟩, fun j hjk t ht hhit hside => ?_⟩
    set zt : ℂ := (1 - t) • (Φ0 Xk).1 + t • (Φ0 q_k).1
    set ht_val : ℝ := (1 - t) * v k (Φ0 Xk).1 + t * (Φ0 q_k).2
    have hzt_D : zt ∈ D := (convex_ball (0 : ℂ) (r / 6)) hzk_D (hP_sub (Φ0 q_k) ⟨q_k, hqkP, rfl⟩)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    -- The convex combination `q_* := (1 - t) • Xk + t • q_k` equals `Ψ0 (zt, ht_val)` and lies on `Gr (π j)`!
    set qStar : SurfaceEuclideanSpace := (1 - t) • Xk + t • q_k
    have hqStar_eq : Ψ0 (zt, ht_val) = qStar := by
      have h1 : Ψ0 ((Φ0 Xk).1, v k (Φ0 Xk).1) = Xk := by rw [← hvk_eq]; exact hΨ0_Φ0 Xk
      have h2 : Ψ0 (Φ0 q_k) = q_k := hΨ0_Φ0 q_k
      dsimp only [Ψ0, zt, ht_val] at h1 h2 ⊢
      have hlin : ∀ (a b : ℝ) (z₁ z₂ : ℂ) (s₁ s₂ : ℝ), a + b = 1 →
          coordinateToEuclidean (Y x0) +
            (normalReferencePlaneCoordinates (unit x0) (a • z₁ + b • z₂) : SurfaceEuclideanSpace) +
            (a * s₁ + b * s₂) • N x0 =
          a • (coordinateToEuclidean (Y x0) +
              (normalReferencePlaneCoordinates (unit x0) z₁ : SurfaceEuclideanSpace) + s₁ • N x0) +
            b • (coordinateToEuclidean (Y x0) +
              (normalReferencePlaneCoordinates (unit x0) z₂ : SurfaceEuclideanSpace) + s₂ • N x0) := by
        intro a b z₁ z₂ s₁ s₂ hab
        rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower, add_smul, mul_smul, mul_smul, smul_add, smul_add,
          smul_add, smul_add]
        have hsum : a • coordinateToEuclidean (Y x0) + b • coordinateToEuclidean (Y x0) =
            coordinateToEuclidean (Y x0) := by rw [← add_smul, hab, one_smul]
        calc coordinateToEuclidean (Y x0) +
              (a • (normalReferencePlaneCoordinates (unit x0) z₁ : SurfaceEuclideanSpace) +
                b • (normalReferencePlaneCoordinates (unit x0) z₂ : SurfaceEuclideanSpace)) +
              (a • (s₁ • N x0) + b • (s₂ • N x0))
            = (a • coordinateToEuclidean (Y x0) + b • coordinateToEuclidean (Y x0)) +
              (a • (normalReferencePlaneCoordinates (unit x0) z₁ : SurfaceEuclideanSpace) +
                b • (normalReferencePlaneCoordinates (unit x0) z₂ : SurfaceEuclideanSpace)) +
              (a • (s₁ • N x0) + b • (s₂ • N x0)) := by rw [hsum]
          _ = a • coordinateToEuclidean (Y x0) +
                a • (normalReferencePlaneCoordinates (unit x0) z₁ : SurfaceEuclideanSpace) +
                a • (s₁ • N x0) +
              (b • coordinateToEuclidean (Y x0) +
                b • (normalReferencePlaneCoordinates (unit x0) z₂ : SurfaceEuclideanSpace) +
                b • (s₂ • N x0)) := by abel
      rw [hlin (1 - t) t (Φ0 Xk).1 (Φ0 q_k).1 (v k (Φ0 Xk).1) (Φ0 q_k).2 (by ring), h1, h2]
    obtain ⟨bj, hbj, hXbj⟩ := hw_graph (perm j) zt hzt_D
    have hqStar_on_Sj : coordinateToEuclidean (Y ((Gr (perm j)).parameter bj)) = qStar := by
      have h1 : Ψ0 (zt, v j zt) = coordinateToEuclidean (Y ((Gr (perm j)).parameter bj)) := hXbj.symm
      rw [← h1, ← hhit, hqStar_eq]
    have hmj_S : (Gr (perm j)).parameter bj ∈ S_cl := hG_in_S (x (perm j)) (hxJ (perm j)) bj hbj
    rcases hqk_cases with ⟨hqk_hb, hqk_min⟩ | ⟨t_k, htk, hqk_ray, hqk_first⟩
    · -- Type 2a: `q_k` is a half-ball minimizer; `qStar` is strictly closer and in `pstarUpperHalfBall`!
      have hqStar_closer : ‖qStar - Xk‖ < ‖q_k - Xk‖ := by
        have hdiff : qStar - Xk = t • (q_k - Xk) := by dsimp [qStar]; module
        rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1.le]
        have hpos : 0 < ‖q_k - Xk‖ := by
          by_contra h0
          have hnorm0 : ‖q_k - Xk‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
          have hqeq : q_k = Xk := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
          have hsh0 : pstarSheetHeight (hG (x ik) (hxJ ik)) Xk = 0 := by
            unfold pstarSheetHeight
            dsimp only [Xk]
            rw [sub_self, map_zero, (hG (x ik) (hxJ ik)).center, sub_self, inner_zero_left]
          have h2 := hqk_hb.2
          rw [hqeq, hsh0, sub_self, inner_zero_left] at h2
          exact lt_irrefl 0 h2
        nlinarith only [ht.2, hpos]
      -- Connect `qStar` to `q_k` by a curve `c(s)` staying strictly on the same vertical side of `G_k`, hence off `G_k`!
      have hqStar_hb : qStar ∈ pstarUpperHalfBall (hG (x ik) (hxJ ik)) ρ₁ := by
        refine ⟨lt_trans hqStar_closer hqk_hb.1, ?_⟩
        -- Build `c : [0, 1] → ℝ³` from `qStar` to `q_k` staying strictly on the same `T_{x0}`-vertical side of `v k`.
        let z_seg : ℝ → ℂ := fun s => (1 - s) • zt + s • (Φ0 q_k).1
        have hz_seg_D : ∀ s ∈ Icc (0 : ℝ) 1, z_seg s ∈ D := fun s hs =>
          (convex_ball (0 : ℂ) (r / 6)) hzt_D (hP_sub (Φ0 q_k) ⟨q_k, hqkP, rfl⟩)
            (sub_nonneg.mpr hs.2) hs.1 (by ring)
        let δ_seg : ℝ → ℝ := fun s =>
          (1 - s) * (ht_val - v k zt) + s * ((Φ0 q_k).2 - v k (Φ0 q_k).1)
        let c_curve : ℝ → SurfaceEuclideanSpace := fun s =>
          Ψ0 (z_seg s, v k (z_seg s) + δ_seg s)
        have hδ_ne : ∀ s ∈ Icc (0 : ℝ) 1, δ_seg s ≠ 0 := by
          intro s hs
          rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlt : δ_seg s < 0 := by
              have ha : ht_val - v k zt < 0 := sub_neg.mpr h2
              have hb : (Φ0 q_k).2 - v k (Φ0 q_k).1 < 0 := sub_neg.mpr h1
              by_cases hs0 : s = 0
              · subst hs0; simp [δ_seg, ha]
              · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
                nlinarith only [ha, hb, hspos, hs.2]
            exact hlt.ne
          · have hgt : 0 < δ_seg s := by
              have ha : 0 < ht_val - v k zt := sub_pos.mpr h2
              have hb : 0 < (Φ0 q_k).2 - v k (Φ0 q_k).1 := sub_pos.mpr h1
              by_cases hs0 : s = 0
              · subst hs0; simp [δ_seg, ha]
              · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
                nlinarith only [ha, hb, hspos, hs.2]
            exact hgt.ne'
        -- Check `c_curve s ∈ ball Xk r` for all `s ∈ [0, 1]` using `|v k z| ≤ |v k 0| + (1/2) ‖z‖`.
        have hvk_bd : ∀ z ∈ D, |v k z| ≤ 3 * (8 * ρ₁) + (1 / 2) * ‖z‖ := by
          intro z hz
          have h0_le : |v k 0| ≤ 3 * (8 * ρ₁) := by
            dsimp only [v]
            generalize perm k = m
            fin_cases m
            · change |u0 0| ≤ _; rw [hu0_0, abs_zero]; positivity
            · exact hu1_0
            · exact hu2_0
          -- Mean value bound on `v k` along `[0, z]` using `|∇ v_k|² ≤ 1/4 → ‖fderiv v_k‖ ≤ 1/2`.
          have hgrad : ∀ w ∈ D, ‖fderiv ℝ (v k) w‖ ≤ 1 / 2 := fun w hw => by
            apply plane_functional_norm_le_half
            dsimp only [v]
            generalize perm k = m
            fin_cases m
            · exact (hsh01 w hw).2.2.2.2.2.2.1
            · exact (hsh01 w hw).2.2.2.2.2.2.2
            · exact (hsh02 w hw).2.2.2.2.2.2.2
          have hdiff : ∀ w ∈ D, DifferentiableAt ℝ (v k) w := fun w hw => by
            dsimp only [v]
            generalize perm k = m
            fin_cases m
            · exact (hsh01 w hw).2.2.1.differentiableAt (by simp)
            · exact (hsh01 w hw).2.2.2.1.differentiableAt (by simp)
            · exact (hsh02 w hw).2.2.2.1.differentiableAt (by simp)
          have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := v k) (C := 1 / 2) (s := D)
            (fun w hw => hdiff w hw) hgrad (convex_ball (0 : ℂ) (r / 6))
            (mem_ball_self (by positivity)) hz
          rw [Real.norm_eq_abs, sub_zero] at hmv
          have htri := abs_sub_abs_le_abs_sub (v k z) (v k 0)
          linarith only [hmv, htri, h0_le]
        have hc_in_r : ∀ s ∈ Icc (0 : ℝ) 1, c_curve s ∈ ball Xk r := by
          intro s hs
          rw [mem_ball, dist_eq_norm]
          have hzs_norm : ‖z_seg s‖ < 14 * ρ₁ := by
            have hzt_n : ‖zt‖ < 14 * ρ₁ := by
              have h1 : ‖(Φ0 Xk).1‖ < 8 * ρ₁ := by
                have ha : ‖(Φ0 Xk).1‖ ≤ ‖Xk - coordinateToEuclidean (Y x0)‖ := by
                  dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
                  exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
                linarith only [ha, hclose_pair 0 ik]
              have h2 : ‖(Φ0 q_k).1‖ < 14 * ρ₁ := by
                have ha : ‖(Φ0 q_k).1‖ ≤ ‖q_k - coordinateToEuclidean (Y x0)‖ := by
                  dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
                  exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
                have htri := norm_sub_le_norm_sub_add_norm_sub q_k c₀ (coordinateToEuclidean (Y x0))
                rw [norm_sub_rev c₀] at htri
                linarith only [ha, htri, hP_ball q_k hqkP, hJ_ball x0 (hxJ 0)]
              calc ‖zt‖ = ‖(1 - t) • (Φ0 Xk).1 + t • (Φ0 q_k).1‖ := rfl
                _ ≤ (1 - t) * ‖(Φ0 Xk).1‖ + t * ‖(Φ0 q_k).1‖ := by
                    calc ‖(1 - t) • (Φ0 Xk).1 + t • (Φ0 q_k).1‖
                        ≤ ‖(1 - t) • (Φ0 Xk).1‖ + ‖t • (Φ0 q_k).1‖ := norm_add_le _ _
                      _ = (1 - t) * ‖(Φ0 Xk).1‖ + t * ‖(Φ0 q_k).1‖ := by
                          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
                            Real.norm_of_nonneg ht.1.le]
                _ < (1 - t) * (14 * ρ₁) + t * (14 * ρ₁) := by nlinarith only [h1, h2, ht.1, ht.2, hρ₁_pos]
                _ = 14 * ρ₁ := by ring
            have hqk_n : ‖(Φ0 q_k).1‖ < 14 * ρ₁ := by
              have ha : ‖(Φ0 q_k).1‖ ≤ ‖q_k - coordinateToEuclidean (Y x0)‖ := by
                dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
                exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
              have htri := norm_sub_le_norm_sub_add_norm_sub q_k c₀ (coordinateToEuclidean (Y x0))
              rw [norm_sub_rev c₀] at htri
              linarith only [ha, htri, hP_ball q_k hqkP, hJ_ball x0 (hxJ 0)]
            calc ‖z_seg s‖ ≤ (1 - s) * ‖zt‖ + s * ‖(Φ0 q_k).1‖ := by
                  calc ‖(1 - s) • zt + s • (Φ0 q_k).1‖
                      ≤ ‖(1 - s) • zt‖ + ‖s • (Φ0 q_k).1‖ := norm_add_le _ _
                    _ = (1 - s) * ‖zt‖ + s * ‖(Φ0 q_k).1‖ := by
                        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
                          Real.norm_of_nonneg hs.1]
              _ < (1 - s) * (14 * ρ₁) + s * (14 * ρ₁) := by
                  by_cases hs0 : s = 0
                  · subst hs0; linarith only [hzt_n]
                  · by_cases hs1 : s = 1
                    · subst hs1; linarith only [hqk_n]
                    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
                      have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
                      nlinarith only [hzt_n, hqk_n, hs_pos, h1s_pos]
              _ = 14 * ρ₁ := by ring
          have hht_bd : |ht_val| ≤ 14 * ρ₁ := by
            have h1 : |v k (Φ0 Xk).1| ≤ 8 * ρ₁ := by
              rw [← hvk_eq]; dsimp only [Φ0]
              exact (abs_real_inner_le_norm _ _).trans
                (by rw [unit x0, mul_one]; exact (hclose_pair 0 ik).le)
            have h2 : |(Φ0 q_k).2| ≤ 14 * ρ₁ := by
              dsimp only [Φ0]
              have htri := norm_sub_le_norm_sub_add_norm_sub q_k c₀ (coordinateToEuclidean (Y x0))
              rw [norm_sub_rev c₀] at htri
              exact (abs_real_inner_le_norm _ _).trans
                (by rw [unit x0, mul_one]; linarith only [htri, hP_ball q_k hqkP, hJ_ball x0 (hxJ 0)])
            calc |ht_val| ≤ |(1 - t) * v k (Φ0 Xk).1| + |t * (Φ0 q_k).2| := abs_add_le _ _
              _ = (1 - t) * |v k (Φ0 Xk).1| + t * |(Φ0 q_k).2| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2.le), abs_of_nonneg ht.1.le]
              _ ≤ (1 - t) * (14 * ρ₁) + t * (14 * ρ₁) := by nlinarith only [h1, h2, ht.1, ht.2, hρ₁_pos]
              _ = 14 * ρ₁ := by ring
          have hδ_bd : |δ_seg s| ≤ 45 * ρ₁ := by
            have hvk_zt : |v k zt| ≤ 31 * ρ₁ := by
              have h := hvk_bd zt hzt_D
              have hzn : ‖zt‖ < 14 * ρ₁ := by
                have h1 : ‖(Φ0 Xk).1‖ < 8 * ρ₁ := by
                  have ha : ‖(Φ0 Xk).1‖ ≤ ‖Xk - coordinateToEuclidean (Y x0)‖ := by
                    dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
                    exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
                  linarith only [ha, hclose_pair 0 ik]
                have h2 : ‖(Φ0 q_k).1‖ < 14 * ρ₁ := by
                  have ha : ‖(Φ0 q_k).1‖ ≤ ‖q_k - coordinateToEuclidean (Y x0)‖ := by
                    dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
                    exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
                  have htri := norm_sub_le_norm_sub_add_norm_sub q_k c₀ (coordinateToEuclidean (Y x0))
                  rw [norm_sub_rev c₀] at htri
                  linarith only [ha, htri, hP_ball q_k hqkP, hJ_ball x0 (hxJ 0)]
                calc ‖zt‖ ≤ (1 - t) * ‖(Φ0 Xk).1‖ + t * ‖(Φ0 q_k).1‖ := by
                      calc ‖(1 - t) • (Φ0 Xk).1 + t • (Φ0 q_k).1‖
                          ≤ ‖(1 - t) • (Φ0 Xk).1‖ + ‖t • (Φ0 q_k).1‖ := norm_add_le _ _
                        _ = (1 - t) * ‖(Φ0 Xk).1‖ + t * ‖(Φ0 q_k).1‖ := by
                            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
                              Real.norm_of_nonneg ht.1.le]
                  _ < (1 - t) * (14 * ρ₁) + t * (14 * ρ₁) := by nlinarith only [h1, h2, ht.1, ht.2, hρ₁_pos]
                  _ = 14 * ρ₁ := by ring
              linarith only [h, hzn]
            have hvk_qk : |v k (Φ0 q_k).1| ≤ 31 * ρ₁ := by
              have h := hvk_bd (Φ0 q_k).1 (hP_sub (Φ0 q_k) ⟨q_k, hqkP, rfl⟩)
              have h2 : ‖(Φ0 q_k).1‖ < 14 * ρ₁ := by
                have ha : ‖(Φ0 q_k).1‖ ≤ ‖q_k - coordinateToEuclidean (Y x0)‖ := by
                  dsimp [Φ0]; simp only [LinearIsometryEquiv.norm_map]
                  exact (normalReferencePlane (N x0)).norm_orthogonalProjectionOnto_apply_le _
                have htri := norm_sub_le_norm_sub_add_norm_sub q_k c₀ (coordinateToEuclidean (Y x0))
                rw [norm_sub_rev c₀] at htri
                linarith only [ha, htri, hP_ball q_k hqkP, hJ_ball x0 (hxJ 0)]
              linarith only [h, h2]
            have hqk2 : |(Φ0 q_k).2| ≤ 14 * ρ₁ := by
              dsimp only [Φ0]
              have htri := norm_sub_le_norm_sub_add_norm_sub q_k c₀ (coordinateToEuclidean (Y x0))
              rw [norm_sub_rev c₀] at htri
              exact (abs_real_inner_le_norm _ _).trans
                (by rw [unit x0, mul_one]; linarith only [htri, hP_ball q_k hqkP, hJ_ball x0 (hxJ 0)])
            have ha : |ht_val - v k zt| ≤ 45 * ρ₁ := (abs_sub _ _).trans (by linarith only [hht_bd, hvk_zt])
            have hb : |(Φ0 q_k).2 - v k (Φ0 q_k).1| ≤ 45 * ρ₁ := (abs_sub _ _).trans (by linarith only [hqk2, hvk_qk])
            calc |δ_seg s| ≤ (1 - s) * |ht_val - v k zt| + s * |(Φ0 q_k).2 - v k (Φ0 q_k).1| := by
                  calc |δ_seg s| ≤ |(1 - s) * (ht_val - v k zt)| + |s * ((Φ0 q_k).2 - v k (Φ0 q_k).1)| :=
                        abs_add_le _ _
                    _ = (1 - s) * |ht_val - v k zt| + s * |(Φ0 q_k).2 - v k (Φ0 q_k).1| := by
                        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
              _ ≤ (1 - s) * (45 * ρ₁) + s * (45 * ρ₁) := by nlinarith only [ha, hb, hs.1, hs.2]
              _ = 45 * ρ₁ := by ring
          have hvk_s : |v k (z_seg s)| ≤ 31 * ρ₁ := by
            linarith only [hvk_bd (z_seg s) (hz_seg_D s hs), hzs_norm]
          have hc_x0 : ‖c_curve s - coordinateToEuclidean (Y x0)‖ ≤ 90 * ρ₁ := by
            dsimp only [c_curve, Ψ0]
            have hsub : (coordinateToEuclidean (Y x0) +
                (normalReferencePlaneCoordinates (unit x0) (z_seg s) : SurfaceEuclideanSpace) +
                (v k (z_seg s) + δ_seg s) • N x0) - coordinateToEuclidean (Y x0) =
                (normalReferencePlaneCoordinates (unit x0) (z_seg s) : SurfaceEuclideanSpace) +
                (v k (z_seg s) + δ_seg s) • N x0 := by abel
            rw [hsub]
            calc ‖(normalReferencePlaneCoordinates (unit x0) (z_seg s) : SurfaceEuclideanSpace) +
                  (v k (z_seg s) + δ_seg s) • N x0‖
                ≤ ‖(normalReferencePlaneCoordinates (unit x0) (z_seg s) : SurfaceEuclideanSpace)‖ +
                  ‖(v k (z_seg s) + δ_seg s) • N x0‖ := norm_add_le _ _
              _ = ‖z_seg s‖ + |v k (z_seg s) + δ_seg s| := by
                  rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, unit x0, mul_one]
              _ ≤ 14 * ρ₁ + (31 * ρ₁ + 45 * ρ₁) := by
                  linarith only [hzs_norm, abs_add_le (v k (z_seg s)) (δ_seg s), hvk_s, hδ_bd]
              _ = 90 * ρ₁ := by ring
          have htri := norm_sub_le_norm_sub_add_norm_sub (c_curve s)
            (coordinateToEuclidean (Y x0)) Xk
          rw [norm_sub_rev (coordinateToEuclidean (Y x0))] at htri
          linarith only [htri, hc_x0, hclose_pair 0 ik, h60_8ρ, hρ₁_pos]
        -- Continuous function `ψ(s) = ⟪c_curve s - Xk, N (x ik)⟫ - pstarSheetHeight G_k (c_curve s)` never vanishes!
        let ψ : ℝ → ℝ := fun s =>
          ⟪c_curve s - Xk, N (x ik)⟫ - pstarSheetHeight (hG (x ik) (hxJ ik)) (c_curve s)
        have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
          have hz_cont : Continuous z_seg :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hδ_cont : Continuous δ_seg :=
            ((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)
          have hc_cont : ContinuousOn c_curve (Icc 0 1) :=
            hΨ0_cont.comp_continuousOn
              (hz_cont.continuousOn.prodMk (((hv_cont k).comp hz_cont.continuousOn hz_seg_D).add hδ_cont.continuousOn))
          exact ((hc_cont.sub continuousOn_const).inner continuousOn_const).sub
            ((pstarSheetHeight_continuousOn (hG (x ik) (hxJ ik)) embedded).comp hc_cont
              (fun s hs => ball_subset_ball hrR (hc_in_r s hs)))
        have hψ_ne : ∀ s ∈ Icc (0 : ℝ) 1, ψ s ≠ 0 := by
          intro s hs h0
          have heq := sub_eq_zero.mp h0
          set b := (normalReferencePlane (N (x ik))).orthogonalProjectionOnto (c_curve s - Xk)
          have hb_ball : b ∈ ball (0 : normalReferencePlane (N (x ik))) r := by
            rw [mem_ball_zero_iff]
            have h1 := mem_ball.mp (hc_in_r s hs); rw [dist_eq_norm] at h1
            exact ((normalReferencePlane (N (x ik))).norm_orthogonalProjectionOnto_apply_le _).trans_lt h1
          have hcb : coordinateToEuclidean (Y ((Gr ik).parameter b)) = c_curve s := by
            have h1 := (hG (x ik) (hxJ ik)).graph b (ball_subset_ball hrR hb_ball)
            have h2 := pstar_normal_decomp (unit (x ik)) (c_curve s - Xk)
            have h3 : c_curve s = Xk + (b : SurfaceEuclideanSpace) + ⟪c_curve s - Xk, N (x ik)⟫ • N (x ik) := by
              have := congrArg (Xk + ·) h2
              simpa [b, add_assoc] using this
            rw [h3]; change coordinateToEuclidean (Y ((hG (x ik) (hxJ ik)).parameter b)) = _
            rw [h1]
            have heq' : ⟪coordinateToEuclidean (Y ((hG (x ik) (hxJ ik)).parameter b)) - Xk, N (x ik)⟫ =
                ⟪c_curve s - Xk, N (x ik)⟫ := heq.symm
            rw [heq']
          have hΦc := hΦ0_Ψ0 (z_seg s, v k (z_seg s) + δ_seg s)
          have hfst : (Φ0 (coordinateToEuclidean (Y ((Gr ik).parameter b)))).1 = z_seg s := by
            rw [hcb]; exact congrArg Prod.fst hΦc
          have hsnd : (Φ0 (coordinateToEuclidean (Y ((Gr ik).parameter b)))).2 = v k (z_seg s) + δ_seg s := by
            rw [hcb]; exact congrArg Prod.snd hΦc
          have huniq := hheight_unique ik b hb_ball (by rw [hfst]; exact hz_seg_D s hs)
          rw [hfst, hsnd] at huniq
          exact hδ_ne s hs (by dsimp [v, ik] at huniq; linarith only [huniq])
        have hψ1_pos : 0 < ψ 1 := by
          have hc1 : c_curve 1 = q_k := by
            have hz1 : z_seg 1 = (Φ0 q_k).1 := by
              dsimp only [z_seg]; rw [sub_self, zero_smul, one_smul, zero_add]
            have hδ1 : δ_seg 1 = (Φ0 q_k).2 - v k (Φ0 q_k).1 := by
              dsimp only [δ_seg]; ring
            dsimp only [c_curve]; rw [hz1, hδ1, add_sub_cancel]; exact hΨ0_Φ0 q_k
          dsimp only [ψ]; rw [hc1]; exact sub_pos.mpr hqk_hb.2
        have hψ0_pos : 0 < ψ 0 := by
          by_contra hle; push Not at hle
          obtain ⟨sStar, hsStar, hzero⟩ := intermediate_value_Icc zero_le_one hψ_cont ⟨hle, hψ1_pos.le⟩
          exact hψ_ne sStar hsStar hzero
        have hc0 : c_curve 0 = qStar := by
          have hz0 : z_seg 0 = zt := by
            dsimp only [z_seg]; rw [sub_zero, one_smul, zero_smul, add_zero]
          have hδ0 : δ_seg 0 = ht_val - v k zt := by
            dsimp only [δ_seg]; ring
          dsimp only [c_curve]; rw [hz0, hδ0, add_sub_cancel]; exact hqStar_eq
        dsimp [ψ] at hψ0_pos; rw [hc0] at hψ0_pos
        linarith only [hψ0_pos]
      have hmin := hqk_min ((Gr (perm j)).parameter bj) hmj_S (hqStar_on_Sj.symm ▸ hqStar_hb)
      rw [hqStar_on_Sj] at hmin
      linarith only [hqStar_closer, hmin]
    · -- Type 2b: `q_k = Xk + t_k • N (x ik)` is the first positive normal-ray hit; `qStar = Xk + (t * t_k) • N (x ik)` contradicts it!
      have hqStar_ray : qStar = Xk + (t * t_k) • N (x ik) := by
        dsimp [qStar]; rw [hqk_ray]; module
      exact hqk_first (t * t_k) ⟨mul_pos ht.1 htk.1, by nlinarith only [ht.2, htk.1]⟩
        ((Gr (perm j)).parameter bj) hmj_S (hqStar_on_Sj.trans hqStar_ray)
  omega

end PStarSurfaceScreening
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_vb2_slab_screening_le_two
