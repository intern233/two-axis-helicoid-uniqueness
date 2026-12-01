import TwoAxisHelicoid.CM1PropIII11Attach
import TwoAxisHelicoid.CM1PropIII11Sep

/-!
# CM I Proposition III.1.1 — Stage 3A: Middle-Sheet Non-Verticality

Proves non-verticality of every point of a thin-slab minimal disk `U_loc` trapped strictly between
two F6 barrier graphs `v_lo < q* < v_hi` over a local annular sector `A(r)` around ray `θ_c`,
using `cm1_propIII11_exact_target_attached` (`CM1PropIII11Attach`),
`cm1_propIII11_f6_barrier_separates_components` (`CM1PropIII11Sep`), and
`cm1_propIII11_catenoid_steep_point` (`CM1PropIII11SepFoot`).

Exports:
* `cm1_propIII11_cos_ge_080`: `|x| ≤ π / 5 → 0.80 ≤ Real.cos x`.
* `cm1_propIII11_barrier_lip`: `1 / 1000`-Lipschitz bound for smooth barriers with `‖∇v‖ ≤ 1 / 1000`.
* `cm1_propIII11_steep_sign_transfer`: catenoid steep-point + MVT barrier sign transfer lemma.
* `cm1_propIII11_middle_nonvertical`: pointwise non-verticality on the sandwiched middle sheet.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Elementary geometry, verticality equivalence & barrier Lipschitz helpers -/

/-- Elementary cosine lower bound on `[-π/5, π/5]`: `0.80 ≤ Real.cos x`. -/
theorem cm1_propIII11_cos_ge_080 {x : ℝ} (hx : |x| ≤ Real.pi / 5) : (0.80 : ℝ) ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
    have hg_d : ∀ s : ℝ, HasDerivAt g (s - Real.sin s) s := fun s => by
      have hcos := Real.hasDerivAt_cos s
      have hsq : HasDerivAt (fun u : ℝ => (1 : ℝ) - u ^ 2 / 2) (-s) s := by
        have h := ((hasDerivAt_pow 2 s).div_const 2).const_sub 1
        convert h using 1; ring
      convert hcos.sub hsq using 1; ring
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hg_d s).deriv]
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          linarith only [Real.sin_le hs0])
    have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g] at h0; simp at h0; linarith only [h0]
  have hcos_abs : 1 - |x| ^ 2 / 2 ≤ Real.cos x := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]; exact h1 x hx0
    · rw [abs_of_nonpos hx0, ← Real.cos_neg]; exact h1 (-x) (neg_nonneg.mpr hx0)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hle : |x| ≤ 0.63 := by linarith only [hx, hpi]
  have hsq : |x| ^ 2 ≤ (0.63 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  linarith only [hcos_abs, hsq]

/-- Smooth barrier `v` on `ball c ρ` with `|fderiv ℝ v w u| ≤ (1/1000) ‖u‖` is `(1/1000)`-Lipschitz. -/
theorem cm1_propIII11_barrier_lip {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hv_sm : ContDiffOn ℝ ∞ v (ball c ρ))
    (hv_grad : ∀ w ∈ ball c ρ, ∀ u : ℂ, |fderiv ℝ v w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ ball c ρ) (hw₂ : w₂ ∈ ball c ρ) :
    |v w₁ - v w₂| ≤ (1 / 1000 : ℝ) * ‖w₁ - w₂‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := v) (s := ball c ρ)
    (C := (1 / 1000 : ℝ))
    (fun w hw => (hv_sm.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
    (fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => by
      rw [Real.norm_eq_abs]; exact hv_grad w hw u)
    (convex_ball c ρ) hw₂ hw₁
  simpa only [Real.norm_eq_abs] using hmvt

private lemma cm1_propIII11_proj_dist_le_euclid (a b : Fin 3 → ℝ) :
    dist (spatialGraphProjection 0 1 a) (spatialGraphProjection 0 1 b) ≤
      dist (coordinateToEuclidean a) (coordinateToEuclidean b) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  have hsq : ‖coordinateToEuclidean (a - b)‖ ^ 2 =
      ‖spatialGraphProjection 0 1 (a - b)‖ ^ 2 + (a 2 - b 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change ‖a 0 - b 0‖ ^ 2 + ‖a 1 - b 1‖ ^ 2 + ‖a 2 - b 2‖ ^ 2 =
      (a 0 - b 0) * (a 0 - b 0) + (a 1 - b 1) * (a 1 - b 1) + (a 2 - b 2) ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (a - b)),
    norm_nonneg (spatialGraphProjection 0 1 (a - b)), sq_nonneg (a 2 - b 2)]

private lemma cm1_propIII11_vert_to_orthProj
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {q : M} (hreg : RegularImmersionChart Y (chartAt ℂ q))
    (hvert : ¬ Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) :
    ¬ Injective
      ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp
          (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)))) := by
  intro hinj
  apply hvert
  let c := chartAt ℂ q
  let z₀ := c q
  have hz₀ : z₀ ∈ c.target := c.map_source (mem_chart_source ℂ q)
  have hfd_comp : fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ c.symm) z₀ =
      (spatialGraphProjection 0 1).comp (fderiv ℝ (Y ∘ c.symm) z₀) :=
    ((spatialGraphProjection 0 1).hasFDerivAt.comp z₀
      ((hreg z₀ hz₀).1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hfd_comp]
  intro u₁ u₂ hu
  apply hinj
  change (normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto
      (coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ u₁)) =
    (normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto
      (coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ u₂))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub]
  set w : Fin 3 → ℝ := fderiv ℝ (Y ∘ c.symm) z₀ (u₁ - u₂)
  have hπ0 : spatialGraphProjection 0 1 w = 0 := by
    dsimp only [w]; rw [map_sub, map_sub]; exact sub_eq_zero.mpr hu
  have hw0 : w 0 = 0 := by simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hπ0
  have hw1 : w 1 = 0 := by simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hπ0
  apply Subtype.ext
  change ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto
    (coordinateToEuclidean w) : 𝔼) = 0
  have horth : coordinateToEuclidean w ∈ (normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv2 : v 2 = 0 := by
      have h0 : ⟪v, coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)⟫ = 0 :=
        (normalReferencePlane_mem _ v).mp hv
      rw [PiLp.inner_apply] at h0; simp [Fin.sum_univ_three] at h0; exact h0
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, hw0, hw1, hv2]
  have hproj0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth
  exact congrArg Subtype.val hproj0

private lemma cm1_propIII11_barrier_ivt
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {U : Set M} {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hv_cont : ContinuousOn v (ball c ρ))
    (hv_miss : ∀ q ∈ U, spatialGraphProjection 0 1 (Y q) ∈ ball c ρ → Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q)))
    {S : Set M} (hS_conn : IsPreconnected S)
    (hS_in : ∀ q ∈ S, q ∈ U ∧ spatialGraphProjection 0 1 (Y q) ∈ ball c ρ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p₁ p₂ : M} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hlt : σ * Y p₁ 2 < σ * v (spatialGraphProjection 0 1 (Y p₁))) :
    σ * Y p₂ 2 < σ * v (spatialGraphProjection 0 1 (Y p₂)) := by
  let g : M → ℝ := fun q => σ * (v (spatialGraphProjection 0 1 (Y q)) - Y q 2)
  have hg_cont : ContinuousOn g S :=
    continuousOn_const.mul ((hv_cont.comp ((spatialGraphProjection 0 1).continuous.comp contY).continuousOn
      fun q hq => (hS_in q hq).2).sub ((continuous_apply 2).comp contY).continuousOn)
  have hg_ne : ∀ q ∈ S, g q ≠ 0 := fun q hq h0 => by
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hsub0 : v (spatialGraphProjection 0 1 (Y q)) - Y q 2 = 0 := (mul_eq_zero.mp h0).resolve_left hσ_ne
    exact hv_miss q (hS_in q hq).1 (hS_in q hq).2 (by linarith only [hsub0])
  by_contra hle; push Not at hle
  have h1 : 0 < g p₁ := by dsimp only [g]; linarith only [hlt]
  have h2 : g p₂ ≤ 0 := by dsimp only [g]; linarith only [hle]
  obtain ⟨m, hmS, hm0⟩ := (hS_conn.image g hg_cont).Icc_subset
    (mem_image_of_mem g hp₂) (mem_image_of_mem g hp₁) ⟨h2, h1.le⟩
  exact hg_ne m hmS hm0

/-! ### 2. Catenoid steep-point + MVT barrier sign transfer -/

/-- **Catenoid steep-point barrier sign transfer**:
if `a₀, z_pt ∈ U_loc ∩ ball c (R_cat / 4)` satisfy `σ * Y a₀ 2 < σ * v₁ (π (Y a₀))`,
`σ * v₁ (π (Y z_pt)) < σ * Y z_pt 2 < σ * v₂ (π (Y z_pt))` for two `(1/1000)`-Lipschitz barriers
`v₁, v₂` on `ball (π c) R_cat` avoiding `Y '' U_loc`, then `cm1_propIII11_catenoid_steep_point` on
`S_loc := connectedComponentIn (U_loc ∩ X⁻¹ ball (X c) R_cat) a₀` yields a point `b' ∈ S_loc`
with `σ * Y b' 2 < σ * v₂ (π (Y b'))`! -/
theorem cm1_propIII11_steep_sign_transfer
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U_loc : Set M} (hUloc_open : IsOpen U_loc) (hclU_comp : IsCompact (closure U_loc))
    {c : Fin 3 → ℝ} {R_cat h_slab : ℝ} (hRcat : 0 < R_cat) (hhR : h_slab ≤ R_cat / 800)
    (hfr_out : ∀ q ∈ frontier U_loc, R_cat < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2 - c 2| ≤ h_slab)
    {v₁ v₂ : ℂ → ℝ}
    (hv₁_cont : ContinuousOn v₁ (ball (spatialGraphProjection 0 1 c) R_cat))
    (hv₁_lip : ∀ w₁ ∈ ball (spatialGraphProjection 0 1 c) R_cat,
      ∀ w₂ ∈ ball (spatialGraphProjection 0 1 c) R_cat, |v₁ w₁ - v₁ w₂| ≤ (1 / 1000 : ℝ) * ‖w₁ - w₂‖)
    (hv₁_miss : ∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 c) R_cat →
      Y q 2 ≠ v₁ (spatialGraphProjection 0 1 (Y q)))
    (hv₂_lip : ∀ w₁ ∈ ball (spatialGraphProjection 0 1 c) R_cat,
      ∀ w₂ ∈ ball (spatialGraphProjection 0 1 c) R_cat, |v₂ w₁ - v₂ w₂| ≤ (1 / 1000 : ℝ) * ‖w₁ - w₂‖)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {a₀ z_pt : M} (ha₀U : a₀ ∈ U_loc) (hzU : z_pt ∈ U_loc)
    (ha₀_near : dist (coordinateToEuclidean (Y a₀)) (coordinateToEuclidean c) < R_cat / 8)
    (hz_near : dist (coordinateToEuclidean (Y z_pt)) (coordinateToEuclidean c) < R_cat / 8)
    (ha₀_lt : σ * Y a₀ 2 < σ * v₁ (spatialGraphProjection 0 1 (Y a₀)))
    (hz_gt : σ * v₁ (spatialGraphProjection 0 1 (Y z_pt)) < σ * Y z_pt 2)
    (hz_lt2 : σ * Y z_pt 2 < σ * v₂ (spatialGraphProjection 0 1 (Y z_pt))) :
    ∃ b' ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) R_cat) a₀,
      σ * Y b' 2 < σ * v₂ (spatialGraphProjection 0 1 (Y b')) := by
  let _instLocConn : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := fun q => coordinateToEuclidean (Y q)
  let xc : 𝔼 := coordinateToEuclidean c
  let πc : ℂ := spatialGraphProjection 0 1 c
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp contY
  let S_loc : Set M := connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R_cat) a₀
  have hS_open : IsOpen S_loc := (hUloc_open.inter (isOpen_ball.preimage hXcont)).connectedComponentIn
  have ha₀_S : a₀ ∈ S_loc := mem_connectedComponentIn ⟨ha₀U, mem_ball.mpr (by
    dsimp only [X, xc]; linarith only [ha₀_near, hRcat])⟩
  have hS_sub_U : S_loc ⊆ U_loc := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hS_comp : IsCompact (closure S_loc) :=
    hclU_comp.of_isClosed_subset isClosed_closure (closure_mono hS_sub_U)
  have hS_fr : ∀ q ∈ frontier S_loc, dist (X q) xc = R_cat := by
    intro q hq
    have hle : dist (X q) xc ≤ R_cat :=
      closure_minimal ((connectedComponentIn_subset _ _).trans fun m hm =>
        show dist (X m) xc ≤ R_cat from le_of_lt (mem_ball.mp hm.2))
        (isClosed_le (hXcont.dist continuous_const) continuous_const) hq.1
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hqU : q ∈ U_loc := by
      by_contra hnot
      have hfr : q ∈ frontier U_loc := ⟨closure_mono hS_sub_U hq.1, by rwa [hUloc_open.interior_eq]⟩
      dsimp only [X, xc] at hlt
      linarith only [hfr_out q hfr, hlt]
    have hq_in : q ∈ U_loc ∩ X ⁻¹' ball xc R_cat := ⟨hqU, mem_ball.mpr hlt⟩
    have hq_open : IsOpen (connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R_cat) q) :=
      (hUloc_open.inter (isOpen_ball.preimage hXcont)).connectedComponentIn (x := q)
    obtain ⟨y, hy1, hy2⟩ := _root_.mem_closure_iff.mp hq.1 _ hq_open (mem_connectedComponentIn hq_in)
    have hqS : q ∈ S_loc := by
      have h1 := connectedComponentIn_eq hy1
      have h2 := connectedComponentIn_eq hy2
      change q ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball xc R_cat) a₀
      rw [← h1.trans h2.symm]; exact mem_connectedComponentIn hq_in
    exact hq.2 (hS_open.interior_eq.symm ▸ hqS)
  have hS_in_ball : ∀ q ∈ S_loc, q ∈ U_loc ∧ spatialGraphProjection 0 1 (Y q) ∈ ball πc R_cat := fun q hq => by
    have h1 := connectedComponentIn_subset _ _ hq
    refine ⟨h1.1, mem_ball.mpr ?_⟩
    exact (cm1_propIII11_proj_dist_le_euclid (Y q) c).trans_lt (mem_ball.mp h1.2)
  have hz_miss : Y z_pt ∉ Y '' S_loc := by
    rintro ⟨q, hqS, hEq⟩
    have hqz : q = z_pt := embedded.injective hEq
    subst hqz
    have hlt := cm1_propIII11_barrier_ivt contY hv₁_cont hv₁_miss
      isPreconnected_connectedComponentIn hS_in_ball hσ ha₀_S hqS ha₀_lt
    linarith only [hlt, hz_gt]
  obtain ⟨b', hb'_S, hsteep, -⟩ := cm1_propIII11_catenoid_steep_point contY regular minimal hRcat
    (by linarith only [hhR, hRcat])
    hS_open hS_comp hS_fr (fun q hq => hUloc_slab q (closure_mono hS_sub_U hq))
    ⟨a₀, ha₀_S, ha₀_near⟩ hz_near (hUloc_slab z_pt (subset_closure hzU)) hz_miss
  have hb'_lt1 : σ * Y b' 2 < σ * v₁ (spatialGraphProjection 0 1 (Y b')) :=
    cm1_propIII11_barrier_ivt contY hv₁_cont hv₁_miss
      isPreconnected_connectedComponentIn hS_in_ball hσ ha₀_S hb'_S ha₀_lt
  have hz_proj_in : spatialGraphProjection 0 1 (Y z_pt) ∈ ball πc R_cat :=
    mem_ball.mpr ((cm1_propIII11_proj_dist_le_euclid (Y z_pt) c).trans_lt (by linarith only [hz_near, hRcat]))
  have hb'_proj_in : spatialGraphProjection 0 1 (Y b') ∈ ball πc R_cat := (hS_in_ball b' hb'_S).2
  have hdiff_pos : 0 < σ * (Y z_pt 2 - Y b' 2) := by
    have hlip1 := hv₁_lip (spatialGraphProjection 0 1 (Y b')) hb'_proj_in
      (spatialGraphProjection 0 1 (Y z_pt)) hz_proj_in
    rw [← map_sub] at hlip1
    have hbd1 : |v₁ (spatialGraphProjection 0 1 (Y b')) - v₁ (spatialGraphProjection 0 1 (Y z_pt))| ≤
        (1 / 100 : ℝ) * |Y b' 2 - Y z_pt 2| := by linarith only [hlip1, hsteep]
    have hsig1 : |σ * (v₁ (spatialGraphProjection 0 1 (Y b')) - v₁ (spatialGraphProjection 0 1 (Y z_pt)))| =
        |v₁ (spatialGraphProjection 0 1 (Y b')) - v₁ (spatialGraphProjection 0 1 (Y z_pt))| := by
      rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
    rw [← hsig1] at hbd1
    by_contra hle; push Not at hle
    have habs_eq : |Y b' 2 - Y z_pt 2| = -(σ * (Y z_pt 2 - Y b' 2)) := by
      have h1 : |σ * (Y b' 2 - Y z_pt 2)| = |Y b' 2 - Y z_pt 2| := by
        rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
      rw [← h1, abs_of_nonneg (by linarith only [hle])]; ring
    rw [habs_eq] at hbd1
    linarith only [hb'_lt1, hz_gt, (abs_le.mp hbd1).2, hle]
  have hlip2 := hv₂_lip (spatialGraphProjection 0 1 (Y b')) hb'_proj_in
    (spatialGraphProjection 0 1 (Y z_pt)) hz_proj_in
  rw [← map_sub] at hlip2
  have habs_eq : |Y b' 2 - Y z_pt 2| = σ * (Y z_pt 2 - Y b' 2) := by
    have h1 : |σ * (Y z_pt 2 - Y b' 2)| = |Y b' 2 - Y z_pt 2| := by
      rw [abs_mul, abs_sub_comm]; rcases hσ with rfl | rfl <;> simp
    rw [← h1, abs_of_pos hdiff_pos]
  have hsig2 : |σ * (v₂ (spatialGraphProjection 0 1 (Y b')) - v₂ (spatialGraphProjection 0 1 (Y z_pt)))| =
      |v₂ (spatialGraphProjection 0 1 (Y b')) - v₂ (spatialGraphProjection 0 1 (Y z_pt))| := by
    rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
  have hbd2 : |σ * (v₂ (spatialGraphProjection 0 1 (Y b')) - v₂ (spatialGraphProjection 0 1 (Y z_pt)))| ≤
      (1 / 100 : ℝ) * (σ * (Y z_pt 2 - Y b' 2)) := by
    rw [hsig2, ← habs_eq]; linarith only [hlip2, hsteep]
  refine ⟨b', hb'_S, ?_⟩
  linarith only [hz_lt2, (abs_le.mp hbd2).1, hdiff_pos]

/-! ### 3. Main middle-sheet non-verticality theorem -/

/-- **Middle-sheet non-verticality**:
over the local annular sector `A(r) = (log (0.90 r), log (1.10 r)) × (θ_c - π/5, θ_c + π/5)`,
every point `q* ∈ U_loc` strictly trapped between smooth `(1/1000)`-Lipschitz barriers
`v_lo < q* < v_hi` on `ball (r e^{i θ_c}) (0.85 * 0.95 * r)` avoiding `Y '' U_loc` (with bottom/top
witnesses `a_bot < v_lo`, `v_hi < a_top` near `c_kill = 0.30 r e^{i θ_c}` connected inside
`U_loc ∩ π⁻¹(ball (π c_kill) (0.85 * 0.42 * r))`) is non-vertical! -/
theorem cm1_propIII11_middle_nonvertical
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {p_loc : M} (hUloc_open : IsOpen U_loc) (hploc_mem : p_loc ∈ U_loc)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {r h_slab θ_c : ℝ} (hr : 0 < r) (hr_le : r ≤ 0.20 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    {v_lo v_hi : ℂ → ℝ}
    (hvlo_sm : ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r))))
    (hvhi_sm : ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r))))
    (hvlo_grad : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)),
      ∀ u : ℂ, |fderiv ℝ v_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hvhi_grad : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)),
      ∀ u : ℂ, |fderiv ℝ v_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hv_miss : ∀ q ∈ U_loc,
      spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)) →
      Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q)))
    {q_star : M} {w_star : ℂ} (hqsU : q_star ∈ U_loc)
    (hw_proj : spatialGraphProjection 0 1 (Y q_star) = Complex.exp w_star)
    (hw_r_lo : 0.90 * r ≤ Real.exp w_star.re) (hw_r_hi : Real.exp w_star.re ≤ 1.10 * r)
    (hw_ang : |w_star.im - θ_c| ≤ Real.pi / 5)
    (hq_lo : v_lo (Complex.exp w_star) < Y q_star 2)
    (hq_hi : Y q_star 2 < v_hi (Complex.exp w_star))
    {a_bot a_top : M} (habU : a_bot ∈ U_loc) (hatU : a_top ∈ U_loc)
    (hab_near : dist (coordinateToEuclidean (Y a_bot))
      (coordinateToEuclidean ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]) < 0.012 * r)
    (hat_near : dist (coordinateToEuclidean (Y a_top))
      (coordinateToEuclidean ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]) < 0.012 * r)
    (hab_lo : Y a_bot 2 < v_lo (spatialGraphProjection 0 1 (Y a_bot)))
    (hat_hi : v_hi (spatialGraphProjection 0 1 (Y a_top)) < Y a_top 2)
    (hjoin_bt : a_top ∈ connectedComponentIn (U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹'
      ball (spatialGraphProjection 0 1 ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]) (0.85 * (0.42 * r)))
      a_bot) :
    Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q_star).symm) ((chartAt ℂ q_star) q_star)) := by
  classical
  by_contra hvert
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := fun q => coordinateToEuclidean (Y q)
  let c_r : Fin 3 → ℝ := ![r * Real.cos θ_c, r * Real.sin θ_c, 0]
  let R_r : ℝ := 0.95 * r
  let πc_r : ℂ := spatialGraphProjection 0 1 c_r
  let c_kill : Fin 3 → ℝ := ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]
  let R_kill : ℝ := 0.42 * r
  let πc_kill : ℂ := spatialGraphProjection 0 1 c_kill
  have hCge1 : (1 : ℝ) ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hh_tiny : h_slab ≤ r / 10 ^ 13 := by
    have hrat : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
      unfold cm1PropIII11SepSlabRatio
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
    have h1 : h_slab ≤ (1 / 10 ^ 13) * (0.42 * r) := hh_le.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
    linarith only [h1, hr]
  -- Disk topology on `U_loc` via `cm1_disk_interior_closure_eq`.
  obtain ⟨hclU_comp, hintU, hfrU_cl, hfrU_ne, ⟨χ, hχ_oe, hχ_rng⟩, ⟨Φ⟩⟩ :=
    cm1_disk_interior_closure_eq embedded regular hUloc_open ⟨D_loc, hDloc⟩ hUloc_maps hUloc_fr htransv_loc
  -- Geometric bounds on `q_star`, `c_r`, `c_kill`.
  have hπcr_eq : πc_r = (r : ℂ) * Complex.exp ((θ_c : ℂ) * I) := by
    apply Complex.ext
    · change r * Real.cos θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change r * Real.sin θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hπckill_eq : πc_kill = (0.30 * r : ℂ) * Complex.exp ((θ_c : ℂ) * I) := by
    apply Complex.ext
    · change 0.30 * r * Real.cos θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change 0.30 * r * Real.sin θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hckill_cr : dist πc_kill πc_r = 0.70 * r := by
    rw [dist_eq_norm, hπckill_eq, hπcr_eq, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h : (0.30 : ℂ) * (r : ℂ) - (r : ℂ) = ((-0.70 * r : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_of_nonpos (by linarith only [hr])]; ring
  have hqs_cr : dist (spatialGraphProjection 0 1 (Y q_star)) πc_r ≤ 0.68 * r := by
    rw [hw_proj, dist_eq_norm, hπcr_eq]
    have hcos : (0.80 : ℝ) ≤ Real.cos (w_star.im - θ_c) := cm1_propIII11_cos_ge_080 hw_ang
    have hsq : ‖Complex.exp w_star - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ^ 2 ≤ (0.68 * r) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (Complex.exp w_star - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)).re =
          Real.exp w_star.re * Real.cos w_star.im - r * Real.cos θ_c := by
        simp [Complex.exp_re, Complex.exp_ofReal_mul_I_im]
      have him : (Complex.exp w_star - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)).im =
          Real.exp w_star.re * Real.sin w_star.im - r * Real.sin θ_c := by
        simp [Complex.exp_im, Complex.exp_ofReal_mul_I_re]
      rw [hre, him]
      have htrig : (Real.exp w_star.re * Real.cos w_star.im - r * Real.cos θ_c) *
            (Real.exp w_star.re * Real.cos w_star.im - r * Real.cos θ_c) +
          (Real.exp w_star.re * Real.sin w_star.im - r * Real.sin θ_c) *
            (Real.exp w_star.re * Real.sin w_star.im - r * Real.sin θ_c) =
          Real.exp w_star.re ^ 2 + r ^ 2 - 2 * Real.exp w_star.re * r * Real.cos (w_star.im - θ_c) := by
        rw [Real.cos_sub]
        linear_combination Real.exp w_star.re ^ 2 * Real.cos_sq_add_sin_sq w_star.im +
          r ^ 2 * Real.cos_sq_add_sin_sq θ_c
      rw [htrig]
      have hexp_pos : 0 < Real.exp w_star.re := Real.exp_pos _
      have hprod : 2 * Real.exp w_star.re * r * 0.80 ≤ 2 * Real.exp w_star.re * r * Real.cos (w_star.im - θ_c) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      have hsq_e : (Real.exp w_star.re - 0.80 * r) ^ 2 ≤ (0.30 * r) ^ 2 := by
        nlinarith only [hw_r_lo, hw_r_hi, hr]
      nlinarith only [hprod, hsq_e, hr]
    nlinarith only [hsq, norm_nonneg (Complex.exp w_star - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)), hr]
  have hqs_ckill : 0.60 * r ≤ ‖coordinateToEuclidean (c_kill - Y q_star)‖ := by
    have h1 := cm1_propIII11_proj_dist_le_euclid c_kill (Y q_star)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub] at h1
    have h2 : 0.60 * r ≤ ‖spatialGraphProjection 0 1 (c_kill - Y q_star)‖ := by
      rw [map_sub, norm_sub_rev, hw_proj, show spatialGraphProjection 0 1 c_kill = πc_kill from rfl, hπckill_eq]
      have htri := norm_sub_norm_le (Complex.exp w_star) ((0.30 * r : ℂ) * Complex.exp ((θ_c : ℂ) * I))
      have hnorm2 : ‖(0.30 * r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ = 0.30 * r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          show (0.30 : ℂ) * (r : ℂ) = ((0.30 * r : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr])]
      rw [Complex.norm_exp, hnorm2] at htri
      linarith only [htri, hw_r_lo]
    exact h2.trans h1
  -- Step 1: Attached 360° exact-target separation from `q_star` targeting `c_kill` at scale `B_sm := r / 8000`!
  let B_sm : ℝ := r / 8000
  let r_sm : ℝ := B_sm / 100
  have hBsm_pos : 0 < B_sm := by dsimp only [B_sm]; positivity
  have hrsm_pos : 0 < r_sm := by dsimp only [r_sm]; positivity
  have hnorm_qs : ‖coordinateToEuclidean (Y q_star)‖ ≤ 1.11 * r := by
    have hsq : ‖coordinateToEuclidean (Y q_star)‖ ^ 2 =
        ‖spatialGraphProjection 0 1 (Y q_star)‖ ^ 2 + (Y q_star 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q_star 0‖ ^ 2 + ‖Y q_star 1‖ ^ 2 + ‖Y q_star 2‖ ^ 2 =
        Y q_star 0 * Y q_star 0 + Y q_star 1 * Y q_star 1 + Y q_star 2 ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    rw [hw_proj, Complex.norm_exp] at hsq
    have hz : (Y q_star 2) ^ 2 ≤ (r / 10 ^ 13) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hUloc_slab q_star (subset_closure hqsU)).trans hh_tiny) 2
    nlinarith only [hsq, hz, hw_r_hi, Real.exp_pos w_star.re, hr, norm_nonneg (coordinateToEuclidean (Y q_star))]
  have hnorm_ckill : ‖coordinateToEuclidean c_kill‖ = 0.30 * r := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √((0.30 * r * Real.cos θ_c) ^ 2 + (0.30 * r * Real.sin θ_c) ^ 2 + 0 ^ 2) = 0.30 * r
    have h1 : (0.30 * r * Real.cos θ_c) ^ 2 + (0.30 * r * Real.sin θ_c) ^ 2 + 0 ^ 2 = (0.30 * r) ^ 2 := by
      linear_combination (0.30 * r) ^ 2 * Real.cos_sq_add_sin_sq θ_c
    rw [h1, Real.sqrt_sq (by linarith only [hr])]
  have hedge_hull : ∀ u : Fin 3 → ℝ,
      (‖coordinateToEuclidean (u - Y q_star)‖ ≤ 390 * B_sm ∨
        ∃ v ∈ segment ℝ (Y q_star) c_kill, ‖coordinateToEuclidean (u - v)‖ ≤ 390 * B_sm) →
      ∀ q ∈ frontier (closure U_loc), B_sm / 4 < ‖coordinateToEuclidean (Y q - u)‖ := by
    intro u hu q hq
    rw [hfrU_cl] at hq
    have hq_norm : ‖coordinateToEuclidean (Y q)‖ = R_loc := by
      simpa [dist_zero_right] using mem_sphere.mp (hUloc_fr q hq)
    have hu_norm : ‖coordinateToEuclidean u‖ ≤ 1.20 * r := by
      rcases hu with h1 | ⟨v, ⟨s, t, hs, ht, hst, rfl⟩, h1⟩
      · have htri : ‖coordinateToEuclidean u‖ ≤ ‖coordinateToEuclidean (u - Y q_star)‖ + ‖coordinateToEuclidean (Y q_star)‖ := by
          conv_lhs => rw [show u = (u - Y q_star) + Y q_star by abel, map_add]
          exact norm_add_le _ _
        dsimp only [B_sm] at h1; linarith only [htri, h1, hnorm_qs, hr]
      · have hv_norm : ‖coordinateToEuclidean (s • Y q_star + t • c_kill)‖ ≤ 1.11 * r := by
          rw [map_add, map_smul, map_smul]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hnorm_ckill]
          have ha := mul_le_mul_of_nonneg_left hnorm_qs hs
          have hb := mul_le_mul_of_nonneg_left (show 0.30 * r ≤ 1.11 * r by linarith only [hr]) ht
          have hc : s * (1.11 * r) + t * (1.11 * r) = 1.11 * r := by rw [← add_mul, hst, one_mul]
          linarith only [ha, hb, hc]
        have htri : ‖coordinateToEuclidean u‖ ≤
            ‖coordinateToEuclidean (u - (s • Y q_star + t • c_kill))‖ + ‖coordinateToEuclidean (s • Y q_star + t • c_kill)‖ := by
          conv_lhs => rw [show u = (u - (s • Y q_star + t • c_kill)) + (s • Y q_star + t • c_kill) by abel, map_add]
          exact norm_add_le _ _
        dsimp only [B_sm] at h1; linarith only [htri, h1, hv_norm, hr]
    have htri := norm_sub_norm_le (coordinateToEuclidean (Y q)) (coordinateToEuclidean u)
    rw [← map_sub] at htri
    dsimp only [B_sm]; linarith only [htri, hq_norm, hu_norm, hr_le, hr]
  obtain ⟨p_c, e_dir, z₁, z₂, x_c, y_c, γ_in, ν₁, ν₂, _, _, hed_unit, hpc_near, hw_eq,
      _, _, hz₁_near, hz₂_near, hjoin_qs_xc, hγ_in_bd, hν₁_tube, hν₂_tube, -, -, hz_half⟩ :=
    cm1_propIII11_exact_target_attached contY regular minimal hUloc_open Φ hclU_comp rfl hintU
      (hfrU_cl.symm ▸ hfrU_ne) hχ_oe hχ_rng hrsm_pos (by dsimp only [r_sm, B_sm]; linarith only [hr])
      (fun q hq => (hUloc_slab q hq).trans (by dsimp only [r_sm, B_sm]; linarith only [hh_tiny, hr]))
      hqsU (cm1_propIII11_vert_to_orthProj (regular q_star) hvert)
      (w_target := c_kill) rfl (by dsimp only [B_sm]; linarith only [hqs_ckill, hr]) hedge_hull
  -- Step 2: Both `z₁` and `z₂` connect to `q_star` inside `U_loc ∩ π⁻¹(ball πc_r (0.85 * R_r))`,
  -- hence satisfy `v_lo < z_i < v_hi`!
  have hpc_cr : dist (spatialGraphProjection 0 1 p_c) πc_r ≤ 0.73 * r := by
    have h1 : dist (spatialGraphProjection 0 1 p_c) (spatialGraphProjection 0 1 (Y q_star)) ≤ 390 * B_sm :=
      (cm1_propIII11_proj_dist_le_euclid p_c (Y q_star)).trans (by rw [dist_eq_norm, ← map_sub]; exact hpc_near)
    have htri := dist_triangle (spatialGraphProjection 0 1 p_c) (spatialGraphProjection 0 1 (Y q_star)) πc_r
    dsimp only [B_sm] at h1; linarith only [htri, h1, hqs_cr, hr]
  have hball400_in : ∀ q : M, ‖coordinateToEuclidean (Y q - Y q_star)‖ < 400 * B_sm →
      spatialGraphProjection 0 1 (Y q) ∈ ball πc_r (0.85 * R_r) := fun q hq => by
    rw [mem_ball]
    have h1 : dist (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (Y q_star)) < 400 * B_sm :=
      (cm1_propIII11_proj_dist_le_euclid (Y q) (Y q_star)).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hq)
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (Y q_star)) πc_r
    dsimp only [R_r, B_sm] at h1 ⊢; linarith only [htri, h1, hqs_cr, hr]
  have htube_in : ∀ q : M, (∃ u ∈ segment ℝ p_c c_kill, ‖coordinateToEuclidean (Y q - u)‖ < B_sm / 7) →
      spatialGraphProjection 0 1 (Y q) ∈ ball πc_r (0.85 * R_r) := by
    rintro q ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    rw [mem_ball]
    have hu_cr : dist (spatialGraphProjection 0 1 (s • p_c + t • c_kill)) πc_r ≤ 0.73 * r := by
      rw [map_add, map_smul, map_smul]
      exact mem_closedBall.mp ((convex_closedBall πc_r (0.73 * r))
        (mem_closedBall.mpr hpc_cr) (mem_closedBall.mpr (by linarith only [hckill_cr, hr])) hs ht hst)
    have h1 : dist (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (s • p_c + t • c_kill)) < B_sm / 7 :=
      (cm1_propIII11_proj_dist_le_euclid (Y q) (s • p_c + t • c_kill)).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
      (spatialGraphProjection 0 1 (s • p_c + t • c_kill)) πc_r
    dsimp only [R_r, B_sm] at h1 ⊢; linarith only [htri, h1, hu_cr, hr]
  let S_mid_band : Set M := U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹' ball πc_r (0.85 * R_r)
  have hjoin_qs_xc' : JoinedIn S_mid_band q_star x_c.1 :=
    hjoin_qs_xc.mono fun q hq => ⟨hq.1, hball400_in q hq.2⟩
  have hjoin_xc_z1 : JoinedIn S_mid_band x_c.1 z₁.1 :=
    ⟨ν₁.map continuous_subtype_val, fun t => ⟨(ν₁ t).2, htube_in (ν₁ t).1 (hν₁_tube t)⟩⟩
  have hjoin_xc_yc : JoinedIn S_mid_band x_c.1 y_c.1 :=
    ⟨γ_in.map continuous_subtype_val, fun t => ⟨(γ_in t).2, hball400_in (γ_in t).1 (hγ_in_bd t)⟩⟩
  have hjoin_yc_z2 : JoinedIn S_mid_band y_c.1 z₂.1 :=
    ⟨ν₂.map continuous_subtype_val, fun t => ⟨(ν₂ t).2, htube_in (ν₂ t).1 (hν₂_tube t)⟩⟩
  have hjoin_qs_z1 : JoinedIn S_mid_band q_star z₁.1 := hjoin_qs_xc'.trans hjoin_xc_z1
  have hjoin_qs_z2 : JoinedIn S_mid_band q_star z₂.1 := (hjoin_qs_xc'.trans hjoin_xc_yc).trans hjoin_yc_z2
  have hvlo_cont : ContinuousOn v_lo (ball πc_r (0.85 * R_r)) := hvlo_sm.continuousOn
  have hvhi_cont : ContinuousOn v_hi (ball πc_r (0.85 * R_r)) := hvhi_sm.continuousOn
  have hz_sand : ∀ z : M, JoinedIn S_mid_band q_star z →
      v_lo (spatialGraphProjection 0 1 (Y z)) < Y z 2 ∧ Y z 2 < v_hi (spatialGraphProjection 0 1 (Y z)) := by
    intro z ⟨γ, hγ⟩
    have hpc : IsPreconnected (range γ) := by
      rw [← image_univ]
      exact isPreconnected_univ.image γ γ.continuous.continuousOn
    have hlo' : (-1 : ℝ) * Y z 2 < (-1 : ℝ) * v_lo (spatialGraphProjection 0 1 (Y z)) :=
      cm1_propIII11_barrier_ivt contY hvlo_cont (fun q hq hqB => (hv_miss q hq hqB).1) hpc
        (fun m ⟨t, ht⟩ => ht ▸ hγ t) (Or.inr rfl) γ.source_mem_range γ.target_mem_range
        (by rw [hw_proj]; linarith only [hq_lo])
    have hhi' : (1 : ℝ) * Y z 2 < (1 : ℝ) * v_hi (spatialGraphProjection 0 1 (Y z)) :=
      cm1_propIII11_barrier_ivt contY hvhi_cont (fun q hq hqB => (hv_miss q hq hqB).2) hpc
        (fun m ⟨t, ht⟩ => ht ▸ hγ t) (Or.inl rfl) γ.source_mem_range γ.target_mem_range
        (by rw [hw_proj]; linarith only [hq_hi])
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hz₁_sand := hz_sand z₁.1 hjoin_qs_z1
  have hz₂_sand := hz_sand z₂.1 hjoin_qs_z2
  -- Step 3: `z₁, z₂` lie in distinct components of `U_loc ∩ ball c_kill R_kill` → F6 barrier `v_kill`!
  have hkill_sub_half : ∀ q : M, dist (X q) (coordinateToEuclidean c_kill) < R_kill →
      3 * B_sm / 5 < ⟪coordinateToEuclidean (Y q - p_c), coordinateToEuclidean e_dir⟫ := by
    intro q hq
    have hL_ge : 0.55 * r ≤ ‖coordinateToEuclidean (c_kill - p_c)‖ := by
      have htri : ‖coordinateToEuclidean (c_kill - Y q_star)‖ ≤
          ‖coordinateToEuclidean (c_kill - p_c)‖ + ‖coordinateToEuclidean (p_c - Y q_star)‖ := by
        rw [show c_kill - Y q_star = (c_kill - p_c) + (p_c - Y q_star) by abel, map_add]; exact norm_add_le _ _
      dsimp only [B_sm] at hpc_near; linarith only [htri, hqs_ckill, hpc_near, hr]
    have hsplit : Y q - p_c = (Y q - c_kill) + ‖coordinateToEuclidean (c_kill - p_c)‖ • e_dir := by
      have h1 : c_kill - p_c = ‖coordinateToEuclidean (c_kill - p_c)‖ • e_dir := by
        conv_lhs => rw [hw_eq]
        exact add_sub_cancel_left p_c _
      rw [← h1]; abel
    rw [hsplit, map_add, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hed_unit, one_pow, mul_one]
    have hcs := abs_real_inner_le_norm (coordinateToEuclidean (Y q - c_kill)) (coordinateToEuclidean e_dir)
    rw [hed_unit, mul_one] at hcs
    have hnorm_dist : ‖coordinateToEuclidean (Y q - c_kill)‖ = dist (X q) (coordinateToEuclidean c_kill) := by
      dsimp only [X]; rw [dist_eq_norm, ← map_sub]
    rw [hnorm_dist] at hcs
    dsimp only [R_kill, B_sm] at hq ⊢
    linarith only [hL_ge, (abs_le.mp hcs).1, hq, hr]
  have hsep_kill : z₂.1 ∉ connectedComponentIn (U_loc ∩ X ⁻¹' ball (coordinateToEuclidean c_kill) R_kill) z₁.1 := by
    intro hz2_in
    let S_k := connectedComponentIn (U_loc ∩ X ⁻¹' ball (coordinateToEuclidean c_kill) R_kill) z₁.1
    let toV : S_k → (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) :=
      fun x => ⟨x.1, (connectedComponentIn_subset _ _ x.2).1⟩
    let _instPC : PreconnectedSpace S_k := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have hpcV : IsPreconnected (toV '' univ) :=
      isPreconnected_univ.image toV (continuous_subtype_val.subtype_mk _).continuousOn
    have hsubV : toV '' univ ⊆ {q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) |
        3 * B_sm / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} := by
      rintro _ ⟨x, -, rfl⟩
      exact hkill_sub_half x.1 (mem_ball.mp (connectedComponentIn_subset _ _ x.2).2)
    have hz1_S : z₁.1 ∈ S_k := mem_connectedComponentIn ⟨z₁.2, mem_ball.mpr (by
      dsimp only [X]; rw [dist_eq_norm, ← map_sub]; dsimp only [R_kill, r_sm, B_sm] at hz₁_near ⊢; linarith only [hz₁_near, hr])⟩
    have hz2_H : z₂ ∈ connectedComponentIn {q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) |
        3 * B_sm / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} z₁ :=
      hpcV.subset_connectedComponentIn ⟨⟨z₁.1, hz1_S⟩, mem_univ _, Subtype.ext rfl⟩ hsubV
        ⟨⟨z₂.1, hz2_in⟩, mem_univ _, Subtype.ext rfl⟩
    exact hz_half (connectedComponentIn_eq hz2_H)
  obtain ⟨v_kill, σ_k, hσk, hvk_sm, hvk_bd, hvk_miss, hvk_z1, hvk_z2⟩ :=
    cm1_propIII11_f6_barrier_separates_components embedded regular minimal hR_loc hUloc_open hploc_mem
      D_loc hDloc hUloc_maps hUloc_fr htransv_loc (c := c_kill) (R := R_kill) (h_slab := h_slab)
      (by dsimp only [R_kill]; positivity) hh_le
      (by rw [dist_zero_right, hnorm_ckill]; dsimp only [R_kill]; linarith only [hr_le, hr])
      (fun q hq => by simpa [c_kill] using hUloc_slab q hq)
      z₁.2 z₂.2
      (by rw [dist_eq_norm, ← map_sub]; dsimp only [R_kill, r_sm, B_sm] at hz₁_near ⊢; linarith only [hz₁_near, hr])
      (by rw [dist_eq_norm, ← map_sub]; dsimp only [R_kill, r_sm, B_sm] at hz₂_near ⊢; linarith only [hz₂_near, hr])
      hsep_kill
  -- WLOG let `(z_lo, z_hi)` be `(z₁, z₂)` if `σ_k = 1` and `(z₂, z₁)` if `σ_k = -1`, so `z_lo < v_kill < z_hi`!
  obtain ⟨z_lo, z_hi, hzloU, hzhiU, hzlo_near, hzhi_near, hzlo_lo, hzhi_hi, hzlo_vk, hzhi_vk⟩ :
      ∃ z_lo z_hi : M, z_lo ∈ U_loc ∧ z_hi ∈ U_loc ∧
        dist (X z_lo) (coordinateToEuclidean c_kill) < 0.012 * r ∧
        dist (X z_hi) (coordinateToEuclidean c_kill) < 0.012 * r ∧
        v_lo (spatialGraphProjection 0 1 (Y z_lo)) < Y z_lo 2 ∧
        Y z_hi 2 < v_hi (spatialGraphProjection 0 1 (Y z_hi)) ∧
        Y z_lo 2 < v_kill (spatialGraphProjection 0 1 (Y z_lo)) ∧
        v_kill (spatialGraphProjection 0 1 (Y z_hi)) < Y z_hi 2 := by
    have hz1d : dist (X z₁.1) (coordinateToEuclidean c_kill) < 0.012 * r := by
      dsimp only [X]; rw [dist_eq_norm, ← map_sub]; dsimp only [r_sm, B_sm] at hz₁_near; linarith only [hz₁_near, hr]
    have hz2d : dist (X z₂.1) (coordinateToEuclidean c_kill) < 0.012 * r := by
      dsimp only [X]; rw [dist_eq_norm, ← map_sub]; dsimp only [r_sm, B_sm] at hz₂_near; linarith only [hz₂_near, hr]
    rcases hσk with rfl | rfl
    · exact ⟨z₁.1, z₂.1, z₁.2, z₂.2, hz1d, hz2d, hz₁_sand.1, hz₂_sand.2, by linarith only [hvk_z1], by linarith only [hvk_z2]⟩
    · exact ⟨z₂.1, z₁.1, z₂.2, z₁.2, hz2d, hz1d, hz₂_sand.1, hz₁_sand.2, by linarith only [hvk_z2], by linarith only [hvk_z1]⟩
  -- Step 4: Transfer `a_bot < v_lo < z_lo < v_kill` → `b' < v_kill` and `v_kill < z_hi < v_hi < a_top` → `v_kill < t'`!
  let R_cat : ℝ := 0.10 * r
  have hRcat_pos : 0 < R_cat := by dsimp only [R_cat]; positivity
  have hball_cat_sub_r : ball πc_kill R_cat ⊆ ball πc_r (0.85 * R_r) := fun w hw => by
    rw [mem_ball] at hw ⊢
    have htri := dist_triangle w πc_kill πc_r
    dsimp only [R_cat, R_r] at hw ⊢; linarith only [htri, hw, hckill_cr, hr]
  have hball_cat_sub_kill : ball πc_kill R_cat ⊆ ball πc_kill (0.85 * R_kill) :=
    ball_subset_ball (by dsimp only [R_cat, R_kill]; linarith only [hr])
  have hfr_cat : ∀ q ∈ frontier U_loc, R_cat < dist (X q) (coordinateToEuclidean c_kill) := fun q hq => by
    have hqR : ‖X q‖ = R_loc := by
      have hs := mem_sphere.mp (hUloc_fr q hq)
      simpa only [X, dist_zero_right] using hs
    have htri := dist_triangle (X q) (coordinateToEuclidean c_kill) (0 : 𝔼)
    simp only [dist_zero_right, hnorm_ckill] at htri
    dsimp only [R_cat]; linarith only [hqR, htri, hr_le, hr]
  obtain ⟨b', hb'_S, hb'_lt_vk⟩ := cm1_propIII11_steep_sign_transfer embedded regular minimal
    hUloc_open hclU_comp (h_slab := h_slab) hRcat_pos (by dsimp only [R_cat]; linarith only [hh_tiny, hr]) hfr_cat
    (fun q hq => by simpa [c_kill] using hUloc_slab q hq)
    (hvlo_cont.mono hball_cat_sub_r)
    (fun w₁ hw₁ w₂ hw₂ => cm1_propIII11_barrier_lip hvlo_sm hvlo_grad (hball_cat_sub_r hw₁) (hball_cat_sub_r hw₂))
    (fun q hq hqB => (hv_miss q hq (hball_cat_sub_r hqB)).1)
    (fun w₁ hw₁ w₂ hw₂ => cm1_propIII11_barrier_lip hvk_sm (fun w hw => (hvk_bd w hw).2)
      (hball_cat_sub_kill hw₁) (hball_cat_sub_kill hw₂))
    (σ := 1) (Or.inl rfl) habU hzloU (by dsimp only [R_cat, c_kill]; linarith only [hab_near, hr])
    (by dsimp only [X, R_cat] at hzlo_near ⊢; linarith only [hzlo_near, hr])
    (by linarith only [hab_lo]) (by linarith only [hzlo_lo]) (by linarith only [hzlo_vk])
  obtain ⟨t', ht'_S, ht'_gt_vk⟩ := cm1_propIII11_steep_sign_transfer embedded regular minimal
    hUloc_open hclU_comp (h_slab := h_slab) hRcat_pos (by dsimp only [R_cat]; linarith only [hh_tiny, hr]) hfr_cat
    (fun q hq => by simpa [c_kill] using hUloc_slab q hq)
    (hvhi_cont.mono hball_cat_sub_r)
    (fun w₁ hw₁ w₂ hw₂ => cm1_propIII11_barrier_lip hvhi_sm hvhi_grad (hball_cat_sub_r hw₁) (hball_cat_sub_r hw₂))
    (fun q hq hqB => (hv_miss q hq (hball_cat_sub_r hqB)).2)
    (fun w₁ hw₁ w₂ hw₂ => cm1_propIII11_barrier_lip hvk_sm (fun w hw => (hvk_bd w hw).2)
      (hball_cat_sub_kill hw₁) (hball_cat_sub_kill hw₂))
    (σ := -1) (Or.inr rfl) hatU hzhiU (by dsimp only [R_cat, c_kill]; linarith only [hat_near, hr])
    (by dsimp only [X, R_cat] at hzhi_near ⊢; linarith only [hzhi_near, hr])
    (by linarith only [hat_hi]) (by linarith only [hzhi_hi]) (by linarith only [hzhi_vk])
  -- Step 5: Connect `b' → a_bot → a_top → t'` inside `U_loc ∩ π⁻¹(ball πc_kill (0.85 * R_kill))` → 1D IVT contradiction!
  let S_kill_band : Set M := U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹' ball πc_kill (0.85 * R_kill)
  have hsub_kill_band : U_loc ∩ X ⁻¹' ball (coordinateToEuclidean c_kill) R_cat ⊆ S_kill_band := fun q hq =>
    ⟨hq.1, hball_cat_sub_kill (mem_ball.mpr ((cm1_propIII11_proj_dist_le_euclid (Y q) c_kill).trans_lt (mem_ball.mp hq.2)))⟩
  have hcomp_in : ∀ {a x : M}, x ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (coordinateToEuclidean c_kill) R_cat) a →
      x ∈ connectedComponentIn S_kill_band a := fun hx => connectedComponentIn_mono _ hsub_kill_band hx
  have ha_bot_in : a_bot ∈ S_kill_band := hsub_kill_band ⟨habU, mem_ball.mpr (by dsimp only [X, R_cat, c_kill]; linarith only [hab_near, hr])⟩
  have hb'_conn_ab : b' ∈ connectedComponentIn S_kill_band a_bot := hcomp_in hb'_S
  have hat_conn_ab : a_top ∈ connectedComponentIn S_kill_band a_bot := hjoin_bt
  have ht'_conn_ab : t' ∈ connectedComponentIn S_kill_band a_bot := by
    have h1 := hcomp_in ht'_S
    rwa [← connectedComponentIn_eq hat_conn_ab] at h1
  have ht'_lt_vk := cm1_propIII11_barrier_ivt contY hvk_sm.continuousOn hvk_miss
    isPreconnected_connectedComponentIn
    (fun q hq => by
      have hm := connectedComponentIn_subset S_kill_band a_bot hq
      exact ⟨hm.1, hm.2⟩)
    (Or.inl rfl) hb'_conn_ab ht'_conn_ab hb'_lt_vk
  linarith only [ht'_lt_vk, ht'_gt_vk]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_cos_ge_080
#print axioms TwoAxisHelicoid.cm1_propIII11_barrier_lip
#print axioms TwoAxisHelicoid.cm1_propIII11_steep_sign_transfer
#print axioms TwoAxisHelicoid.cm1_propIII11_middle_nonvertical
