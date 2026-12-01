import TwoAxisHelicoid.OtherHalfThinGraph
import TwoAxisHelicoid.OtherHalfDiskData
import TwoAxisHelicoid.OtherHalfFootTransverse
import TwoAxisHelicoid.OtherHalfCutAxis
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# Node D6: CM IV Lemma II.1.1 (connectedness of the inner region `E₀ ∩ Σ`)

Unconditional Lean 4 formalization of Colding–Minicozzi IV Lemma II.1.1 assembling generic
transverse radii (Nodes B8/B8c, fixing X21), upgraded Green sub-disk data (`OtherHalfDiskData`),
exact vertical foot transversality (`OtherHalfFootTransverse`, X22), unconditional `T_I`
foot-linking (`OtherHalfThinGraph`), and the cut-the-axis contradiction (`OtherHalfCutAxis`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
/-! ### 4. Main theorem: Node D6 = CM IV Lemma II.1.1 -/

/-- **Node D6 (CM IV Lemma II.1.1, completely unconditional — zero `T_I` assumptions).**
Let `V` be a closed embedded minimal disk (`H : closedBall 0 1 ≃ₜ closure V`) inside a properly
embedded path-connected regular minimal surface `(M, Y)`, with `frontier V` outside
`closedBall 0 (otherHalfCs * r₀)`, containing a 2-valued graph `Sd` (`OtherHalfTwoValuedGraph`)
with basepoint `p_a ∈ V` on `Sd`. Then every point `y ∈ V` with `X y ∈ E₀` lies in the same
connected component of `V ∩ X⁻¹(ball 0 (otherHalfCs * r₀))` as `p_a`, and is joined to `p_a` by
a continuous path `σ₀` inside `V ∩ X⁻¹(ball 0 (otherHalfCs * r₀))`. -/
theorem otherHalf_lemmaII11
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (hpath : ∀ a b : M, Joined a b)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ} (hG : OtherHalfTwoValuedGraph r₀ θ₀ u)
    (away : ∀ q ∈ frontier V, otherHalfCs * r₀ < dist (coordinateToEuclidean (Y q)) 0)
    (hSd_in_V : otherHalfTwoValuedImage r₀ θ₀ u ⊆ (coordinateToEuclidean ∘ Y) '' V)
    {p_a : M} (hp_a_V : p_a ∈ V)
    (hp_a_Sd : coordinateToEuclidean (Y p_a) ∈ otherHalfTwoValuedImage r₀ θ₀ u) :
    ∀ y ∈ V, coordinateToEuclidean (Y y) ∈ otherHalfInnerE0 r₀ θ₀ u →
      y ∈ connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0:𝔼) (otherHalfCs * r₀)) p_a ∧
      ∃ σ₀ : Path p_a y, ∀ t : unitInterval,
        σ₀ t ∈ V ∧ dist (coordinateToEuclidean (Y (σ₀ t))) 0 < otherHalfCs * r₀ := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp embedded.continuous
  have hXclosed : IsClosed (range X) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp embedded).isClosed_range
  have hCs_large : 5 * 10 ^ 13 ≤ otherHalfCs := by
    unfold otherHalfCs
    have hC1 := universalStableCurvatureConstant_ge_one
    linarith
  have hr₀_pos : 0 < r₀ := hG.r₀_pos
  have hCs_pos : 0 < otherHalfCs := by linarith
  -- Choose generic transverse radii `R_b ∈ (C_s/2 * r₀, 5*C_s/8 * r₀)` and `R_Ω ∈ (3*C_s/4 * r₀, C_s * r₀)`.
  obtain ⟨R_b, hRb_Ioo, _, hRb_comp⟩ := thin_slab_transverse_subball_closed_disk_generic
    embedded.continuous regular minimal openV H hH (0:𝔼)
    (show 0 < otherHalfCs / 2 * r₀ by positivity)
    (show otherHalfCs / 2 * r₀ < 5 * otherHalfCs / 8 * r₀ by
      have h1 : 0 < otherHalfCs * r₀ := mul_pos hCs_pos hr₀_pos
      linarith)
    (fun q hq => by
      have h1 : 0 < otherHalfCs * r₀ := mul_pos hCs_pos hr₀_pos
      linarith [away q hq])
  obtain ⟨R_Ω, hRΩ_Ioo, hRΩ_trans⟩ := minimal_surface_exists_regular_radius regular minimal (0:𝔼)
    (show 0 ≤ 3 * otherHalfCs / 4 * r₀ by positivity)
    (show 3 * otherHalfCs / 4 * r₀ < otherHalfCs * r₀ by
      have h1 : 0 < otherHalfCs * r₀ := mul_pos hCs_pos hr₀_pos
      linarith)
  have hRb_gt5 : 5 * r₀ < R_b := by
    have h1 : 5 * 10 ^ 13 * r₀ ≤ otherHalfCs * r₀ := mul_le_mul_of_nonneg_right hCs_large hr₀_pos.le
    linarith [hRb_Ioo.1]
  have hRbΩ : R_b < R_Ω := by
    have h1 : 0 < otherHalfCs * r₀ := mul_pos hCs_pos hr₀_pos
    linarith [hRb_Ioo.2, hRΩ_Ioo.1]
  have hRΩ_pos : 0 < R_Ω := lt_trans (by positivity) (hRb_gt5.trans hRbΩ)
  -- The connected 2-valued graph `Sd` lies entirely inside `Sa := connectedComponentIn (V ∩ X⁻¹(ball 0 R_b)) p_a`.
  let instNE : Nonempty M := ⟨p_a⟩
  have hX_inj : Injective X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective.comp embedded.injective
  have hp_a_ball : X p_a ∈ ball (0:𝔼) R_b := by
    obtain ⟨x, hx, hEq⟩ := hp_a_Sd
    rw [mem_ball_zero_iff]
    change ‖coordinateToEuclidean (Y p_a)‖ < R_b
    rw [← hEq]
    exact (otherHalfTwoValued_norm_lt hG hx).trans hRb_gt5
  let Sa : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) R_b) p_a
  have hSd_sub_Sa : otherHalfTwoValuedImage r₀ θ₀ u ⊆ X '' Sa := by
    have hPre_conn : IsPreconnected (X ⁻¹' otherHalfTwoValuedImage r₀ θ₀ u) := by
      have hIm_conn : IsPreconnected (otherHalfTwoValuedImage r₀ θ₀ u) :=
        (isPreconnected_Icc.prod isPreconnected_Icc).image _
          (coordinateToEuclidean.continuous.comp_continuousOn
            (otherHalfBandMap_continuous.comp_continuousOn
              (continuousOn_fst.prodMk (continuousOn_snd.prodMk hG.continuousU))))
      have hX_emb := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp embedded).isEmbedding
      have hpre_eq : X ⁻¹' otherHalfTwoValuedImage r₀ θ₀ u =
          invFun X '' otherHalfTwoValuedImage r₀ θ₀ u := by
        ext m
        constructor
        · intro hm
          exact ⟨X m, hm, leftInverse_invFun hX_emb.injective m⟩
        · rintro ⟨P, hP, rfl⟩
          have ⟨m', _, hm'⟩ := hSd_in_V hP
          have hXm' : X m' = P := hm'
          rw [mem_preimage, invFun_eq ⟨m', hXm'⟩]
          exact hP
      have hinv_cont : ContinuousOn (invFun X) (otherHalfTwoValuedImage r₀ θ₀ u) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hmaps : ∀ P : otherHalfTwoValuedImage r₀ θ₀ u, P.1 ∈ range X := fun P =>
          let ⟨m, _, hm⟩ := hSd_in_V P.2; ⟨m, hm⟩
        have hcomp : Continuous (X ∘ fun P : otherHalfTwoValuedImage r₀ θ₀ u => invFun X P.1) := by
          have : (X ∘ fun P : otherHalfTwoValuedImage r₀ θ₀ u => invFun X P.1) = Subtype.val := by
            funext P; exact invFun_eq (hmaps P)
          rw [this]; exact continuous_subtype_val
        exact hX_emb.continuous_iff.mpr hcomp
      rw [hpre_eq]
      exact hIm_conn.image _ hinv_cont
    have hPre_sub : X ⁻¹' otherHalfTwoValuedImage r₀ θ₀ u ⊆ V ∩ X ⁻¹' ball (0:𝔼) R_b := by
      intro q hq
      obtain ⟨m, hmV, hmEq⟩ := hSd_in_V hq
      have hqm : q = m := hX_inj hmEq.symm
      obtain ⟨x, hx, hxEq⟩ := hq
      refine ⟨hqm ▸ hmV, ?_⟩
      rw [mem_preimage, mem_ball_zero_iff, ← hxEq]
      exact (otherHalfTwoValued_norm_lt hG hx).trans hRb_gt5
    have hsub := hPre_conn.subset_connectedComponentIn hp_a_Sd hPre_sub
    intro P hP
    obtain ⟨m, hmV, hmEq⟩ := hSd_in_V hP
    exact ⟨m, hsub (by rw [mem_preimage]; change (coordinateToEuclidean ∘ Y) m ∈ _; rw [hmEq]; exact hP), hmEq⟩
  -- Prove the conclusion for any `y ∈ V` with `X y ∈ E₀`.
  intro y hyV hyE0
  have hy_ball : X y ∈ ball (0:𝔼) R_b := by
    rw [mem_ball_zero_iff]
    change ‖coordinateToEuclidean (Y y)‖ < R_b
    have h1 := otherHalfInnerE0_norm_lt hG hyE0
    linarith [hRb_gt5, hr₀_pos]
  have hy_in_Sa : y ∈ Sa := by
    by_contra hnot
    let Sb : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) R_b) y
    have hSb_disj_a : Disjoint Sb Sa := by
      rw [Set.disjoint_left]
      intro q hqb hqa
      have heq : Sb = Sa := (connectedComponentIn_eq hqb).trans (connectedComponentIn_eq hqa).symm
      exact hnot (heq ▸ mem_connectedComponentIn ⟨hyV, hy_ball⟩)
    have hSb_disj_Sd : Disjoint (X '' Sb) (otherHalfTwoValuedImage r₀ θ₀ u) := by
      rw [Set.disjoint_left]
      rintro P ⟨q, hqb, rfl⟩ hPSd
      obtain ⟨m, hma, hmEq⟩ := hSd_sub_Sa hPSd
      have hqm : q = m := hX_inj hmEq.symm
      exact Set.disjoint_left.mp hSb_disj_a hqb (hqm ▸ hma)
    obtain ⟨hSb_open, hy_Sb, _, hSb_comp, hSb_maps, hSb_fr, Db, hDb⟩ := hRb_comp y hyV hy_ball
    -- Compact subset `K := closure Sb ∩ X⁻¹(closedBall 0 (R_b - r₀)) ⊆ Sb`.
    let K : Set M := closure Sb ∩ X ⁻¹' closedBall (0:𝔼) (R_b - r₀)
    have hK_comp : IsCompact K :=
      hSb_comp.of_isClosed_subset
        (isClosed_closure.inter (isClosed_closedBall.preimage hXcont)) inter_subset_left
    have hK_sub : K ⊆ Sb := by
      intro q ⟨hqcl, hqball⟩
      by_contra hnotb
      have hfr : q ∈ frontier Sb := ⟨hqcl, by rwa [hSb_open.interior_eq]⟩
      have hsp : ‖coordinateToEuclidean (Y q)‖ = R_b := mem_sphere_zero_iff_norm.mp (hSb_fr q hfr)
      have hle : ‖coordinateToEuclidean (Y q)‖ ≤ R_b - r₀ := mem_closedBall_zero_iff.mp hqball
      linarith [hr₀_pos]
    let Sb_op : TopologicalSpace.Opens M := ⟨Sb, hSb_open⟩
    obtain ⟨φ, n, hφsm, hnsm, hsurf, hinj_cl, himm_cl, hunit_ort, himm_sph, hcovK, hbd_miss⟩ :=
      otherHalf_closed_disk_green_immersed_data embedded.injective regular minimal (V := Sb_op)
        Db hDb hK_comp hK_sub
    have hcov3 : ∀ q ∈ Sb, dist (X q) 0 ≤ 3 * r₀ → ∃ z ∈ ball (0:ℂ) 1, φ z = X q := by
      intro q hq hdist
      exact hcovK q ⟨subset_closure hq, by rw [mem_preimage, mem_closedBall]; linarith [hRb_gt5, hG.r₀_pos]⟩
    -- Vertical foot transversality (X22).
    obtain ⟨z₀, σ, t₁, q_hit, hz₀_ball, hσ, ht₁_pos, hq_hit, hout, honly, hseg_E0, hseg_open, hside⟩ :=
      otherHalf_foot_transversality_vertical embedded regular hG hRb_gt5 hRbΩ hSb_open hSb_comp
        (fun q hq => by simpa [mem_ball] using hSb_maps hq)
        (fun q hq => by simpa [mem_sphere] using hSb_fr q hq)
        (fun P hP => let ⟨m, _, hm⟩ := hSd_in_V hP; ⟨m, hm⟩)
        hSb_disj_Sd hy_Sb hyE0 hφsm hnsm hsurf hinj_cl himm_cl hunit_ort hcov3
    let n' : ℂ → 𝔼 := fun z => σ • n z
    let e : 𝔼 := t₁ • verticalUnit
    let Ω : Set 𝔼 := connectedComponentIn (ball (0:𝔼) R_Ω \ range X) (φ z₀ + (1 / 2 : ℝ) • e)
    have hΩ_open : IsOpen Ω :=
      (isOpen_ball.sdiff hXclosed).connectedComponentIn
    have hΩ_sub : Ω ⊆ ball (0:𝔼) R_Ω \ range X := connectedComponentIn_subset _ _
    have hΩ_clopen : IsOpen ((ball (0:𝔼) R_Ω \ range X) \ Ω) := by
      rw [isOpen_iff_mem_nhds]
      intro x ⟨hxU, hxnot⟩
      have hcx_open : IsOpen (connectedComponentIn (ball (0:𝔼) R_Ω \ range X) x) :=
        (isOpen_ball.sdiff hXclosed).connectedComponentIn
      refine Filter.mem_of_superset (hcx_open.mem_nhds (mem_connectedComponentIn hxU)) ?_
      intro z hz
      refine ⟨connectedComponentIn_subset _ _ hz, fun hzΩ => ?_⟩
      have heq : connectedComponentIn (ball (0:𝔼) R_Ω \ range X) x = Ω :=
        (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzΩ).symm
      exact hxnot (heq ▸ mem_connectedComponentIn hxU)
    have hsurf' : ∀ z ∈ closedBall (0:ℂ) 1, ∃ m : M, φ z = X m ∧ TubeUnitNormalAt Y m (n' z) := by
      intro z hz
      obtain ⟨m, _, hφm, hNm⟩ := hsurf z hz
      refine ⟨m, hφm, ?_⟩
      rcases hσ with h1 | h1
      · simpa [n', h1] using hNm
      · obtain ⟨hN1, d, hd, hmd, hort⟩ := hNm
        refine ⟨by simp [n', h1, hN1], d, hd, hmd, fun v => ?_⟩
        simp [n', h1, inner_neg_left, hort v]
    have hinside : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∈ ball (0:𝔼) R_Ω := by
      intro z hz
      obtain ⟨m, hmSb, hφm, -⟩ := hsurf z hz
      rw [hφm]
      exact ball_subset_ball hRbΩ.le (hSb_maps hmSb)
    -- Path `μ : Path (φ z₀ + e) (φ z₀)` in `range X`.
    obtain ⟨m₀, _, hφm₀, -⟩ := hsurf z₀ (ball_subset_closedBall hz₀_ball)
    have hjoin : Joined q_hit m₀ := hpath q_hit m₀
    let μ_M : Path q_hit m₀ := hjoin.somePath
    let μ : Path (φ z₀ + e) (φ z₀) :=
      { toFun := fun t => X (μ_M t)
        continuous_toFun := hXcont.comp μ_M.continuous
        source' := by rw [μ_M.source]; exact hq_hit.symm
        target' := by rw [μ_M.target]; exact hφm₀.symm }
    -- Unconditional F6 barrier disk hitting `(φ z₀, φ z₀ + e) ⊆ E₀`!
    obtain ⟨ℓ₀, hℓ₀_pos, hHit⟩ := tube_pushoff_immersed_disk_meets_foot_segment embedded regular
      minimal hRΩ_pos hRΩ_trans hΩ_open hΩ_sub hΩ_clopen hφsm (hnsm.const_smul σ) hsurf' hinside
      (hinj_cl.mono sphere_subset_closedBall) himm_sph hside hz₀_ball
      (himm_cl z₀ (ball_subset_closedBall hz₀_ball)) hout honly μ (fun t => ⟨μ_M t, rfl⟩)
    let ℓ : ℝ := min (ℓ₀ / 2) (r₀ / 6)
    have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓ₀_pos) (by linarith [hG.r₀_pos])
    have hℓ_lt : ℓ < ℓ₀ := (min_le_left _ _).trans_lt (half_lt_self hℓ₀_pos)
    have h3ℓ_lt : 3 * ℓ < r₀ := by
      have := min_le_right (ℓ₀ / 2) (r₀ / 6)
      linarith [hG.r₀_pos]
    obtain ⟨h, γU, hγ, formula, -, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, hReg, z_hit, hz_hit, hQz_open⟩ :=
      hHit ℓ hℓ_pos hℓ_lt
    -- Check `Q z_hit` is far from `γU`: `‖γU θ‖ > R_b - 2 r₀`, `‖Q z_hit‖ < 3 r₀`.
    have hFar : ∀ θ : loopCircle,
        2 * (10 ^ 13 * universalStableCurvatureConstant * r₀) < dist (Q z_hit : 𝔼) (γU θ : 𝔼) := by
      intro θ
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hfor := formula t
      let w : ℂ := circleMap 0 1 (2 * Real.pi * t)
      have hw_sph : w ∈ sphere (0:ℂ) 1 := by simp [w]
      obtain ⟨m, hmSb, hφm, hNm⟩ := hsurf w (sphere_subset_closedBall hw_sph)
      have hm_far : R_b - r₀ < ‖φ w‖ := by
        by_contra hnot
        push Not at hnot
        have hm_K : m ∈ K := ⟨subset_closure hmSb, by
          rw [mem_preimage, mem_closedBall_zero_iff]
          change ‖coordinateToEuclidean (Y m)‖ ≤ R_b - r₀
          rw [← hφm]; exact hnot⟩
        exact hbd_miss w hw_sph m hm_K hφm
      have hγ_norm : R_b - 2 * r₀ < ‖(γU (t : loopCircle) : 𝔼)‖ := by
        have htri := norm_sub_norm_le (φ w) (-(3 * ℓ) • n' w)
        rw [neg_smul, sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at htri
        have hn1 : ‖n' w‖ = 1 := by
          have h1 := (hunit_ort w (sphere_subset_closedBall hw_sph)).1
          rcases hσ with h | h <;> simp [n', h, h1]
        rw [hn1, mul_one, ← hfor] at htri
        linarith
      have hQ_norm : ‖(Q z_hit : 𝔼)‖ < 3 * r₀ := otherHalfInnerE0_norm_lt hG (hseg_E0 _ hQz_open)
      have hdist_ge : ‖(γU (t : loopCircle) : 𝔼)‖ - ‖(Q z_hit : 𝔼)‖ ≤
          dist (Q z_hit : 𝔼) (γU (t : loopCircle) : 𝔼) := by
        rw [dist_comm, dist_eq_norm]
        exact norm_sub_norm_le _ _
      have hRb_big : 2.5 * 10 ^ 13 * universalStableCurvatureConstant * r₀ < R_b := by
        have h1 := hRb_Ioo.1
        unfold otherHalfCs at h1
        linarith
      have hCr_ge : r₀ ≤ universalStableCurvatureConstant * r₀ := by
        have hC1 := universalStableCurvatureConstant_ge_one
        have := mul_le_mul_of_nonneg_right hC1 hr₀_pos.le
        linarith
      linarith
    -- Apply cut-the-axis contradiction!
    exact otherHalf_flat_graph_cuts_two_valued h.flat hγ hq hQ coreQ harmonicQ hReg hG
      (fun z hz hmem =>
        let ⟨m, _, hm⟩ := hSd_in_V hmem
        (hΩ_sub (inΩB z (ball_subset_closedBall hz)).1).2 ⟨m, hm⟩)
      hz_hit (hseg_E0 _ hQz_open) hFar
  -- `Sa ⊆ connectedComponentIn (V ∩ X⁻¹(ball 0 (otherHalfCs * r₀))) p_a`, and open connected
  -- subsets of a manifold are path-connected!
  have hsub_big : V ∩ X ⁻¹' ball (0:𝔼) R_b ⊆ V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r₀) :=
    inter_subset_inter_right V (preimage_mono (ball_subset_ball (hRbΩ.le.trans hRΩ_Ioo.2.le)))
  have hpa_mem : p_a ∈ V ∩ X ⁻¹' ball (0:𝔼) R_b := ⟨hp_a_V, hp_a_ball⟩
  have hy_big : y ∈ connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r₀)) p_a :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpa_mem)
      ((connectedComponentIn_subset _ _).trans hsub_big) hy_in_Sa
  refine ⟨hy_big, ?_⟩
  -- Build explicit path `σ₀ : Path p_a y` inside the open connected component `U_big ⊆ V` via `H : closedBall 0 1 ≃ₜ closure V`.
  let U_big : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r₀)) p_a
  have hU_open : IsOpen U_big := by
    let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
    exact (openV.inter (isOpen_ball.preimage hXcont)).connectedComponentIn
  let W_big : Set ℂ := {z : ℂ | ∃ hz : z ∈ ball (0:ℂ) 1, (H ⟨z, ball_subset_closedBall hz⟩).1 ∈ U_big}
  have hW_open : IsOpen W_big := by
    have hmap_cont : Continuous (fun z : ball (0:ℂ) 1 => (H ⟨z.1, ball_subset_closedBall z.2⟩).1) :=
      continuous_subtype_val.comp (H.continuous.comp (continuous_inclusion ball_subset_closedBall))
    have hEq : W_big = (Subtype.val : ball (0:ℂ) 1 → ℂ) ''
        ((fun z : ball (0:ℂ) 1 => (H ⟨z.1, ball_subset_closedBall z.2⟩).1) ⁻¹' U_big) := by
      ext z
      constructor
      · rintro ⟨hz, hmem⟩; exact ⟨⟨z, hz⟩, hmem, rfl⟩
      · rintro ⟨⟨z, hz⟩, hmem, rfl⟩; exact ⟨hz, hmem⟩
    rw [hEq]
    exact isOpen_ball.isOpenMap_subtype_val _ (hU_open.preimage hmap_cont)
  have hU_sub_V : U_big ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
  let invH : U_big → ℂ := fun q => (H.symm ⟨q.1, subset_closure (hU_sub_V q.2)⟩).1
  have hinvH_cont : Continuous invH :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hW_eq_im : W_big = invH '' (univ : Set U_big) := by
    ext z
    constructor
    · rintro ⟨hz, hmem⟩
      refine ⟨⟨(H ⟨z, ball_subset_closedBall hz⟩).1, hmem⟩, mem_univ _, ?_⟩
      change (H.symm ⟨(H ⟨z, ball_subset_closedBall hz⟩).1, _⟩).1 = z
      simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    · rintro ⟨⟨q, hq⟩, -, rfl⟩
      have hzq : invH ⟨q, hq⟩ ∈ ball (0:ℂ) 1 :=
        (hH (H.symm ⟨q, subset_closure (hU_sub_V hq)⟩)).mpr (by
          simpa only [Homeomorph.apply_symm_apply] using hU_sub_V hq)
      refine ⟨hzq, ?_⟩
      have heq : (H ⟨invH ⟨q, hq⟩, ball_subset_closedBall hzq⟩).1 = q := by
        change (H (H.symm ⟨q, subset_closure (hU_sub_V hq)⟩)).1 = q
        simp only [Homeomorph.apply_symm_apply]
      rwa [heq]
  have hp_a_U : p_a ∈ U_big :=
    mem_connectedComponentIn ⟨hp_a_V, ball_subset_ball (hRbΩ.le.trans hRΩ_Ioo.2.le) hp_a_ball⟩
  have hW_conn : IsConnected W_big := by
    rw [hW_eq_im]
    have hU_conn : IsConnected U_big := ⟨⟨p_a, hp_a_U⟩, isPreconnected_connectedComponentIn⟩
    let instConnU : ConnectedSpace U_big := isConnected_iff_connectedSpace.mp hU_conn
    exact isConnected_univ.image invH hinvH_cont.continuousOn
  have hW_path : IsPathConnected W_big := hW_open.isConnected_iff_isPathConnected.mp hW_conn
  let za : ℂ := invH ⟨p_a, hp_a_U⟩
  let zy : ℂ := invH ⟨y, hy_big⟩
  have hza_W : za ∈ W_big := hW_eq_im ▸ ⟨⟨p_a, hp_a_U⟩, mem_univ _, rfl⟩
  have hzy_W : zy ∈ W_big := hW_eq_im ▸ ⟨⟨y, hy_big⟩, mem_univ _, rfl⟩
  obtain ⟨γc, hγc⟩ := hW_path.joinedIn za hza_W zy hzy_W
  have hγc_cl : ∀ t : unitInterval, γc t ∈ closedBall (0:ℂ) 1 := fun t =>
    ball_subset_closedBall (hγc t).1
  refine ⟨{
    toFun := fun t => (H ⟨γc t, hγc_cl t⟩).1
    continuous_toFun := continuous_subtype_val.comp
      (H.continuous.comp (γc.continuous.subtype_mk hγc_cl))
    source' := by
      have h0 : γc 0 = za := γc.source
      change (H ⟨γc 0, hγc_cl 0⟩).1 = p_a
      simp only [h0, za, invH, Subtype.coe_eta, Homeomorph.apply_symm_apply]
    target' := by
      have h1 : γc 1 = zy := γc.target
      change (H ⟨γc 1, hγc_cl 1⟩).1 = y
      simp only [h1, zy, invH, Subtype.coe_eta, Homeomorph.apply_symm_apply]
  }, fun t => ?_⟩
  have hmem := connectedComponentIn_subset _ _ (hγc t).2
  have hdist : dist (coordinateToEuclidean (Y (H ⟨γc t, hγc_cl t⟩).1)) 0 < otherHalfCs * r₀ :=
    mem_ball.mp hmem.2
  exact ⟨hmem.1, hdist⟩

end TwoAxisHelicoid


#print axioms TwoAxisHelicoid.otherHalf_lemmaII11
