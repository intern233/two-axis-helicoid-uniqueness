import TwoAxisHelicoid.CM1ThmIII24Aux

/-!
# Thin-Slab Betweenness Clopenness & Radial-Lift Injectivity (`CM1PropI016SlabLift`)

Provides two clean geometric lemmas for the thin-slab specialization `CM1PropI016Slab` (where
`σ₁, σ₂` are smooth bounding graphs over `ball y₀ (3 * r₀)` that need NOT lie inside `U`, and
`U` satisfies the global slab bound `|Y p 2| ≤ β_s * r₀`):

1. `cm1_slab_between_of_joined`: any path in `{m : M | π (Y m) ∈ ball y₀ (3 * r₀)}` starting
   strictly between `v₁` and `v₂` stays strictly between `v₁` and `v₂` (because `σ₁ '' ball y₀ (3 * r₀)`
   and `σ₂ '' ball y₀ (3 * r₀)` are open in `M` by `thinSlab_smooth_graph_image_isOpen`).
2. `cm1_slab_nonvertical_implies_inj`: if every point of the between-graphs cylinder component
   `K_cyl := connectedComponentIn S_cyl q` is non-vertical, then `InjOn (π ∘ Y) K_cyl` (and
   `K ⊆ K_cyl`), by proper radial lifting over `ball y₀ ((3 / 2) * r₀)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Between-graphs invariance along paths over `ball y₀ (3 * r₀)` -/

/-- Any preconnected subset of `{m : M | π (Y m) ∈ ball y₀ (3 * r₀)}` containing a point strictly
between two smooth embedded graphs `v₁ < v₂` lies entirely strictly between `v₁` and `v₂`. -/
theorem cm1_slab_between_of_preconnected
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {r₀ : ℝ} {y₀ : ℂ} {σ₁ σ₂ : ℂ → M} {v₁ v₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      Y (σ₁ w) = euclideanGraph v₁ w ∧ Y (σ₂ w) = euclideanGraph v₂ w ∧
      ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w)
    {P : Set M} (hP_conn : IsPreconnected P)
    (hP_sub_A : P ⊆ {m : M | spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀)})
    {p_a p_b : M} (ha_P : p_a ∈ P) (hb_P : p_b ∈ P)
    (ha_lo : v₁ (spatialGraphProjection 0 1 (Y p_a)) < Y p_a 2)
    (ha_hi : Y p_a 2 < v₂ (spatialGraphProjection 0 1 (Y p_a))) :
    v₁ (spatialGraphProjection 0 1 (Y p_b)) < Y p_b 2 ∧
    Y p_b 2 < v₂ (spatialGraphProjection 0 1 (Y p_b)) := by
  let A : Set M := {m : M | spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀)}
  let πY : M → ℂ := spatialGraphProjection 0 1 ∘ Y
  have hπY_cont : Continuous πY := (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hY2_cont : Continuous (fun m : M => Y m 2) := (continuous_apply 2).comp embedded.continuous
  have hA_open : IsOpen A := isOpen_ball.preimage hπY_cont
  have hv₁_cont : ContinuousOn v₁ (ball y₀ (3 * r₀)) :=
    fun w hw => (hσ_spec w hw).2.2.1.continuousAt.continuousWithinAt
  have hv₂_cont : ContinuousOn v₂ (ball y₀ (3 * r₀)) :=
    fun w hw => (hσ_spec w hw).2.2.2.continuousAt.continuousWithinAt
  have hS1_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).1, (hσ_spec w hw).2.2.1⟩)
  have hS2_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.1, (hσ_spec w hw).2.2.2⟩)
  have hA_diff_open : ∀ (σ : ℂ → M) (v : ℂ → ℝ),
      ContinuousOn v (ball y₀ (3 * r₀)) →
      (∀ w ∈ ball y₀ (3 * r₀), Y (σ w) = euclideanGraph v w) →
      IsOpen (A \ (σ '' ball y₀ (3 * r₀))) := by
    intro σ v hv_cont hYσ
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hxw : πY x ∈ ball y₀ (3 * r₀) := hx.1
    have hne_val : Y x 2 ≠ v (πY x) := fun heq => by
      have hYx : Y x = Y (σ (πY x)) := by
        rw [hYσ _ hxw]; ext j; fin_cases j
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq
      exact hx.2 ⟨_, hxw, (embedded.injective hYx).symm⟩
    have hv_at : ContinuousAt (fun m => v (πY m)) x :=
      (hv_cont.continuousAt (isOpen_ball.mem_nhds hxw)).comp (f := πY) hπY_cont.continuousAt
    have hne_nhds : {m : M | Y m 2 ≠ v (πY m)} ∈ 𝓝 x :=
      (hY2_cont.continuousAt.prodMk hv_at).preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds (show (Y x 2, v (πY x)) ∈ (diagonal ℝ)ᶜ from hne_val))
    obtain ⟨O, hO_sub, hO_open, hxO⟩ :=
      _root_.mem_nhds_iff.mp (Filter.inter_mem (hA_open.mem_nhds hx.1) hne_nhds)
    refine ⟨O, fun m hm => ⟨(hO_sub hm).1, ?_⟩, hO_open, hxO⟩
    rintro ⟨w, hwb, rfl⟩
    have hπw : πY (σ w) = w := by
      change spatialGraphProjection 0 1 (Y (σ w)) = w
      rw [hYσ w hwb]; apply Complex.ext <;>
        simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
    have h2w : Y (σ w) 2 = v w := by rw [hYσ w hwb]; rfl
    exact (hO_sub hm).2 (by rw [hπw, h2w])
  have hdisj1 : ∀ m ∈ P, Y m 2 ≠ v₁ (πY m) := by
    intro m hm heq
    have hmA : m ∈ A := hP_sub_A hm
    have hYm : Y m = Y (σ₁ (πY m)) := by
      have h1 := (hσ_spec (πY m) hmA).1
      rw [h1]; ext j; fin_cases j
      · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simpa [euclideanGraph] using heq
    have hm_in : m ∈ σ₁ '' ball y₀ (3 * r₀) := ⟨πY m, hmA, (embedded.injective hYm).symm⟩
    have ha_not : p_a ∉ σ₁ '' ball y₀ (3 * r₀) := by
      rintro ⟨w, hwb, hpa⟩
      have hπw : πY p_a = w := by
        rw [← hpa]; change spatialGraphProjection 0 1 (Y (σ₁ w)) = w
        rw [(hσ_spec w hwb).1]; apply Complex.ext <;>
          simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have h2w : Y p_a 2 = v₁ w := by rw [← hpa, (hσ_spec w hwb).1]; rfl
      change v₁ (πY p_a) < Y p_a 2 at ha_lo
      rw [hπw, h2w] at ha_lo; exact lt_irrefl _ ha_lo
    obtain ⟨x, _, hx1, hx2⟩ := hP_conn _ _ hS1_open
      (hA_diff_open σ₁ v₁ hv₁_cont (fun w hw => (hσ_spec w hw).1))
      (fun x hx => by by_cases h : x ∈ σ₁ '' ball y₀ (3 * r₀); exact Or.inl h; exact Or.inr ⟨hP_sub_A hx, h⟩)
      ⟨m, hm, hm_in⟩ ⟨p_a, ha_P, ⟨hP_sub_A ha_P, ha_not⟩⟩
    exact hx2.2 hx1
  have hdisj2 : ∀ m ∈ P, Y m 2 ≠ v₂ (πY m) := by
    intro m hm heq
    have hmA : m ∈ A := hP_sub_A hm
    have hYm : Y m = Y (σ₂ (πY m)) := by
      have h1 := (hσ_spec (πY m) hmA).2.1
      rw [h1]; ext j; fin_cases j
      · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simpa [euclideanGraph] using heq
    have hm_in : m ∈ σ₂ '' ball y₀ (3 * r₀) := ⟨πY m, hmA, (embedded.injective hYm).symm⟩
    have ha_not : p_a ∉ σ₂ '' ball y₀ (3 * r₀) := by
      rintro ⟨w, hwb, hpa⟩
      have hπw : πY p_a = w := by
        rw [← hpa]; change spatialGraphProjection 0 1 (Y (σ₂ w)) = w
        rw [(hσ_spec w hwb).2.1]; apply Complex.ext <;>
          simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have h2w : Y p_a 2 = v₂ w := by rw [← hpa, (hσ_spec w hwb).2.1]; rfl
      change Y p_a 2 < v₂ (πY p_a) at ha_hi
      rw [hπw, h2w] at ha_hi; exact lt_irrefl _ ha_hi
    obtain ⟨x, _, hx1, hx2⟩ := hP_conn _ _ hS2_open
      (hA_diff_open σ₂ v₂ hv₂_cont (fun w hw => (hσ_spec w hw).2.1))
      (fun x hx => by by_cases h : x ∈ σ₂ '' ball y₀ (3 * r₀); exact Or.inl h; exact Or.inr ⟨hP_sub_A hx, h⟩)
      ⟨m, hm, hm_in⟩ ⟨p_a, ha_P, ⟨hP_sub_A ha_P, ha_not⟩⟩
    exact hx2.2 hx1
  have hcont1 : ContinuousOn (fun m => Y m 2 - v₁ (πY m)) P := fun m hm =>
    (hY2_cont.continuousAt.sub
      ((hv₁_cont.continuousAt (isOpen_ball.mem_nhds (hP_sub_A hm))).comp (f := πY) hπY_cont.continuousAt)).continuousWithinAt
  have hcont2 : ContinuousOn (fun m => v₂ (πY m) - Y m 2) P := fun m hm =>
    (((hv₂_cont.continuousAt (isOpen_ball.mem_nhds (hP_sub_A hm))).comp (f := πY) hπY_cont.continuousAt).sub
      hY2_cont.continuousAt).continuousWithinAt
  constructor
  · by_contra hle; push Not at hle
    change Y p_b 2 ≤ v₁ (πY p_b) at hle
    change v₁ (πY p_a) < Y p_a 2 at ha_lo
    have h0 : (0 : ℝ) ∈ (fun m => Y m 2 - v₁ (πY m)) '' P :=
      (hP_conn.image _ hcont1).Icc_subset (mem_image_of_mem _ hb_P) (mem_image_of_mem _ ha_P)
        ⟨by linarith only [hle], by linarith only [ha_lo]⟩
    obtain ⟨m, hmP, hm0⟩ := h0
    exact hdisj1 m hmP (by linarith only [hm0])
  · by_contra hle; push Not at hle
    change v₂ (πY p_b) ≤ Y p_b 2 at hle
    change Y p_a 2 < v₂ (πY p_a) at ha_hi
    have h0 : (0 : ℝ) ∈ (fun m => v₂ (πY m) - Y m 2) '' P :=
      (hP_conn.image _ hcont2).Icc_subset (mem_image_of_mem _ hb_P) (mem_image_of_mem _ ha_P)
        ⟨by linarith only [hle], by linarith only [ha_hi]⟩
    obtain ⟨m, hmP, hm0⟩ := h0
    exact hdisj2 m hmP (by linarith only [hm0])

/-- Any `JoinedIn` path inside `{m : M | π (Y m) ∈ ball y₀ (3 * r₀)}` starting strictly between
two smooth embedded graphs `v₁ < v₂` ends strictly between `v₁` and `v₂`. -/
theorem cm1_slab_between_of_joined
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {r₀ : ℝ} {y₀ : ℂ} {σ₁ σ₂ : ℂ → M} {v₁ v₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      Y (σ₁ w) = euclideanGraph v₁ w ∧ Y (σ₂ w) = euclideanGraph v₂ w ∧
      ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w)
    {p_a p_b : M}
    (hjoin : JoinedIn {m : M | spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀)} p_a p_b)
    (ha_lo : v₁ (spatialGraphProjection 0 1 (Y p_a)) < Y p_a 2)
    (ha_hi : Y p_a 2 < v₂ (spatialGraphProjection 0 1 (Y p_a))) :
    v₁ (spatialGraphProjection 0 1 (Y p_b)) < Y p_b 2 ∧
    Y p_b 2 < v₂ (spatialGraphProjection 0 1 (Y p_b)) := by
  obtain ⟨γ, hγ_mem⟩ := hjoin
  have hconn : IsPreconnected (range γ) := by
    rw [← image_univ]; exact isPreconnected_univ.image γ γ.continuous.continuousOn
  exact cm1_slab_between_of_preconnected embedded regular hσ₁_cont hσ₂_cont hσ_spec hconn
    (by rintro _ ⟨t, rfl⟩; exact hγ_mem t) ⟨0, γ.source⟩ ⟨1, γ.target⟩ ha_lo ha_hi

/-! ## 2. Proper radial-lift injectivity on the thin-slab cylinder component -/

private lemma cm1_slab_lift_eqOn {N E Z : Type*} [TopologicalSpace N] [T2Space N]
    [TopologicalSpace E] {proj : N → Z} {S : Set E} (connected : IsPreconnected S)
    {φ₁ φ₂ : E → N} (continuous₁ : ContinuousOn φ₁ S) (continuous₂ : ContinuousOn φ₂ S)
    (same : ∀ u ∈ S, proj (φ₁ u) = proj (φ₂ u))
    (injective : ∀ u ∈ S, LocallyInjectiveAt proj (φ₁ u)) {u₀ : E} (h₀ : u₀ ∈ S)
    (agree : φ₁ u₀ = φ₂ u₀) : EqOn φ₁ φ₂ S := by
  have instPre : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp connected
  let f₁ : S → N := fun u => φ₁ u
  let f₂ : S → N := fun u => φ₂ u
  have c₁ : Continuous f₁ := continuousOn_iff_continuous_domRestrict.mp continuous₁
  have c₂ : Continuous f₂ := continuousOn_iff_continuous_domRestrict.mp continuous₂
  let T : Set S := {u | f₁ u = f₂ u}
  have closed : IsClosed T := isClosed_eq c₁ c₂
  have opened : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨O, hO, inj⟩ := injective u u.2
    have near₁ : ∀ᶠ w in 𝓝 u, f₁ w ∈ O := c₁.continuousAt.eventually_mem hO
    have hO' : O ∈ 𝓝 (f₂ u) := by
      have equal : f₁ u = f₂ u := hu
      rw [← equal]; exact hO
    have near₂ : ∀ᶠ w in 𝓝 u, f₂ w ∈ O := c₂.continuousAt.eventually_mem hO'
    filter_upwards [near₁, near₂] with w h₁ h₂
    exact inj h₁ h₂ (same w w.2)
  have whole : T = univ := IsClopen.eq_univ ⟨closed, opened⟩ ⟨⟨u₀, h₀⟩, agree⟩
  intro u hu
  have member : (⟨u, hu⟩ : S) ∈ T := by rw [whole]; trivial
  exact member

/-- **Thin-slab non-verticality implies `K ⊆ K_cyl` and `InjOn (π ∘ Y) K_cyl`** (without
requiring `σ₁, σ₂ ∈ U`, using only `|Y p 2| ≤ β_s * r₀` on `U` with `β_s ≤ 1 / 2`). -/
theorem cm1_slab_nonvertical_implies_inj
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set M} (hU_open : IsOpen U) (hU_comp : IsCompact (closure U))
    {d₁ β_s r₀ : ℝ} (hd₁ : 8 ≤ d₁) (hβ_le : β_s ≤ 1 / 2) (hr₀ : 0 < r₀)
    {y₀ : ℂ} (hy₀ : ‖y₀‖ = 5 * r₀)
    (hU_fr : ∀ p ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y p)) 0)
    (hU_slab : ∀ p ∈ U, |Y p 2| ≤ β_s * r₀)
    {σ₁ σ₂ : ℂ → M} {v₁ v₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      Y (σ₁ w) = euclideanGraph v₁ w ∧ Y (σ₂ w) = euclideanGraph v₂ w ∧
      v₁ w < v₂ w ∧ ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w)
    {q : M} (hqU : q ∈ U)
    (hq_ball : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀)
    (hq_lo : v₁ (spatialGraphProjection 0 1 (Y q)) < Y q 2)
    (hq_hi : Y q 2 < v₂ (spatialGraphProjection 0 1 (Y q)))
    (hnonvert :
      let S_cyl : Set M := {p ∈ U | ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
        v₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧
        Y p 2 < v₂ (spatialGraphProjection 0 1 (Y p))}
      ∀ p ∈ connectedComponentIn S_cyl q, Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    let S_cyl : Set M := {p ∈ U | ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
      v₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧
      Y p 2 < v₂ (spatialGraphProjection 0 1 (Y p))}
    connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
      ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q ⊆ connectedComponentIn S_cyl q ∧
    InjOn (spatialGraphProjection 0 1 ∘ Y) (connectedComponentIn S_cyl q) := by
  classical
  intro S_cyl
  have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have instFC : FirstCountableTopology M := embedded.isEmbedding.firstCountableTopology
  let πY : M → ℂ := spatialGraphProjection 0 1 ∘ Y
  let c₀ : 𝔼 := coordinateToEuclidean ![y₀.re, y₀.im, 0]
  have hπY_cont : Continuous πY := (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hY2_cont : Continuous (fun p : M => Y p 2) := (continuous_apply 2).comp embedded.continuous
  have hv₁_cont : ContinuousOn v₁ (ball y₀ (3 * r₀)) :=
    fun z hz => (hσ_spec z hz).2.2.2.1.continuousAt.continuousWithinAt
  have hv₂_cont : ContinuousOn v₂ (ball y₀ (3 * r₀)) :=
    fun z hz => (hσ_spec z hz).2.2.2.2.continuousAt.continuousWithinAt
  have hS1_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).1, (hσ_spec w hw).2.2.2.1⟩)
  have hS2_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.1, (hσ_spec w hw).2.2.2.2⟩)
  -- 1. Openness of `S_cyl`
  have hScyl_open : IsOpen S_cyl := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    have hp_rad : πY p ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
      simpa [πY, mem_ball, dist_eq_norm] using hp.2.1
    have hp_rad3 : πY p ∈ ball y₀ (3 * r₀) := ball_subset_ball (by linarith only [hr₀]) hp_rad
    have hv1_at : ContinuousAt (fun m => v₁ (πY m)) p :=
      (hv₁_cont.continuousAt (isOpen_ball.mem_nhds hp_rad3)).comp hπY_cont.continuousAt
    have hv2_at : ContinuousAt (fun m => v₂ (πY m)) p :=
      (hv₂_cont.continuousAt (isOpen_ball.mem_nhds hp_rad3)).comp hπY_cont.continuousAt
    have hO1 : {m : M | v₁ (πY m) < Y m 2} ∈ 𝓝 p :=
      (hv1_at.prodMk hY2_cont.continuousAt).preimage_mem_nhds
        ((isOpen_lt continuous_fst continuous_snd).mem_nhds (show (v₁ (πY p), Y p 2) ∈ _ from hp.2.2.1))
    have hO2 : {m : M | Y m 2 < v₂ (πY m)} ∈ 𝓝 p :=
      (hY2_cont.continuousAt.prodMk hv2_at).preimage_mem_nhds
        ((isOpen_lt continuous_fst continuous_snd).mem_nhds (show (Y p 2, v₂ (πY p)) ∈ _ from hp.2.2.2))
    have hnhds : S_cyl ∈ 𝓝 p :=
      Filter.mem_of_superset
        (Filter.inter_mem (Filter.inter_mem (hU_open.mem_nhds hp.1)
          (hπY_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp_rad)))
          (Filter.inter_mem hO1 hO2))
        (fun m hm => ⟨hm.1.1, by simpa [πY, mem_ball, dist_eq_norm] using hm.1.2, hm.2.1, hm.2.2⟩)
    exact _root_.mem_nhds_iff.mp hnhds
  -- 2. `K ⊆ K_cyl` via `cm1_slab_between_of_joined`
  let B_set : Set M := U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀
  let K : Set M := connectedComponentIn B_set q
  let K_cyl : Set M := connectedComponentIn S_cyl q
  have hB_open : IsOpen B_set :=
    hU_open.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous))
  have hq_in_B : q ∈ B_set := ⟨hqU, by simpa [c₀, mem_ball] using hq_ball⟩
  have hproj_lt : ∀ p : M, dist (coordinateToEuclidean (Y p)) c₀ < r₀ → ‖πY p - y₀‖ < r₀ := fun p hp => by
    have hle : ‖πY p - y₀‖ ≤ dist (coordinateToEuclidean (Y p)) c₀ := by
      have h1 := horizontal_complex_projection_norm_le (Y p - ![y₀.re, y₀.im, 0])
      have heq : spatialGraphProjection 0 1 (Y p - ![y₀.re, y₀.im, 0]) = πY p - y₀ := by
        rw [map_sub]; rfl
      rw [heq, map_sub] at h1
      simpa [c₀, dist_eq_norm] using h1
    exact lt_of_le_of_lt hle hp
  have hK_sub_Scyl : K ⊆ S_cyl := by
    intro p hpK
    have hpB : p ∈ B_set := connectedComponentIn_subset B_set q hpK
    have hp_rad : ‖πY p - y₀‖ < r₀ := hproj_lt p (mem_ball.mp hpB.2)
    have hK_sub_A : K ⊆ {m : M | spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀)} := fun m hm => by
      have hmB := connectedComponentIn_subset B_set q hm
      show spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀)
      rw [mem_ball, dist_eq_norm]; exact (hproj_lt m (mem_ball.mp hmB.2)).trans (by linarith only [hr₀])
    obtain ⟨hlo, hhi⟩ := cm1_slab_between_of_preconnected embedded regular hσ₁_cont hσ₂_cont
      (fun w hw => let h := hσ_spec w hw; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      isPreconnected_connectedComponentIn hK_sub_A (mem_connectedComponentIn hq_in_B) hpK hq_lo hq_hi
    exact ⟨hpB.1, hp_rad.trans (by linarith only [hr₀]), hlo, hhi⟩
  have hK_sub_Kcyl : K ⊆ K_cyl :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq_in_B) hK_sub_Scyl
  have hKcyl_open : IsOpen K_cyl := hScyl_open.connectedComponentIn
  have hKcyl_conn : IsPreconnected K_cyl := isPreconnected_connectedComponentIn
  have hq_in_Kcyl : q ∈ K_cyl := hK_sub_Kcyl (mem_connectedComponentIn hq_in_B)
  -- 3. Properness of `πY` on `K_cyl` over compact subsets of `ball y₀ ((3 / 2) * r₀)`
  have hproper : ∀ C : Set ℂ, IsCompact C → C ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) →
      IsCompact (K_cyl ∩ πY ⁻¹' C) := by
    intro C hC_comp hC_sub
    have hsub_clU : K_cyl ∩ πY ⁻¹' C ⊆ closure U :=
      fun p hp => subset_closure (connectedComponentIn_subset S_cyl q hp.1).1
    refine hU_comp.of_isClosed_subset ?_ hsub_clU
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hseq hlim
    have hp_clU : p ∈ closure U :=
      isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hsub_clU (hseq n))
    have hπ_lim : Tendsto (fun n => πY (seq n)) atTop (𝓝 (πY p)) := (hπY_cont.tendsto p).comp hlim
    have hp_C : πY p ∈ C :=
      hC_comp.isClosed.mem_of_tendsto hπ_lim (Filter.Eventually.of_forall fun n => (hseq n).2)
    have hp_rad : ‖πY p - y₀‖ < (3 / 2 : ℝ) * r₀ := by simpa [mem_ball, dist_eq_norm] using hC_sub hp_C
    have hp_rad3 : πY p ∈ ball y₀ (3 * r₀) := by rw [mem_ball, dist_eq_norm]; linarith only [hp_rad, hr₀]
    have hp_ht : |Y p 2| ≤ β_s * r₀ := by
      have h2_lim : Tendsto (fun n => |Y (seq n) 2|) atTop (𝓝 |Y p 2|) :=
        (continuous_abs.comp hY2_cont |>.tendsto p).comp hlim
      exact le_of_tendsto h2_lim (Filter.Eventually.of_forall fun n =>
        hU_slab _ (connectedComponentIn_subset S_cyl q (hseq n).1).1)
    have hpU : p ∈ U := by
      by_contra hp_notU
      have hp_fr : p ∈ frontier U := ⟨hp_clU, by rw [hU_open.interior_eq]; exact hp_notU⟩
      have hfar := hU_fr p hp_fr
      have hnorm := physical_norm_le_radius_add_height (Y p)
      have hrad0 : catenoidSpatialRadius (Y p) = ‖πY p‖ := rfl
      have hπ_le : ‖πY p‖ < (13 / 2 : ℝ) * r₀ := by
        have htri := norm_add_le (πY p - y₀) y₀; simp only [sub_add_cancel] at htri
        rw [hy₀] at htri; linarith only [htri, hp_rad]
      have hdist0 : dist (coordinateToEuclidean (Y p)) 0 < 8 * r₀ := by
        rw [dist_zero_right]; rw [hrad0] at hnorm
        have hβr : β_s * r₀ ≤ (1 / 2 : ℝ) * r₀ := by nlinarith only [hβ_le, hr₀]
        linarith only [hnorm, hπ_le, hp_ht, hβr, hr₀]
      have hd1r : 8 * r₀ ≤ d₁ * r₀ := mul_le_mul_of_nonneg_right hd₁ hr₀.le
      linarith only [hfar, hdist0, hd1r]
    have hv1_at : ContinuousAt (fun m => v₁ (πY m)) p :=
      (hv₁_cont.continuousAt (isOpen_ball.mem_nhds hp_rad3)).comp hπY_cont.continuousAt
    have hv2_at : ContinuousAt (fun m => v₂ (πY m)) p :=
      (hv₂_cont.continuousAt (isOpen_ball.mem_nhds hp_rad3)).comp hπY_cont.continuousAt
    have hp_ge1 : v₁ (πY p) ≤ Y p 2 :=
      le_of_tendsto_of_tendsto (hv1_at.tendsto.comp hlim) ((hY2_cont.tendsto p).comp hlim)
        (Filter.Eventually.of_forall fun n => (connectedComponentIn_subset S_cyl q (hseq n).1).2.2.1.le)
    have hp_le2 : Y p 2 ≤ v₂ (πY p) :=
      le_of_tendsto_of_tendsto ((hY2_cont.tendsto p).comp hlim) (hv2_at.tendsto.comp hlim)
        (Filter.Eventually.of_forall fun n => (connectedComponentIn_subset S_cyl q (hseq n).1).2.2.2.le)
    have hp_gt1 : v₁ (πY p) < Y p 2 := by
      refine lt_of_le_of_ne hp_ge1 fun heq => ?_
      have hYp : Y p = Y (σ₁ (πY p)) := by
        rw [(hσ_spec _ hp_rad3).1]; ext j; fin_cases j
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq.symm
      have hp_mem1 : p ∈ σ₁ '' ball y₀ (3 * r₀) := ⟨πY p, hp_rad3, (embedded.injective hYp).symm⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (hS1_open.mem_nhds hp_mem1))
      obtain ⟨w, hwb, hseqN⟩ := hN N le_rfl
      have hlo := (connectedComponentIn_subset S_cyl q (hseq N).1).2.2.1
      have hπN : πY (seq N) = w := by
        rw [← hseqN]; change spatialGraphProjection 0 1 (Y (σ₁ w)) = w
        rw [(hσ_spec w hwb).1]; apply Complex.ext <;>
          simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have h2N : Y (seq N) 2 = v₁ w := by rw [← hseqN, (hσ_spec w hwb).1]; rfl
      change v₁ (πY (seq N)) < Y (seq N) 2 at hlo
      rw [hπN, h2N] at hlo; exact lt_irrefl _ hlo
    have hp_lt2 : Y p 2 < v₂ (πY p) := by
      refine lt_of_le_of_ne hp_le2 fun heq => ?_
      have hYp : Y p = Y (σ₂ (πY p)) := by
        rw [(hσ_spec _ hp_rad3).2.1]; ext j; fin_cases j
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq
      have hp_mem2 : p ∈ σ₂ '' ball y₀ (3 * r₀) := ⟨πY p, hp_rad3, (embedded.injective hYp).symm⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (hS2_open.mem_nhds hp_mem2))
      obtain ⟨w, hwb, hseqN⟩ := hN N le_rfl
      have hhi := (connectedComponentIn_subset S_cyl q (hseq N).1).2.2.2
      have hπN : πY (seq N) = w := by
        rw [← hseqN]; change spatialGraphProjection 0 1 (Y (σ₂ w)) = w
        rw [(hσ_spec w hwb).2.1]; apply Complex.ext <;>
          simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have h2N : Y (seq N) 2 = v₂ w := by rw [← hseqN, (hσ_spec w hwb).2.1]; rfl
      change Y (seq N) 2 < v₂ (πY (seq N)) at hhi
      rw [hπN, h2N] at hhi; exact lt_irrefl _ hhi
    have hpS : p ∈ S_cyl := ⟨hpU, hp_rad, hp_gt1, hp_lt2⟩
    have hpK : p ∈ K_cyl := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hlim ((hScyl_open.connectedComponentIn (x := p)).mem_nhds (mem_connectedComponentIn hpS)))
      have h1 : connectedComponentIn S_cyl p = connectedComponentIn S_cyl (seq N) :=
        connectedComponentIn_eq (hN N le_rfl)
      have h2 : K_cyl = connectedComponentIn S_cyl (seq N) := connectedComponentIn_eq (hseq N).1
      rw [← h1.trans h2.symm]; exact mem_connectedComponentIn hpS
    exact ⟨hpK, hp_C⟩
  -- 4. Local horizontal inverse at every `p ∈ K_cyl` and radial lifting over `ball y₀ ((3 / 2) * r₀)`
  have hloc_inv : ∀ p ∈ K_cyl, ∃ r > 0, ∃ τ : ℂ → M,
      ContinuousOn τ (ball (πY p) r) ∧ τ (πY p) = p ∧
      (∀ w ∈ ball (πY p) r, τ w ∈ K_cyl ∧ πY (τ w) = w) ∧
      LocallyInjectiveAt πY p := fun p hp =>
    cm1_thmIII24_local_horiz_inv regular (hnonvert p hp) hKcyl_open hp
  let w₀ : ℂ := πY q
  have hw₀_B : w₀ ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
    simpa [w₀, πY, mem_ball, dist_eq_norm] using (connectedComponentIn_subset S_cyl q hq_in_Kcyl).2.1
  let α : ℂ → ℝ → ℂ := fun w t => ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w
  have hα_cont : ∀ w : ℂ, Continuous (α w) := fun w =>
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hα_mem : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀), ∀ t ∈ Icc (0 : ℝ) 1, α w t ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
    intro w hw t ht
    have hseg : α w t = (1 - t) • w₀ + t • w := by simp [α, Complex.real_smul]
    rw [hseg]
    exact (convex_ball y₀ ((3 / 2 : ℝ) * r₀)) hw₀_B hw (by linarith only [ht.2]) ht.1 (by ring)
  have hlift_uniq : ∀ (w : ℂ) {t : ℝ} (ht : 0 ≤ t) {φ₁ φ₂ : ℝ → M},
      ContinuousOn φ₁ (Icc 0 t) → ContinuousOn φ₂ (Icc 0 t) →
      φ₁ 0 = q → φ₂ 0 = q →
      (∀ s ∈ Icc 0 t, φ₁ s ∈ K_cyl ∧ πY (φ₁ s) = α w s) →
      (∀ s ∈ Icc 0 t, φ₂ s ∈ K_cyl ∧ πY (φ₂ s) = α w s) →
      EqOn φ₁ φ₂ (Icc 0 t) := fun w t ht φ₁ φ₂ hc1 hc2 h01 h02 hm1 hm2 =>
    cm1_slab_lift_eqOn (convex_Icc 0 t).isPreconnected hc1 hc2
      (fun s hs => by rw [(hm1 s hs).2, (hm2 s hs).2])
      (fun s hs => (hloc_inv (φ₁ s) (hm1 s hs).1).choose_spec.2.choose_spec.2.2.2)
      (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Icc 0 t) (h01.trans h02.symm)
  have hlift_exists : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀),
      ∃ φ : ℝ → M, ContinuousOn φ (Icc 0 1) ∧ φ 0 = q ∧
        ∀ s ∈ Icc 0 1, φ s ∈ K_cyl ∧ πY (φ s) = α w s := by
    intro w hw
    let GoodT : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ φ : ℝ → M, ContinuousOn φ (Icc 0 t) ∧ φ 0 = q ∧
      ∀ s ∈ Icc 0 t, φ s ∈ K_cyl ∧ πY (φ s) = α w s}
    have h0_good : (0 : ℝ) ∈ GoodT := ⟨⟨le_rfl, zero_le_one⟩, fun _ => q, continuousOn_const, rfl,
      fun s hs => by
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        rw [hs0]; exact ⟨hq_in_Kcyl, by simp [α, w₀]⟩⟩
    have hbdd : BddAbove GoodT := ⟨1, fun _ ht => ht.1.2⟩
    set t_sup := sSup GoodT
    have ht_sup_mem : t_sup ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0_good, csSup_le ⟨0, h0_good⟩ fun _ ht => ht.1.2⟩
    have ht_sup_good : t_sup ∈ GoodT := by
      by_cases h0eq : t_sup = 0
      · rwa [h0eq]
      have ht_pos : 0 < t_sup := lt_of_le_of_ne ht_sup_mem.1 (Ne.symm h0eq)
      have hex_above : ∀ s ∈ Ico (0 : ℝ) t_sup, ∃ t ∈ GoodT, s < t := fun s hs =>
        exists_lt_of_lt_csSup ⟨0, h0_good⟩ hs.2
      let ψ : ℝ → M := fun s =>
        if hs : s ∈ Ico (0 : ℝ) t_sup then (hex_above s hs).choose_spec.1.2.choose s else q
      have hψ_agrees : ∀ t ∈ GoodT, ∀ φ : ℝ → M,
          ContinuousOn φ (Icc 0 t) → φ 0 = q → (∀ s ∈ Icc 0 t, φ s ∈ K_cyl ∧ πY (φ s) = α w s) →
          ∀ s ∈ Icc 0 t, s < t_sup → ψ s = φ s := by
        intro t htG φ hφc hφ0 hφm s hs hlt
        have hsIco : s ∈ Ico (0 : ℝ) t_sup := ⟨hs.1, hlt⟩
        have hψ_val : ψ s = (hex_above s hsIco).choose_spec.1.2.choose s := by
          dsimp only [ψ]; simp only [hsIco, ↓reduceDIte]
        rw [hψ_val]
        set t' := (hex_above s hsIco).choose
        have ht'G := (hex_above s hsIco).choose_spec.1
        have hst' := (hex_above s hsIco).choose_spec.2
        set φ' := ht'G.2.choose
        have hφ' := ht'G.2.choose_spec
        set m_t := min t t'
        have hmt0 : 0 ≤ m_t := le_min htG.1.1 ht'G.1.1
        exact hlift_uniq w hmt0 (hφ'.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
          (hφc.mono (Icc_subset_Icc_right (min_le_left _ _))) hφ'.2.1 hφ0
          (fun u hu => hφ'.2.2 u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
          (fun u hu => hφm u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩) ⟨hs.1, le_min hs.2 hst'.le⟩
      have hψ_props : ∀ s ∈ Ico (0 : ℝ) t_sup, ψ s ∈ K_cyl ∧ πY (ψ s) = α w s := fun s hs => by
        have hψ_val : ψ s = (hex_above s hs).choose_spec.1.2.choose s := by
          dsimp only [ψ]; simp only [hs, ↓reduceDIte]
        rw [hψ_val]
        exact (hex_above s hs).choose_spec.1.2.choose_spec.2.2 s ⟨hs.1, (hex_above s hs).choose_spec.2.le⟩
      have hψ_cont : ContinuousOn ψ (Ico 0 t_sup) := fun s hs => by
        obtain ⟨t, htG, hst⟩ := hex_above s hs
        obtain ⟨φ, hφc, hφ0, hφm⟩ := htG.2
        have hlt_min : s < min t t_sup := lt_min hst hs.2
        have hmem_nhds : Ico 0 t_sup ∩ Iio (min t t_sup) ∈ 𝓝[Ico 0 t_sup] s :=
          inter_mem_nhdsWithin _ (Iio_mem_nhds hlt_min)
        have heq_ev : ψ =ᶠ[𝓝[Ico 0 t_sup] s] φ :=
          Filter.eventually_of_mem hmem_nhds fun u hu =>
            hψ_agrees t htG φ hφc hφ0 hφm u ⟨hu.1.1, (lt_of_lt_of_le hu.2 (min_le_left _ _)).le⟩ hu.1.2
        have hφ_c : ContinuousWithinAt φ (Ico 0 t_sup) s :=
          (hφc s ⟨hs.1, hst.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset hmem_nhds fun u hu =>
            ⟨hu.1.1, (lt_of_lt_of_le hu.2 (min_le_left _ _)).le⟩)
        exact hφ_c.congr_of_eventuallyEq heq_ev (hψ_agrees t htG φ hφc hφ0 hφm s ⟨hs.1, hst.le⟩ hs.2)
      let s_seq : ℕ → ℝ := fun n => t_sup * (1 - 1 / ((n : ℝ) + 2))
      have hs_in : ∀ n, s_seq n ∈ Ico (0 : ℝ) t_sup := fun n => by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
        have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hn]
        dsimp only [s_seq]; exact ⟨by nlinarith only [ht_pos, hdiv_le], by nlinarith only [ht_pos, hdiv_pos]⟩
      have hs_lim : Tendsto s_seq atTop (𝓝 t_sup) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s_seq] using (tendsto_const_nhds (x := t_sup)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      have hC_comp : IsCompact (α w '' Icc 0 1) := isCompact_Icc.image (hα_cont w)
      have hC_sub : α w '' Icc 0 1 ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) := by
        rintro _ ⟨s, hs, rfl⟩; exact hα_mem w hw s hs
      obtain ⟨p_end, hp_end_mem, φ_sub, hφ_mono, hφ_lim⟩ :=
        (hproper _ hC_comp hC_sub).tendsto_subseq fun n => ⟨(hψ_props (s_seq n) (hs_in n)).1,
          ⟨s_seq n, ⟨(hs_in n).1, (hs_in n).2.le.trans ht_sup_mem.2⟩, (hψ_props (s_seq n) (hs_in n)).2.symm⟩⟩
      have hπ_end : πY p_end = α w t_sup := by
        have h1 : Tendsto (fun n => πY (ψ (s_seq (φ_sub n)))) atTop (𝓝 (πY p_end)) :=
          (hπY_cont.tendsto p_end).comp hφ_lim
        have h2 : Tendsto (fun n => α w (s_seq (φ_sub n))) atTop (𝓝 (α w t_sup)) :=
          ((hα_cont w).tendsto t_sup).comp (hs_lim.comp hφ_mono.tendsto_atTop)
        have heq : (fun n => πY (ψ (s_seq (φ_sub n)))) = fun n => α w (s_seq (φ_sub n)) :=
          funext fun n => (hψ_props _ (hs_in _)).2
        rw [heq] at h1; exact tendsto_nhds_unique h1 h2
      obtain ⟨r_e, hr_e_pos, τ_e, hτ_cont, hτ_p, hτ_mem, hloc_e⟩ := hloc_inv p_end hp_end_mem.1
      obtain ⟨O_e, hOe_nhds, hOe_inj⟩ := hloc_e
      have hτ_at : ContinuousAt (fun s => τ_e (α w s)) t_sup :=
        (hτ_cont.continuousAt (isOpen_ball.mem_nhds (by rw [hπ_end]; exact mem_ball_self hr_e_pos))).comp
          (hα_cont w).continuousAt
      have hτ_val : τ_e (α w t_sup) = p_end := by rw [← hπ_end, hτ_p]
      have hnear_nhds : {s : ℝ | α w s ∈ ball (πY p_end) r_e ∧ τ_e (α w s) ∈ O_e} ∈ 𝓝 t_sup :=
        Filter.inter_mem
          ((hα_cont w).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hπ_end]; exact mem_ball_self hr_e_pos)))
          (hτ_at.preimage_mem_nhds (hτ_val.symm ▸ hOe_nhds))
      obtain ⟨δ_e, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnear_nhds
      obtain ⟨n₀, hn₀_ball, hn₀_O⟩ :=
        (((hs_lim.comp hφ_mono.tendsto_atTop).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).and
          (hφ_lim.eventually hOe_nhds)).exists
      set s₀ := s_seq (φ_sub n₀)
      have hs₀_lt : s₀ < t_sup := (hs_in (φ_sub n₀)).2
      have hs₀_ge : 0 ≤ s₀ := (hs_in (φ_sub n₀)).1
      have hψs₀_O : ψ s₀ ∈ O_e := hn₀_O
      have hψ_s₀_eq : ψ s₀ = τ_e (α w s₀) :=
        hOe_inj hψs₀_O (hδ_sub hn₀_ball).2
          (by rw [(hψ_props s₀ (hs_in _)).2]; exact (hτ_mem _ (hδ_sub hn₀_ball).1).2.symm)
      have hIco_sub : Icc s₀ t_sup ⊆ ball t_sup δ_e := fun s hs => by
        rw [mem_ball, Real.dist_eq]
        have h1 : |s₀ - t_sup| < δ_e := by simpa [mem_ball, Real.dist_eq] using hn₀_ball
        rw [abs_of_neg (by linarith only [hs₀_lt])] at h1
        rw [abs_of_nonpos (by linarith only [hs.2])]; linarith only [h1, hs.1]
      have hψ_eq_τ : EqOn ψ (fun s => τ_e (α w s)) (Ico s₀ t_sup) :=
        cm1_slab_lift_eqOn (convex_Ico s₀ t_sup).isPreconnected
          (hψ_cont.mono (Ico_subset_Ico_left hs₀_ge))
          (hτ_cont.comp (hα_cont w).continuousOn fun s hs => (hδ_sub (hIco_sub ⟨hs.1, hs.2.le⟩)).1)
          (fun s hs => by rw [(hψ_props s ⟨hs₀_ge.trans hs.1, hs.2⟩).2, (hτ_mem _ (hδ_sub (hIco_sub ⟨hs.1, hs.2.le⟩)).1).2])
          (fun s hs => (hloc_inv (ψ s) (hψ_props s ⟨hs₀_ge.trans hs.1, hs.2⟩).1).choose_spec.2.choose_spec.2.2.2)
          (⟨le_rfl, hs₀_lt⟩ : s₀ ∈ Ico s₀ t_sup) hψ_s₀_eq
      let φ_end : ℝ → M := fun s => if s < t_sup then ψ s else p_end
      have hφ_end_cont : ContinuousOn φ_end (Icc 0 t_sup) := by
        intro s hs
        by_cases hlt : s < t_sup
        · have hev : φ_end =ᶠ[𝓝[Icc 0 t_sup] s] ψ :=
            Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun u hu => by
              dsimp only [φ_end]; simp only [show u < t_sup from hu.2, ↓reduceIte]
          exact ((hψ_cont s ⟨hs.1, hlt⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun u hu => ⟨hu.1.1, hu.2⟩)).congr_of_eventuallyEq
            hev (by dsimp only [φ_end]; simp only [hlt, ↓reduceIte])
        · have hseq_eq : s = t_sup := le_antisymm hs.2 (not_lt.mp hlt)
          subst hseq_eq
          have hev : φ_end =ᶠ[𝓝[Icc 0 t_sup] t_sup] fun u => τ_e (α w u) :=
            Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hs₀_lt)) fun u hu => by
              by_cases hu_lt : u < t_sup
              · dsimp only [φ_end]; simp only [hu_lt, ↓reduceIte]
                exact hψ_eq_τ ⟨(show s₀ < u from hu.2).le, hu_lt⟩
              · have hu_eq : u = t_sup := le_antisymm hu.1.2 (not_lt.mp hu_lt)
                dsimp only [φ_end]; simp only [hu_lt, ↓reduceIte]; rw [hu_eq, hτ_val]
          exact hτ_at.continuousWithinAt.congr_of_eventuallyEq hev
            (by dsimp only [φ_end]; simp only [lt_irrefl, ↓reduceIte]; exact hτ_val.symm)
      refine ⟨ht_sup_mem, φ_end, hφ_end_cont, ?_, fun s hs => ?_⟩
      · dsimp only [φ_end]; simp only [ht_pos, ↓reduceIte]
        have h0_mem : (0 : ℝ) ∈ Ico 0 t_sup := ⟨le_rfl, ht_pos⟩
        dsimp only [ψ]; simp only [h0_mem, ↓reduceDIte]
        exact (hex_above 0 h0_mem).choose_spec.1.2.choose_spec.2.1
      · by_cases hlt : s < t_sup
        · dsimp only [φ_end]; simp only [hlt, ↓reduceIte]; exact hψ_props s ⟨hs.1, hlt⟩
        · have hseq : s = t_sup := le_antisymm hs.2 (not_lt.mp hlt)
          dsimp only [φ_end]; simp only [hlt, ↓reduceIte]; rw [hseq]; exact ⟨hp_end_mem.1, hπ_end⟩
    -- Prove `t_sup = 1`
    have ht_sup_one : t_sup = 1 := by
      by_contra hne
      have ht_lt1 : t_sup < 1 := lt_of_le_of_ne ht_sup_mem.2 hne
      obtain ⟨φ, hφc, hφ0, hφm⟩ := ht_sup_good.2
      have ht_in : t_sup ∈ Icc 0 t_sup := ⟨ht_sup_mem.1, le_rfl⟩
      obtain ⟨r_e, hr_e_pos, τ_e, hτ_cont, hτ_p, hτ_mem, _⟩ := hloc_inv (φ t_sup) (hφm t_sup ht_in).1
      have hα_at : ContinuousAt (α w) t_sup := (hα_cont w).continuousAt
      obtain ⟨δ_e, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        (hα_at.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [← (hφm t_sup ht_in).2]; exact mem_ball_self hr_e_pos)))
      set t_new := min 1 (t_sup + δ_e / 2)
      have ht_lt_new : t_sup < t_new := lt_min ht_lt1 (by linarith only [hδ_pos])
      have hnew_mem : t_new ∈ Icc (0 : ℝ) 1 := ⟨ht_sup_mem.1.trans ht_lt_new.le, min_le_left _ _⟩
      let φ_new : ℝ → M := fun s => if s ≤ t_sup then φ s else τ_e (α w s)
      have hτ_at_sup : τ_e (α w t_sup) = φ t_sup := by rw [← (hφm t_sup ht_in).2, hτ_p]
      have hseg_in : ∀ s ∈ Icc t_sup t_new, α w s ∈ ball (πY (φ t_sup)) r_e := fun s hs =>
        hδ_sub (by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith only [hs.1])]
          have h1 : t_new ≤ t_sup + δ_e / 2 := min_le_right _ _
          linarith only [hs.2, h1, hδ_pos])
      have hφ_new_cont : ContinuousOn φ_new (Icc 0 t_new) := by
        intro s hs
        by_cases hlt : s < t_sup
        · have hev : φ_new =ᶠ[𝓝[Icc 0 t_new] s] φ :=
            Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun u hu => by
              dsimp only [φ_new]; simp only [(show u < t_sup from hu.2).le, ↓reduceIte]
          exact ((hφc s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun u hu => ⟨hu.1.1, hu.2.le⟩)).congr_of_eventuallyEq
            hev (by dsimp only [φ_new]; simp only [hlt.le, ↓reduceIte])
        · by_cases hgt : t_sup < s
          · have hev : φ_new =ᶠ[𝓝[Icc 0 t_new] s] fun u => τ_e (α w u) :=
              Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt)) fun u hu => by
                dsimp only [φ_new]; simp only [not_le.mpr (show t_sup < u from hu.2), ↓reduceIte]
            have hτ_c : ContinuousAt (fun u => τ_e (α w u)) s :=
              (hτ_cont.continuousAt (isOpen_ball.mem_nhds (hseg_in s ⟨hgt.le, hs.2⟩))).comp
                (hα_cont w).continuousAt
            exact hτ_c.continuousWithinAt.congr_of_eventuallyEq
              hev (by dsimp only [φ_new]; simp only [not_le.mpr hgt, ↓reduceIte])
          · have hseq : s = t_sup := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hseq
            have hleft : ContinuousWithinAt φ_new (Icc 0 t_sup) t_sup :=
              (hφc t_sup ht_in).congr (fun u hu => by dsimp only [φ_new]; simp only [hu.2, ↓reduceIte])
                (by dsimp only [φ_new]; simp only [le_rfl, ↓reduceIte])
            have hτ_c : ContinuousAt (fun u => τ_e (α w u)) t_sup :=
              (hτ_cont.continuousAt (isOpen_ball.mem_nhds (hseg_in t_sup ⟨le_rfl, ht_lt_new.le⟩))).comp
                (hα_cont w).continuousAt
            have hright : ContinuousWithinAt φ_new (Icc t_sup t_new) t_sup :=
              hτ_c.continuousWithinAt.congr
                (fun u hu => by
                  by_cases hu_le : u ≤ t_sup
                  · have hu_eq : u = t_sup := le_antisymm hu_le hu.1
                    dsimp only [φ_new]; simp only [hu_le, ↓reduceIte]; rw [hu_eq, hτ_at_sup]
                  · dsimp only [φ_new]; simp only [hu_le, ↓reduceIte])
                (by dsimp only [φ_new]; simp only [le_rfl, ↓reduceIte]; exact hτ_at_sup.symm)
            have hunion : Icc 0 t_sup ∪ Icc t_sup t_new = Icc 0 t_new :=
              Icc_union_Icc_eq_Icc ht_sup_mem.1 ht_lt_new.le
            rw [← hunion]
            exact hleft.union hright
      have hnew_good : t_new ∈ GoodT := ⟨hnew_mem, φ_new, hφ_new_cont,
        by dsimp only [φ_new]; simp only [ht_sup_mem.1, ↓reduceIte]; exact hφ0,
        fun s hs => by
          by_cases hle : s ≤ t_sup
          · dsimp only [φ_new]; simp only [hle, ↓reduceIte]; exact hφm s ⟨hs.1, hle⟩
          · dsimp only [φ_new]; simp only [hle, ↓reduceIte]
            exact hτ_mem _ (hseg_in s ⟨(not_le.mp hle).le, hs.2⟩)⟩
      exact not_lt.mpr (le_csSup hbdd hnew_good) ht_lt_new
    rw [ht_sup_one] at ht_sup_good
    exact ht_sup_good.2
  -- 5. Continuous global section `τ_glob : ball y₀ ((3 / 2) * r₀) → K_cyl` via local continuity of radial lifts
  let τ_glob : ℂ → M := fun w =>
    if hw : w ∈ ball y₀ ((3 / 2 : ℝ) * r₀) then (hlift_exists w hw).choose 1 else q
  have hτ_glob_props : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀), τ_glob w ∈ K_cyl ∧ πY (τ_glob w) = w := by
    intro w hw
    dsimp only [τ_glob]; simp only [hw, ↓reduceDIte]
    have h1 := (hlift_exists w hw).choose_spec.2.2 1 ⟨zero_le_one, le_rfl⟩
    simpa [α] using h1
  have hτ_glob_w₀ : τ_glob w₀ = q := by
    dsimp only [τ_glob]; simp only [hw₀_B, ↓reduceDIte]
    set φ := (hlift_exists w₀ hw₀_B).choose
    have hφ := (hlift_exists w₀ hw₀_B).choose_spec
    have hconst : EqOn φ (fun _ => q) (Icc 0 1) :=
      hlift_uniq w₀ zero_le_one hφ.1 continuousOn_const hφ.2.1 rfl hφ.2.2
        (fun s _ => ⟨hq_in_Kcyl, by simp [α, w₀]; ring⟩)
    exact hconst ⟨zero_le_one, le_rfl⟩
  have hτ_glob_cont : ContinuousOn τ_glob (ball y₀ ((3 / 2 : ℝ) * r₀)) := by
    intro w hw
    obtain ⟨φ, hφc, hφ0, hφm⟩ := hlift_exists w hw
    have hcov_pt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r_t > 0, ∃ r_img > 0, ∃ τ_t : ℂ → M,
        ContinuousOn τ_t (ball (α w t) r_img) ∧
        (∀ z ∈ ball (α w t) r_img, τ_t z ∈ K_cyl ∧ πY (τ_t z) = z) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < r_t → α w s ∈ ball (α w t) (r_img / 2) ∧ φ s = τ_t (α w s) := by
      intro t ht
      obtain ⟨r_e, hr_e_pos, τ_e, hτ_c, hτ_p, hτ_m, hloc_e⟩ := hloc_inv (φ t) (hφm t ht).1
      obtain ⟨O_e, hOe_nhds, hOe_inj⟩ := hloc_e
      have hπt : πY (φ t) = α w t := (hφm t ht).2
      have hτ_at : ContinuousAt (fun s => τ_e (α w s)) t :=
        (hτ_c.continuousAt (isOpen_ball.mem_nhds (by rw [hπt]; exact mem_ball_self hr_e_pos))).comp
          (hα_cont w).continuousAt
      have hτ_val : τ_e (α w t) = φ t := by rw [← hπt, hτ_p]
      have hnhds_s : {s : ℝ | α w s ∈ ball (α w t) (r_e / 2) ∧ τ_e (α w s) ∈ O_e} ∈ 𝓝 t :=
        Filter.inter_mem
          ((hα_cont w).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_e_pos))))
          (hτ_at.preimage_mem_nhds (hτ_val.symm ▸ hOe_nhds))
      have hφ_nhds : φ ⁻¹' O_e ∈ 𝓝[Icc 0 1] t := (hφc t ht).preimage_mem_nhdsWithin hOe_nhds
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds_s
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hφ_nhds
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, r_e, hr_e_pos, τ_e, by rwa [← hπt], by rwa [← hπt], fun s hs hst => ?_⟩
      have hs1 : s ∈ ball t δ₁ := by rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hst (min_le_left _ _)
      have hs2 : s ∈ ball t δ₂ := by rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hst (min_le_right _ _)
      have h1 := hδ₁_sub hs1
      have h2 := hδ₂_sub ⟨hs2, hs⟩
      have hα_in_r : α w s ∈ ball (πY (φ t)) r_e := by
        rw [hπt]; exact ball_subset_ball (half_le_self hr_e_pos.le) h1.1
      exact ⟨h1.1, hOe_inj h2 h1.2 (by rw [(hφm s hs).2, (hτ_m _ hα_in_r).2])⟩
    obtain ⟨η, hη_pos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (c := fun (t : Icc (0 : ℝ) 1) => ball t.1 (hcov_pt t.1 t.2).choose)
      (fun _ => isOpen_ball) (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hcov_pt t ht).choose_spec.1⟩)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / η)
    have hN_pos : 0 < N := by
      by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero] at hN_gt; linarith only [hN_gt, (by positivity : 0 < 2 / η)]
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hstep_lt : 1 / (N : ℝ) < η / 2 := by
      rw [div_lt_iff₀ hN_real]
      have hmul := (div_lt_iff₀ hη_pos).mp hN_gt
      linarith only [hmul]
    have hpiece_exists : ∀ j : Fin N, ∃ (t_j : ℝ) (r_j : ℝ) (τ_j : ℂ → M),
        0 < r_j ∧ ContinuousOn τ_j (ball (α w t_j) r_j) ∧
        (∀ z ∈ ball (α w t_j) r_j, τ_j z ∈ K_cyl ∧ πY (τ_j z) = z) ∧
        ∀ s ∈ Icc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
          α w s ∈ ball (α w t_j) (r_j / 2) ∧ φ s = τ_j (α w s) := by
      intro j
      have hj_in : ((j.1 : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_real.le, (div_le_one hN_real).mpr (by exact_mod_cast j.2.le)⟩
      obtain ⟨t_j, ht_sub⟩ := hLeb _ hj_in
      obtain ⟨_, r_img, hr_img_pos, τ_j, hτ_c, hτ_m, hnear⟩ := (hcov_pt t_j.1 t_j.2).choose_spec
      refine ⟨t_j.1, r_img, τ_j, hr_img_pos, hτ_c, hτ_m, fun s hs => ?_⟩
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
          hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast j.2))⟩
      have hs_ball : s ∈ ball t_j.1 (hcov_pt t_j.1 t_j.2).choose := ht_sub (by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith only [hs.1])]
        have hdiff : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (j.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
        linarith only [hs.2, hdiff, hstep_lt, hη_pos])
      exact hnear s hs01 (by simpa [mem_ball, Real.dist_eq] using hs_ball)
    choose t_p r_p τ_p hrp_pos hτp_cont hτp_mem hτp_near using hpiece_exists
    obtain ⟨δ_B, hδB_pos, hδB_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    have hfin_nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    set δ_grid : ℝ := (Finset.univ : Finset (Fin N)).inf' hfin_nonempty fun j => r_p j / 2
    have hδgrid_pos : 0 < δ_grid := (Finset.lt_inf'_iff _).mpr fun j _ => half_pos (hrp_pos j)
    set δ := min δ_B δ_grid
    have hδ_pos : 0 < δ := lt_min hδB_pos hδgrid_pos
    have hδ_sub : ball w δ ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) := (ball_subset_ball (min_le_left _ _)).trans hδB_sub
    have hδ_le_half : ∀ j : Fin N, δ ≤ r_p j / 2 := fun j =>
      (min_le_right _ _).trans (Finset.inf'_le (f := fun i => r_p i / 2) (Finset.mem_univ j))
    let j_last : Fin N := ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
    have h1_in_last : (1 : ℝ) ∈ Icc ((j_last.1 : ℝ) / (N : ℝ)) (((j_last.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have hcast : ((j_last.1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
        dsimp only [j_last]; exact_mod_cast Nat.sub_add_cancel hN_pos
      rw [hcast, div_self hN_real.ne']
      exact ⟨(div_le_one hN_real).mpr (by exact_mod_cast Nat.sub_le N 1), le_rfl⟩
    have hball_w_in_last : ball w δ ⊆ ball (α w (t_p j_last)) (r_p j_last) := fun w' hw' => by
      have h1 := (hτp_near j_last 1 h1_in_last).1
      rw [show α w 1 = w by simp [α]] at h1
      have hle := hδ_le_half j_last
      rw [mem_ball, dist_eq_norm] at h1 hw' ⊢
      have htri := norm_add_le (w' - w) (w - α w (t_p j_last))
      rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hw', hle]
    have hagree_ball : ∀ w' ∈ ball w δ, τ_glob w' = τ_p j_last w' := by
      intro w' hw'
      have hα_shift : ∀ s ∈ Icc (0 : ℝ) 1, ‖α w' s - α w s‖ < δ := fun s hs => by
        have hdiff : α w' s - α w s = (s : ℂ) * (w' - w) := by dsimp only [α]; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have hw'_lt : ‖w' - w‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw'
        nlinarith only [hs.2, hw'_lt, norm_nonneg (w' - w)]
      have hpiece_mem : ∀ (j : Fin N), ∀ s ∈ Icc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
          α w' s ∈ ball (α w (t_p j)) (r_p j) := fun j s hs => by
        have hs01 : s ∈ Icc (0 : ℝ) 1 :=
          ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
            hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast j.2))⟩
        have h1 := (hτp_near j s hs).1
        have h2 := hα_shift s hs01
        have hle := hδ_le_half j
        rw [mem_ball, dist_eq_norm] at h1 ⊢
        have htri := norm_add_le (α w' s - α w s) (α w s - α w (t_p j))
        rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, h2, hle]
      obtain ⟨φ', hφ'c, hφ'0, hφ'm⟩ := hlift_exists w' (hδ_sub hw')
      have hstep_eq : ∀ (k : ℕ) (hk : k < N),
          φ' (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = τ_p ⟨k, hk⟩ (α w' (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        intro k
        induction k with
        | zero =>
          intro h0N
          let j0 : Fin N := ⟨0, h0N⟩
          have h0_in : (0 : ℝ) ∈ Icc ((j0.1 : ℝ) / (N : ℝ)) (((j0.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
            dsimp only [j0]; simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_one]
            exact ⟨le_rfl, div_nonneg zero_le_one hN_real.le⟩
          have h0_eq : φ' 0 = τ_p j0 (α w' 0) := by
            rw [hφ'0, show α w' 0 = α w 0 by simp [α], ← hφ0]
            exact (hτp_near j0 0 h0_in).2
          have hIcc_eq := cm1_slab_lift_eqOn (convex_Icc (0 : ℝ) (1 / (N : ℝ))).isPreconnected
            (hφ'c.mono (Icc_subset_Icc_right ((div_le_one hN_real).mpr (by exact_mod_cast h0N))))
            ((hτp_cont j0).comp (hα_cont w').continuousOn fun s hs => hpiece_mem j0 s (by simpa [j0] using hs))
            (fun s hs => by
              have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast h0N))⟩
              change πY (φ' s) = πY (τ_p j0 (α w' s))
              rw [(hφ'm s hs01).2, (hτp_mem j0 _ (hpiece_mem j0 s (by simpa [j0] using hs))).2])
            (fun s hs =>
              have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast h0N))⟩
              (hloc_inv (φ' s) (hφ'm s hs01).1).choose_spec.2.choose_spec.2.2.2)
            (⟨le_rfl, div_nonneg zero_le_one hN_real.le⟩ : (0 : ℝ) ∈ Icc 0 (1 / (N : ℝ))) h0_eq
          simpa [j0] using hIcc_eq ⟨div_nonneg zero_le_one hN_real.le, le_rfl⟩
        | succ k ih =>
          intro hk1
          have hk : k < N := Nat.lt_of_succ_lt hk1
          let jk : Fin N := ⟨k, hk⟩
          let jk1 : Fin N := ⟨k + 1, hk1⟩
          set s_mid : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
          set s_hi : ℝ := ((k + 2 : ℕ) : ℝ) / (N : ℝ)
          have hsmid_le : s_mid ≤ s_hi :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) hN_real.le
          have hsmid_in_k : s_mid ∈ Icc ((jk.1 : ℝ) / (N : ℝ)) (((jk.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :=
            ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_real.le, le_rfl⟩
          have hsmid_in_k1 : s_mid ∈ Icc ((jk1.1 : ℝ) / (N : ℝ)) (((jk1.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :=
            ⟨le_rfl, hsmid_le⟩
          have hsmid_agree_w : τ_p jk (α w s_mid) = τ_p jk1 (α w s_mid) :=
            (hτp_near jk s_mid hsmid_in_k).2.symm.trans (hτp_near jk1 s_mid hsmid_in_k1).2
          have hseg_agree : EqOn (τ_p jk) (τ_p jk1) (ball (α w s_mid) δ) := by
            have hsub_k : ball (α w s_mid) δ ⊆ ball (α w (t_p jk)) (r_p jk) := fun z hz => by
              have h1 := (hτp_near jk s_mid hsmid_in_k).1
              have hle := hδ_le_half jk
              rw [mem_ball, dist_eq_norm] at h1 hz ⊢
              have htri := norm_add_le (z - α w s_mid) (α w s_mid - α w (t_p jk))
              rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hz, hle]
            have hsub_k1 : ball (α w s_mid) δ ⊆ ball (α w (t_p jk1)) (r_p jk1) := fun z hz => by
              have h1 := (hτp_near jk1 s_mid hsmid_in_k1).1
              have hle := hδ_le_half jk1
              rw [mem_ball, dist_eq_norm] at h1 hz ⊢
              have htri := norm_add_le (z - α w s_mid) (α w s_mid - α w (t_p jk1))
              rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hz, hle]
            exact cm1_slab_lift_eqOn (convex_ball (α w s_mid) δ).isPreconnected
              ((hτp_cont jk).mono hsub_k) ((hτp_cont jk1).mono hsub_k1)
              (fun z hz => by rw [(hτp_mem jk z (hsub_k hz)).2, (hτp_mem jk1 z (hsub_k1 hz)).2])
              (fun z hz => (hloc_inv (τ_p jk z) (hτp_mem jk z (hsub_k hz)).1).choose_spec.2.choose_spec.2.2.2)
              (mem_ball_self hδ_pos) hsmid_agree_w
          have hmid_eq : φ' s_mid = τ_p jk1 (α w' s_mid) := by
            have h1 : φ' s_mid = τ_p jk (α w' s_mid) := ih hk
            have h2 : α w' s_mid ∈ ball (α w s_mid) δ := by
              rw [mem_ball, dist_eq_norm]
              exact hα_shift s_mid ⟨div_nonneg (Nat.cast_nonneg _) hN_real.le,
                (div_le_one hN_real).mpr (by exact_mod_cast hk)⟩
            exact h1.trans (hseg_agree h2)
          have hIcc_eq := cm1_slab_lift_eqOn (convex_Icc s_mid s_hi).isPreconnected
            (hφ'c.mono fun s hs => ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
              hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast hk1))⟩)
            ((hτp_cont jk1).comp (hα_cont w').continuousOn fun s hs => hpiece_mem jk1 s hs)
            (fun s hs => by
              have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
                hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast hk1))⟩
              change πY (φ' s) = πY (τ_p jk1 (α w' s))
              rw [(hφ'm s hs01).2, (hτp_mem jk1 _ (hpiece_mem jk1 s hs)).2])
            (fun s hs =>
              have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
                hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast hk1))⟩
              (hloc_inv (φ' s) (hφ'm s hs01).1).choose_spec.2.choose_spec.2.2.2)
            (⟨le_rfl, hsmid_le⟩ : s_mid ∈ Icc s_mid s_hi) hmid_eq
          exact hIcc_eq ⟨hsmid_le, le_rfl⟩
      have hcast_last : (((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)) = 1 := by
        rw [Nat.sub_add_cancel hN_pos, div_self hN_real.ne']
      have hφ'1 : φ' 1 = τ_p j_last w' := by
        have h1 := hstep_eq (N - 1) (Nat.sub_lt hN_pos Nat.one_pos)
        rw [hcast_last, show α w' 1 = w' by simp [α]] at h1
        exact h1
      have huniq_w' : τ_glob w' = φ' 1 := by
        dsimp only [τ_glob]; simp only [hδ_sub hw', ↓reduceDIte]
        exact hlift_uniq w' zero_le_one (hlift_exists w' (hδ_sub hw')).choose_spec.1 hφ'c
          (hlift_exists w' (hδ_sub hw')).choose_spec.2.1 hφ'0
          (hlift_exists w' (hδ_sub hw')).choose_spec.2.2 hφ'm ⟨zero_le_one, le_rfl⟩
      exact huniq_w'.trans hφ'1
    have hcont_at : ContinuousAt (τ_p j_last) w :=
      ((hτp_cont j_last).mono hball_w_in_last).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
    exact hcont_at.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))) hagree_ball)
      (hagree_ball w (mem_ball_self hδ_pos))
  -- 6. Clopenness of `Im := τ_glob '' ball y₀ ((3 / 2) * r₀)` inside connected `K_cyl`
  let Im : Set M := τ_glob '' ball y₀ ((3 / 2 : ℝ) * r₀)
  have hIm_open : IsOpen Im := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨O, hO_nhds, hO_inj⟩ := (hloc_inv (τ_glob w) (hτ_glob_props w hw).1).choose_spec.2.choose_spec.2.2.2
    have hπ_w : πY (τ_glob w) = w := (hτ_glob_props w hw).2
    have hτ_at : ContinuousAt (fun m => τ_glob (πY m)) (τ_glob w) :=
      (hτ_glob_cont.continuousAt (isOpen_ball.mem_nhds (by rwa [hπ_w]))).comp hπY_cont.continuousAt
    have hnhds : O ∩ πY ⁻¹' ball y₀ ((3 / 2 : ℝ) * r₀) ∩ (fun m => τ_glob (πY m)) ⁻¹' O ∈ 𝓝 (τ_glob w) :=
      Filter.inter_mem (Filter.inter_mem hO_nhds
        (hπY_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hπ_w]))))
        (hτ_at.preimage_mem_nhds (by simpa [hπ_w] using hO_nhds))
    obtain ⟨O', hO'_sub, hO'_open, hpO'⟩ := _root_.mem_nhds_iff.mp hnhds
    refine ⟨O', fun m hm => ?_, hO'_open, hpO'⟩
    have hm' := hO'_sub hm
    have heq : m = τ_glob (πY m) := hO_inj hm'.1.1 hm'.2 (hτ_glob_props (πY m) hm'.1.2).2.symm
    exact ⟨πY m, hm'.1.2, heq.symm⟩
  have hIm_compl_open : IsOpen (K_cyl \ Im) := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hpK, hpNotIm⟩
    have hp_rad : πY p ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
      simpa [πY, mem_ball, dist_eq_norm] using (connectedComponentIn_subset S_cyl q hpK).2.1
    have hne : p ≠ τ_glob (πY p) := fun heq => hpNotIm ⟨πY p, hp_rad, heq.symm⟩
    obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hpO₁, hτO₂, hdisj⟩ := t2_separation hne
    have hτ_at : ContinuousAt (fun m => τ_glob (πY m)) p :=
      (hτ_glob_cont.continuousAt (isOpen_ball.mem_nhds hp_rad)).comp hπY_cont.continuousAt
    have hnhds : K_cyl ∩ O₁ ∩ (fun m => τ_glob (πY m)) ⁻¹' O₂ ∈ 𝓝 p :=
      Filter.inter_mem (Filter.inter_mem (hKcyl_open.mem_nhds hpK) (hO₁_open.mem_nhds hpO₁))
        (hτ_at.preimage_mem_nhds (hO₂_open.mem_nhds hτO₂))
    obtain ⟨O', hO'_sub, hO'_open, hpO'⟩ := _root_.mem_nhds_iff.mp hnhds
    refine ⟨O', fun m hm => ⟨(hO'_sub hm).1.1, ?_⟩, hO'_open, hpO'⟩
    rintro ⟨w, hw, rfl⟩
    have hm' := hO'_sub hm
    have hπw : πY (τ_glob w) = w := (hτ_glob_props w hw).2
    exact Set.disjoint_left.mp hdisj hm'.1.2 (by simpa [hπw] using hm'.2)
  have hKcyl_sub_Im : K_cyl ⊆ Im := by
    intro p hpK
    by_contra hpNotIm
    obtain ⟨m, _, hm1, hm2⟩ := hKcyl_conn Im (K_cyl \ Im) hIm_open hIm_compl_open
      (fun x hx => by by_cases h : x ∈ Im; exact Or.inl h; exact Or.inr ⟨hx, h⟩)
      ⟨q, hq_in_Kcyl, ⟨w₀, hw₀_B, hτ_glob_w₀⟩⟩ ⟨p, hpK, ⟨hpK, hpNotIm⟩⟩
    exact hm2.2 hm1
  refine ⟨hK_sub_Kcyl, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  obtain ⟨w₁, hw₁, rfl⟩ := hKcyl_sub_Im hp₁
  obtain ⟨w₂, hw₂, rfl⟩ := hKcyl_sub_Im hp₂
  change πY (τ_glob w₁) = πY (τ_glob w₂) at hEq
  rw [(hτ_glob_props w₁ hw₁).2, (hτ_glob_props w₂ hw₂).2] at hEq
  rw [hEq]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_slab_between_of_joined
#print axioms TwoAxisHelicoid.cm1_slab_nonvertical_implies_inj
