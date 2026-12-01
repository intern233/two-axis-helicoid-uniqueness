import TwoAxisHelicoid.PaperClassStatements
import TwoAxisHelicoid.PaperMainTheorems
import TwoAxisHelicoid.ExteriorHeightEscape

/-!
# Theorem 1.5 (`thm:class`)(1): similarity of the surfaces of `𝓒`

Lemma `lem:graph-end-exterior`(4) and the classification of `𝓒` up to similarity.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Lemma `lem:graph-end-exterior`(4) -/

/-- The one-end argument of Lemma `lem:graph-end-exterior`(2): on a surface with
connected compact tails, the parameter of a graph end escapes to infinity. -/
theorem graph_parameter_escapes {Y : Type*} [TopologicalSpace Y] (tail : HasConnectedCompactTails Y)
    {S : Set Y} (core : IsCompact Sᶜ) {W : Set (ℝ × ℝ)} (hWc : IsCompact Wᶜ)
    (p : Y → ℝ × ℝ) (cp : ContinuousOn p S) (lift : ℝ × ℝ → Y) (clift : ContinuousOn lift W)
    (pl : ∀ b ∈ W, p (lift b) = b) (lp : ∀ y ∈ S, lift (p y) = y)
    (far : ∀ C : Set Y, IsCompact C → ∃ D : ℝ, ∀ b ∈ W, D < ‖b‖ → lift b ∉ C) (A : ℝ) :
    ∃ C : Set Y, IsCompact C ∧ ∀ y ∉ C, y ∈ S ∧ A < ‖p y‖ := by
  obtain ⟨R₂, hR₂⟩ := hWc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let ρ := max A R₂ + 1
  have ar : A < ρ := by dsimp [ρ]; linarith [le_max_left A R₂]
  have rr : R₂ < ρ := by dsimp [ρ]; linarith [le_max_right A R₂]
  have inW (b : ℝ × ℝ) (hb : R₂ < ‖b‖) : b ∈ W := by
    by_contra hn
    have := hR₂ hn
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have sphW : sphere (0 : ℝ × ℝ) ρ ⊆ W := fun b hb => inW b (by
    rw [mem_sphere, dist_zero_right] at hb; rw [hb]; exact rr)
  have kc : IsCompact (lift '' sphere (0 : ℝ × ℝ) ρ) :=
    (isCompact_sphere _ _).image_of_continuousOn (clift.mono sphW)
  obtain ⟨U, conn, covered, off⟩ := tail _ (core.union kc)
  have included : U ⊆ S := fun q hq => by
    by_contra hn
    exact disjoint_left.mp off hq (Or.inl hn)
  have avoid (q : Y) (hq : q ∈ U) : ‖p q‖ ≠ ρ := by
    intro eq
    have hs : p q ∈ sphere (0 : ℝ × ℝ) ρ := by rw [mem_sphere, dist_zero_right]; exact eq
    exact disjoint_left.mp off hq (Or.inr ⟨p q, hs, lp q (included hq)⟩)
  let T := (fun x => ‖p x‖) '' U
  have ct : IsPreconnected T := conn.image _ (cp.norm.mono included)
  have gap : T ⊆ Iio ρ ∪ Ioi ρ := by
    rintro _ ⟨q, hq, rfl⟩
    exact lt_or_gt_of_ne (avoid q hq)
  obtain ⟨D, hD⟩ := far _ covered
  let s := max 0 (max D ρ) + 1
  have sp : 0 < s := by dsimp [s]; linarith [le_max_left (0 : ℝ) (max D ρ)]
  have ds : D < s := by dsimp [s]; linarith [le_max_left D ρ, le_max_right (0 : ℝ) (max D ρ)]
  have rs : ρ < s := by dsimp [s]; linarith [le_max_right D ρ, le_max_right (0 : ℝ) (max D ρ)]
  have ss : ‖((s, 0) : ℝ × ℝ)‖ = s := by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos sp, sp.le]
  have bW : ((s, 0) : ℝ × ℝ) ∈ W := inW _ (by rw [ss]; linarith)
  have big : lift (s, 0) ∈ U := not_not.mp (hD _ bW (by rw [ss]; exact ds))
  have val : ‖p (lift (s, 0))‖ = s := by rw [pl _ bW, ss]
  rcases ct.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr fun _ l h => (l : _ < ρ).asymm h) gap with small | large
  · exact False.elim (rs.not_gt (val ▸ (small (mem_image_of_mem _ big) : ‖p (lift (s, 0))‖ < ρ)))
  · refine ⟨Uᶜ, covered, fun y hy => ?_⟩
    have hy : y ∈ U := by by_contra hn; exact hy hn
    exact ⟨included hy, ar.trans (large (mem_image_of_mem _ hy) : ρ < ‖p y‖)⟩

theorem norm_helicoidNormal (p : ℝ) (hp : p ≠ 0) (b : ℝ × ℝ) : ‖helicoidNormal p b‖ = 1 := by
  have hpos : 0 < b.1 ^ 2 + p ^ 2 := by positivity
  have hq : ‖coordinateToEuclidean ![p * Real.sin b.2, -(p * Real.cos b.2), b.1]‖ =
      Real.sqrt (b.1 ^ 2 + p ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_coord_sq]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    nlinarith [Real.sin_sq_add_cos_sq b.2]
  rw [helicoidNormal, norm_smul, hq, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hpos),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

theorem helicoidMap_norm_lower (p : ℝ) (b : ℝ × ℝ) :
    min 1 |p| * ‖b‖ ≤ ‖helicoidMap p b‖ := by
  have h := norm_coord_sq ![b.1 * Real.cos b.2, b.1 * Real.sin b.2, p * b.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h
  have hsq : ‖helicoidMap p b‖ ^ 2 = b.1 ^ 2 + p ^ 2 * b.2 ^ 2 := by
    rw [helicoidMap, h]; nlinarith [Real.sin_sq_add_cos_sq b.2]
  have c0 : 0 ≤ min 1 |p| := le_min zero_le_one (abs_nonneg p)
  have c1 : min 1 |p| ≤ 1 := min_le_left _ _
  have c2 : min 1 |p| ≤ |p| := min_le_right _ _
  have hb : ‖b‖ = max |b.1| |b.2| := by simp [Prod.norm_def, Real.norm_eq_abs]
  have key : (min 1 |p| * ‖b‖) ^ 2 ≤ ‖helicoidMap p b‖ ^ 2 := by
    rw [hsq, hb, mul_pow]
    rcases le_total |b.1| |b.2| with h' | h'
    · rw [max_eq_right h', sq_abs]
      have : min 1 |p| ^ 2 ≤ p ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ c0 c2 2
      nlinarith [sq_nonneg b.1, sq_nonneg b.2]
    · rw [max_eq_left h', sq_abs]
      have : min 1 |p| ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg b.1, sq_nonneg b.2, sq_nonneg p]
  exact (pow_le_pow_iff_left₀ (mul_nonneg c0 (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp key

theorem graph_decay_radius {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (hdec : Tendsto (fun b => |u b| + helicoidGradNorm p u b) (cobounded (ℝ × ℝ) ⊓ 𝓟 W) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ b ∈ W, R < ‖b‖ → |u b| < ε := by
  have h1 := hdec (Iio_mem_nhds hε)
  rw [Filter.mem_map, Filter.mem_inf_principal] at h1
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ × ℝ)).mem_iff.mp h1
  refine ⟨R, fun b hb hRb => ?_⟩
  have hnb : b ∈ (closedBall (0 : ℝ × ℝ) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hRb
  have := hR hnb hb
  have g0 : 0 ≤ helicoidGradNorm p u b := Real.sqrt_nonneg _
  simp only [mem_preimage, mem_Iio] at this
  linarith

/-- Lemma `lem:graph-end-exterior`(4): a surface homeomorphic to a torus with one point
removed with a `C¹` graph end over `H_p` satisfies `dist(x,H_p) → 0`. -/
theorem graph_end_dist (s : PaperSurface) {p : ℝ} (hp : p ≠ 0)
    (h : HasC1GraphEndOverStandard s.image p) : DistTendsToZero s.image (helicoidSurface p) := by
  classical
  obtain ⟨K, W, u, hK, hKM, -, hWc, -, ⟨e, he⟩, hdec⟩ := h
  let X' : s.carrier → E3 := coordinateToEuclidean ∘ s.position
  have hX' : IsClosedEmbedding X' :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding).comp
      s.closedEmbedding
  let Ξ : ℝ × ℝ → E3 := fun b => helicoidMap p b + u b • helicoidNormal p b
  have hΞ (b : W) : (e b : E3) = Ξ b := he b
  let S : Set s.carrier := X' ⁻¹' (s.image \ K)
  have core : IsCompact Sᶜ := by
    have : Sᶜ = X' ⁻¹' K := by
      ext y
      simp only [S, mem_compl_iff, mem_preimage, mem_diff, not_and, not_not]
      exact ⟨fun h => h ⟨y, rfl⟩, fun h _ => h⟩
    rw [this]
    exact hX'.isCompact_preimage hK
  let φ := hX'.isEmbedding.toHomeomorph
  have φv (y : s.carrier) : (φ y : E3) = X' y := rfl
  obtain ⟨R₂, hR₂⟩ := hWc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have b0W : ((R₂ + 1, 0) : ℝ × ℝ) ∈ W := by
    by_contra hn
    have := hR₂ hn
    rw [mem_closedBall, dist_zero_right] at this
    have h2 : R₂ + 1 ≤ ‖((R₂ + 1, 0) : ℝ × ℝ)‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs, norm_zero]
      exact (le_abs_self _).trans (le_max_left _ _)
    linarith
  let b0 : W := ⟨_, b0W⟩
  have memR (b : W) : (e b : E3) ∈ range X' := (e b).2.1
  let lift : ℝ × ℝ → s.carrier := fun b =>
    if hb : b ∈ W then φ.symm ⟨e ⟨b, hb⟩, memR _⟩ else φ.symm ⟨e b0, memR _⟩
  have liftX (b : ℝ × ℝ) (hb : b ∈ W) : X' (lift b) = Ξ b := by
    simp only [lift, dif_pos hb]
    rw [← φv, φ.apply_symm_apply]
    exact hΞ ⟨b, hb⟩
  let pr : s.carrier → ℝ × ℝ := fun y =>
    if hy : X' y ∈ s.image \ K then (e.symm ⟨X' y, hy⟩ : ℝ × ℝ) else 0
  have prE (y : s.carrier) (hy : y ∈ S) : pr y = (e.symm ⟨X' y, hy⟩ : ℝ × ℝ) := dif_pos hy
  have prX (y : s.carrier) (hy : y ∈ S) : X' y = Ξ (pr y) := by
    rw [prE y hy, ← hΞ, e.apply_symm_apply]
  have prW (y : s.carrier) (hy : y ∈ S) : pr y ∈ W := by
    rw [prE y hy]
    exact (e.symm _).2
  have cpr : ContinuousOn pr S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict pr = fun y : S => (e.symm ⟨X' y, y.2⟩ : ℝ × ℝ) := by
      funext y
      exact prE y y.2
    rw [this]
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      ((hX'.continuous.comp continuous_subtype_val).subtype_mk _))
  have clift : ContinuousOn lift W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict lift = fun b : W => φ.symm ⟨e b, memR b⟩ := by
      funext b
      exact dif_pos b.2
    rw [this]
    exact φ.symm.continuous.comp ((continuous_subtype_val.comp e.continuous).subtype_mk _)
  have pl (b : ℝ × ℝ) (hb : b ∈ W) : pr (lift b) = b := by
    have hm : X' (lift b) ∈ s.image \ K := by
      simp only [lift, dif_pos hb]
      rw [← φv, φ.apply_symm_apply]
      exact (e ⟨b, hb⟩).2
    rw [prE (lift b) hm]
    have : (⟨X' (lift b), hm⟩ : (s.image \ K : Set E3)) = e ⟨b, hb⟩ := by
      apply Subtype.ext
      simp only [lift, dif_pos hb]
      rw [← φv, φ.apply_symm_apply]
    rw [this, e.symm_apply_apply]
  have lp (y : s.carrier) (hy : y ∈ S) : lift (pr y) = y := by
    have hW := prW y hy
    simp only [lift, dif_pos hW]
    have : (⟨pr y, hW⟩ : W) = e.symm ⟨X' y, hy⟩ := by
      apply Subtype.ext
      exact prE y hy
    apply φ.injective
    rw [φ.apply_symm_apply]
    apply Subtype.ext
    show (e ⟨pr y, hW⟩ : E3) = X' y
    rw [this, e.apply_symm_apply]
  have Ξlow (b : ℝ × ℝ) : min 1 |p| * ‖b‖ - |u b| ≤ ‖Ξ b‖ := by
    have h1 := helicoidMap_norm_lower p b
    have h2 : ‖u b • helicoidNormal p b‖ = |u b| := by
      rw [norm_smul, norm_helicoidNormal p hp, mul_one, Real.norm_eq_abs]
    have h3 := norm_sub_norm_le (helicoidMap p b) (-(u b • helicoidNormal p b))
    rw [sub_neg_eq_add, norm_neg, h2] at h3
    linarith
  have c0 : 0 < min 1 |p| := lt_min one_pos (abs_pos.mpr hp)
  have far : ∀ C : Set s.carrier, IsCompact C → ∃ D : ℝ, ∀ b ∈ W, D < ‖b‖ → lift b ∉ C := by
    intro C hC
    obtain ⟨B, hB⟩ := (hC.image hX'.continuous).isBounded.subset_closedBall (0 : E3)
    obtain ⟨R₁, hR₁⟩ := graph_decay_radius hdec 1 one_pos
    refine ⟨max R₁ ((B + 1) / min 1 |p|), fun b hb hbD hc => ?_⟩
    have hu1 := hR₁ b hb ((le_max_left _ _).trans_lt hbD)
    have hbig : (B + 1) / min 1 |p| < ‖b‖ := (le_max_right _ _).trans_lt hbD
    have hmul : B + 1 < min 1 |p| * ‖b‖ := by
      rwa [div_lt_iff₀ c0, mul_comm] at hbig
    have hin := hB (mem_image_of_mem X' hc)
    rw [mem_closedBall, dist_zero_right, liftX b hb] at hin
    linarith [Ξlow b]
  have tail := homeomorphic_punctured_surface_connected_tails (0 : PeriodTorus s.modelTorus)
    s.topologicalType
  intro δ hδ
  obtain ⟨R₁, hR₁⟩ := graph_decay_radius hdec δ hδ
  obtain ⟨C, hC, hCy⟩ := graph_parameter_escapes tail core hWc pr cpr lift clift pl lp far R₁
  obtain ⟨B, hB⟩ := (hC.image hX'.continuous).isBounded.subset_closedBall (0 : E3)
  refine ⟨B + 1, ?_⟩
  rintro _ ⟨y, rfl⟩ hy
  have hyC : y ∉ C := by
    intro hc
    have := hB (mem_image_of_mem X' hc)
    rw [mem_closedBall, dist_zero_right] at this
    change B + 1 ≤ ‖X' y‖ at hy
    linarith
  obtain ⟨hyS, hyR⟩ := hCy y hyC
  have hu := hR₁ _ (prW y hyS) hyR
  change infDist (X' y) _ < δ
  rw [prX y hyS]
  calc infDist (Ξ (pr y)) (helicoidSurface p)
      ≤ dist (Ξ (pr y)) (helicoidMap p (pr y)) := infDist_le_dist_of_mem ⟨pr y, rfl⟩
    _ = |u (pr y)| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_helicoidNormal p hp, mul_one,
          Real.norm_eq_abs]
    _ < δ := hu

theorem dist_isometry_image {M H : Set E3} (V : E3 ≃ᵢ E3) (h : DistTendsToZero (V '' M) H) :
    DistTendsToZero M (V.symm '' H) := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R + ‖V 0‖, fun x hx hRx => ?_⟩
  have hn : R ≤ ‖V x‖ := by
    have := V.dist_eq x 0
    rw [dist_zero_right] at this
    have h3 := norm_sub_le (V x) (V 0)
    rw [← dist_eq_norm, this] at h3
    linarith
  have e1 := Metric.infDist_image V.isometry (x := x) (t := V.symm '' H)
  rw [image_image] at e1
  simp only [IsometryEquiv.apply_symm_apply, image_id'] at e1
  rw [← e1]
  exact hR _ (mem_image_of_mem V hx) hn

/-- Every surface of `𝓒` approaches a helicoid and contains two orthogonal lines. -/
theorem classC_asymptotic {M : Set E3} (h : InClassC M) :
    (∃ H, IsHelicoid H ∧ DistTendsToZero M H) ∧ ContainsOrthogonalLines M := by
  obtain ⟨⟨s, rfl⟩, H, Z, ℓ, w, v, hHZ, ⟨U, p, hp, hH, hg⟩, hZ, hZw, hℓ, hℓM, hvw⟩ := h
  refine ⟨⟨H, ⟨Z, hHZ⟩, ?_⟩, ⟨Z, ℓ, w, v, hZw, hℓ, by rw [real_inner_comm]; exact hvw, hZ, hℓM⟩⟩
  obtain ⟨F, hF⟩ := frame_of_isometry U
  have himg : (s.transport F).image = U.symm '' s.image := by
    change range (coordinateToEuclidean ∘ (F.homeo ∘ s.position)) =
      U.symm '' range (coordinateToEuclidean ∘ s.position)
    rw [← range_comp]
    congr 1
    funext q
    exact hF (s.position q)
  have hd := graph_end_dist (s.transport F) hp (himg ▸ hg)
  rw [himg] at hd
  have := dist_isometry_image U.symm hd
  rwa [IsometryEquiv.symm_symm, ← hH] at this

/-- Theorem 1.5 (`thm:class`)(1), similarity clause: any two surfaces of `𝓒` are similar. -/
theorem classC_similar {M M' : Set E3} (h : InClassC M) (h' : InClassC M') : IsSimilar M M' :=
  two_lines_similar_of_asymptotic h.1 (classC_asymptotic h).2 (classC_asymptotic h).1
    h'.1 (classC_asymptotic h').2 (classC_asymptotic h').1

/-- Theorem 1.5 (`thm:class`)(1), clause ``any `M ∈ 𝓒` is similar to `M₀`'' (with Lean's model). -/
theorem classC_similar_model {M : Set E3} (h : InClassC M) : IsSimilar M leanModelSurface := by
  obtain ⟨-, ⟨σ₀, hσ₀⟩, -⟩ := original_annals_theorem_one_one
  obtain ⟨⟨H, hH, hd⟩, l⟩ := classC_asymptotic h
  obtain ⟨s, rfl⟩ := h.1
  obtain ⟨σ, U, e⟩ := positional_model s hH hd l
  apply isSimilar_of_rel
  have r₁ : (spatialSimilaritySetoid E3).r s.image σ.image := e ▸ isometric_rel _ U
  exact (spatialSimilaritySetoid E3).iseqv.trans r₁
    ((spatialSimilaritySetoid E3).iseqv.trans (positional_images_related σ σ₀) (Quotient.exact hσ₀))


theorem theorem_1_5_similar_to_model : Theorem15SimilarToModel := fun _ h => classC_similar_model h

theorem theorem_1_5_class_similar : Theorem15ClassSimilar := fun _ _ h h' => classC_similar h h'

end TwoAxisHelicoid.Paper
