import TwoAxisHelicoid.ConformalDomainRegularLocus
import TwoAxisHelicoid.ParamDiskRecoveryDistance
import TwoAxisHelicoid.ParamDiskCrosscutCounting
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.SmoothLipschitz
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness

/-!
# Node H15: Discharging `swept` from unconditional `T_I`, `SmoothDiskExtension`, and parameter-disk distance bounds

This module bridges the parameter-disk Euclidean path-length lower bounds
(`param_disk_recov_lemmaII38_distance`, `param_disk_recov_far_length`, `param_disk_cross_D`) and
unconditional `T_I` (`(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1`) to the intrinsic-ball
compactness hypothesis `swept` required by `f6_sheet_stays_between_walls`,
`f6_sheet_stays_between_walls_from`, `f6_sheet_chain`, and `f6_sheet_recovery`.

Key observations:
* Because `SmoothDiskExtension (E := 𝔼) q Q` provides a smooth extension of `Q` to an open
  neighbourhood of `closedBall (0:ℂ) 1`, `Q` is globally Euclidean Lipschitz on `closedBall (0:ℂ) 1`
  (`spacer_euclidean_lipschitz_of_smoothDiskExtension`). Therefore no Courant–Lebesgue arc lemma is
  needed to bridge near-boundary points of the open disk to `sphere (0:ℂ) 1`: the radial segment
  from `x ∈ ball (0:ℂ) 1` to `x / ‖x‖ ∈ sphere (0:ℂ) 1` has Euclidean `Q`-variation at most
  `L * (1 - ‖x‖)`.
* Along any `C¹` curve in `barrierRegularLocus Q`, the Riemannian path length in
  `barrierRegularMetric hQ` dominates the Euclidean variation `eVariationOn` of `Q`
  (`spacer_exists_path_eVariationOn_lt_of_riemannianEDistOf_lt`).
* Combining these with `(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1` yields
  `spacer_compact_intrinsic_ball_of_boundary_distance`: if every parameter path from `p` to
  `sphere (0:ℂ) 1` has Euclidean variation at least `D > 2 R`, then the closed intrinsic `2R`-ball
  around `p` lies in `closedBall (0:ℂ) r` for some `r < 1` and is compact.
* We also prove `spacer_recov_lemmaII38_distance_any`, extending
  `param_disk_recov_lemmaII38_distance` from odd `N` to **all `N ≥ 1`** (odd or even, including
  `N = 4`) by a horizontal π-rotation `(x₁, x₂, x₃) ↦ (-x₁, -x₂, x₃)` and `±π` angle shifts
  reducing even `N ≥ 2` to odd `N - 1`.
* Finally, `spacer_swept_of_recovery_distance` and `spacer_swept_of_crosscut_D` package the
  resulting compactness directly for Lemma II.3.8-R1 and Corollary II.3.1-R1.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance spacerSweptLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace

local instance spacerSweptSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

/-! ## Euclidean Lipschitz bound from `SmoothDiskExtension` -/

/-- A `SmoothDiskExtension` into an open subset `U ⊆ 𝔼` is Euclidean Lipschitz on the closed
unit disk. -/
theorem spacer_euclidean_lipschitz_of_smoothDiskExtension
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖(Q z : 𝔼) - (Q w : 𝔼)‖ ≤ L * ‖z - w‖ := by
  obtain ⟨_, O, openO, subO, smoothQ⟩ := hQ
  let f : ℂ → 𝔼 := fun z => (Q z : 𝔼)
  have smoothF : ContDiffOn ℝ ∞ f O :=
    contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn smoothQ)
  have diffF : ∀ z ∈ O, DifferentiableAt ℝ f z := fun z hz =>
    (smoothF z hz).contDiffAt (openO.mem_nhds hz) |>.differentiableAt (by simp)
  have contDeriv : ContinuousOn (fun z => ‖fderiv ℝ f z‖) (closedBall (0 : ℂ) 1) := by
    have h1 : ContDiffOn ℝ 1 f O := smoothF.of_le (by simp)
    have h2 : ContinuousOn (fderivWithin ℝ f O) O :=
      h1.continuousOn_fderivWithin openO.uniqueDiffOn le_rfl
    have h3 : ContinuousOn (fderiv ℝ f) O := h2.congr fun z hz =>
      (fderivWithin_of_isOpen openO hz).symm
    exact continuous_norm.comp_continuousOn (h3.mono subO)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn contDeriv
  refine ⟨max L 0, le_max_right _ _, fun z hz w hw => ?_⟩
  have hbound : ∀ x ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ f x‖ ≤ max L 0 := by
    intro x hx
    have hxL := hL x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hxL
    exact hxL.trans (le_max_left _ _)
  exact (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => diffF x (subO hx)) hbound hw hz

/-! ## Euclidean variation bounded by Riemannian path length -/

/-- If `edist (f a) (f b) ≤ ∫⁻ t in Ioo a b, g t` for all `0 ≤ a ≤ b ≤ 1`, then
`eVariationOn f (Icc 0 1) ≤ ∫⁻ t in Icc 0 1, g t`. -/
theorem spacer_eVariationOn_le_lintegral_of_interval_bound {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {g : ℝ → ENNReal}
    (hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → edist (f a) (f b) ≤ ∫⁻ t in Ioo a b, g t) :
    eVariationOn f (Icc (0 : ℝ) 1) ≤ ∫⁻ t in Icc (0 : ℝ) 1, g t := by
  rw [eVariationOn]
  refine iSup_le fun p => ?_
  rcases p with ⟨n, u, hmono, hmem⟩
  have hsum : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ≤
        ∫⁻ t in Ioc (u 0) (u k), g t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h0k : u 0 ≤ u k := hmono (Nat.zero_le k)
      have hkk : u k ≤ u (k + 1) := hmono (Nat.le_succ k)
      have h1 : edist (f (u (k + 1))) (f (u k)) ≤ ∫⁻ t in Ioc (u k) (u (k + 1)), g t := by
        rw [edist_comm, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hstep (u k) (u (k + 1)) (hmem k).1 hkk (hmem (k + 1)).2
      have hunion : Ioc (u 0) (u (k + 1)) = Ioc (u 0) (u k) ∪ Ioc (u k) (u (k + 1)) :=
        (Ioc_union_Ioc_eq_Ioc h0k hkk).symm
      have hdisj : Disjoint (Ioc (u 0) (u k)) (Ioc (u k) (u (k + 1))) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      calc
        ∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) +
            edist (f (u (k + 1))) (f (u k))
          ≤ (∫⁻ t in Ioc (u 0) (u k), g t) + ∫⁻ t in Ioc (u k) (u (k + 1)), g t :=
            add_le_add ih h1
        _ = ∫⁻ t in Ioc (u 0) (u (k + 1)), g t := by
            rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  refine (hsum n).trans (lintegral_mono_set ?_)
  intro t ht
  exact ⟨(hmem 0).1.trans ht.1.le, ht.2.trans (hmem n).2⟩

/-- Variation of a Lipschitz curve on `[0, 1]` is bounded by the Lipschitz constant. -/
theorem spacer_eVariationOn_le_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist (f a) (f b) ≤ C * |a - b|) :
    eVariationOn f (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal C := by
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      edist (f a) (f b) ≤ ∫⁻ _t in Ioo a b, ENNReal.ofReal C := by
    intro a b ha hab hb
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      edist_dist, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    have h := hlip a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at h
    exact h
  refine (spacer_eVariationOn_le_lintegral_of_interval_bound hstep).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one]

/-- Variation of a `Path.trans` concatenation is bounded by the sum of variations. -/
theorem spacer_eVariationOn_path_trans_le {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) (f : X → E) :
    eVariationOn (fun t => f ((γ₁.trans γ₂) t)) univ ≤
      eVariationOn (fun t => f (γ₁ t)) univ + eVariationOn (fun t => f (γ₂ t)) univ := by
  rw [param_disk_cross_path_eVariationOn (γ₁.trans γ₂) f,
    param_disk_cross_path_eVariationOn γ₁ f,
    param_disk_cross_path_eVariationOn γ₂ f]
  rw [← param_disk_cross_eVariationOn_split (fun t => f ((γ₁.trans γ₂).extend t))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  apply add_le_add
  · have hEq : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        f ((γ₁.trans γ₂).extend t) = f (γ₁.extend (2 * t)) := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have h2tI : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Path.extend_extends' _ ⟨t, htI⟩, Path.extend_extends' _ ⟨2 * t, h2tI⟩, Path.trans_apply]
      have hle : t ≤ (2 : ℝ)⁻¹ := by linarith [ht.2]
      simp [hle]
    rw [param_disk_cross_eVariationOn_congr hEq]
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (fun s => f (γ₁.extend s))
      (t := Icc (0 : ℝ) (1 / 2)) (fun t => 2 * t) (fun a _ b _ hab => by linarith)
    have himg : (fun t : ℝ => 2 * t) '' Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) 1 := by
      ext s
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨s / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [himg] at hcomp
    exact hcomp.le
  · have hEq : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        f ((γ₁.trans γ₂).extend t) = f (γ₂.extend (2 * t - 1)) := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩
      have h2tI : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Path.extend_extends' _ ⟨t, htI⟩, Path.extend_extends' _ ⟨2 * t - 1, h2tI⟩, Path.trans_apply]
      by_cases hhalf : t ≤ (2 : ℝ)⁻¹
      · have htEq : t = 1 / 2 := le_antisymm (by linarith) ht.1
        subst htEq
        rw [dite_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)]
        congr 1
        exact (congrArg γ₁ (Subtype.ext (by norm_num))).trans
          (γ₁.target.trans (γ₂.source.symm.trans (congrArg γ₂ (Subtype.ext (by norm_num)))))
      · simp [hhalf]
    rw [param_disk_cross_eVariationOn_congr hEq]
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (fun s => f (γ₂.extend s))
      (t := Icc (1 / 2 : ℝ) 1) (fun t => 2 * t - 1) (fun a _ b _ hab => by linarith)
    have himg : (fun t : ℝ => 2 * t - 1) '' Icc (1 / 2 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext s
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [himg] at hcomp
    exact hcomp.le

set_option backward.isDefEq.respectTransparency false in
/-- If `riemannianEDistOf (barrierRegularMetric hQ) p x < ENNReal.ofReal s`, then there is a
continuous path in `ball (0:ℂ) 1` from `p` to `x` whose Euclidean `Q`-variation is strictly less
than `ENNReal.ofReal s`. -/
theorem spacer_exists_path_eVariationOn_lt_of_riemannianEDistOf_lt
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {p x : barrierRegularLocus Q} {s : ℝ}
    (hdist : riemannianEDistOf (barrierRegularMetric hQ) p x < ENNReal.ofReal s) :
    ∃ γ : Path (p : ℂ) (x : ℂ), (∀ t, γ t ∈ ball (0 : ℂ) 1) ∧
      eVariationOn (fun t => (Q (γ t) : 𝔼)) univ < ENNReal.ofReal s := by
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let f : N → 𝔼 := fun w => (Q (w : ℂ) : 𝔼)
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) ∞ f :=
    euclidean_chart_restriction_smooth N (fun w => (Q w : 𝔼))
      (canonical_domain_extension_smoothOn hQ N (barrierRegularLocus_inside Q))
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : N → Type _) := ⟨g.toRiemannianMetric⟩
  have hsmall : Manifold.riemannianEDist 𝓘(ℝ, ℂ) p x < ENNReal.ofReal s := hdist
  obtain ⟨γ, hγp, hγx, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hsmall
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      edist (f (γ a)) (f (γ b)) ≤
        ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t (1 : ℝ)‖ₑ := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    have hbound := edist_comp_le_lintegral_of_metric_mfderiv_bound g hab zero_le_one
      (hγ.mono hsub) (fun t _ => (hf.of_le (by simp)).contMDiffAt)
      (fun t _ v => by
        rw [one_mul]
        let w : 𝔼 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) f (γ t) v
        have hinner : inner ℝ w w = g.inner (γ t) v v := rfl
        have hnorm : @Norm.norm 𝔼 _ w = Real.sqrt (g.inner (γ t) v v) := by
          rw [← hinner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
        exact le_of_eq hnorm)
    rw [ENNReal.ofReal_one, one_mul] at hbound
    refine hbound.trans (le_of_eq (lintegral_congr fun t => ?_))
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hvar : eVariationOn (fun t => f (γ t)) (Icc (0 : ℝ) 1) < ENNReal.ofReal s := by
    refine (spacer_eVariationOn_le_lintegral_of_interval_bound hstep).trans_lt ?_
    rwa [← pathELength_eq_lintegral_mfderiv_Icc]
  let γPath : Path (p : ℂ) (x : ℂ) :=
    { toFun := fun t => (γ (t : ℝ) : ℂ)
      continuous_toFun := continuous_subtype_val.comp
        (hγ.continuousOn.comp_continuous continuous_subtype_val fun t => t.2)
      source' := by simp [hγp]
      target' := by simp [hγx] }
  refine ⟨γPath, fun t => barrierRegularLocus_inside Q (γ (t : ℝ)).2, ?_⟩
  rw [param_disk_cross_path_eVariationOn γPath (fun z => (Q z : 𝔼))]
  have hcongr : ∀ t ∈ Icc (0 : ℝ) 1, (Q (γPath.extend t) : 𝔼) = f (γ t) := by
    intro t ht
    rw [Path.extend_extends' γPath ⟨t, ht⟩]
    rfl
  rwa [param_disk_cross_eVariationOn_congr hcongr]

/-! ## Core Node H15 bridge: boundary distance + `T_I` ⇒ compact intrinsic balls -/

/-- **Core H15 bridge (`spacer_compact_intrinsic_ball_of_boundary_distance`).**
Under unconditional `T_I` (`(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1`) and
`SmoothDiskExtension`, if every parameter path from `p` to `sphere (0:ℂ) 1` has Euclidean
`Q`-variation at least `D` with `2 * R < D`, then the closed intrinsic `2R`-ball around `p` in
`barrierRegularLocus Q` is compact. -/
theorem spacer_compact_intrinsic_ball_of_boundary_distance
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (p : barrierRegularLocus Q) {R D : ℝ} (hR : 0 ≤ R) (h2RD : 2 * R < D)
    (hdist : ∀ (b : ℂ) (ν : Path (p : ℂ) b), b ∈ sphere (0 : ℂ) 1 →
      (∀ t, ν t ∈ closedBall (0 : ℂ) 1) →
      ENNReal.ofReal D ≤
        eVariationOn (fun t => coordinateToEuclidean (surfaceCartesianEquiv (Q (ν t) : 𝔼))) univ) :
    IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R)} := by
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  set B : Set N := {x : N | riemannianEDistOf g p x ≤ ENNReal.ofReal (2 * R)} with hBdef
  -- Step 1: `B` is closed in `N`
  have closedB : IsClosed B := by
    rw [← isOpen_compl_iff]
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : N → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : N → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hgt : ENNReal.ofReal (2 * R) < riemannianEDistOf g p z := by
      simpa only [hBdef, mem_compl_iff, mem_ofPred_eq, not_le] using hz
    obtain ⟨δ', hδ', hzδ'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hgt
    have hlocal := eventually_riemannianEDist_lt 𝓘(ℝ, ℂ) z
      (c := (δ' : ℝ≥0∞)) (by exact_mod_cast hδ')
    filter_upwards [hlocal] with w hw
    show ¬ riemannianEDistOf g p w ≤ ENNReal.ofReal (2 * R)
    intro hle
    have htri : riemannianEDistOf g p z ≤ riemannianEDistOf g p w + riemannianEDistOf g z w := by
      rw [riemannianEDistOf_comm g z w]
      exact riemannianEDistOf_triangle g p w z
    have h1 : riemannianEDistOf g p w + riemannianEDistOf g z w < riemannianEDistOf g p z :=
      calc
        riemannianEDistOf g p w + riemannianEDistOf g z w
          ≤ ENNReal.ofReal (2 * R) + riemannianEDistOf g z w := add_le_add hle le_rfl
        _ < ENNReal.ofReal (2 * R) + (δ' : ℝ≥0∞) :=
            ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hw
        _ < riemannianEDistOf g p z := hzδ'
    exact not_le_of_gt h1 htri
  -- Step 2: Euclidean Lipschitz constant of `Q` on `closedBall 0 1`
  obtain ⟨L, hL0, hLip⟩ := spacer_euclidean_lipschitz_of_smoothDiskExtension hQ
  set δ : ℝ := min ((D - 2 * R) / (2 * (L + 1))) (1 / 2) with hδdef
  have hδpos : 0 < δ := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hLδ : L * δ < (D - 2 * R) / 2 := by
    have h1 : δ ≤ (D - 2 * R) / (2 * (L + 1)) := min_le_left _ _
    have hL1 : 0 < L + 1 := by linarith
    have h2 : L * δ ≤ L * ((D - 2 * R) / (2 * (L + 1))) :=
      mul_le_mul_of_nonneg_left h1 hL0
    have h3 : L * ((D - 2 * R) / (2 * (L + 1))) < (D - 2 * R) / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    exact h2.trans_lt h3
  set r : ℝ := 1 - δ with hrdef
  have hrlt : r < 1 := by linarith
  -- Step 3: every `x ∈ B` satisfies `‖(x : ℂ)‖ ≤ r`
  have insideR : ∀ x ∈ B, (x : ℂ) ∈ closedBall (0 : ℂ) r := by
    intro x hx
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hxnorm_pos : 0 < ‖(x : ℂ)‖ := by linarith
    have hxlt1 : ‖(x : ℂ)‖ < 1 := mem_ball_zero_iff.mp (barrierRegularLocus_inside Q x.2)
    have hgap : 1 - ‖(x : ℂ)‖ < δ := by linarith
    have hs : 0 < (D + 2 * R) / 2 := by linarith
    have hlt : riemannianEDistOf g p x < ENNReal.ofReal ((D + 2 * R) / 2) :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).mpr (by linarith))
    obtain ⟨γ₁, hγ₁ball, hvar₁⟩ :=
      spacer_exists_path_eVariationOn_lt_of_riemannianEDistOf_lt hQ hlt
    -- Radial segment from `x` to `b = x / ‖x‖ ∈ sphere 0 1`
    let b : ℂ := ((‖(x : ℂ)‖⁻¹ : ℝ) : ℂ) * (x : ℂ)
    have hbSphere : b ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖((‖(x : ℂ)‖⁻¹ : ℝ) : ℂ) * (x : ℂ)‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxnorm_pos.le),
        inv_mul_cancel₀ hxnorm_pos.ne']
    have hbx : ‖b - (x : ℂ)‖ = 1 - ‖(x : ℂ)‖ := by
      have hfactor : b - (x : ℂ) = (((‖(x : ℂ)‖⁻¹ - 1 : ℝ) : ℂ)) * (x : ℂ) := by
        simp only [b, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnonneg : 0 ≤ ‖(x : ℂ)‖⁻¹ - 1 := by
        rw [sub_nonneg, one_le_inv₀ hxnorm_pos]
        exact hxlt1.le
      rw [abs_of_nonneg hnonneg, sub_mul, inv_mul_cancel₀ hxnorm_pos.ne', one_mul]
    let seg : Path (x : ℂ) b :=
      { toFun := fun t => (1 - (t : ℝ)) • (x : ℂ) + (t : ℝ) • b
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hsegDisk : ∀ t : unitInterval, seg t ∈ closedBall (0 : ℂ) 1 := fun t =>
      (convex_closedBall (0 : ℂ) 1) (ball_subset_closedBall (barrierRegularLocus_inside Q x.2))
        (sphere_subset_closedBall hbSphere) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
    have hvar₂ : eVariationOn (fun t => (Q (seg t) : 𝔼)) univ ≤
        ENNReal.ofReal (L * (1 - ‖(x : ℂ)‖)) := by
      rw [param_disk_cross_path_eVariationOn seg (fun z => (Q z : 𝔼))]
      apply spacer_eVariationOn_le_of_lipschitz (mul_nonneg hL0 (by linarith))
      intro t₁ ht₁ t₂ ht₂
      rw [Path.extend_extends' seg ⟨t₁, ht₁⟩, Path.extend_extends' seg ⟨t₂, ht₂⟩, dist_eq_norm]
      have h1 := hLip _ (hsegDisk ⟨t₁, ht₁⟩) _ (hsegDisk ⟨t₂, ht₂⟩)
      have hdiff : seg ⟨t₁, ht₁⟩ - seg ⟨t₂, ht₂⟩ = (t₁ - t₂) • (b - (x : ℂ)) := by
        show ((1 - t₁) • (x : ℂ) + t₁ • b) - ((1 - t₂) • (x : ℂ) + t₂ • b) =
          (t₁ - t₂) • (b - (x : ℂ))
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, hbx] at h1
      linarith
    -- Concatenate `γ₁` and `seg`
    let ν : Path (p : ℂ) b := γ₁.trans seg
    have hνDisk : ∀ t, ν t ∈ closedBall (0 : ℂ) 1 := by
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact ball_subset_closedBall (hγ₁ball _)
      · exact hsegDisk _
    have htotal : eVariationOn (fun t => (Q (ν t) : 𝔼)) univ < ENNReal.ofReal D := by
      have hsum := spacer_eVariationOn_path_trans_le γ₁ seg (fun z => (Q z : 𝔼))
      set v₁ : ℝ≥0∞ := eVariationOn (fun t => (Q (γ₁ t) : 𝔼)) univ
      set v₂ : ℝ≥0∞ := eVariationOn (fun t => (Q (seg t) : 𝔼)) univ
      have h2lt : v₂ ≤ ENNReal.ofReal ((D - 2 * R) / 2) :=
        hvar₂.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hgap.le hL0).trans hLδ.le))
      have hadd : v₁ + v₂ < ENNReal.ofReal ((D + 2 * R) / 2) + ENNReal.ofReal ((D - 2 * R) / 2) :=
        calc
          v₁ + v₂ ≤ v₁ + ENNReal.ofReal ((D - 2 * R) / 2) := add_le_add le_rfl h2lt
          _ < ENNReal.ofReal ((D + 2 * R) / 2) + ENNReal.ofReal ((D - 2 * R) / 2) :=
              ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hvar₁
      rw [← ENNReal.ofReal_add hs.le (by linarith),
        show (D + 2 * R) / 2 + (D - 2 * R) / 2 = D by ring] at hadd
      exact hsum.trans_lt hadd
    have hlower := hdist b ν hbSphere hνDisk
    have hEqFun : (fun t => coordinateToEuclidean (surfaceCartesianEquiv (Q (ν t) : 𝔼))) =
        fun t => (Q (ν t) : 𝔼) := by
      funext t
      exact surfaceEuclidean_toCartesian _
    rw [hEqFun] at hlower
    exact not_le_of_gt htotal hlower
  -- Step 4: `B` is a closed subset of the compact preimage of `closedBall 0 r` inside `N`
  have hSubN : closedBall (0 : ℂ) r ⊆ range (Subtype.val : N → ℂ) := by
    intro z hz
    have hzN : z ∈ (N : Set ℂ) := by
      rw [hReg]
      exact closedBall_subset_ball hrlt hz
    exact ⟨⟨z, hzN⟩, rfl⟩
  have hKcomp : IsCompact ((Subtype.val : N → ℂ) ⁻¹' closedBall (0 : ℂ) r) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall (0 : ℂ) r) hSubN
  exact hKcomp.of_isClosed_subset closedB insideR

/-! ## Recovery distance for BOTH odd and even `N ≥ 1` (including `N = 4`) -/

/-- Horizontal π-rotation `(x₁, x₂, x₃) ↦ (-x₁, -x₂, x₃)` on `Fin 3 → ℝ`. -/
def spacerHorizontalPiRot (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if i = 2 then v 2 else -v i

theorem spacerHorizontalPiRot_continuous : Continuous spacerHorizontalPiRot :=
  continuous_pi fun i => by
    unfold spacerHorizontalPiRot
    split_ifs
    · exact continuous_apply 2
    · exact (continuous_apply i).neg

theorem spacerHorizontalPiRot_proj (v : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (spacerHorizontalPiRot v) = -(spatialGraphProjection 0 1 v) := by
  apply Complex.ext
  · change (if (0 : Fin 3) = 2 then v 2 else -v 0) = -v 0; simp
  · change (if (1 : Fin 3) = 2 then v 2 else -v 1) = -v 1; simp

theorem spacerHorizontalPiRot_edist (v w : Fin 3 → ℝ) :
    edist (coordinateToEuclidean (spacerHorizontalPiRot v))
      (coordinateToEuclidean (spacerHorizontalPiRot w)) =
    edist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  congr 1
  have hsq : ‖coordinateToEuclidean (spacerHorizontalPiRot v - spacerHorizontalPiRot w)‖ ^ 2 =
      ‖coordinateToEuclidean (v - w)‖ ^ 2 := by
    rw [param_disk_cross_euclid_sq, param_disk_cross_euclid_sq]
    simp only [Pi.sub_apply, spacerHorizontalPiRot]
    norm_num
    ring
  nlinarith [norm_nonneg (coordinateToEuclidean (spacerHorizontalPiRot v - spacerHorizontalPiRot w)),
    norm_nonneg (coordinateToEuclidean (v - w))]

theorem spacer_polar_shift_add_pi (r θ : ℝ) :
    -(param_disk_minp_polar (r, θ + Real.pi)) = param_disk_minp_polar (r, θ) := by
  simp only [param_disk_minp_polar, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

theorem spacer_polar_shift_sub_pi (r θ : ℝ) :
    -(param_disk_minp_polar (r, θ - Real.pi)) = param_disk_minp_polar (r, θ) := by
  simp only [param_disk_minp_polar, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    Complex.exp_pi_mul_I]
  ring

/-- Re-anchoring a `param_disk_recov_escape` continuum to any angle on the inner edge of the strip. -/
theorem spacer_recov_escape_reanchor {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {s θ₁ θ₂ : ℝ}
    (strip : param_disk_minp_strip F φ s (2 * s) θ₁ θ₂) {Near : Set ℂ}
    {θη θ' : ℝ} (hθη : θη ∈ Icc θ₁ θ₂) (hθ' : θ' ∈ Icc θ₁ θ₂)
    (eta : param_disk_recov_escape F Near s (φ (s, θη))) :
    param_disk_recov_escape F Near s (φ (s, θ')) := by
  obtain ⟨K, connK, startK, eK, nearK, radK⟩ := eta
  let E : Set ℂ := φ '' ({s} ×ˢ Icc θ₁ θ₂)
  have subE : {s} ×ˢ Icc θ₁ θ₂ ⊆ Icc s (2 * s) ×ˢ Icc θ₁ θ₂ :=
    prod_mono (singleton_subset_iff.mpr ⟨le_rfl, by linarith [strip.pos]⟩) subset_rfl
  have connE : IsPreconnected E :=
    ((convex_singleton s).prod (convex_Icc θ₁ θ₂)).isPreconnected.image φ (strip.cont.mono subE)
  have h1 : φ (s, θη) ∈ E := mem_image_of_mem φ ⟨mem_singleton s, hθη⟩
  have h2 : φ (s, θ') ∈ E := mem_image_of_mem φ ⟨mem_singleton s, hθ'⟩
  refine ⟨K ∪ E, connK.union (φ (s, θη)) startK h1 connE, Or.inr h2, ?_, ?_, ?_⟩
  · obtain ⟨e, heK, heS⟩ := eK
    exact ⟨e, Or.inl heK, heS⟩
  · rintro z ⟨hz | ⟨x, hx, rfl⟩, hzS⟩
    · exact nearK ⟨hz, hzS⟩
    · exfalso
      have hlt := mem_ball_zero_iff.mp (strip.disk (subE hx))
      have heq := mem_sphere_zero_iff_norm.mp hzS
      linarith
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact radK z hz
    · rw [param_disk_minp_strip_radius strip (subE hx), mem_singleton_iff.mp hx.1]

/-- **Recovery distance for ALL `N ≥ 1` (both odd and even, including `N = 4`).**
Extends `param_disk_recov_lemmaII38_distance` to every positive natural `N ≥ 1`: for odd `N` it
invokes `param_disk_recov_lemmaII38_distance` directly; for even `N ≥ 2` it applies a horizontal
π-rotation and `±π` angle shifts to reduce to the odd strip `N - 1 ≥ 1`. -/
theorem spacer_recov_lemmaII38_distance_any {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0 : ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη)))
    {φc : ℝ × ℝ → ℂ} {A : Set (ℝ × ℝ)}
    (subA : A ⊆ Icc (2 * s) (3 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (radialA : ∀ x ∈ A, ∀ r ∈ Icc (2 * s) x.1, (r, x.2) ∈ A)
    (contA : ContinuousOn φc A) (diskA : MapsTo φc A (ball (0 : ℂ) 1))
    (glueA : ∀ x ∈ A, x.1 = 2 * s → φc x = φ x)
    (polarA : ∀ x ∈ A, spatialGraphProjection 0 1 (F (φc x)) = param_disk_minp_polar x)
    {x : ℝ × ℝ} {p : ℂ}
    (hp : (x ∈ A ∧ p = φc x) ∨
      (x ∈ Icc (7 * s / 4) (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) ∧ p = φ x))
    {q : ℂ} (nearQ : q ∈ Near) (ν : Path p q) (inDisk : ∀ t, ν t ∈ closedBall (0 : ℂ) 1) :
    ENNReal.ofReal (min (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | oddN
  · -- Even `N = m + m ≥ 2`; set `M = N - 1`, which is odd and `≥ 1`
    have hN2 : 2 ≤ N := by omega
    set M : ℕ := N - 1 with hMdef
    have oddM : Odd M := ⟨m - 1, by omega⟩
    have hMN : (M : ℝ) + 1 = (N : ℝ) := by
      have : M + 1 = N := by omega
      exact_mod_cast this
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hπ : 0 < Real.pi := Real.pi_pos
    let F' : ℂ → Fin 3 → ℝ := fun z => spacerHorizontalPiRot (F z)
    have contF' : ContinuousOn F' (closedBall (0 : ℂ) 1) :=
      spacerHorizontalPiRot_continuous.comp_continuousOn continuousF
    have harmF' : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F' w 0) z := by
      intro z hz
      have hneg : (fun w => F' w 0) = fun w => -(F w 0) := by
        funext w; simp [F', spacerHorizontalPiRot]
      rw [hneg]
      exact (harmonic₁ z hz).neg
    have nearSlab' : ∀ z ∈ Near, |F' z 0| ≤ a := by
      intro z hz
      have h0 : F' z 0 = -(F z 0) := by simp [F', spacerHorizontalPiRot]
      rw [h0, abs_neg]
      exact nearSlab z hz
    have h0mem : (0 : ℝ) ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) :=
      ⟨by nlinarith only [hMN, hMge1, hπ], by nlinarith only [hMN, hMge1, hπ]⟩
    have eta0 : param_disk_recov_escape F' Near s (φ (s, 0)) := by
      obtain ⟨K, connK, startK, eK, nearK, radK⟩ :=
        spacer_recov_escape_reanchor strip hθη h0mem eta
      refine ⟨K, connK, startK, eK, nearK, fun z hz => ?_⟩
      rw [spacerHorizontalPiRot_proj, norm_neg]
      exact radK z hz
    have hvarEq : eVariationOn (fun t => coordinateToEuclidean (F' (ν t))) univ =
        eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
      unfold eVariationOn
      refine iSup_congr fun p => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact spacerHorizontalPiRot_edist (F (ν (p.2.1 (i + 1)))) (F (ν (p.2.1 i)))
    rw [← hvarEq]
    -- Helper for shift `σ ∈ {+π, -π}`
    have applyShift : ∀ (σ : ℝ), (σ = Real.pi ∨ σ = -Real.pi) →
        (∀ θ ∈ Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi),
          θ + σ ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) →
        (-σ ∈ Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi)) →
        (x.2 - σ ∈ Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi)) →
        ENNReal.ofReal (min (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a))) ≤
          eVariationOn (fun t => coordinateToEuclidean (F' (ν t))) univ := by
      intro σ hσ hshift hθη' hx'
      let sh : ℝ × ℝ → ℝ × ℝ := fun y => (y.1, y.2 + σ)
      let φ' : ℝ × ℝ → ℂ := φ ∘ sh
      have hshCont : Continuous sh := continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hshSub : Icc s (2 * s) ×ˢ Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi) ⊆
          sh ⁻¹' (Icc s (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) :=
        fun y hy => ⟨hy.1, hshift y.2 hy.2⟩
      have hshOpenSub : Ioo s (2 * s) ×ˢ Ioo (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi) ⊆
          sh ⁻¹' (Ioo s (2 * s) ×ˢ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) := by
        intro y hy
        refine ⟨hy.1, ?_⟩
        rcases hσ with rfl | rfl <;> constructor <;>
          nlinarith only [hMN, hMge1, hπ, hy.2.1, hy.2.2]
      have hpolarShift : ∀ y : ℝ × ℝ, -(param_disk_minp_polar (sh y)) = param_disk_minp_polar y := by
        intro y
        rcases hσ with rfl | rfl
        · exact spacer_polar_shift_add_pi y.1 y.2
        · simpa only [sh, ← sub_eq_add_neg] using spacer_polar_shift_sub_pi y.1 y.2
      have strip' : param_disk_minp_strip F' φ' s (2 * s)
          (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi) :=
        { pos := strip.pos
          radii := strip.radii
          angles := by nlinarith only [hMge1, hπ]
          cont := strip.cont.comp hshCont.continuousOn hshSub
          inj := fun y₁ hy₁ y₂ hy₂ heq => by
            have h := strip.inj (hshSub hy₁) (hshSub hy₂) heq
            have h1 : (sh y₁).1 = (sh y₂).1 := congrArg Prod.fst h
            have h2 : (sh y₁).2 = (sh y₂).2 := congrArg Prod.snd h
            exact Prod.ext h1 (add_right_cancel h2)
          disk := fun y hy => strip.disk (hshSub hy)
          isOpenAt := fun y hy W hW => by
            have himg : φ' '' W = φ '' (sh '' W) := image_comp φ sh W
            rw [himg]
            let hshHomeo : Homeomorph (ℝ × ℝ) (ℝ × ℝ) :=
              Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.addRight σ)
            have hfun : (hshHomeo : ℝ × ℝ → ℝ × ℝ) = sh := by
              funext z
              rfl
            have hshW : sh '' W ∈ 𝓝 (sh y) := by
              rw [← hfun]
              exact hshHomeo.isOpenMap.image_mem_nhds hW
            exact strip.isOpenAt (sh y) (hshOpenSub hy) (sh '' W) hshW
          polar := fun y hy => by
            change spatialGraphProjection 0 1 (spacerHorizontalPiRot (F (φ (sh y)))) = _
            rw [spacerHorizontalPiRot_proj, strip.polar (sh y) (hshSub hy), hpolarShift y] }
      let A' : Set (ℝ × ℝ) :=
        {y | sh y ∈ A ∧ y.2 ∈ Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi)}
      let φc' : ℝ × ℝ → ℂ := φc ∘ sh
      have hsubA' : A' ⊆ Icc (2 * s) (3 * s) ×ˢ
          Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi) :=
        fun y hy => ⟨(subA hy.1).1, hy.2⟩
      have hradA' : ∀ y ∈ A', ∀ r ∈ Icc (2 * s) y.1, (r, y.2) ∈ A' := fun y hy r hr =>
        ⟨radialA (sh y) hy.1 r hr, hy.2⟩
      have hcontA' : ContinuousOn φc' A' := contA.comp hshCont.continuousOn fun _ hy => hy.1
      have hdiskA' : MapsTo φc' A' (ball (0 : ℂ) 1) := fun _ hy => diskA hy.1
      have hglueA' : ∀ y ∈ A', y.1 = 2 * s → φc' y = φ' y := fun y hy hr => glueA (sh y) hy.1 hr
      have hpolarA' : ∀ y ∈ A',
          spatialGraphProjection 0 1 (F' (φc' y)) = param_disk_minp_polar y := by
        intro y hy
        change spatialGraphProjection 0 1 (spacerHorizontalPiRot (F (φc (sh y)))) = _
        rw [spacerHorizontalPiRot_proj, polarA (sh y) hy.1, hpolarShift y]
      have heta' : param_disk_recov_escape F' Near s (φ' (s, -σ)) := by
        have heq : φ' (s, -σ) = φ (s, 0) := by simp [φ', sh]
        rwa [heq]
      have hx'sh : sh (x.1, x.2 - σ) = x := Prod.ext rfl (sub_add_cancel x.2 σ)
      have hp' : ((x.1, x.2 - σ) ∈ A' ∧ p = φc' (x.1, x.2 - σ)) ∨
          ((x.1, x.2 - σ) ∈ Icc (7 * s / 4) (2 * s) ×ˢ
            Icc (-((M : ℝ) * Real.pi)) ((M : ℝ) * Real.pi) ∧ p = φ' (x.1, x.2 - σ)) := by
        rcases hp with ⟨hxA, rfl⟩ | ⟨hxD, rfl⟩
        · exact Or.inl ⟨⟨by rwa [hx'sh], hx'⟩, by simp [φc', hx'sh]⟩
        · exact Or.inr ⟨⟨hxD.1, hx'⟩, by simp [φ', hx'sh]⟩
      exact param_disk_recov_lemmaII38_distance contF' harmF' oddM strip' nearSphere connNear
        nearSlab' hθη' heta' hsubA' hradA' hcontA' hdiskA' hglueA' hpolarA' hp' nearQ ν inDisk
    have hx2 : x.2 ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
      rcases hp with ⟨hxA, _⟩ | ⟨hxD, _⟩
      · exact (subA hxA).2
      · exact hxD.2
    rcases le_total 0 x.2 with hxpos | hxneg
    · exact applyShift Real.pi (Or.inl rfl)
        (fun θ hθ => ⟨by nlinarith only [hMN, hMge1, hπ, hθ.1],
          by nlinarith only [hMN, hMge1, hπ, hθ.2]⟩)
        ⟨by nlinarith only [hMge1, hπ], by nlinarith only [hMge1, hπ]⟩
        ⟨by nlinarith only [hMge1, hπ, hxpos], by nlinarith only [hMN, hπ, hx2.2]⟩
    · exact applyShift (-Real.pi) (Or.inr rfl)
        (fun θ hθ => ⟨by nlinarith only [hMN, hMge1, hπ, hθ.1],
          by nlinarith only [hMN, hMge1, hπ, hθ.2]⟩)
        ⟨by nlinarith only [hMge1, hπ], by nlinarith only [hMge1, hπ]⟩
        ⟨by nlinarith only [hMN, hπ, hx2.1], by nlinarith only [hMge1, hπ, hxneg]⟩
  · exact param_disk_recov_lemmaII38_distance continuousF harmonic₁ oddN strip nearSphere connNear
      nearSlab hθη eta subA radialA contA diskA glueA polarA hp nearQ ν inDisk

/-! ## Discharging `swept` for Lemma II.3.8-R1 and Cor II.3.1-R1 -/

/-- **Node H15 (Lemma II.3.8-R1 `swept`).** Under unconditional `T_I`
(`(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1`), for ANY `N ≥ 1` (odd or even, including
`N = 4`), every point `p` of the glued strip over `[7s/4, 3s] × [-Nπ, Nπ]` satisfying
`2 * R < min (x.1 - 3s/2) (min (3s/2 - a) (min (7s/4 - a) (Rf - ‖Q p‖)))` has a compact closed
intrinsic `2R`-ball in `barrierRegularLocus Q`. -/
theorem spacer_swept_of_recovery_distance
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (strip : param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φ s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a Rf : ℝ}
    (nearSlab : ∀ z ∈ Near, |surfaceCartesianEquiv (Q z : 𝔼) 0| ≤ a)
    (farBig : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → Rf ≤ ‖(Q z : 𝔼)‖)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (eta : param_disk_recov_escape (fun z => surfaceCartesianEquiv (Q z : 𝔼)) Near s (φ (s, θη)))
    {φc : ℝ × ℝ → ℂ} {A : Set (ℝ × ℝ)}
    (subA : A ⊆ Icc (2 * s) (3 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (radialA : ∀ x ∈ A, ∀ r ∈ Icc (2 * s) x.1, (r, x.2) ∈ A)
    (contA : ContinuousOn φc A) (diskA : MapsTo φc A (ball (0 : ℂ) 1))
    (glueA : ∀ x ∈ A, x.1 = 2 * s → φc x = φ x)
    (polarA : ∀ x ∈ A,
      spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (φc x) : 𝔼)) = param_disk_minp_polar x)
    {x : ℝ × ℝ} (p : barrierRegularLocus Q)
    (hp : (x ∈ A ∧ (p : ℂ) = φc x) ∨
      (x ∈ Icc (7 * s / 4) (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) ∧
        (p : ℂ) = φ x))
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : 2 * R < min (min (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a)))
      (Rf - ‖(Q (p : ℂ) : 𝔼)‖)) :
    IsCompact {y : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p y ≤ ENNReal.ofReal (2 * R)} := by
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have contF : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, openO, subO, smoothQ⟩ := hQ
    have hcontQ : ContinuousOn (fun z => (Q z : 𝔼)) (closedBall (0 : ℂ) 1) :=
      ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    exact surfaceCartesianEquiv.continuous.comp_continuousOn hcontQ
  have harm₁ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F w 0) z := fun z hz =>
    ((harmonic z hz).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  refine spacer_compact_intrinsic_ball_of_boundary_distance hQ hReg p hR hbound ?_
  intro b ν hbSphere hνDisk
  by_cases hbNear : b ∈ Near
  · have hnear := spacer_recov_lemmaII38_distance_any contF harm₁ hN strip nearSphere connNear
      nearSlab hθη eta subA radialA contA diskA glueA polarA hp hbNear ν hνDisk
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hnear
  · have hfar := param_disk_recov_far_length (F := F) (Far := sphere (0 : ℂ) 1 \ Near) (Rf := Rf)
      (fun z hz => by
        have heq : coordinateToEuclidean (F z) = (Q z : 𝔼) := surfaceEuclidean_toCartesian _
        rw [heq]
        exact farBig z hz.1 hz.2)
      ⟨hbSphere, hbNear⟩ ν
    have heqP : coordinateToEuclidean (F (p : ℂ)) = (Q (p : ℂ) : 𝔼) :=
      surfaceEuclidean_toCartesian _
    rw [heqP] at hfar
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hfar

/-- **Node H15 (Cor II.3.1-R1 `swept`).** Under unconditional `T_I`, combines
`spacer_compact_intrinsic_ball_of_boundary_distance` with `param_disk_cross_D` to prove
compactness of closed intrinsic `2R`-balls in `barrierRegularLocus Q` for points reached from `γ₂`
by a short path in `{|Π| > ρ}`. -/
theorem spacer_swept_of_crosscut_D
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φ r₂ R₂
      (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi))
    {Near : Set ℂ} (nearSub : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a Rf : ℝ}
    (near : ∀ w ∈ Near, surfaceCartesianEquiv (Q w : 𝔼) 0 ≤ a)
    (farBound : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖(Q w : 𝔼)‖)
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) {K : Set ℂ}
    (connK : IsPreconnected K) (startK : φ (r₂, θη) ∈ K) {e : ℂ} (eK : e ∈ K)
    (sphereE : e ∈ sphere (0 : ℂ) 1)
    (subK : K ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))‖ ≤ r₂})
    (etaNear : K ∩ sphere (0 : ℂ) 1 ⊆ Near)
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂) (ha : a < 3 * ρ / 4)
    {i₂ i₃ kM kP : ℤ} {M : ℕ} (hM : 1 ≤ M) (low : 0 ≤ i₂) (gap₁ : i₂ + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ i₃) (high : i₃ ≤ (m₀ : ℤ) - 1)
    {θp : ℝ} (hθp : θp ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    (p : barrierRegularLocus Q) (πp : Path (φ (ρ, θp)) (p : ℂ))
    (diskπ : ∀ t, πp t ∈ ball (0 : ℂ) 1)
    (outπ : ∀ t, t ≠ 0 →
      ρ < ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (πp t) : 𝔼))‖)
    {L : ℝ}
    (lengthπ : eVariationOn (fun t => (Q (πp t) : 𝔼)) univ ≤ ENNReal.ofReal L)
    (shortπ : L < ((M : ℝ) - 1) * ρ)
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : 2 * R < min (((M : ℝ) - 1) * ρ - L)
      (min (Rf - ‖(Q (p : ℂ) : 𝔼)‖)
        (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (p : ℂ) : 𝔼))‖ - ρ))) :
    IsCompact {y : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p y ≤ ENNReal.ofReal (2 * R)} := by
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have contF : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    have hcontQ : ContinuousOn (fun z => (Q z : 𝔼)) (closedBall (0 : ℂ) 1) :=
      ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    exact surfaceCartesianEquiv.continuous.comp_continuousOn hcontQ
  have harm₁ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F w 0) z := fun z hz =>
    ((harmonic z hz).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  have heqEuclid : ∀ z : ℂ, coordinateToEuclidean (F z) = (Q z : 𝔼) :=
    fun z => surfaceEuclidean_toCartesian _
  refine spacer_compact_intrinsic_ball_of_boundary_distance hQ hReg p hR hbound ?_
  intro b ν hbSphere hνDisk
  have hD := param_disk_cross_D contF harm₁ strip nearSub connNear near
    (fun w hwS hwN => by rw [heqEuclid]; exact farBound w hwS hwN)
    hθη connK startK eK sphereE subK etaNear inner outer ha hM low gap₁ order gap₂ high
    hθp πp diskπ outπ
    (by
      have hcongr : (fun t => coordinateToEuclidean (F (πp t))) = fun t => (Q (πp t) : 𝔼) := by
        funext t; exact heqEuclid _
      rwa [hcongr])
    shortπ hbSphere ν hνDisk
  rwa [heqEuclid (p : ℂ)] at hD

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacer_euclidean_lipschitz_of_smoothDiskExtension
#print axioms TwoAxisHelicoid.spacer_eVariationOn_le_lintegral_of_interval_bound
#print axioms TwoAxisHelicoid.spacer_exists_path_eVariationOn_lt_of_riemannianEDistOf_lt
#print axioms TwoAxisHelicoid.spacer_compact_intrinsic_ball_of_boundary_distance
#print axioms TwoAxisHelicoid.spacer_recov_lemmaII38_distance_any
#print axioms TwoAxisHelicoid.spacer_swept_of_recovery_distance
#print axioms TwoAxisHelicoid.spacer_swept_of_crosscut_D
