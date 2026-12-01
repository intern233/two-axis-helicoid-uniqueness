import TwoAxisHelicoid.LemmaOneTenReduction
import TwoAxisHelicoid.LemmaOneTenRadoMaximum
import TwoAxisHelicoid.LemmaOneTenRadoContact
import TwoAxisHelicoid.LemmaOneTenRadoLoop
import TwoAxisHelicoid.LemmaOneTenRadoGraph
import TwoAxisHelicoid.LemmaOneTenRadoFrame
import TwoAxisHelicoid.LemmaOneTenRadoHeinz
import TwoAxisHelicoid.MinimalGraphSeparationEquation

/-!
# CM II Lemma 1.10: Radó and Heinz (steps B4 and C)

This module proves the planar Radó core `PlanarLemmaOneTenCore 3072` of CM II Lemma 1.10 from the
output of the topological steps T1–T5 (the level circle `Γ₀ ⊆ Π⁻¹(∂D_{2s})` is one-valued over
`∂D_{2s}` and bounds a disk `Ω ∋ 0` inside `D_{8s}`):

* `lemma110_rado_vertical_core` (vertical frame, `F 0 = 0`, `e = e₃`):
  1. the curve `F(Γ₀)` is a smooth embedded loop over the circle (`lemma110_rado_level_loop`);
  2. the Morrey disk spanning it is a minimal graph `v` over `D̄_{2s}`, continuous up to the
     boundary, analytic and minimal inside (`lemma110_rado_morrey_graph`);
  3. `|Π F| < 2s` on `Ω` (strong maximum principle for the harmonic functions `⟨Π F, u⟩` in
     conformal parameters, `lemma110_rado_linear_contact`);
  4. `H = h - v ∘ Π F` vanishes on `∂Ω` and is locally constant at interior extrema
     (one-sided contact of translated graphs, `lemma110_rado_graph_contact`; this is CM's
     "translate the graph above and slide it down to the first point of contact"), hence
     `F(Ω) ⊆ graph v` (`lemma110_rado_zero_of_frontier`);
  5. `D_{2s} ⊆ Ω`, and Heinz (`lemma110_rado_graph_curvature`) gives `κ ≤ 3072 / s` on `D_s`.
* `lemma110_rado_core_of_level_disk`: the same in the original frame of `PlanarLemmaOneTenCore`,
  after a proper rotation taking `e` to `e₃` (`disk_frame_with_prescribed_halfspace`).
* `lemma110_rado_level_disk_topology`: the T1–T5 output as a statement about all data of the
  planar core; `lemma110_rado_planar_core`: it implies `PlanarLemmaOneTenCore 3072`, hence (by
  `lemma_one_ten_of_planar_core`, `corollary_one_eighteen_of_planar_core`) CM II Lemma 1.10 and
  Corollary 1.18.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Metric Topology Complex Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix

/-- **Steps B4 and C of CM II Lemma 1.10 in the vertical frame.** -/
theorem lemma110_rado_vertical_core {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {κ : ℂ → ℝ} {s : ℝ} (hs : 0 < s) (h : GaussPolarImmersion F b κ (9*s)) (origin : F 0 = 0)
    (near : ∀ z ∈ ball (0:ℂ) (9*s), ‖spatialGraphProjection 0 1 (F z)‖ ≤ ‖z‖)
    {Ω : Set ℂ} (openΩ : IsOpen Ω) (connected : IsPreconnected Ω)
    (closureΩ : closure Ω ⊆ ball (0:ℂ) (9*s)) (originΩ : (0:ℂ) ∈ Ω)
    (level : ∀ z ∈ frontier Ω, ‖spatialGraphProjection 0 1 (F z)‖ = 2*s)
    (oneValued : InjOn (fun z => spatialGraphProjection 0 1 (F z)) (frontier Ω))
    (onto : ∀ w : ℂ, ‖w‖ = 2*s → ∃ z ∈ frontier Ω, spatialGraphProjection 0 1 (F z) = w)
    (regular : ∀ z ∈ frontier Ω,
      Function.Injective (fderiv ℝ (fun z => spatialGraphProjection 0 1 (F z)) z)) :
    ∀ z ∈ ball (0:ℂ) s, κ z ≤ 3072 / s := by
  have r2 : 0 < 2*s := by linarith
  have bounded : Bornology.IsBounded Ω := isBounded_ball.subset (subset_closure.trans closureΩ)
  have nonempty : Ω.Nonempty := ⟨0, originΩ⟩
  have compactΓ : IsCompact (frontier Ω) :=
    bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have inside : ∀ z ∈ closure Ω, z ∈ ball (0:ℂ) (9*s) := fun z hz => closureΩ hz
  have smooth : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ F z := fun z hz => h.smooth z (inside z hz)
  have smooth2 : ∀ z ∈ closure Ω, ContDiffAt ℝ 2 F z := fun z hz =>
    (smooth z hz).of_le (by norm_num)
  have immersion : ∀ z ∈ closure Ω, Function.Injective (fderiv ℝ F z) := fun z hz =>
    h.immersion z (inside z hz)
  have minimalNear : ∀ z ∈ closure Ω, ∀ᶠ w in 𝓝 z, coordinateMeanCurvature F w = 0 :=
    fun z hz => by
      filter_upwards [isOpen_ball.mem_nhds (inside z hz)] with w hw
      exact h.minimal w hw
  have qcont : ContinuousOn (fun z => spatialGraphProjection 0 1 (F z)) (closure Ω) :=
    fun z hz => ((spatialGraphProjection 0 1).continuous.continuousAt.comp
      (smooth z hz).continuousAt).continuousWithinAt
  have q0 : spatialGraphProjection 0 1 (F 0) = 0 := by rw [origin, map_zero]
  -- (1) the level circle is a smooth embedded loop; (2) the Morrey graph spanning it
  obtain ⟨γ, hγ, circle, onLoop⟩ := lemma110_rado_level_loop r2 compactΓ
    (fun z hz => smooth z (frontier_subset_closure hz)) level oneValued onto regular
  obtain ⟨G, Gcont, -, Gloop, Ganalytic⟩ := lemma110_rado_morrey_graph γ hγ r2 circle
  -- (3) `|Π F| < 2s` on `Ω`
  have linear : ∀ u : ℂ, ∀ z ∈ Ω,
      (∀ w ∈ Ω, ⟪u, spatialGraphProjection 0 1 (F w)⟫ ≤ ⟪u, spatialGraphProjection 0 1 (F z)⟫) →
      ∀ᶠ w in 𝓝 z, ⟪u, spatialGraphProjection 0 1 (F w)⟫ =
        ⟪u, spatialGraphProjection 0 1 (F z)⟫ := by
    intro u z hz hmax
    have hz' := subset_closure hz
    exact lemma110_rado_linear_contact (smooth2 z hz') (immersion z hz') (minimalNear z hz')
      ((innerSL ℝ u).comp (spatialGraphProjection 0 1))
      (by
        filter_upwards [openΩ.mem_nhds hz] with w hw
        exact hmax w hw)
  have innerCont (u : ℂ) :
      ContinuousOn (fun w => ⟪u, spatialGraphProjection 0 1 (F w)⟫) (closure Ω) :=
    continuousOn_const.inner qcont
  have qle : ∀ z ∈ closure Ω, ‖spatialGraphProjection 0 1 (F z)‖ ≤ 2*s := by
    intro z hz
    by_cases hq0 : spatialGraphProjection 0 1 (F z) = 0
    · rw [hq0, norm_zero]
      exact r2.le
    have hn : ‖spatialGraphProjection 0 1 (F z)‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
    obtain ⟨u, hu⟩ : ∃ u : ℂ,
        u = (‖spatialGraphProjection 0 1 (F z)‖⁻¹ : ℝ) • spatialGraphProjection 0 1 (F z) :=
      ⟨_, rfl⟩
    have unorm : ‖u‖ = 1 := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    have uz : ⟪u, spatialGraphProjection 0 1 (F z)⟫ = ‖spatialGraphProjection 0 1 (F z)‖ := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul]
    obtain ⟨y, hy, hymax⟩ := lemma110_rado_max_on_frontier openΩ connected bounded nonempty
      (innerCont u) (linear u)
    have bound := hymax z hz
    have cs := real_inner_le_norm u (spatialGraphProjection 0 1 (F y))
    rw [unorm, one_mul, level y hy] at cs
    linarith
  have qlt : ∀ z ∈ Ω, ‖spatialGraphProjection 0 1 (F z)‖ < 2*s := by
    intro z hz
    rcases (qle z (subset_closure hz)).lt_or_eq with lt | eq
    · exact lt
    exfalso
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ((2*s)⁻¹ : ℝ) • spatialGraphProjection 0 1 (F z) := ⟨_, rfl⟩
    have unorm : ‖u‖ = 1 := by
      rw [hu, norm_smul, eq, Real.norm_eq_abs, abs_inv, abs_of_pos r2, inv_mul_cancel₀ r2.ne']
    have uz : ⟪u, spatialGraphProjection 0 1 (F z)⟫ = 2*s := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq, eq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ r2.ne', one_mul]
    have umax : ∀ w ∈ Ω,
        ⟪u, spatialGraphProjection 0 1 (F w)⟫ ≤ ⟪u, spatialGraphProjection 0 1 (F z)⟫ := by
      intro w hw
      have cs := real_inner_le_norm u (spatialGraphProjection 0 1 (F w))
      rw [unorm, one_mul] at cs
      rw [uz]
      exact cs.trans (qle w (subset_closure hw))
    have const := lemma110_rado_constant_of_local openΩ connected
      ((innerCont u).mono subset_closure) ⟨z, hz, rfl⟩
      (fun w hw hwz => (linear u w hw (fun x hx => (umax x hx).trans_eq hwz.symm)).mono
        fun x hx => hx.trans hwz)
    have at0 := const 0 originΩ
    simp only [q0, inner_zero_right] at at0
    rw [uz] at at0
    linarith
  -- (4) the comparison function `H = h - v ∘ Π F`
  have qclosed : ∀ z ∈ closure Ω,
      spatialGraphProjection 0 1 (F z) ∈ closedBall (0:ℂ) (2*s) :=
    fun z hz => mem_closedBall_zero_iff.mpr (qle z hz)
  have Hcont : ContinuousOn (fun z => F z 2 - G (spatialGraphProjection 0 1 (F z)) 2)
      (closure Ω) := by
    have c1 : ContinuousOn (fun z => F z 2) (closure Ω) := fun z hz =>
      ((continuous_apply 2).continuousAt.comp (smooth z hz).continuousAt).continuousWithinAt
    have c2 : ContinuousOn (fun z => G (spatialGraphProjection 0 1 (F z)) 2) (closure Ω) :=
      ((continuous_apply 2).comp_continuousOn Gcont).comp qcont (fun z hz => qclosed z hz)
    exact c1.sub c2
  have Hfrontier : ∀ z ∈ frontier Ω, F z 2 - G (spatialGraphProjection 0 1 (F z)) 2 = 0 := by
    intro z hz
    obtain ⟨θ, hθ⟩ := onLoop z hz
    have hqz : spatialGraphProjection 0 1 (F z) =
        ((2*s : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ) := by
      rw [← hθ]
      exact circle θ
    rw [hqz, Gloop θ, hθ, sub_self]
  have localExt : ∀ z ∈ Ω,
      ((∀ w ∈ Ω, F w 2 - G (spatialGraphProjection 0 1 (F w)) 2 ≤
          F z 2 - G (spatialGraphProjection 0 1 (F z)) 2) ∨
        (∀ w ∈ Ω, F z 2 - G (spatialGraphProjection 0 1 (F z)) 2 ≤
          F w 2 - G (spatialGraphProjection 0 1 (F w)) 2)) →
      ∀ᶠ w in 𝓝 z, F w 2 - G (spatialGraphProjection 0 1 (F w)) 2 =
        F z 2 - G (spatialGraphProjection 0 1 (F z)) 2 := by
    intro z hz hext
    have hz' := subset_closure hz
    have hball : spatialGraphProjection 0 1 (F z) ∈ ball (0:ℂ) (2*s) :=
      mem_ball_zero_iff.mpr (qlt z hz)
    set c := F z 2 - G (spatialGraphProjection 0 1 (F z)) 2
    have analytic : AnalyticAt ℝ (fun x => G x 2 + c) (spatialGraphProjection 0 1 (F z)) :=
      (Ganalytic _ hball).1.add analyticAt_const
    have equation : ∀ᶠ w in 𝓝 (spatialGraphProjection 0 1 (F z)),
        cartesianMinimalGraphOperator (fun x => G x 2 + c) w = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hball] with w hw
      have e1 : fderiv ℝ (fun x => G x 2 + c) = fderiv ℝ (fun x => G x 2) :=
        funext fun x => fderiv_add_const c
      have e2 : cartesianMinimalGraphOperator (fun x => G x 2 + c) w =
          cartesianMinimalGraphOperator (fun x => G x 2) w := by
        unfold cartesianMinimalGraphOperator
        rw [e1]
      rw [e2]
      exact (Ganalytic w hw).2
    have difference (w : ℂ) : immersionGraphDifference F (fun x => G x 2 + c) w =
        (F w 2 - G (spatialGraphProjection 0 1 (F w)) 2) - c := by
      show F w 2 - (G (spatialGraphProjection 0 1 (F w)) 2 + c) = _
      ring
    have touch : immersionGraphDifference F (fun x => G x 2 + c) z = 0 := by
      rw [difference, sub_self]
    have side : (∀ᶠ w in 𝓝 z, 0 ≤ immersionGraphDifference F (fun x => G x 2 + c) w) ∨
        (∀ᶠ w in 𝓝 z, immersionGraphDifference F (fun x => G x 2 + c) w ≤ 0) := by
      rcases hext with hmax | hmin
      · right
        filter_upwards [openΩ.mem_nhds hz] with w hw
        rw [difference]
        linarith [hmax w hw]
      · left
        filter_upwards [openΩ.mem_nhds hz] with w hw
        rw [difference]
        linarith [hmin w hw]
    have contact := lemma110_rado_graph_contact (smooth2 z hz') (immersion z hz')
      (minimalNear z hz') analytic equation touch side
    exact contact.mono fun w hw => by
      rw [difference] at hw
      linarith
  have Hzero : ∀ z ∈ Ω, F z 2 - G (spatialGraphProjection 0 1 (F z)) 2 = 0 :=
    lemma110_rado_zero_of_frontier openΩ connected bounded nonempty Hcont Hfrontier
      (fun z hz hmax => localExt z hz (Or.inl hmax)) (fun z hz hmin => localExt z hz (Or.inr hmin))
  -- `F(Ω)` lies on the graph of `v = G · 2`
  have graph : ∀ z ∈ Ω,
      F z = euclideanGraph (fun x => G x 2) (spatialGraphProjection 0 1 (F z)) := by
    intro z hz
    have h2 : F z 2 = G (spatialGraphProjection 0 1 (F z)) 2 := sub_eq_zero.mp (Hzero z hz)
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact h2
  -- (5) `D_{2s} ⊆ Ω` and Heinz
  have disk2 : ball (0:ℂ) (2*s) ⊆ Ω := by
    apply (convex_ball (0:ℂ) (2*s)).isPreconnected.subset_of_closure_inter_subset openΩ
      ⟨0, mem_ball_self r2, originΩ⟩
    rintro z ⟨hzc, hzb⟩
    by_contra hzΩ
    have hzF : z ∈ frontier Ω := by
      rw [closure_eq_self_union_frontier] at hzc
      exact hzc.resolve_left hzΩ
    have a := level z hzF
    have b := near z (ball_subset_ball (by linarith) hzb)
    have c := mem_ball_zero_iff.mp hzb
    linarith
  intro z hz
  have hzΩ : z ∈ Ω := disk2 (ball_subset_ball (by linarith) hz)
  have hz9 : z ∈ ball (0:ℂ) (9*s) := inside z (subset_closure hzΩ)
  refine lemma110_rado_graph_curvature (v := fun x => G x 2) h hz9 ?_ hs ?_
  · filter_upwards [openΩ.mem_nhds hzΩ] with x hx
    exact graph x hx
  · intro w hw
    have hqz : ‖spatialGraphProjection 0 1 (F z)‖ < s :=
      (near z hz9).trans_lt (mem_ball_zero_iff.mp hz)
    have hw2 : w ∈ ball (0:ℂ) (2*s) := by
      rw [mem_ball_zero_iff]
      have h1 : ‖w - spatialGraphProjection 0 1 (F z)‖ < s := by
        rw [← dist_eq_norm]
        exact mem_ball.mp hw
      have h2 := norm_sub_norm_le w (spatialGraphProjection 0 1 (F z))
      linarith
    obtain ⟨an, eqn⟩ := Ganalytic w hw2
    exact ⟨an.contDiffAt, (minimalGraphEquation_iff_cartesianOperator an.contDiffAt).mpr eqn⟩

/-- In the rotated frame, equality of horizontal projections is equality of projections to
`e⊥`. -/
theorem lemma110_rado_frame_projection_eq_iff {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (ortho : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y)
    (third : ∀ x, T x 2 = ⟪coordinateToEuclidean x, e⟫) (y₁ y₂ : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (T y₁) = spatialGraphProjection 0 1 (T y₂) ↔
      fixedNormalProjection e (coordinateToEuclidean y₁) =
        fixedNormalProjection e (coordinateToEuclidean y₂) := by
  have hn := lemma110_rado_frame_projection_norm unit ortho third (y₁ - y₂)
  simp only [map_sub] at hn
  constructor
  · intro hq
    rw [hq, sub_self, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
  · intro hp
    rw [hp, sub_self, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Every point of `ℂ` is the horizontal projection, in the rotated frame, of a vector of `e⊥` of
the same length. -/
theorem lemma110_rado_frame_lift {e : SurfaceEuclideanSpace}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (ortho : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y)
    (third : ∀ x, T x 2 = ⟪coordinateToEuclidean x, e⟫) (w : ℂ) :
    ∃ y : Fin 3 → ℝ, spatialGraphProjection 0 1 (T y) = w ∧
      ⟪coordinateToEuclidean y, e⟫ = 0 ∧ ‖coordinateToEuclidean y‖ = ‖w‖ := by
  refine ⟨T.symm ![w.re, w.im, 0], ?_, ?_, ?_⟩
  · rw [T.apply_symm_apply]
    apply Complex.ext
    · rfl
    · rfl
  · rw [← third, T.apply_symm_apply]
    rfl
  · rw [← euclidean_speed_of_orthogonal_frame ortho, T.apply_symm_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, disk_cartesian_inner, Complex.sq_norm, Complex.normSq_apply]
    simp only [dotProduct, Fin.sum_univ_three]
    simp

/-- **CM II Lemma 1.10, steps B4 and C**: the conclusion of `PlanarLemmaOneTenCore 3072` from the
hypotheses of the planar core together with the output of steps T1–T5. Here
`f z = Π_e (F z - F 0)`, `Ω` is the disk bounded by the level circle `Γ₀ = ∂Ω`; the hypotheses
`level`, `oneValued` and `onto` say that `Γ₀` is a one-valued graph over the circle
`{x ∈ e⊥ : ‖x‖ = 2s}`. The hypotheses `InjOn F` and the `far` bound of the planar core are not
used here (they enter only through T1–T5). -/
theorem lemma110_rado_core_of_level_disk {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {κ : ℂ → ℝ} {s : ℝ} {e : SurfaceEuclideanSpace} (hs : 0 < s) (unit : ‖e‖ = 1)
    (immersion : GaussPolarImmersion F b κ (9*s))
    (flat : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10)
    (near : ∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖)
    {Ω : Set ℂ} (openΩ : IsOpen Ω) (connected : IsPreconnected Ω)
    (bounded : Ω ⊆ ball (0:ℂ) (8*s)) (originΩ : (0:ℂ) ∈ Ω)
    (level : ∀ z ∈ frontier Ω,
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ = 2*s)
    (oneValued : InjOn (fun z => fixedNormalProjection e
      (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))) (frontier Ω))
    (onto : ∀ x : SurfaceEuclideanSpace, ⟪x, e⟫ = 0 → ‖x‖ = 2*s → ∃ z ∈ frontier Ω,
      fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0)) = x) :
    ∀ z ∈ ball (0:ℂ) s, κ z ≤ 3072 / s := by
  obtain ⟨T, ortho, oriented, third⟩ := disk_frame_with_prescribed_halfspace e unit
  have hW : GaussPolarImmersion (fun z => -T (F 0) + T (F z)) b κ (9*s) :=
    lemma110_rado_rigid_gaussPolar immersion T ortho oriented (-T (F 0))
  have Wvalue (z : ℂ) : -T (F 0) + T (F z) = T (F z - F 0) := by
    rw [map_sub]
    abel
  have cTEsub (z : ℂ) : coordinateToEuclidean (F z) - coordinateToEuclidean (F 0) =
      coordinateToEuclidean (F z - F 0) := (map_sub _ _ _).symm
  have normW (z : ℂ) : ‖spatialGraphProjection 0 1 (-T (F 0) + T (F z))‖ =
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ := by
    rw [Wvalue, cTEsub]
    exact lemma110_rado_frame_projection_norm unit ortho third _
  have closureΩ : closure Ω ⊆ ball (0:ℂ) (9*s) :=
    (closure_mono bounded).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)))
  refine lemma110_rado_vertical_core hs hW (neg_add_cancel _)
    (fun z hz => (normW z).trans_le (near z hz)) openΩ connected closureΩ originΩ ?_ ?_ ?_ ?_
  · intro z hz
    rw [normW]
    exact level z hz
  · intro z₁ h₁ z₂ h₂ hq
    apply oneValued h₁ h₂
    have hq' : spatialGraphProjection 0 1 (T (F z₁ - F 0)) =
        spatialGraphProjection 0 1 (T (F z₂ - F 0)) := by
      rw [← Wvalue, ← Wvalue]
      exact hq
    have key := (lemma110_rado_frame_projection_eq_iff unit ortho third _ _).mp hq'
    show fixedNormalProjection e (coordinateToEuclidean (F z₁) - coordinateToEuclidean (F 0)) =
      fixedNormalProjection e (coordinateToEuclidean (F z₂) - coordinateToEuclidean (F 0))
    rw [cTEsub, cTEsub]
    exact key
  · intro w hw
    obtain ⟨y, hyw, hye, hyn⟩ := lemma110_rado_frame_lift ortho third w
    obtain ⟨z, hz, hzx⟩ := onto (coordinateToEuclidean y) hye (hyn.trans hw)
    refine ⟨z, hz, ?_⟩
    show spatialGraphProjection 0 1 (-T (F 0) + T (F z)) = w
    rw [Wvalue, ← hyw, lemma110_rado_frame_projection_eq_iff unit ortho third, ← cTEsub, hzx,
      lemma110_rado_fixedNormalProjection_apply, real_inner_comm, hye, zero_smul, sub_zero]
  · intro z hz
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    have hz9 : z ∈ ball (0:ℂ) (9*s) := closureΩ hzc
    have h2 : 2*s ≤ ‖z‖ := (level z hz).symm.le.trans (near z hz9)
    have h8 : ‖z‖ ≤ 8*s := by
      have := (closure_mono bounded).trans closure_ball_subset_closedBall hzc
      exact mem_closedBall_zero_iff.mp this
    exact lemma110_rado_frame_regular immersion unit ortho third (-T (F 0)) hz9 (flat z h2 h8)

/-- **The output of steps T1–T5 of CM II Lemma 1.10**, for all data of the planar core: a disk
`Ω ∋ 0` inside `D_{8s}`, whose frontier `Γ₀` lies on the level `‖Π_e (F - F 0)‖ = 2s` and is a
one-valued graph over the circle of radius `2s` in `e⊥`. -/
def lemma110_rado_level_disk_topology : Prop :=
  ∀ (F : ℂ → Fin 3 → ℝ) (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (κ : ℂ → ℝ) (s : ℝ)
    (e : SurfaceEuclideanSpace), 0 < s → ‖e‖ = 1 →
    GaussPolarImmersion F b κ (9*s) → InjOn F (ball (0:ℂ) (9*s)) →
    (∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10) →
    (∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖) →
    (∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖) →
    ∃ Ω : Set ℂ, IsOpen Ω ∧ IsPreconnected Ω ∧ Ω ⊆ ball (0:ℂ) (8*s) ∧ (0:ℂ) ∈ Ω ∧
      (∀ z ∈ frontier Ω, ‖fixedNormalProjection e
        (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ = 2*s) ∧
      InjOn (fun z => fixedNormalProjection e
        (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))) (frontier Ω) ∧
      ∀ x : SurfaceEuclideanSpace, ⟪x, e⟫ = 0 → ‖x‖ = 2*s → ∃ z ∈ frontier Ω,
        fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0)) = x

/-- **The planar Radó core of CM II Lemma 1.10 with `C_H = 3072`**, from steps T1–T5. -/
theorem lemma110_rado_planar_core (topology : lemma110_rado_level_disk_topology) :
    PlanarLemmaOneTenCore 3072 := by
  intro F b κ s e hs unit immersion injective flat far near
  obtain ⟨Ω, openΩ, connected, bounded, originΩ, level, oneValued, onto⟩ :=
    topology F b κ s e hs unit immersion injective flat far near
  exact lemma110_rado_core_of_level_disk hs unit immersion flat near openΩ connected bounded
    originΩ level oneValued onto

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_vertical_core
#print axioms TwoAxisHelicoid.lemma110_rado_core_of_level_disk
#print axioms TwoAxisHelicoid.lemma110_rado_planar_core
