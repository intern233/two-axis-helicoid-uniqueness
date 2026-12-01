import TwoAxisHelicoid.SpacerCorII31
import TwoAxisHelicoid.ThinSlabUTSGlobalRegraph
import TwoAxisHelicoid.CM1GraphCurvature
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# CM I Spacer-Route: F6 Disk Parameter-Strip, Tilt, Wall Re-graphing & Unique Continuation Data

Core geometric bridges on the regular locus `barrierRegularLocus Q` of an F6 barrier disk `Q`
consuming `SpacerCorII31`, `ThinSlabUTSGlobalRegraph`, and `CM1GraphCurvature`:

1. `cm1_multigraph_injOn_of_strict_sheet_order`: strict monotonic sheet ordering on an
   `AlmostFlatMultigraph` implies global `InjOn (X ∘ Ψ)` and `InjOn Ψ` (no embeddedness needed!).
2. `cm1_regularLocus_param_contDiffAt`: smooth parameter-disk lift `w ↦ (Ψ w : ℂ)` for any
   `AlmostFlatMultigraph` on `barrierRegularLocus Q`.
3. `cm1_regularLocus_proj_locally_injective_of_multigraph`: local injectivity of horizontal
   projection `z ↦ Π(F z)` near `(Ψ w : ℂ)` via chain rule + finite-dimensional inverse function
   theorem.
4. `cm1_horizontal_multigraph_to_strip`: converts any injective horizontal `AlmostFlatMultigraph`
   on `barrierRegularLocus Q` into a `param_disk_minp_strip` on any closed subrectangle.
5. `cm1_horizontal_lift_eqOn_of_preconnected`: unique continuation for two continuous horizontal
   lifts on a preconnected planar domain agreeing at one point.
6. `cm1_unit_vector_sin_triangle` & `cm1_wall_tilt_from_common_point`: angle-triangle bound
   `sin ∠(T e₃, e₃) ≤ τ₁ + ε_w` whenever a horizontal multigraph (slope `≤ τ₁`) and a tilted
   multigraph (frame `T`, slope `≤ ε_w`) share a single common parameter point `q ∈ barrierRegularLocus Q`.
7. `cm1_tilted_wall_sharpen_horizontal_gradient`: sharpens the horizontal gradient of any
   re-graphed barrier wall to `≤ (η + ε_w) / √(1 - (η + ε_w)²)`, and in particular
   `≤ spacerDeltaW = 2.1 × 10⁻⁶` whenever `η ≤ 15 / 10^7` and `ε_w ≤ 5 / 10^7`.
8. `cm1_regraph_2valued_wall_two_halves`: re-graphs any `2`-valued tilted barrier wall (`N = 2`)
   horizontally on BOTH halves of its `4 π` angular span by applying
   `thin_slab_multigraph_regraph_horizontal` directly and under horizontal reflection, yielding two
   overlapping `1`-valued horizontal `AlmostFlatMultigraph`s with slope `≤ spacerDeltaW` covering
   an interval of width `4 π - 2 > 3.36 π` (overlapping by width `2 > π / 2`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology InnerProductSpace
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Strict sheet ordering ⇒ global injectivity of `Ψ` (E-free) -/

/-- Strict monotonic ordering between consecutive sheets (`w` and `w + 2 π i`) implies
`InjOn (X ∘ Ψ)` and `InjOn Ψ` on `almostFlatLogRegion ρ₁ ρ₂ α N` without embeddedness. -/
theorem cm1_multigraph_injOn_of_strict_sheet_order {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hord : (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        u w < u (w + logarithmicGraphStep)) ∨
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        u (w + logarithmicGraphStep) < u w)) :
    InjOn (X ∘ Ψ) (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
    InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  have hstep_lt : ∀ (f : ℂ → ℝ),
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        f w < f (w + logarithmicGraphStep)) →
      ∀ (w : ℂ) (k : ℕ), 0 < k → w ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        f w < f (w + (k : ℂ) * logarithmicGraphStep) := by
    intro f hf w k hk
    induction k with
    | zero => exact absurd hk (Nat.not_lt_zero 0)
    | succ m ih =>
      intro hw hwm1
      have hre : (w + ((m : ℂ) * logarithmicGraphStep)).re = w.re := by
        simp [logarithmicGraphStep]
      have him : (w + ((m : ℂ) * logarithmicGraphStep)).im = w.im + (m : ℝ) * (2 * Real.pi) := by
        simp [logarithmicGraphStep]
      have him1 : (w + (((m + 1 : ℕ) : ℂ) * logarithmicGraphStep)).im =
          w.im + ((m : ℝ) + 1) * (2 * Real.pi) := by
        simp [logarithmicGraphStep]
      have hwm : w + (m : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
        refine ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1, ?_, ?_⟩
        · rw [him]; nlinarith [hw.2.2.1, Real.pi_pos]
        · have h2 := hwm1.2.2.2; rw [him1] at h2; rw [him]; nlinarith [Real.pi_pos]
      have hadd : w + (m : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
          w + (((m + 1 : ℕ) : ℂ) * logarithmicGraphStep) := by push_cast; ring
      have hlast : f (w + (m : ℂ) * logarithmicGraphStep) <
          f (w + (((m + 1 : ℕ) : ℂ) * logarithmicGraphStep)) := by
        rw [← hadd]
        exact hf _ hwm (by rwa [hadd])
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simpa using hlast
      · exact (ih hmpos hw hwm).trans hlast
  have hinjX : InjOn (X ∘ Ψ) (almostFlatLogRegion ρ₁ ρ₂ α N) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hT : logarithmicGraph u w₁ = logarithmicGraph u w₂ := by
      have h1 := mg.graph w₁ hw₁
      have h2 := mg.graph w₂ hw₂
      change X (Ψ w₁) = X (Ψ w₂) at heq
      rw [heq] at h1
      exact h1.symm.trans h2
    have hexp : Complex.exp w₁ = Complex.exp w₂ := by
      apply Complex.ext
      · exact congrFun hT 0
      · exact congrFun hT 1
    have hu_eq : u w₁ = u w₂ := congrFun hT 2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp.symm
    have hdiff : w₂ = w₁ + (k : ℂ) * logarithmicGraphStep := by
      unfold logarithmicGraphStep; linear_combination hk
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hklt | hkgt
      · set m : ℕ := (-k).toNat
        have hm_pos : 0 < m := by omega
        have hm_eq : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        have hw1_eq : w₁ = w₂ + (m : ℂ) * logarithmicGraphStep := by
          have hc : ((m : ℂ)) = -(k : ℂ) := by exact_mod_cast hm_eq
          rw [hc, hdiff]; ring
        rcases hord with hinc | hdec
        · have hlt := hstep_lt u hinc w₂ m hm_pos hw₂ (hw1_eq ▸ hw₁)
          rw [← hw1_eq] at hlt; exact lt_irrefl _ (hu_eq ▸ hlt)
        · have hlt := hstep_lt (fun z => -u z) (fun w hw hw' => neg_lt_neg (hdec w hw hw'))
            w₂ m hm_pos hw₂ (hw1_eq ▸ hw₁)
          rw [← hw1_eq] at hlt; linarith [hu_eq, hlt]
      · set m : ℕ := k.toNat
        have hm_pos : 0 < m := by omega
        have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hw2_eq : w₂ = w₁ + (m : ℂ) * logarithmicGraphStep := by
          have hc : ((m : ℂ)) = (k : ℂ) := by exact_mod_cast hm_eq
          rw [hc]; exact hdiff
        rcases hord with hinc | hdec
        · have hlt := hstep_lt u hinc w₁ m hm_pos hw₁ (hw2_eq ▸ hw₂)
          rw [← hw2_eq] at hlt; exact lt_irrefl _ (hu_eq ▸ hlt)
        · have hlt := hstep_lt (fun z => -u z) (fun w hw hw' => neg_lt_neg (hdec w hw hw'))
            w₁ m hm_pos hw₁ (hw2_eq ▸ hw₂)
          rw [← hw2_eq] at hlt; linarith [hu_eq, hlt]
    rw [hdiff, hk0]; simp
  exact ⟨hinjX, fun w₁ hw₁ w₂ hw₂ h => hinjX hw₁ hw₂ (congrArg X h)⟩

/-! ## 2. Smoothness & local projection injectivity on `barrierRegularLocus Q` -/

/-- For any `AlmostFlatMultigraph` on `barrierRegularLocus Q`, the parameter map `w ↦ (Ψ w : ℂ)`
is `C^∞` at every point of `almostFlatLogRegion`. -/
theorem cm1_regularLocus_param_contDiffAt
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → barrierRegularLocus Q} {u : ℂ → ℝ}
    {r₁ r₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ u r₁ r₂ α N ε)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion r₁ r₂ α N) :
    ContDiffAt ℝ ∞ (fun w' => (Ψ w' : ℂ)) w := by
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have hF_sm : ContDiffAt ℝ ∞ F (Ψ w : ℂ) := by
    obtain ⟨_, O, openO, subO, smoothQ⟩ := hQ
    have hmem : (Ψ w : ℂ) ∈ O := subO (ball_subset_closedBall (barrierRegularLocus_inside Q (Ψ w).2))
    have hsmQ : ContDiffAt ℝ ∞ (fun z => (Q z : 𝔼)) (Ψ w : ℂ) :=
      (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn smoothQ)).contDiffAt
        (openO.mem_nhds hmem)
    exact surfaceCartesianEquiv.contDiff.contDiffAt.comp _ hsmQ
  have hF_inj : Function.Injective (fderiv ℝ F (Ψ w : ℂ)) :=
    barrierRegularLocus_regular Q (Ψ w : ℂ) (Ψ w).2
  have hcont : ContinuousAt (fun w' => (Ψ w' : ℂ)) w :=
    continuous_subtype_val.continuousAt.comp
      (mg.continuous.continuousAt ((isOpen_almostFlatLogRegion r₁ r₂ α N).mem_nhds hw))
  have hcomp_eq : F ∘ (fun w' => (Ψ w' : ℂ)) =ᶠ[𝓝 w] T.symm ∘ logarithmicGraph u := by
    filter_upwards [(isOpen_almostFlatLogRegion r₁ r₂ α N).mem_nhds hw] with w' hw'
    change regularLocusCartesian Q (Ψ w') = T.symm (logarithmicGraph u w')
    have hg := congrArg T.symm (mg.graph w' hw')
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hg
  have hcomp_sm : ContDiffAt ℝ ∞ (F ∘ (fun w' => (Ψ w' : ℂ))) w :=
    (T.symm.contDiff.contDiffAt.comp _ (logarithmicGraph_contDiffAt (mg.smooth w hw))).congr_of_eventuallyEq
      hcomp_eq
  exact contDiffAt_of_comp_immersion hF_sm hF_inj hcont hcomp_sm

/-- Local injectivity of the horizontal projection `z ↦ Π(F z)` near `(Ψ w : ℂ)` for any
horizontal `AlmostFlatMultigraph` on `barrierRegularLocus Q` (derives `(G4)` for
`param_disk_minp_strip_of_locallyInjective` via finite-dimensional inverse function theorem). -/
theorem cm1_regularLocus_proj_locally_injective_of_multigraph
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ : ℂ → barrierRegularLocus Q} {u : ℂ → ℝ} {r₁ r₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N ε)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion r₁ r₂ α N) :
    ∃ O ∈ 𝓝 (Ψ w : ℂ),
      InjOn (fun z => spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))) O := by
  let π : ℂ → ℂ := fun z => spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))
  have hπ_sm : ContDiffAt ℝ ∞ π (Ψ w : ℂ) := by
    obtain ⟨_, O, openO, subO, smoothQ⟩ := hQ
    have hmem : (Ψ w : ℂ) ∈ O := subO (ball_subset_closedBall (barrierRegularLocus_inside Q (Ψ w).2))
    have hsmQ : ContDiffAt ℝ ∞ (fun z => (Q z : 𝔼)) (Ψ w : ℂ) :=
      (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn smoothQ)).contDiffAt
        (openO.mem_nhds hmem)
    exact (spatialGraphProjection 0 1).contDiff.contDiffAt.comp _
      (surfaceCartesianEquiv.contDiff.contDiffAt.comp _ hsmQ)
  have hΨ_sm : ContDiffAt ℝ ∞ (fun w' => (Ψ w' : ℂ)) w :=
    cm1_regularLocus_param_contDiffAt hQ mg hw
  have hcomp_eq : π ∘ (fun w' => (Ψ w' : ℂ)) =ᶠ[𝓝 w] Complex.exp := by
    filter_upwards [(isOpen_almostFlatLogRegion r₁ r₂ α N).mem_nhds hw] with w' hw'
    have hg : regularLocusCartesian Q (Ψ w') = logarithmicGraph u w' := by
      simpa using mg.graph w' hw'
    change spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ w')) = Complex.exp w'
    rw [hg]
    apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hfd_comp : (fderiv ℝ π (Ψ w : ℂ)).comp (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w) =
      fderiv ℝ Complex.exp w := by
    have h1 := ((hπ_sm.differentiableAt (by simp)).hasFDerivAt.comp w
      (hΨ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [← h1]
    exact hcomp_eq.fderiv_eq
  have hsurj_exp : Function.Surjective (fderiv ℝ Complex.exp w) := by
    intro y
    have hexp_d : HasFDerivAt Complex.exp
        (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp w)).restrictScalars ℝ) w :=
      (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
    refine ⟨y / Complex.exp w, ?_⟩
    rw [hexp_d.fderiv]
    change (y / Complex.exp w) * Complex.exp w = y
    exact div_mul_cancel₀ y (Complex.exp_ne_zero w)
  have hsurj_π : Function.Surjective (fderiv ℝ π (Ψ w : ℂ)) := by
    intro y
    obtain ⟨v, hv⟩ := hsurj_exp y
    refine ⟨fderiv ℝ (fun w' => (Ψ w' : ℂ)) w v, ?_⟩
    simpa only [ContinuousLinearMap.comp_apply] using
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hfd_comp).trans hv
  have hbij_π : Function.Bijective (fderiv ℝ π (Ψ w : ℂ)) :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj_π, hsurj_π⟩
  let L_eq : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ π (Ψ w : ℂ)).toLinearMap hbij_π).toContinuousLinearEquiv
  have hL_eq : (L_eq : ℂ →L[ℝ] ℂ) = fderiv ℝ π (Ψ w : ℂ) := by ext v; rfl
  have hstrict : HasStrictFDerivAt π (L_eq : ℂ →L[ℝ] ℂ) (Ψ w : ℂ) := by
    rw [hL_eq]
    exact (hπ_sm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).hasStrictFDerivAt (by simp)
  let e := hstrict.toOpenPartialHomeomorph π
  exact ⟨e.source, e.open_source.mem_nhds (hstrict.mem_toOpenPartialHomeomorph_source), e.injOn⟩

/-! ## 3. Horizontal `AlmostFlatMultigraph` → `param_disk_minp_strip` -/

/-- Converts an injective horizontal `AlmostFlatMultigraph` on `barrierRegularLocus Q` into a
`param_disk_minp_strip` on any strictly interior closed polar rectangle `[r₁', r₂'] × [θ₁', θ₂']`. -/
theorem cm1_horizontal_multigraph_to_strip
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ : ℂ → barrierRegularLocus Q} {u : ℂ → ℝ} {r₁ r₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N ε)
    (hinj : InjOn Ψ (almostFlatLogRegion r₁ r₂ α N))
    {r₁' r₂' θ₁' θ₂' : ℝ} (hr₁ : 0 < r₁) (hlo : r₁ < r₁') (hrad : r₁' < r₂') (hhi : r₂' < r₂)
    (hθlo : α < θ₁') (hang : θ₁' < θ₂') (hθhi : θ₂' < α + 2 * Real.pi * (N : ℝ)) :
    param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼))
      (fun x : ℝ × ℝ => (Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) : ℂ)) r₁' r₂' θ₁' θ₂' := by
  let g : ℝ × ℝ → ℂ := fun x => (Real.log x.1 : ℂ) + (x.2 : ℂ) * I
  let φ : ℝ × ℝ → ℂ := fun x => (Ψ (g x) : ℂ)
  have hmaps : MapsTo g (Icc r₁' r₂' ×ˢ Icc θ₁' θ₂') (almostFlatLogRegion r₁ r₂ α N) := by
    intro x hx
    have hx1_pos : 0 < x.1 := lt_of_lt_of_le (hr₁.trans hlo) hx.1.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [g, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log hr₁ (lt_of_lt_of_le hlo hx.1.1)
    · simp only [g, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log hx1_pos (lt_of_le_of_lt hx.1.2 hhi)
    · simp only [g, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact lt_of_lt_of_le hθlo hx.2.1
    · simp only [g, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact lt_of_le_of_lt hx.2.2 hθhi
  have hcont_g : ContinuousOn g (Icc r₁' r₂' ×ˢ Icc θ₁' θ₂') := by
    refine ContinuousOn.add ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuousOn_fst fun x hx =>
          (lt_of_lt_of_le (hr₁.trans hlo) hx.1.1).ne')
    · exact (Complex.continuous_ofReal.comp_continuousOn continuousOn_snd).mul continuousOn_const
  have hcont_φ : ContinuousOn φ (Icc r₁' r₂' ×ˢ Icc θ₁' θ₂') :=
    continuous_subtype_val.comp_continuousOn (mg.continuous.comp hcont_g hmaps)
  have hinj_φ : InjOn φ (Icc r₁' r₂' ×ˢ Icc θ₁' θ₂') := by
    intro x hx y hy hxy
    have hΨeq : Ψ (g x) = Ψ (g y) := Subtype.ext hxy
    have hgeq : g x = g y := hinj (hmaps hx) (hmaps hy) hΨeq
    have hre := congrArg Complex.re hgeq
    have him := congrArg Complex.im hgeq
    simp only [g, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
    have hx1 : 0 < x.1 := lt_of_lt_of_le (hr₁.trans hlo) hx.1.1
    have hy1 : 0 < y.1 := lt_of_lt_of_le (hr₁.trans hlo) hy.1.1
    exact Prod.ext (Real.log_injOn_pos hx1 hy1 hre) him
  have hdisk : MapsTo φ (Icc r₁' r₂' ×ˢ Icc θ₁' θ₂') (ball (0 : ℂ) 1) :=
    fun x _ => barrierRegularLocus_inside Q (Ψ (g x)).2
  have hpolar : ∀ x ∈ Icc r₁' r₂' ×ˢ Icc θ₁' θ₂',
      spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (φ x) : 𝔼)) =
        param_disk_minp_polar x := by
    intro x hx
    have hg : regularLocusCartesian Q (Ψ (g x)) = logarithmicGraph u (g x) := by
      simpa using mg.graph (g x) (hmaps hx)
    change spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ (g x))) = param_disk_minp_polar x
    rw [hg]
    have hx1 : 0 < x.1 := lt_of_lt_of_le (hr₁.trans hlo) hx.1.1
    have hexp : Complex.exp (g x) = param_disk_minp_polar x := by
      dsimp only [g, param_disk_minp_polar]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx1]
    rw [← hexp]
    apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hcontF : ContinuousOn (fun z => surfaceCartesianEquiv (Q z : 𝔼)) (ball (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    have hcontQ : ContinuousOn (fun z => (Q z : 𝔼)) (ball (0 : ℂ) 1) :=
      ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono
        (ball_subset_closedBall.trans subO)
    exact surfaceCartesianEquiv.continuous.comp_continuousOn hcontQ
  have hlocInj : ∀ x ∈ Ioo r₁' r₂' ×ˢ Ioo θ₁' θ₂', ∃ O ∈ 𝓝 (φ x),
      InjOn (fun z => spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))) O := by
    intro x hx
    have hxIcc : x ∈ Icc r₁' r₂' ×ˢ Icc θ₁' θ₂' :=
      ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
    exact cm1_regularLocus_proj_locally_injective_of_multigraph hQ mg (hmaps hxIcc)
  exact param_disk_minp_strip_of_locallyInjective (hr₁.trans hlo) hrad hang hcont_φ hinj_φ hdisk
    hpolar hcontF hlocInj

/-! ## 4. Unique continuation for horizontal lifts on a preconnected domain -/

/-- Two continuous horizontal lifts `φ₁, φ₂ : ℂ → barrierRegularLocus Q` over a preconnected
domain `S ⊆ ℂ` that agree at one point `u₀ ∈ S` agree everywhere on `S`, provided horizontal
projection is locally injective at every `φ₁ u` (`u ∈ S`). -/
theorem cm1_horizontal_lift_eqOn_of_preconnected
    {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U}
    {S : Set ℂ} (hconn : IsPreconnected S) {u₀ : ℂ} (hu₀ : u₀ ∈ S)
    {φ₁ φ₂ : ℂ → barrierRegularLocus Q}
    (hcont₁ : ContinuousOn φ₁ S) (hcont₂ : ContinuousOn φ₂ S)
    (hproj₁ : ∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₁ u)) = u)
    (hproj₂ : ∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₂ u)) = u)
    (hlocInj : ∀ u ∈ S, ∃ O ∈ 𝓝 (φ₁ u : ℂ),
      InjOn (fun z => spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))) O)
    (hstart : φ₁ u₀ = φ₂ u₀) :
    EqOn φ₁ φ₂ S := by
  refine @lift_eqOn_of_isPreconnected (barrierRegularLocus Q) ℂ _ _ _
    (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y)) S hconn φ₁ φ₂
    hcont₁ hcont₂ (fun u hu => (hproj₁ u hu).trans (hproj₂ u hu).symm) ?_ u₀ hu₀ hstart
  intro u hu
  obtain ⟨O, hO, hinjO⟩ := hlocInj u hu
  refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO, ?_⟩
  intro x hx y hy hxy
  exact Subtype.ext (hinjO hx hy hxy)

/-! ## 5. Plane tilt from a single common parameter point (`cst` §2.3) -/

/-- Elementary sine-angle triangle inequality on unit vectors in `ℝ³`:
if `‖a‖ = ‖b‖ = ‖c‖ = 1` with `√(1 - ⟪a, b⟫²) ≤ τ₁` and `√(1 - ⟪b, c⟫²) ≤ τ₂`
(`0 ≤ τ₁, τ₂`, `τ₁ + τ₂ ≤ 1`), then `√(1 - ⟪a, c⟫²) ≤ τ₁ + τ₂`. -/
theorem cm1_unit_vector_sin_triangle {a b c : SurfaceEuclideanSpace}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {τ₁ τ₂ : ℝ} (hτ₁0 : 0 ≤ τ₁) (hτ₂0 : 0 ≤ τ₂) (hsum : τ₁ + τ₂ ≤ 1)
    (hab : Real.sqrt (1 - inner ℝ a b ^ 2) ≤ τ₁)
    (hbc : Real.sqrt (1 - inner ℝ b c ^ 2) ≤ τ₂) :
    Real.sqrt (1 - inner ℝ a c ^ 2) ≤ τ₁ + τ₂ := by
  have hab_sq : 1 - inner ℝ a b ^ 2 ≤ τ₁ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hab 2
    have hcs : |inner ℝ a b| ≤ 1 := by
      have := abs_real_inner_le_norm a b; rwa [ha, hb, mul_one] at this
    have hnn : 0 ≤ 1 - inner ℝ a b ^ 2 := by
      nlinarith only [sq_abs (inner ℝ a b), pow_le_pow_left₀ (abs_nonneg _) hcs 2]
    rwa [Real.sq_sqrt hnn] at h1
  have hbc_sq : 1 - inner ℝ b c ^ 2 ≤ τ₂ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbc 2
    have hcs : |inner ℝ b c| ≤ 1 := by
      have := abs_real_inner_le_norm b c; rwa [hb, hc, mul_one] at this
    have hnn : 0 ≤ 1 - inner ℝ b c ^ 2 := by
      nlinarith only [sq_abs (inner ℝ b c), pow_le_pow_left₀ (abs_nonneg _) hcs 2]
    rwa [Real.sq_sqrt hnn] at h1
  -- Decompose `a = α b + p_a`, `c = γ b + p_c` orthogonal to `b`!
  set α : ℝ := inner ℝ a b
  set γ : ℝ := inner ℝ b c
  let pa : SurfaceEuclideanSpace := a - α • b
  let pc : SurfaceEuclideanSpace := c - γ • b
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hcc : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hpa_sq : ‖pa‖ ^ 2 = 1 - α ^ 2 := by
    dsimp only [pa]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b, haa, hbb]
    dsimp only [α]; ring
  have hpc_sq : ‖pc‖ ^ 2 = 1 - γ ^ 2 := by
    dsimp only [pc]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b c, hcc, hbb]
    dsimp only [γ]; ring
  have hpa_le : ‖pa‖ ≤ τ₁ := le_of_sq_le_sq (by rw [hpa_sq]; exact hab_sq) hτ₁0
  have hpc_le : ‖pc‖ ≤ τ₂ := le_of_sq_le_sq (by rw [hpc_sq]; exact hbc_sq) hτ₂0
  have hpa_pc : |inner ℝ pa pc| ≤ τ₁ * τ₂ :=
    (abs_real_inner_le_norm pa pc).trans (mul_le_mul hpa_le hpc_le (norm_nonneg _) hτ₁0)
  have hac_eq : inner ℝ a c = α * γ + inner ℝ pa pc := by
    dsimp only [pa, pc]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hbb]
    dsimp only [α, γ]; ring
  -- Lower bound `|inner ℝ a c| ≥ √(1 - τ₁²) √(1 - τ₂²) - τ₁ τ₂ ≥ 0`!
  have hα_ge : Real.sqrt (1 - τ₁ ^ 2) ≤ |α| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [Real.sq_sqrt (by nlinarith only [hτ₁0, hτ₂0, hsum]), sq_abs]
    linarith only [hab_sq]
  have hγ_ge : Real.sqrt (1 - τ₂ ^ 2) ≤ |γ| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [Real.sq_sqrt (by nlinarith only [hτ₁0, hτ₂0, hsum]), sq_abs]
    linarith only [hbc_sq]
  have hcos_ge : Real.sqrt (1 - τ₁ ^ 2) * Real.sqrt (1 - τ₂ ^ 2) - τ₁ * τ₂ ≤ |inner ℝ a c| := by
    have htri := abs_sub_abs_le_abs_add (α * γ) (inner ℝ pa pc)
    rw [← hac_eq, abs_mul] at htri
    have hprod := mul_le_mul hα_ge hγ_ge (Real.sqrt_nonneg _) (abs_nonneg _)
    linarith only [htri, hprod, hpa_pc]
  have hcos_nn : 0 ≤ Real.sqrt (1 - τ₁ ^ 2) * Real.sqrt (1 - τ₂ ^ 2) - τ₁ * τ₂ := by
    have hsq : (τ₁ * τ₂) ^ 2 ≤ (Real.sqrt (1 - τ₁ ^ 2) * Real.sqrt (1 - τ₂ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith only [hτ₁0, hτ₂0, hsum]),
        Real.sq_sqrt (by nlinarith only [hτ₁0, hτ₂0, hsum])]
      have h1 : τ₁ ^ 2 + τ₂ ^ 2 ≤ (τ₁ + τ₂) ^ 2 := by nlinarith only [hτ₁0, hτ₂0]
      have h2 : (τ₁ + τ₂) ^ 2 ≤ 1 := by nlinarith only [hτ₁0, hτ₂0, hsum]
      nlinarith only [h1, h2]
    exact sub_nonneg.mpr (le_of_sq_le_sq hsq (by positivity))
  have hac_sq_ge : (Real.sqrt (1 - τ₁ ^ 2) * Real.sqrt (1 - τ₂ ^ 2) - τ₁ * τ₂) ^ 2 ≤
      inner ℝ a c ^ 2 := by
    rw [← sq_abs (inner ℝ a c)]
    exact pow_le_pow_left₀ hcos_nn hcos_ge 2
  have htrig_id : (Real.sqrt (1 - τ₁ ^ 2) * Real.sqrt (1 - τ₂ ^ 2) - τ₁ * τ₂) ^ 2 +
      (τ₁ * Real.sqrt (1 - τ₂ ^ 2) + τ₂ * Real.sqrt (1 - τ₁ ^ 2)) ^ 2 = 1 := by
    have s1 : Real.sqrt (1 - τ₁ ^ 2) ^ 2 = 1 - τ₁ ^ 2 :=
      Real.sq_sqrt (by nlinarith only [hτ₁0, hτ₂0, hsum])
    have s2 : Real.sqrt (1 - τ₂ ^ 2) ^ 2 = 1 - τ₂ ^ 2 :=
      Real.sq_sqrt (by nlinarith only [hτ₁0, hτ₂0, hsum])
    nlinarith only [s1, s2]
  have hsin_le : τ₁ * Real.sqrt (1 - τ₂ ^ 2) + τ₂ * Real.sqrt (1 - τ₁ ^ 2) ≤ τ₁ + τ₂ := by
    have r1 : Real.sqrt (1 - τ₁ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith only [sq_nonneg τ₁]
    have r2 : Real.sqrt (1 - τ₂ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith only [sq_nonneg τ₂]
    nlinarith only [r1, r2, hτ₁0, hτ₂0]
  have hgoal_sq : 1 - inner ℝ a c ^ 2 ≤ (τ₁ + τ₂) ^ 2 := by
    have h1 : (τ₁ * Real.sqrt (1 - τ₂ ^ 2) + τ₂ * Real.sqrt (1 - τ₁ ^ 2)) ^ 2 ≤ (τ₁ + τ₂) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_le 2
    linarith only [hac_sq_ge, htrig_id, h1]
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [hτ₁0, hτ₂0], hgoal_sq⟩

/-- Helper: an orthogonal `AlmostFlatMultigraph` on `barrierRegularLocus Q` at `w` gives a unit
vector `N_q ∈ SurfaceEuclideanSpace` orthogonal to the full tangent image `range (fderiv (coord ∘ F) (Ψ w))`
whose angle to `T⁻¹ e₃` has sine `≤ ε / √(1 + ε²) ≤ ε`. -/
private lemma cm1_multigraph_unit_normal_at
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → barrierRegularLocus Q} {u : ℂ → ℝ}
    {r₁ r₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ u r₁ r₂ α N ε)
    (hε0 : 0 ≤ ε) {w : ℂ} (hw : w ∈ almostFlatLogRegion r₁ r₂ α N) :
    ∃ N_q : SurfaceEuclideanSpace,
      ‖N_q‖ = 1 ∧
      (∀ v : ℂ, inner ℝ (coordinateToEuclidean
        (fderiv ℝ (fun z => surfaceCartesianEquiv (Q z : 𝔼)) (Ψ w : ℂ) v)) N_q = 0) ∧
      Real.sqrt (1 - inner ℝ N_q (coordinateToEuclidean (T.symm ![0, 0, 1])) ^ 2) ≤
        ε / Real.sqrt (1 + ε ^ 2) := by
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have hF_sm : ContDiffAt ℝ ∞ F (Ψ w : ℂ) := by
    obtain ⟨_, O, openO, subO, smoothQ⟩ := hQ
    have hmem : (Ψ w : ℂ) ∈ O := subO (ball_subset_closedBall (barrierRegularLocus_inside Q (Ψ w).2))
    have hsmQ : ContDiffAt ℝ ∞ (fun z => (Q z : 𝔼)) (Ψ w : ℂ) :=
      (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn smoothQ)).contDiffAt
        (openO.mem_nhds hmem)
    exact surfaceCartesianEquiv.contDiff.contDiffAt.comp _ hsmQ
  have hΨ_sm : ContDiffAt ℝ ∞ (fun w' => (Ψ w' : ℂ)) w :=
    cm1_regularLocus_param_contDiffAt hQ mg hw
  have hcomp_eq : (fun w' => T (F (Ψ w' : ℂ))) =ᶠ[𝓝 w] logarithmicGraph u := by
    filter_upwards [(isOpen_almostFlatLogRegion r₁ r₂ α N).mem_nhds hw] with w' hw'
    exact mg.graph w' hw'
  have hdu := (mg.smooth w hw).differentiableAt (by simp)
  have hfd_comp (d : ℂ) : T (fderiv ℝ F (Ψ w : ℂ) (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w d)) =
      fderiv ℝ (logarithmicGraph u) w d := by
    have h1 := ((T.hasFDerivAt.comp _ (hF_sm.differentiableAt (by simp)).hasFDerivAt).comp w
      (hΨ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 := congrArg (fun L : ℂ →L[ℝ] Fin 3 → ℝ => L d) (h1.symm.trans hcomp_eq.fderiv_eq)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h2
  -- `fderiv (fun w' => (Ψ w' : ℂ)) w : ℂ →L[ℝ] ℂ` is surjective since `d(logGraph u)` is injective!
  have hinj_Ψ : Function.Injective (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h0 : fderiv ℝ (logarithmicGraph u) w d = 0 := by
      rw [← hfd_comp d, hd, map_zero, map_zero]
    rw [logarithmicGraph_fderiv hdu d] at h0
    have h00 : (d * Complex.exp w).re = 0 := congrFun h0 0
    have h01 : (d * Complex.exp w).im = 0 := congrFun h0 1
    have hmul : d * Complex.exp w = 0 := Complex.ext h00 h01
    exact (mul_eq_zero.mp hmul).resolve_right (Complex.exp_ne_zero w)
  have hsurj_Ψ : Function.Surjective (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w) :=
    LinearMap.injective_iff_surjective.mp hinj_Ψ
  -- Build the explicit normal `n_std = (-p₀, -p₁, 1) / √(1 + p₀² + p₁²)` in `T`-coordinates!
  set e_w : ℂ := Complex.exp w
  have he_ne : ‖e_w‖ ≠ 0 := (norm_pos_iff.mpr (Complex.exp_ne_zero w)).ne'
  set r : ℝ := Real.exp w.re
  have hr_pos : 0 < r := Real.exp_pos w.re
  set c_r : ℝ := e_w.re / r
  set s_r : ℝ := e_w.im / r
  have hcs : c_r ^ 2 + s_r ^ 2 = 1 := by
    have hsq : e_w.re ^ 2 + e_w.im ^ 2 = r ^ 2 := by
      rw [show e_w.re ^ 2 + e_w.im ^ 2 = ‖e_w‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring,
        Complex.norm_exp]
    dsimp only [c_r, s_r]; field_simp [hr_pos.ne']; linarith
  set a₁ : ℝ := fderiv ℝ u w 1 / r
  set a₂ : ℝ := fderiv ℝ u w I / r
  set p₀ : ℝ := c_r * a₁ - s_r * a₂
  set p₁ : ℝ := s_r * a₁ + c_r * a₂
  have hp_sq : p₀ ^ 2 + p₁ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
    dsimp only [p₀, p₁]; nlinarith only [hcs]
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 ≤ ε ^ 2 := by
    have hg := mg.gradient w hw
    have hr2 : Real.exp (2 * w.re) = r ^ 2 := by
      dsimp only [r]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hr2] at hg
    dsimp only [a₁, a₂]
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (pow_pos hr_pos 2)]
    linarith only [hg]
  set D : ℝ := Real.sqrt (1 + p₀ ^ 2 + p₁ ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let n_std : Fin 3 → ℝ := ![-p₀ / D, -p₁ / D, 1 / D]
  have hn_dot : n_std ⬝ᵥ n_std = 1 := by
    simp only [n_std, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hD2 : D ^ 2 = 1 + p₀ ^ 2 + p₁ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hD_pos.ne']; nlinarith only [hD2]
  let N_q : SurfaceEuclideanSpace := coordinateToEuclidean (T.symm n_std)
  have hN_norm : ‖N_q‖ = 1 := by
    dsimp only [N_q]
    rw [orthogonal_coord_norm_eq (orthogonal_symm mg.orthogonal)]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, hn_dot, one_pow]
  have hN_orth : ∀ v : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ F (Ψ w : ℂ) v)) N_q = 0 := by
    intro v
    obtain ⟨d, rfl⟩ := hsurj_Ψ v
    dsimp only [N_q]
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial]
    have hsym : fderiv ℝ F (Ψ w : ℂ) (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w d) ⬝ᵥ T.symm n_std =
        T (fderiv ℝ F (Ψ w : ℂ) (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w d)) ⬝ᵥ n_std := by
      have := orthogonal_symm mg.orthogonal (T (fderiv ℝ F (Ψ w : ℂ)
        (fderiv ℝ (fun w' => (Ψ w' : ℂ)) w d))) n_std
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using this
    rw [dotProduct_comm, hsym, hfd_comp d, logarithmicGraph_fderiv hdu d]
    simp only [n_std, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hexp_d : fderiv ℝ u w d = d.re * (r * a₁) + d.im * (r * a₂) := by
      have h1 := real_linear_complex_expansion (fderiv ℝ u w) d
      simp only [smul_eq_mul] at h1
      have ha1 : r * a₁ = fderiv ℝ u w 1 := mul_div_cancel₀ _ hr_pos.ne'
      have ha2 : r * a₂ = fderiv ℝ u w I := mul_div_cancel₀ _ hr_pos.ne'
      rw [ha1, ha2]; exact h1
    have hre_e : e_w.re = r * c_r := (mul_div_cancel₀ _ hr_pos.ne').symm
    have him_e : e_w.im = r * s_r := (mul_div_cancel₀ _ hr_pos.ne').symm
    have hre_d : (d * Complex.exp w).re = d.re * (r * c_r) - d.im * (r * s_r) := by
      change (d * e_w).re = _; rw [Complex.mul_re, hre_e, him_e]
    have him_d : (d * Complex.exp w).im = d.re * (r * s_r) + d.im * (r * c_r) := by
      change (d * e_w).im = _; rw [Complex.mul_im, hre_e, him_e]
    rw [hexp_d, hre_d, him_d]
    dsimp only [p₀, p₁]
    field_simp [hD_pos.ne']
    linear_combination -r * (d.re * a₁ + d.im * a₂) * hcs
  have hN_sin : Real.sqrt (1 - inner ℝ N_q (coordinateToEuclidean (T.symm ![0, 0, 1])) ^ 2) ≤
      ε / Real.sqrt (1 + ε ^ 2) := by
    have hin : inner ℝ N_q (coordinateToEuclidean (T.symm ![0, 0, 1])) = 1 / D := by
      dsimp only [N_q]
      rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
        star_trivial, orthogonal_symm mg.orthogonal]
      simp [n_std, dotProduct, Fin.sum_univ_three]
    rw [hin]
    have hD2 : D ^ 2 = 1 + (p₀ ^ 2 + p₁ ^ 2) := by
      have := Real.sq_sqrt (show 0 ≤ 1 + p₀ ^ 2 + p₁ ^ 2 by positivity); linarith
    have h1 : 1 - (1 / D) ^ 2 = (p₀ ^ 2 + p₁ ^ 2) / (1 + (p₀ ^ 2 + p₁ ^ 2)) := by
      field_simp [hD_pos.ne']; linarith
    rw [h1, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hp_sq, ha_sq]
  exact ⟨N_q, hN_norm, hN_orth, hN_sin⟩

/-- Two unit normals to the same 2D tangent plane in `ℝ³` coincide up to sign (`|⟪N₁, N₂⟫| = 1`). -/
private lemma cm1_unit_normals_collinear {L : ℂ →L[ℝ] Fin 3 → ℝ} (hinj : Function.Injective L)
    {N₁ N₂ : SurfaceEuclideanSpace} (h1 : ‖N₁‖ = 1) (h2 : ‖N₂‖ = 1)
    (ho1 : ∀ v : ℂ, inner ℝ (coordinateToEuclidean (L v)) N₁ = 0)
    (ho2 : ∀ v : ℂ, inner ℝ (coordinateToEuclidean (L v)) N₂ = 0) :
    inner ℝ N₁ N₂ ^ 2 = 1 := by
  let v₁ : SurfaceEuclideanSpace := coordinateToEuclidean (L 1)
  let v₂ : SurfaceEuclideanSpace := coordinateToEuclidean (L I)
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : coordinateToEuclidean (L ((c 0 : ℂ) + (c 1 : ℂ) * I)) = 0 := by
      have hlin : L ((c 0 : ℂ) + (c 1 : ℂ) * I) = c 0 • L 1 + c 1 • L I := by
        rw [show (c 0 : ℂ) = c 0 • (1 : ℂ) by simp [Complex.real_smul],
          show (c 1 : ℂ) * I = c 1 • I by simp [Complex.real_smul], map_add, map_smul, map_smul]
      rw [hlin, map_add, map_smul, map_smul]
      simpa [Fin.sum_univ_two, v₁, v₂] using hc
    have hL0 : L ((c 0 : ℂ) + (c 1 : ℂ) * I) = 0 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective (by simpa using hcomb)
    have hz0 : (c 0 : ℂ) + (c 1 : ℂ) * I = 0 := hinj (by simpa using hL0)
    intro i; fin_cases i
    · simpa using congrArg Complex.re hz0
    · simpa using congrArg Complex.im hz0
  -- If `N₂ - ⟪N₂, N₁⟫ • N₁ ≠ 0`, then `v₁, v₂, N₁, N₂ - ⟪N₂, N₁⟫ • N₁` would be 4 linearly independent vectors in `ℝ³`!
  set p : SurfaceEuclideanSpace := N₂ - inner ℝ N₁ N₂ • N₁
  have hp0 : p = 0 := by
    by_contra hne
    have hlin4 : LinearIndependent ℝ ![v₁, v₂, N₁, p] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hv_orth_N1 : inner ℝ (c 0 • v₁ + c 1 • v₂) N₁ = 0 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ho1 1, ho1 I]; ring
      have hv_orth_p : inner ℝ (c 0 • v₁ + c 1 • v₂) p = 0 := by
        dsimp only [p]
        rw [inner_sub_right, real_inner_smul_right, hv_orth_N1,
          inner_add_left, real_inner_smul_left, real_inner_smul_left, ho2 1, ho2 I]; ring
      have hN1_p : inner ℝ N₁ p = 0 := by
        dsimp only [p]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1]; ring
      have hN1_N1 : inner ℝ N₁ N₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
      have hsum_eq : c 0 • v₁ + c 1 • v₂ + c 2 • N₁ + c 3 • p = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using hc
      have hc2 : c 2 = 0 := by
        have h := congrArg (fun x => inner ℝ x N₁) hsum_eq
        rw [inner_zero_left, inner_add_left, inner_add_left, hv_orth_N1,
          real_inner_smul_left, real_inner_smul_left, hN1_N1, real_inner_comm N₁ p, hN1_p] at h
        linarith
      have hc3 : c 3 = 0 := by
        have h := congrArg (fun x => inner ℝ x p) hsum_eq
        rw [inner_zero_left, inner_add_left, inner_add_left, hv_orth_p,
          real_inner_smul_left, real_inner_smul_left, hN1_p, real_inner_self_eq_norm_sq] at h
        have hppos : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
        nlinarith only [h, hppos]
      have hlin2 : c 0 • v₁ + c 1 • v₂ = 0 := by
        rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hsum_eq; exact hsum_eq
      have h2 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hlin2)
      intro i; fin_cases i
      · exact h2 0
      · exact h2 1
      · exact hc2
      · exact hc3
    have hcard := hlin4.fintype_card_le_finrank
    have hfin : Module.finrank ℝ SurfaceEuclideanSpace = 3 := by
      simp [SurfaceEuclideanSpace]
    simp only [Fintype.card_fin, hfin] at hcard
    omega
  have hp_sq : ‖p‖ ^ 2 = 1 - inner ℝ N₁ N₂ ^ 2 := by
    dsimp only [p]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm N₂ N₁, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1, h2]
    ring
  rw [hp0, norm_zero, zero_pow two_ne_zero] at hp_sq
  linarith only [hp_sq]

/-- **Plane tilt from a single common parameter point (`cst` §2.3)**:
if a horizontal multigraph `mg_g` (slope `≤ τ₁`) and a tilted multigraph `mg_w` (frame `T`,
slope `≤ ε_w`) on `barrierRegularLocus Q` share ONE common parameter `Ψ_g w_g = Ψ_w w_w`, then
`√((T ![0, 0, 1] 0)² + (T ![0, 0, 1] 1)²) ≤ τ₁ + ε_w`. -/
theorem cm1_wall_tilt_from_common_point
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ_g : ℂ → barrierRegularLocus Q} {u_g : ℂ → ℝ} {r₁ r₂ α_g : ℝ} {N_g : ℕ} {τ₁ : ℝ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₁ r₂ α_g N_g τ₁)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ_w : ℂ → barrierRegularLocus Q} {u_w : ℂ → ℝ} {ρ₁ ρ₂ α_w : ℝ} {N_w : ℕ} {ε_w : ℝ}
    (mg_w : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ_w u_w ρ₁ ρ₂ α_w N_w ε_w)
    (hτ₁0 : 0 ≤ τ₁) (hε_w0 : 0 ≤ ε_w) (hsum : τ₁ + ε_w ≤ 1)
    {w_g w_w : ℂ} (hw_g : w_g ∈ almostFlatLogRegion r₁ r₂ α_g N_g)
    (hw_w : w_w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w N_w)
    (hcommon : Ψ_g w_g = Ψ_w w_w) :
    Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ τ₁ + ε_w := by
  obtain ⟨N₁, hN₁_norm, hN₁_orth, hN₁_sin⟩ := cm1_multigraph_unit_normal_at hQ mg_g hτ₁0 hw_g
  obtain ⟨N₂, hN₂_norm, hN₂_orth, hN₂_sin⟩ := cm1_multigraph_unit_normal_at hQ mg_w hε_w0 hw_w
  rw [← hcommon] at hN₂_orth
  have hcol : inner ℝ N₁ N₂ ^ 2 = 1 :=
    cm1_unit_normals_collinear (barrierRegularLocus_regular Q (Ψ_g w_g : ℂ) (Ψ_g w_g).2)
      hN₁_norm hN₂_norm hN₁_orth hN₂_orth
  -- So `N₂ = ± N₁`, hence `inner ℝ N₁ (coord (T.symm e₃)) ^ 2 = inner ℝ N₂ (coord (T.symm e₃)) ^ 2`!
  have hN₂_eq : N₂ = N₁ ∨ N₂ = -N₁ := by
    have h1 : inner ℝ N₁ N₂ = 1 ∨ inner ℝ N₁ N₂ = -1 := sq_eq_one_iff.mp hcol
    rcases h1 with hp | hm
    · left
      have hsq : ‖N₂ - N₁‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm N₁ N₂, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hN₁_norm, hN₂_norm, hp]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · right
      have hsq : ‖N₂ + N₁‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm N₁ N₂, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hN₁_norm, hN₂_norm, hm]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let e₃ : SurfaceEuclideanSpace := coordinateToEuclidean ![0, 0, 1]
  let w₃ : SurfaceEuclideanSpace := coordinateToEuclidean (T.symm ![0, 0, 1])
  have he₃_norm : ‖e₃‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₃, coordinateToEuclidean_apply, dotProduct, Fin.sum_univ_three]
  have hw₃_norm : ‖w₃‖ = 1 := by
    dsimp only [w₃]; rw [orthogonal_coord_norm_eq (orthogonal_symm mg_w.orthogonal)]; exact he₃_norm
  have hsin1 : Real.sqrt (1 - inner ℝ e₃ N₁ ^ 2) ≤ τ₁ := by
    rw [real_inner_comm]
    refine (show Real.sqrt (1 - inner ℝ N₁ e₃ ^ 2) ≤ τ₁ / Real.sqrt (1 + τ₁ ^ 2) from by
      simpa [e₃] using hN₁_sin).trans ?_
    exact div_le_self hτ₁0 (Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg τ₁]))
  have hsin2 : Real.sqrt (1 - inner ℝ N₁ w₃ ^ 2) ≤ ε_w := by
    have hsq_eq : inner ℝ N₁ w₃ ^ 2 = inner ℝ N₂ w₃ ^ 2 := by
      rcases hN₂_eq with rfl | rfl <;> simp
    rw [hsq_eq]
    exact hN₂_sin.trans (div_le_self hε_w0 (Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg ε_w])))
  have htri := cm1_unit_vector_sin_triangle he₃_norm hN₁_norm hw₃_norm hτ₁0 hε_w0 hsum hsin1 hsin2
  -- Show `(T e₃ 0)² + (T e₃ 1)² = 1 - ⟪e₃, w₃⟫²`!
  have hdot_eq : inner ℝ e₃ w₃ = T ![0, 0, 1] 2 := by
    dsimp only [e₃, w₃]
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, orthogonal_symm_dot_right mg_w.orthogonal]
    simp [dotProduct, Fin.sum_univ_three]
  have hunit_T : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
    have h := mg_w.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    linarith
  have hrad_eq : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 = 1 - inner ℝ e₃ w₃ ^ 2 := by
    rw [hdot_eq]; linarith
  rwa [hrad_eq]

/-! ## 6. Sharp wall gradient bound (`≤ spacerDeltaW = 2.1 × 10⁻⁶`) after horizontal re-graphing -/

/-- **Sharp horizontal wall slope bound**: if `(Ψ_h, u_h)` is a horizontal `AlmostFlatMultigraph`
on `barrierRegularLocus Q` whose image lies inside a tilted `AlmostFlatMultigraph` `mg_w`
(frame `T` with plane tilt `sin ≤ η`, slope `≤ ε_w`, `η + ε_w ≤ 1 / 100`), then at every `ξ`
the horizontal gradient satisfies
`fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2 ≤ ((η + ε_w) ^ 2 / (1 - (η + ε_w) ^ 2)) * exp (2 * ξ.re)`.
In particular, for `η ≤ 15 / 10^7` and `ε_w ≤ 5 / 10^7`, the slope is `≤ spacerDeltaW = 2.1 × 10⁻⁶`. -/
theorem cm1_tilted_wall_sharpen_horizontal_gradient
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ_w : ℂ → barrierRegularLocus Q} {u_w : ℂ → ℝ} {ρ₁ ρ₂ α_w : ℝ} {N_w : ℕ} {ε_w η : ℝ}
    (mg_w : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ_w u_w ρ₁ ρ₂ α_w N_w ε_w)
    (hε0 : 0 ≤ ε_w) (hη0 : 0 ≤ η) (hsum : η + ε_w ≤ 1 / 100)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    {Ψ_h : ℂ → barrierRegularLocus Q} {u_h : ℂ → ℝ} {r₁ r₂ α_h : ℝ} {N_h : ℕ} {ε_h : ℝ}
    (mg_h : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_h u_h r₁ r₂ α_h N_h ε_h)
    {ξ w : ℂ} (hξ : ξ ∈ almostFlatLogRegion r₁ r₂ α_h N_h)
    (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w N_w)
    (hmatch : Ψ_h ξ = Ψ_w w) :
    fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2 ≤
      ((η + ε_w) ^ 2 / (1 - (η + ε_w) ^ 2)) * Real.exp (2 * ξ.re) := by
  -- Compare unit normal `N_h` of `mg_h` at `ξ` with unit normal `N_w` of `mg_w` at `w`!
  obtain ⟨N_w, hNw_norm, hNw_orth, hNw_sin⟩ := cm1_multigraph_unit_normal_at hQ mg_w hε0 hw
  let e₃ : SurfaceEuclideanSpace := coordinateToEuclidean ![0, 0, 1]
  let w₃ : SurfaceEuclideanSpace := coordinateToEuclidean (T.symm ![0, 0, 1])
  have he₃_norm : ‖e₃‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₃, coordinateToEuclidean_apply, dotProduct, Fin.sum_univ_three]
  have hw₃_norm : ‖w₃‖ = 1 := by
    dsimp only [w₃]; rw [orthogonal_coord_norm_eq (orthogonal_symm mg_w.orthogonal)]; exact he₃_norm
  have hsin_ew : Real.sqrt (1 - inner ℝ e₃ w₃ ^ 2) ≤ η := by
    have hdot_eq : inner ℝ e₃ w₃ = T ![0, 0, 1] 2 := by
      dsimp only [e₃, w₃]
      rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
        star_trivial, orthogonal_symm_dot_right mg_w.orthogonal]
      simp [dotProduct, Fin.sum_univ_three]
    have hunit_T : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
      have h := mg_w.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    rw [show 1 - inner ℝ e₃ w₃ ^ 2 = (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 by rw [hdot_eq]; linarith]
    exact htilt
  have hsin_wN : Real.sqrt (1 - inner ℝ w₃ N_w ^ 2) ≤ ε_w := by
    rw [real_inner_comm]
    exact hNw_sin.trans (div_le_self hε0 (Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg ε_w])))
  have hsin_eN : Real.sqrt (1 - inner ℝ e₃ N_w ^ 2) ≤ η + ε_w :=
    cm1_unit_vector_sin_triangle he₃_norm hw₃_norm hNw_norm hη0 hε0 (by linarith) hsin_ew hsin_wN
  -- Compute exact horizontal slope of `u_h` from `N_w ⊥ T_{Ψ_h ξ} Γ`!
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have hF_sm : ContDiffAt ℝ ∞ F (Ψ_h ξ : ℂ) := by
    obtain ⟨_, O, openO, subO, smoothQ⟩ := hQ
    have hmem : (Ψ_h ξ : ℂ) ∈ O := subO (ball_subset_closedBall (barrierRegularLocus_inside Q (Ψ_h ξ).2))
    have hsmQ : ContDiffAt ℝ ∞ (fun z => (Q z : 𝔼)) (Ψ_h ξ : ℂ) :=
      (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn smoothQ)).contDiffAt
        (openO.mem_nhds hmem)
    exact surfaceCartesianEquiv.contDiff.contDiffAt.comp _ hsmQ
  have hΨ_sm : ContDiffAt ℝ ∞ (fun ξ' => (Ψ_h ξ' : ℂ)) ξ :=
    cm1_regularLocus_param_contDiffAt hQ mg_h hξ
  have hcomp_eq : (fun ξ' => F (Ψ_h ξ' : ℂ)) =ᶠ[𝓝 ξ] logarithmicGraph u_h := by
    filter_upwards [(isOpen_almostFlatLogRegion r₁ r₂ α_h N_h).mem_nhds hξ] with ξ' hξ'
    simpa using mg_h.graph ξ' hξ'
  have hdu := (mg_h.smooth ξ hξ).differentiableAt (by simp)
  have horth_lg (d : ℂ) : inner ℝ (coordinateToEuclidean (fderiv ℝ (logarithmicGraph u_h) ξ d)) N_w = 0 := by
    have h1 := ((hF_sm.differentiableAt (by simp)).hasFDerivAt.comp ξ
      (hΨ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (logarithmicGraph u_h) ξ d =
        fderiv ℝ F (Ψ_h ξ : ℂ) (fderiv ℝ (fun ξ' => (Ψ_h ξ' : ℂ)) ξ d) := by
      have := congrArg (fun L : ℂ →L[ℝ] Fin 3 → ℝ => L d) (hcomp_eq.fderiv_eq.symm.trans h1)
      simpa only [ContinuousLinearMap.comp_apply] using this
    rw [h2, hmatch]
    exact hNw_orth _
  -- Evaluate `horth_lg` at `d = 1` and `d = I`: gives `n₂² * (u₁² + u_I²) = (n₀² + n₁²) * e^{2 ξ.re}`!
  set n₀ : ℝ := N_w 0
  set n₁ : ℝ := N_w 1
  set n₂ : ℝ := N_w 2
  have hn_sq : n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq N_w
    rw [hNw_norm, one_pow] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, Fin.sum_univ_three, star_trivial] at h
    dsimp only [n₀, n₁, n₂]; linarith
  have hn2_eq : inner ℝ e₃ N_w = n₂ := by
    dsimp only [e₃, n₂]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [coordinateToEuclidean_apply, dotProduct, Fin.sum_univ_three]
  have hhoriz_le : n₀ ^ 2 + n₁ ^ 2 ≤ (η + ε_w) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_eN 2
    rw [hn2_eq, Real.sq_sqrt (by nlinarith only [hn_sq, sq_nonneg n₀, sq_nonneg n₁])] at h1
    linarith only [h1, hn_sq]
  have hn2_ge : 1 - (η + ε_w) ^ 2 ≤ n₂ ^ 2 := by linarith only [hn_sq, hhoriz_le]
  have h1 := horth_lg 1
  have hI := horth_lg I
  rw [logarithmicGraph_fderiv hdu 1, one_mul] at h1
  rw [logarithmicGraph_fderiv hdu I] at hI
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1 hI
  simp only [coordinateToEuclidean_apply, dotProduct, Fin.sum_univ_three, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.mul_re, Complex.mul_im, I_re, I_im, zero_mul, one_mul,
    zero_sub] at h1 hI
  have hid : n₂ ^ 2 * (fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2) =
      (n₀ ^ 2 + n₁ ^ 2) * ((Complex.exp ξ).re ^ 2 + (Complex.exp ξ).im ^ 2) := by
    have e1 : fderiv ℝ u_h ξ 1 * n₂ = -((Complex.exp ξ).re * n₀ + (Complex.exp ξ).im * n₁) := by
      dsimp only [n₀, n₁, n₂]; linarith only [h1]
    have e2 : fderiv ℝ u_h ξ I * n₂ = -(-(Complex.exp ξ).im * n₀ + (Complex.exp ξ).re * n₁) := by
      dsimp only [n₀, n₁, n₂]; linarith only [hI]
    calc n₂ ^ 2 * (fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2)
        = (fderiv ℝ u_h ξ 1 * n₂) ^ 2 + (fderiv ℝ u_h ξ I * n₂) ^ 2 := by ring
      _ = (-((Complex.exp ξ).re * n₀ + (Complex.exp ξ).im * n₁)) ^ 2 +
            (-(-(Complex.exp ξ).im * n₀ + (Complex.exp ξ).re * n₁)) ^ 2 := by rw [e1, e2]
      _ = (n₀ ^ 2 + n₁ ^ 2) * ((Complex.exp ξ).re ^ 2 + (Complex.exp ξ).im ^ 2) := by ring
  have hexp_sq : (Complex.exp ξ).re ^ 2 + (Complex.exp ξ).im ^ 2 = Real.exp (2 * ξ.re) := by
    rw [show (Complex.exp ξ).re ^ 2 + (Complex.exp ξ).im ^ 2 = ‖Complex.exp ξ‖ ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring, Complex.norm_exp, sq, ← Real.exp_add]
    congr 1; ring
  rw [hexp_sq] at hid
  have hden_pos : 0 < 1 - (η + ε_w) ^ 2 := by nlinarith only [hη0, hε0, hsum]
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  have hmul1 : (fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2) * (1 - (η + ε_w) ^ 2) ≤
      n₂ ^ 2 * (fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hn2_ge (by positivity)
  have hmul2 : (n₀ ^ 2 + n₁ ^ 2) * Real.exp (2 * ξ.re) ≤ (η + ε_w) ^ 2 * Real.exp (2 * ξ.re) :=
    mul_le_mul_of_nonneg_right hhoriz_le (Real.exp_pos _).le
  linarith only [hmul1, hid, hmul2]

/-- Numeric specialization to `spacerDeltaW = 2.1 × 10⁻⁶` for `η ≤ 15 / 10^7` and `ε_w ≤ 5 / 10^7`. -/
theorem cm1_sharp_wall_slope_le_spacerDeltaW {η ε_w : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 15 / 10 ^ 7) (hε0 : 0 ≤ ε_w) (hε : ε_w ≤ 5 / 10 ^ 7) :
    (η + ε_w) ^ 2 / (1 - (η + ε_w) ^ 2) ≤ spacerDeltaW ^ 2 := by
  have hden : 0 < 1 - (η + ε_w) ^ 2 := by nlinarith only [hη0, hη, hε0, hε]
  rw [div_le_iff₀ hden]
  unfold spacerDeltaW
  nlinarith only [hη0, hη, hε0, hε]

/-! ## 7. Re-graphing a 2-valued tilted barrier wall horizontally on BOTH overlapping halves -/

/-- Horizontal `2 π`-shift of an `AlmostFlatMultigraph`. -/
theorem cm1_multigraph_shift_two_pi {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) (k : ℤ) :
    AlmostFlatMultigraph X κ T
      (fun w => Ψ (w - (k : ℂ) * logarithmicGraphStep))
      (fun w => u (w - (k : ℂ) * logarithmicGraphStep))
      ρ₁ ρ₂ (α + (k : ℝ) * (2 * Real.pi)) N ε := by
  let sh : ℂ → ℂ := fun w => w - (k : ℂ) * logarithmicGraphStep
  have hsh_mem : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (α + (k : ℝ) * (2 * Real.pi)) N,
      sh w ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    have hre : (sh w).re = w.re := by simp [sh, logarithmicGraphStep]
    have him : (sh w).im = w.im - (k : ℝ) * (2 * Real.pi) := by
      simp [sh, logarithmicGraphStep]
    exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; linarith [hw.2.2.1], by rw [him]; linarith [hw.2.2.2]⟩
  have hsh_exp : ∀ w : ℂ, Complex.exp (sh w) = Complex.exp w := fun w => by
    dsimp only [sh, logarithmicGraphStep]
    rw [sub_eq_add_neg, Complex.exp_add]
    have hper : Complex.exp (-(↑k * (2 * ↑Real.pi * I))) = 1 := by
      rw [show -(↑k * (2 * ↑Real.pi * I)) = ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    rw [hper, mul_one]
  refine ⟨mg.orthogonal, mg.continuous.comp (continuous_id.sub continuous_const).continuousOn hsh_mem,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [mg.graph (sh w) (hsh_mem w hw)]
    ext j; fin_cases j
    · simp [logarithmicGraph, hsh_exp w]
    · simp [logarithmicGraph, hsh_exp w]
    · rfl
  · intro w hw
    exact (mg.smooth (sh w) (hsh_mem w hw)).comp w (contDiffAt_id.sub contDiffAt_const)
  · intro w hw
    have hlg_eq : logarithmicGraph (u ∘ sh) = (logarithmicGraph u) ∘ sh := by
      funext z; ext j; fin_cases j <;> simp [logarithmicGraph, hsh_exp z]
    have hmin := mg.minimal (sh w) (hsh_mem w hw)
    have hsm : ContDiffAt ℝ 2 (logarithmicGraph u) (sh w) :=
      (logarithmicGraph_contDiffAt (mg.smooth (sh w) (hsh_mem w hw))).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
    have hre := minimal_surface_reparametrization hsm
      ((contDiffAt_id.sub contDiffAt_const).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)) hmin
    rw [← hlg_eq] at hre
    exact hre
  · intro w hw
    have hfd : fderiv ℝ (u ∘ sh) w = fderiv ℝ u (sh w) := by
      have hdu := (mg.smooth (sh w) (hsh_mem w hw)).differentiableAt (by simp)
      have h1 := (hdu.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const _)).fderiv
      simpa using h1
    change fderiv ℝ (u ∘ sh) w 1 ^ 2 + fderiv ℝ (u ∘ sh) w I ^ 2 ≤ _
    rw [hfd]
    have hre : (sh w).re = w.re := by simp [sh, logarithmicGraphStep]
    rw [← hre]; exact mg.gradient (sh w) (hsh_mem w hw)
  · intro w hw
    have hre : (sh w).re = w.re := by simp [sh, logarithmicGraphStep]
    rw [← hre]; exact mg.curvature (sh w) (hsh_mem w hw)

/-- Wide Banach contraction inverse of `F(w) = w + i θ₀ + h(w)` on the `3 π`-wide strip
`log (2 ρ₁) < ξ.re < log (ρ₂ / 2)`, `α + θ₀ + 1 / 2 < ξ.im < α + θ₀ + 4 π - 1 / 2`. -/
private theorem cm1_log_contraction_inverse_wide {h : ℂ → ℂ} {ρ₁ ρ₂ α θ₀ η : ℝ}
    (_hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000) (hρ₁ : 0 < ρ₁) (hρ₁₂ : 4 * ρ₁ < ρ₂)
    (hh_norm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α 2, ‖h w‖ ≤ 10 * η)
    (hh_sm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α 2, ContDiffAt ℝ ∞ h w)
    (hh_df : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α 2, ‖fderiv ℝ h w‖ ≤ 1 / 50) :
    let Ω_w : Set ℂ := {ξ : ℂ | Real.log (2 * ρ₁) < ξ.re ∧ ξ.re < Real.log (ρ₂ / 2) ∧
      α + θ₀ + 1 / 2 < ξ.im ∧ ξ.im < α + θ₀ + 4 * Real.pi - 1 / 2}
    ∃ w_map : ℂ → ℂ,
      MapsTo w_map Ω_w (almostFlatLogRegion ρ₁ ρ₂ α 2) ∧
      (∀ ξ ∈ Ω_w, w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ) ∧
      (∀ ξ ∈ Ω_w, ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η) ∧
      (∀ ξ ∈ Ω_w, ContDiffAt ℝ ∞ w_map ξ) := by
  classical
  intro Ω_w
  have hΩ_open : IsOpen Ω_w :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hball_sub (ξ : ℂ) (hξ : ξ ∈ Ω_w) :
      closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) ⊆ almostFlatLogRegion ρ₁ ρ₂ α 2 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := abs_le.mp ((abs_re_le_norm _).trans hw)
    have him := abs_le.mp ((abs_im_le_norm _).trans hw)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero] at hre him
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_l : Real.log (2 * ρ₁) = Real.log 2 + Real.log ρ₁ := Real.log_mul (by norm_num) hρ₁.ne'
    have hlog_u : Real.log (ρ₂ / 2) = Real.log ρ₂ - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    refine ⟨by linarith [hξ.1, hlog_l], by linarith [hξ.2.1, hlog_u],
      by linarith [hξ.2.2.1], ?_⟩
    have h2 := hξ.2.2.2
    push_cast
    linarith
  have hh_lip (ξ : ℂ) (hξ : ξ ∈ Ω_w) :
      LipschitzOnWith (1 / 50 : NNReal) h (closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2)) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun w hw => (hh_sm w (hball_sub ξ hξ hw)).differentiableAt (by simp))
      (fun w hw => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hh_df w (hball_sub ξ hξ hw))
      (convex_closedBall _ _)
  have hexists (ξ : ℂ) (hξ : ξ ∈ Ω_w) :
      ∃ w ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2), w + (θ₀ : ℂ) * I + h w = ξ := by
    let B := closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2)
    let instCompleteB : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    let x0 : B := ⟨ξ - (θ₀ : ℂ) * I, mem_closedBall_self (by norm_num)⟩
    let instNonemptyB : Nonempty B := ⟨x0⟩
    let Φ : B → B := fun w =>
      ⟨ξ - (θ₀ : ℂ) * I - h w.1, by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (hh_norm w.1 (hball_sub ξ hξ w.2)).trans (by linarith)⟩
    have hcontr : ContractingWith (1 / 50 : NNReal) Φ := by
      refine ⟨by norm_num, fun x y => ?_⟩
      change edist (ξ - (θ₀ : ℂ) * I - h x.1) (ξ - (θ₀ : ℂ) * I - h y.1) ≤ (1 / 50 : NNReal) * edist x.1 y.1
      rw [edist_sub_left]; exact hh_lip ξ hξ x.2 y.2
    let w_fix : B := hcontr.fixedPoint Φ
    refine ⟨w_fix.1, w_fix.2, ?_⟩
    have hval : ξ - (θ₀ : ℂ) * I - h w_fix.1 = w_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    linear_combination -hval
  let w_map : ℂ → ℂ := fun ξ => if hξ : ξ ∈ Ω_w then Classical.choose (hexists ξ hξ) else 0
  have hw_ball (ξ : ℂ) (hξ : ξ ∈ Ω_w) : w_map ξ ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).1
  have hw_F (ξ : ℂ) (hξ : ξ ∈ Ω_w) : w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).2
  have hw_mem (ξ : ℂ) (hξ : ξ ∈ Ω_w) : w_map ξ ∈ almostFlatLogRegion ρ₁ ρ₂ α 2 :=
    hball_sub ξ hξ (hw_ball ξ hξ)
  have hw_close (ξ : ℂ) (hξ : ξ ∈ Ω_w) : ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η := by
    have hF := hw_F ξ hξ
    rw [show w_map ξ - (ξ - (θ₀ : ℂ) * I) = -h (w_map ξ) by linear_combination hF, norm_neg]
    exact hh_norm _ (hw_mem ξ hξ)
  have hw_contAt (ξ : ℂ) (hξ : ξ ∈ Ω_w) : ContinuousAt w_map ξ := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open ξ hξ
    set δ' := min δ (1 / 4)
    have hlip_loc : ∀ ξ' ∈ ball ξ δ', ‖w_map ξ' - w_map ξ‖ ≤ 2 * ‖ξ' - ξ‖ := by
      intro ξ' hξ'
      have hξ'_mem : ξ' ∈ Ω_w := hδ_sub (ball_subset_ball (min_le_left _ _) hξ')
      have hξ'_ball : w_map ξ' ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hw_close ξ' hξ'_mem
        have h2 : ‖ξ' - ξ‖ < 1 / 4 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hξ').trans_le (min_le_right _ _)
        have htri := norm_add_le (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) (ξ' - ξ)
        rw [show (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) + (ξ' - ξ) = w_map ξ' - (ξ - (θ₀ : ℂ) * I) by ring] at htri
        linarith
      have hdiff : w_map ξ' - w_map ξ = (ξ' - ξ) - (h (w_map ξ') - h (w_map ξ)) := by
        linear_combination hw_F ξ' hξ'_mem - hw_F ξ hξ
      have hh_diff : ‖h (w_map ξ') - h (w_map ξ)‖ ≤ (1 / 50 : ℝ) * ‖w_map ξ' - w_map ξ‖ := by
        have h1 := (hh_lip ξ hξ).dist_le_mul (w_map ξ') hξ'_ball (w_map ξ) (hw_ball ξ hξ)
        simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h1
      have htri : ‖w_map ξ' - w_map ξ‖ ≤ ‖ξ' - ξ‖ + ‖h (w_map ξ') - h (w_map ξ)‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      linarith only [htri, hh_diff, norm_nonneg (ξ' - ξ)]
    rw [Metric.continuousAt_iff]
    intro r hr
    refine ⟨min δ' (r / 2), lt_min (lt_min hδ_pos (by norm_num)) (by positivity), fun ξ' hξ' => ?_⟩
    rw [dist_eq_norm] at hξ' ⊢
    have h1 := hlip_loc ξ' (mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hξ' (min_le_left _ _)))
    have h2 : ‖ξ' - ξ‖ < r / 2 := lt_of_lt_of_le hξ' (min_le_right _ _)
    linarith
  have hw_sm (ξ : ℂ) (hξ : ξ ∈ Ω_w) : ContDiffAt ℝ ∞ w_map ξ := by
    let F : ℂ → ℂ := fun w => w + (θ₀ : ℂ) * I + h w
    have hF_sm : ContDiffAt ℝ ∞ F (w_map ξ) :=
      (contDiffAt_id.add contDiffAt_const).add (hh_sm _ (hw_mem ξ hξ))
    have hF_inj : Function.Injective (fderiv ℝ F (w_map ξ)) := by
      have hdh := (hh_sm _ (hw_mem ξ hξ)).differentiableAt (by simp)
      have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ h (w_map ξ)) (w_map ξ) :=
        ((hasFDerivAt_id (w_map ξ)).add_const ((θ₀ : ℂ) * I)).fun_add hdh.hasFDerivAt
      rw [hFd.fderiv, injective_iff_map_eq_zero]
      intro d hd
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply] at hd
      have hd_eq : d = -fderiv ℝ h (w_map ξ) d := eq_neg_of_add_eq_zero_left hd
      have h1 : ‖d‖ = ‖fderiv ℝ h (w_map ξ) d‖ := by
        calc ‖d‖ = ‖-fderiv ℝ h (w_map ξ) d‖ := congrArg norm hd_eq
          _ = ‖fderiv ℝ h (w_map ξ) d‖ := norm_neg _
      have h2 := (fderiv ℝ h (w_map ξ)).le_opNorm d
      have h3 := hh_df _ (hw_mem ξ hξ)
      have h4 : ‖d‖ ≤ (1 / 50 : ℝ) * ‖d‖ :=
        calc ‖d‖ = ‖fderiv ℝ h (w_map ξ) d‖ := h1
          _ ≤ ‖fderiv ℝ h (w_map ξ)‖ * ‖d‖ := h2
          _ ≤ (1 / 50 : ℝ) * ‖d‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
      exact norm_le_zero_iff.mp (by linarith only [h4])
    have hgerm : F ∘ w_map =ᶠ[𝓝 ξ] id := by
      filter_upwards [hΩ_open.mem_nhds hξ] with ξ' hξ'
      exact hw_F ξ' hξ'
    exact contDiffAt_of_comp_immersion hF_sm hF_inj (hw_contAt ξ hξ)
      (contDiffAt_id.congr_of_eventuallyEq hgerm)
  exact ⟨w_map, hw_mem, hw_F, hw_close, hw_sm⟩

/-- Positive-determinant case of wide horizontal re-graphing on TWO `π`-shifted overlapping
`1`-valued horizontal multigraphs sharing the exact same `(w_map, u_h)`! -/
private theorem cm1_regraph_2valued_wall_wide_pos_det
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ_w : ℂ → barrierRegularLocus Q} {u_w : ℂ → ℝ} {ρ₁ ρ₂ α_w : ℝ} {ε_w η : ℝ}
    (mg_w : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ_w u_w ρ₁ ρ₂ α_w 2 ε_w)
    (hε0 : 0 ≤ ε_w) (hε : ε_w ≤ 5 / 10 ^ 7) (hη0 : 0 ≤ η) (hη : η ≤ 15 / 10 ^ 7)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hdet : 0 < (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).re)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : 4 * ρ₁ < ρ₂)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2, |u_w w| ≤ 4 * Real.exp w.re) :
    ∃ (w_map : ℂ → ℂ) (u_h : ℂ → ℝ) (α₁ : ℝ),
      AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ_w ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) α₁ 1 spacerDeltaW ∧
      AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ_w ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) (α₁ + Real.pi) 1 spacerDeltaW ∧
      MapsTo w_map (almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α₁ 1) (almostFlatLogRegion ρ₁ ρ₂ α_w 2) ∧
      MapsTo w_map (almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) (α₁ + Real.pi) 1) (almostFlatLogRegion ρ₁ ρ₂ α_w 2) := by
  set a₀ := spatialGraphProjection 0 1 (T.symm ![1, 0, 0])
  set a₁ := spatialGraphProjection 0 1 (T.symm ![0, 1, 0])
  set b := spatialGraphProjection 0 1 (T.symm ![0, 0, 1])
  let A : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight a₀ + Complex.imCLM.smulRight a₁
  obtain ⟨e₀, θ₀, L, he₀_norm, he₀_exp, hb_norm, hA_eq, hL_bound⟩ :=
    thin_slab_horizontal_block_deviation mg_w.orthogonal hη0 (by linarith only [hη]) htilt hdet
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  set b' : ℂ := e₀⁻¹ * b
  have hb'_norm : ‖b'‖ ≤ η := by
    rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul]; exact hb_norm
  let E : ℂ → ℂ := fun w => (L (exp w) + (u_w w : ℂ) * b') * exp (-w)
  let h : ℂ → ℂ := fun w => Complex.log (1 + E w)
  have hpert := thin_slab_log_perturbation_bounds hε0 (by linarith only [hε]) hη0
    (by linarith only [hη]) hL_bound hb'_norm mg_w.smooth mg_w.gradient hheight
  obtain ⟨w_map, hw_mem, hw_F, hw_close, hw_sm⟩ :=
    cm1_log_contraction_inverse_wide (h := h) hη0 (by linarith only [hη]) hρ₁ hρ₁₂
      (fun w hw => (hpert w hw).2.1) (fun w hw => (hpert w hw).2.2.1) (fun w hw => (hpert w hw).2.2.2)
  set Ω_w : Set ℂ := {ξ : ℂ | Real.log (2 * ρ₁) < ξ.re ∧ ξ.re < Real.log (ρ₂ / 2) ∧
    α_w + θ₀ + 1 / 2 < ξ.im ∧ ξ.im < α_w + θ₀ + 4 * Real.pi - 1 / 2}
  have hΩ_open : IsOpen Ω_w :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  let α₁ : ℝ := α_w + θ₀ + 1
  have hsub1 : almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α₁ 1 ⊆ Ω_w := fun ξ hξ => by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    refine ⟨hξ.1, hξ.2.1, by dsimp [α₁] at hξ; linarith [hξ.2.2.1], ?_⟩
    have h2 := hξ.2.2.2; push_cast at h2; dsimp [α₁] at h2; linarith
  have hsub2 : almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) (α₁ + Real.pi) 1 ⊆ Ω_w := fun ξ hξ => by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    refine ⟨hξ.1, hξ.2.1, by dsimp [α₁] at hξ; linarith [hξ.2.2.1], ?_⟩
    have h2 := hξ.2.2.2; push_cast at h2; dsimp [α₁] at h2; linarith
  have hproj_eq (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2) :
      spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ_w w)) = A (exp w) + (u_w w : ℂ) * b := by
    have hgr := congrArg T.symm (mg_w.graph w hw)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
    have hdecomp : logarithmicGraph u_w w =
        (exp w).re • ![1, 0, 0] + (exp w).im • ![0, 1, 0] + u_w w • ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [logarithmicGraph]
    rw [hgr, hdecomp]
    simp only [map_add, map_smul, A, a₀, a₁, b, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.real_smul]
  have hproj_exp (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2) :
      spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ_w w)) = exp (w + (θ₀ : ℂ) * I + h w) := by
    have hE := (hpert w hw).1
    have hslit : 1 + E w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith)
    rw [hproj_eq w hw, hA_eq (exp w)]
    have h1 : e₀ * (exp w + L (exp w)) + (u_w w : ℂ) * b = e₀ * (exp w * (1 + E w)) := by
      have hb_eq : (u_w w : ℂ) * b = e₀ * ((u_w w : ℂ) * b') := by
        dsimp only [b']; field_simp [he₀_ne]
      rw [hb_eq, ← mul_add]; congr 1
      dsimp only [E]
      have hexp_cancel : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc exp w + L (exp w) + (u_w w : ℂ) * b'
          = exp w + (L (exp w) + (u_w w : ℂ) * b') * (exp w * exp (-w)) := by rw [hexp_cancel, mul_one]; ring
        _ = exp w * (1 + (L (exp w) + (u_w w : ℂ) * b') * exp (-w)) := by ring
    rw [h1]
    simp only [h, exp_add, he₀_exp, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]; ring
  let u_h : ℂ → ℝ := fun ξ => regularLocusCartesian Q (Ψ_w (w_map ξ)) 2
  have hgraph_h (ξ : ℂ) (hξ : ξ ∈ Ω_w) :
      regularLocusCartesian Q (Ψ_w (w_map ξ)) = logarithmicGraph u_h ξ := by
    have hp := hproj_exp (w_map ξ) (hw_mem hξ); rw [hw_F ξ hξ] at hp
    ext j; fin_cases j
    · exact congrArg Complex.re hp
    · exact congrArg Complex.im hp
    · rfl
  have hgerm_lg (ξ : ℂ) (hξ : ξ ∈ Ω_w) :
      logarithmicGraph u_h =ᶠ[𝓝 ξ] (T.symm ∘ logarithmicGraph u_w) ∘ w_map := by
    filter_upwards [hΩ_open.mem_nhds hξ] with ξ' hξ'
    rw [← hgraph_h ξ' hξ']
    have h1 := congrArg T.symm (mg_w.graph _ (hw_mem hξ'))
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h1
  have hu_h_sm (ξ : ℂ) (hξ : ξ ∈ Ω_w) : ContDiffAt ℝ ∞ u_h ξ := by
    have hsm : ContDiffAt ℝ ∞ (fun ξ' => (T.symm (logarithmicGraph u_w (w_map ξ'))) 2) ξ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp ξ
        (T.symm.contDiff.contDiffAt.comp _
          ((logarithmicGraph_contDiffAt (mg_w.smooth _ (hw_mem hξ))).comp ξ (hw_sm ξ hξ)))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hgerm_lg ξ hξ] with ξ' hξ'
    exact congrFun hξ' 2
  have hu_h_min (ξ : ℂ) (hξ : ξ ∈ Ω_w) : coordinateMeanCurvature (logarithmicGraph u_h) ξ = 0 := by
    have hmin1 := coordinate_minimal_orthogonal_affine T.symm (orthogonal_symm mg_w.orthogonal) 0
      (mg_w.minimal _ (hw_mem hξ))
    have hmin2 : coordinateMeanCurvature (T.symm ∘ logarithmicGraph u_w) (w_map ξ) = 0 := by
      simpa only [zero_add, Function.comp_def] using hmin1
    have hsm : ContDiffAt ℝ 2 (T.symm ∘ logarithmicGraph u_w) (w_map ξ) :=
      (T.symm.contDiff.contDiffAt.comp _ (logarithmicGraph_contDiffAt (mg_w.smooth _ (hw_mem hξ)))).of_le
        (by norm_num)
    have hmin3 := minimal_surface_reparametrization hsm ((hw_sm ξ hξ).of_le (by norm_num)) hmin2
    rwa [coordinateMeanCurvature_congr (hgerm_lg ξ hξ)]
  have hcurv_h (ξ : ℂ) (hξ : ξ ∈ Ω_w) :
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian Q) (Ψ_w (w_map ξ)) * Real.exp ξ.re ≤
        spacerDeltaW := by
    have hc := mg_w.curvature (w_map ξ) (hw_mem hξ)
    have hre : ξ.re - (w_map ξ).re ≤ 10 * η := by
      have h1 := (abs_le.mp ((abs_re_le_norm _).trans (hw_close ξ hξ))).1
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero] at h1; linarith
    have hexp : Real.exp (ξ.re - (w_map ξ).re) ≤ 2 := by
      have h1 := Real.exp_le_exp.mpr (show ξ.re - (w_map ξ).re ≤ 1 / 2 by linarith)
      have h2 : Real.exp (1 / 2) ≤ 2 := by
        apply le_of_sq_le_sq _ (by norm_num); rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
      exact h1.trans h2
    rw [show Real.exp ξ.re = Real.exp (w_map ξ).re * Real.exp (ξ.re - (w_map ξ).re) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    have h2ε : 2 * ε_w ≤ spacerDeltaW := by unfold spacerDeltaW; linarith only [hε]
    have hκ0 : 0 ≤ surfaceCurvatureScale (regularLocusCartesian Q) (Ψ_w (w_map ξ)) := Real.sqrt_nonneg _
    exact (mul_le_mul hc hexp (Real.exp_pos _).le hε0).trans (by linarith)
  have mk_mg : ∀ (β : ℝ) (hsub : almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) β 1 ⊆ Ω_w),
      AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ_w ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) β 1 spacerDeltaW := by
    intro β hsub
    -- First build `mg_rough` with rough gradient bound (say `1`) or directly sharpen via `cm1_tilted_wall_sharpen_horizontal_gradient`!
    -- Notice `cm1_tilted_wall_sharpen_horizontal_gradient` does NOT use `mg_h.gradient` or `mg_h.curvature`!
    -- Wait: to instantiate `mg_rough` we need SOME `ε_rough` for `mg_rough.gradient`!
    -- Prove directly `fderiv u_h ξ 1 ^ 2 + fderiv u_h ξ I ^ 2 ≤ spacerDeltaW ^ 2 * exp (2 * ξ.re)` using `hcurv_h`?
    -- No: just construct a dummy `mg_big`? Better: prove `hgrad_h` directly from `hu_h_grad` (identical 20-line calc from `ThinSlabUTSGlobalRegraph` giving `2*(η + ε_w)`) and then sharpen with `cm1_tilted_wall_sharpen_horizontal_gradient`!
    have hgrad_rough : ∀ ξ ∈ almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) β 1,
        fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2 ≤ (2 * (η + ε_w)) ^ 2 * Real.exp (2 * ξ.re) := by
      intro ξ hξ_b
      have hξ := hsub hξ_b
      set w := w_map ξ
      have hw := hw_mem hξ
      have hsin_sq : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 ≤ η ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2; rwa [Real.sq_sqrt (by positivity)] at this
      have hunit_v : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
        have h1 := mg_w.orthogonal ![0, 0, 1] ![0, 0, 1]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1; linarith
      have hdiff_u := (mg_w.smooth w hw).differentiableAt (by simp)
      have hdiff_uh := (hu_h_sm ξ hξ).differentiableAt (by simp)
      have hdiff_w := (hw_sm ξ hξ).differentiableAt (by simp)
      let d₀ : ℂ := ⟨fderiv ℝ u_h ξ 1, fderiv ℝ u_h ξ I⟩
      have hdir : fderiv ℝ u_h ξ d₀ = fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2 := by
        simpa only [d₀, smul_eq_mul, sq] using real_linear_complex_expansion (fderiv ℝ u_h ξ) d₀
      set k : ℂ := fderiv ℝ w_map ξ d₀
      have hfd_eq : fderiv ℝ (logarithmicGraph u_h) ξ d₀ = T.symm (fderiv ℝ (logarithmicGraph u_w) w k) := by
        have hd_lg := (logarithmicGraph_contDiffAt (mg_w.smooth w hw)).differentiableAt (by simp)
        rw [(hgerm_lg ξ hξ).fderiv_eq,
          ((T.symm.hasFDerivAt.comp w hd_lg.hasFDerivAt).comp ξ hdiff_w.hasFDerivAt).fderiv]; rfl
      have hlhs := congrFun hfd_eq 2
      rw [logarithmicGraph_fderiv hdiff_uh d₀, logarithmicGraph_fderiv hdiff_u k] at hlhs hfd_eq
      have hdot : fderiv ℝ u_h ξ d₀ = ![(k * exp w).re, (k * exp w).im, fderiv ℝ u_w w k] ⬝ᵥ T ![0, 0, 1] := by
        change fderiv ℝ u_h ξ d₀ = (T.symm ![(k * exp w).re, (k * exp w).im, fderiv ℝ u_w w k]) 2 at hlhs
        rw [hlhs, show (T.symm ![(k * exp w).re, (k * exp w).im, fderiv ℝ u_w w k]) 2 =
            T.symm ![(k * exp w).re, (k * exp w).im, fderiv ℝ u_w w k] ⬝ᵥ ![0, 0, 1] by
          simp [dotProduct, Fin.sum_univ_three], orthogonal_symm_dot_right mg_w.orthogonal]
      have hke : ‖k * exp w‖ = ‖k‖ * Real.exp w.re := by rw [norm_mul, Complex.norm_exp]
      have hdu_k : |fderiv ℝ u_w w k| ≤ ε_w * ‖k * exp w‖ := by
        have hg := mg_w.gradient w hw
        have hexp := real_linear_complex_expansion (fderiv ℝ u_w w) k
        simp only [smul_eq_mul] at hexp; rw [hexp, hke]
        apply abs_le_of_sq_le_sq _ (by positivity)
        have hksq : k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hesq : Real.exp w.re ^ 2 = Real.exp (2 * w.re) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← hesq] at hg
        have hcs : (k.re * fderiv ℝ u_w w 1 + k.im * fderiv ℝ u_w w I) ^ 2 ≤
            ‖k‖ ^ 2 * (fderiv ℝ u_w w 1 ^ 2 + fderiv ℝ u_w w I ^ 2) := by
          rw [← hksq]; nlinarith only [sq_nonneg (k.re * fderiv ℝ u_w w I - k.im * fderiv ℝ u_w w 1)]
        nlinarith only [hcs, hg, sq_nonneg ‖k‖]
      have hdir_le : |fderiv ℝ u_h ξ d₀| ≤ (η + ε_w) * ‖k * exp w‖ := by
        rw [hdot]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hv2_le : |T ![0, 0, 1] 2| ≤ 1 := by
          apply abs_le_of_sq_le_sq _ zero_le_one
          nlinarith only [hunit_v, sq_nonneg (T ![0, 0, 1] 0), sq_nonneg (T ![0, 0, 1] 1)]
        have hp1 : |(k * exp w).re * T ![0, 0, 1] 0 + (k * exp w).im * T ![0, 0, 1] 1| ≤ η * ‖k * exp w‖ := by
          apply abs_le_of_sq_le_sq _ (by positivity)
          have hsq : (k * exp w).re ^ 2 + (k * exp w).im ^ 2 = ‖k * exp w‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hcs : ((k * exp w).re * T ![0, 0, 1] 0 + (k * exp w).im * T ![0, 0, 1] 1) ^ 2 ≤
              ‖k * exp w‖ ^ 2 * ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) := by
            rw [← hsq]; nlinarith only [sq_nonneg ((k * exp w).re * T ![0, 0, 1] 1 - (k * exp w).im * T ![0, 0, 1] 0)]
          nlinarith only [hcs, hsin_sq, sq_nonneg ‖k * exp w‖]
        have hp2 : |fderiv ℝ u_w w k * T ![0, 0, 1] 2| ≤ ε_w * ‖k * exp w‖ := by
          rw [abs_mul]; exact (mul_le_mul hdu_k hv2_le (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
        exact (abs_add_le _ _).trans (by linarith only [hp1, hp2])
      have hnorm_eq : (d₀ * exp ξ).re ^ 2 + (d₀ * exp ξ).im ^ 2 + fderiv ℝ u_h ξ d₀ ^ 2 =
          ‖k * exp w‖ ^ 2 + fderiv ℝ u_w w k ^ 2 := by
        have hsq1 : ![(d₀ * exp ξ).re, (d₀ * exp ξ).im, fderiv ℝ u_h ξ d₀] ⬝ᵥ
            ![(d₀ * exp ξ).re, (d₀ * exp ξ).im, fderiv ℝ u_h ξ d₀] =
            ![(k * exp w).re, (k * exp w).im, fderiv ℝ u_w w k] ⬝ᵥ
            ![(k * exp w).re, (k * exp w).im, fderiv ℝ u_w w k] := by
          rw [hfd_eq, orthogonal_symm mg_w.orthogonal]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq1
        have hksq : (k * exp w).re ^ 2 + (k * exp w).im ^ 2 = ‖k * exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith only [hsq1, hksq]
      have hmul_sq : (d₀ * exp ξ).re ^ 2 + (d₀ * exp ξ).im ^ 2 =
          (fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2) * Real.exp (2 * ξ.re) := by
        have h1 : (d₀ * exp ξ).re ^ 2 + (d₀ * exp ξ).im ^ 2 = ‖d₀ * exp ξ‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, norm_mul, mul_pow, Complex.norm_exp, Complex.sq_norm, Complex.normSq_apply]
        have hesq : Real.exp ξ.re ^ 2 = Real.exp (2 * ξ.re) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hesq]; dsimp [d₀]; ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hdir_le 2
      rw [sq_abs, mul_pow, hdir] at hsq
      set S : ℝ := fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2
      have hle_tot : S ^ 2 ≤ (η + ε_w) ^ 2 * (S * Real.exp (2 * ξ.re) + S ^ 2) := by
        have hle_k : ‖k * exp w‖ ^ 2 ≤ S * Real.exp (2 * ξ.re) + S ^ 2 := by
          rw [← hmul_sq, ← hdir]; nlinarith only [hnorm_eq, sq_nonneg (fderiv ℝ u_w w k)]
        exact hsq.trans (mul_le_mul_of_nonneg_left hle_k (sq_nonneg _))
      by_cases hS0 : S = 0
      · rw [hS0]; positivity
      · have hS_pos : 0 < S := lt_of_le_of_ne (by positivity) (Ne.symm hS0)
        have h1 : (1 - (η + ε_w) ^ 2) * S ≤ (η + ε_w) ^ 2 * Real.exp (2 * ξ.re) := by
          nlinarith only [hle_tot, hS_pos]
        have h2 : (1 / 4 : ℝ) ≤ 1 - (η + ε_w) ^ 2 := by nlinarith only [hη0, hη, hε0, hε]
        nlinarith only [h1, h2, hS_pos, Real.exp_pos (2 * ξ.re)]
    have mg_tmp : AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ_w ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) β 1 (max (2 * (η + ε_w)) spacerDeltaW) :=
      { orthogonal := fun _ _ => rfl
        continuous := mg_w.continuous.comp
          (fun ξ hξ => (hw_sm ξ (hsub hξ)).continuousAt.continuousWithinAt)
          (fun ξ hξ => hw_mem (hsub hξ))
        graph := fun ξ hξ => hgraph_h ξ (hsub hξ)
        smooth := fun ξ hξ => hu_h_sm ξ (hsub hξ)
        minimal := fun ξ hξ => hu_h_min ξ (hsub hξ)
        gradient := fun ξ hξ => (hgrad_rough ξ hξ).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2) (Real.exp_pos _).le)
        curvature := fun ξ hξ => (hcurv_h ξ (hsub hξ)).trans (le_max_right _ _) }
    refine ⟨mg_tmp.orthogonal, mg_tmp.continuous, mg_tmp.graph, mg_tmp.smooth, mg_tmp.minimal, ?_,
      fun ξ hξ => hcurv_h ξ (hsub hξ)⟩
    intro ξ hξ
    have h1 := cm1_tilted_wall_sharpen_horizontal_gradient hQ mg_w hε0 hη0
      (by linarith only [hη, hε]) htilt mg_tmp hξ (hw_mem (hsub hξ)) rfl
    exact h1.trans (mul_le_mul_of_nonneg_right
      (cm1_sharp_wall_slope_le_spacerDeltaW hη0 hη hε0 hε) (Real.exp_pos _).le)
  exact ⟨w_map, u_h, α₁, mk_mg α₁ hsub1, mk_mg (α₁ + Real.pi) hsub2,
    fun ξ hξ => hw_mem (hsub1 hξ), fun ξ hξ => hw_mem (hsub2 hξ)⟩

/-- **Wide horizontal re-graphing of a 2-valued tilted barrier wall (`cst` §2.3)**:
re-graphs ANY `2`-valued tilted `AlmostFlatMultigraph` `mg_w` on `barrierRegularLocus Q`
(`η ≤ 15 / 10^7`, `ε_w ≤ 5 / 10^7`, `|u_w w| ≤ 4 e^{w.re}`, `4 ρ₁ < ρ₂`) horizontally via ONE
single `(w_map, u_h)` covering BOTH `almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α₁ 1` AND
`almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) (α₁ + π) 1` with sharpened slope `≤ spacerDeltaW = 2.1 × 10⁻⁶`!
In particular, EVERY angle `θ ∈ ℝ` has a representative `θ + 2πk` with a full `± π / 3` collar
strictly inside at least one of the two overlapping `2 π`-wide halves. -/
theorem cm1_regraph_2valued_wall_wide
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ_w : ℂ → barrierRegularLocus Q} {u_w : ℂ → ℝ} {ρ₁ ρ₂ α_w : ℝ} {ε_w η : ℝ}
    (mg_w : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ_w u_w ρ₁ ρ₂ α_w 2 ε_w)
    (hε0 : 0 ≤ ε_w) (hε : ε_w ≤ 5 / 10 ^ 7) (hη0 : 0 ≤ η) (hη : η ≤ 15 / 10 ^ 7)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : 4 * ρ₁ < ρ₂)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2, |u_w w| ≤ 4 * Real.exp w.re) :
    ∃ (w_map : ℂ → ℂ) (u_h : ℂ → ℝ) (α₁ : ℝ),
      AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ_w ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) α₁ 1 spacerDeltaW ∧
      AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ_w ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) (α₁ + Real.pi) 1 spacerDeltaW ∧
      MapsTo w_map (almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α₁ 1) (almostFlatLogRegion ρ₁ ρ₂ α_w 2) ∧
      MapsTo w_map (almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) (α₁ + Real.pi) 1) (almostFlatLogRegion ρ₁ ρ₂ α_w 2) ∧
      (∀ θ : ℝ, ∃ k : ℤ,
        (α₁ + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
          θ + 2 * Real.pi * (k : ℝ) < α₁ + 2 * Real.pi - Real.pi / 3) ∨
        (α₁ + Real.pi + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
          θ + 2 * Real.pi * (k : ℝ) < α₁ + 3 * Real.pi - Real.pi / 3)) := by
  have hcover : ∀ α₁ θ : ℝ, ∃ k : ℤ,
      (α₁ + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
        θ + 2 * Real.pi * (k : ℝ) < α₁ + 2 * Real.pi - Real.pi / 3) ∨
      (α₁ + Real.pi + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
        θ + 2 * Real.pi * (k : ℝ) < α₁ + 3 * Real.pi - Real.pi / 3) := by
    intro α₁ θ
    have h2pi : 0 < 2 * Real.pi := by positivity
    -- Pick `k : ℤ` so `θ' := θ + 2πk ∈ [α₁ + π / 2, α₁ + 5 π / 2)`!
    let k : ℤ := -⌊(θ - (α₁ + Real.pi / 2)) / (2 * Real.pi)⌋
    have hfl := Int.floor_le ((θ - (α₁ + Real.pi / 2)) / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one ((θ - (α₁ + Real.pi / 2)) / (2 * Real.pi))
    have hlo : α₁ + Real.pi / 2 ≤ θ + 2 * Real.pi * (k : ℝ) := by
      have h1 := (le_div_iff₀ h2pi).mp hfl
      have hk : (k : ℝ) = -(⌊(θ - (α₁ + Real.pi / 2)) / (2 * Real.pi)⌋ : ℝ) := by simp [k]
      rw [hk]; linarith
    have hhi : θ + 2 * Real.pi * (k : ℝ) < α₁ + 5 * Real.pi / 2 := by
      have h1 := (div_lt_iff₀ h2pi).mp hlt
      have hk : (k : ℝ) = -(⌊(θ - (α₁ + Real.pi / 2)) / (2 * Real.pi)⌋ : ℝ) := by simp [k]
      rw [hk]; linarith
    refine ⟨k, ?_⟩
    rcases le_or_gt (θ + 2 * Real.pi * (k : ℝ)) (α₁ + 3 * Real.pi / 2) with hmid | hmid
    · left; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · right; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  -- Split by sign of `det A`, identical to `thin_slab_multigraph_regraph_horizontal`!
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set c₀ : Fin 3 → ℝ := T.symm ![1, 0, 0] with hc₀_def
  set c₁ : Fin 3 → ℝ := T.symm ![0, 1, 0] with hc₁_def
  set a₀ : ℂ := spatialGraphProjection 0 1 c₀
  set a₁ : ℂ := spatialGraphProjection 0 1 c₁
  set detA : ℝ := a₀.re * a₁.im - a₀.im * a₁.re
  have hdet_ne : detA ≠ 0 := by
    have hsin_sq : v 0 ^ 2 + v 1 ^ 2 ≤ η ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2; rwa [Real.sq_sqrt (by positivity)] at this
    have hc02 : c₀ 2 = v 0 := by
      have h1 : c₀ 2 = c₀ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1, hc₀_def, orthogonal_symm_dot_right mg_w.orthogonal]; simp [dotProduct, Fin.sum_univ_three, hv_def]
    have hc12 : c₁ 2 = v 1 := by
      have h1 : c₁ 2 = c₁ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1, hc₁_def, orthogonal_symm_dot_right mg_w.orthogonal]; simp [dotProduct, Fin.sum_univ_three, hv_def]
    have hR := orthogonal_symm mg_w.orthogonal
    have h00 := hR ![1, 0, 0] ![1, 0, 0]; have h11 := hR ![0, 1, 0] ![0, 1, 0]; have h01 := hR ![1, 0, 0] ![0, 1, 0]
    rw [← hc₀_def] at h00 h01; rw [← hc₁_def] at h11 h01
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc02, hc12] at h00 h11 h01
    have hsq : detA ^ 2 = 1 - (v 0 ^ 2 + v 1 ^ 2) := by
      change (c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0) ^ 2 = _
      have hlag : (c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0) ^ 2 =
          (c₀ 0 ^ 2 + c₀ 1 ^ 2) * (c₁ 0 ^ 2 + c₁ 1 ^ 2) - (c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1) ^ 2 := by ring
      have s0 : c₀ 0 ^ 2 + c₀ 1 ^ 2 = 1 - v 0 ^ 2 := by nlinarith only [h00]
      have s1 : c₁ 0 ^ 2 + c₁ 1 ^ 2 = 1 - v 1 ^ 2 := by nlinarith only [h11]
      have s01 : c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1 = -v 0 * v 1 := by linarith only [h01]
      rw [hlag, s0, s1, s01]; ring
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; nlinarith only [hsq, hsin_sq, hη0, hη]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · have mg' := almostFlatMultigraph_conj_reflect mg_w
    have htilt' : Real.sqrt (((T.trans utsHorizontalReflect) ![0, 0, 1] 0) ^ 2 +
        ((T.trans utsHorizontalReflect) ![0, 0, 1] 1) ^ 2) ≤ η := by
      simpa only [ContinuousLinearEquiv.trans_apply, utsHorizontalReflect_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, neg_sq] using htilt
    have hdet' : 0 < (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).re := by
      have h1 : (T.trans utsHorizontalReflect).symm ![1, 0, 0] = c₀ := by
        rw [ContinuousLinearEquiv.symm_trans_apply, hc₀_def]; congr 1; ext j; fin_cases j <;> simp [utsHorizontalReflect]
      have h2 : (T.trans utsHorizontalReflect).symm ![0, 1, 0] = -c₁ := by
        rw [ContinuousLinearEquiv.symm_trans_apply, hc₁_def, ← map_neg]; congr 1; ext j; fin_cases j <;> simp [utsHorizontalReflect]
      rw [h1, h2, show spatialGraphProjection 0 1 (-c₁) = -a₁ by apply Complex.ext <;> simp [spatialGraphProjection, a₁]]
      simp only [neg_re, neg_im]; linarith [hneg]
    have hheight' : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (-(α_w + 2 * Real.pi * (2 : ℕ))) 2,
        |u_w ((starRingEnd ℂ) w)| ≤ 4 * Real.exp w.re := fun w hw => by
      simpa using hheight ((starRingEnd ℂ) w) ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [conj_im]; linarith [hw.2.2.2], by simp only [conj_im]; linarith [hw.2.2.1]⟩
    obtain ⟨w_map, u_h, α₁, mg₁, mg₂, hm₁, hm₂⟩ :=
      cm1_regraph_2valued_wall_wide_pos_det hQ mg' hε0 hε hη0 hη htilt' hdet' hρ₁ hρ₁₂ hheight'
    refine ⟨fun ξ => (starRingEnd ℂ) (w_map ξ), u_h, α₁, mg₁, mg₂, ?_, ?_, hcover α₁⟩
    · intro ξ hξ; have hw := hm₁ hξ
      exact ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [conj_im]; linarith [hw.2.2.2], by simp only [conj_im]; linarith [hw.2.2.1]⟩
    · intro ξ hξ; have hw := hm₂ hξ
      exact ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [conj_im]; linarith [hw.2.2.2], by simp only [conj_im]; linarith [hw.2.2.1]⟩
  · obtain ⟨w_map, u_h, α₁, mg₁, mg₂, hm₁, hm₂⟩ :=
      cm1_regraph_2valued_wall_wide_pos_det hQ mg_w hε0 hε hη0 hη htilt hpos hρ₁ hρ₁₂ hheight
    exact ⟨w_map, u_h, α₁, mg₁, mg₂, hm₁, hm₂, hcover α₁⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_multigraph_injOn_of_strict_sheet_order
#print axioms TwoAxisHelicoid.cm1_regularLocus_param_contDiffAt
#print axioms TwoAxisHelicoid.cm1_regularLocus_proj_locally_injective_of_multigraph
#print axioms TwoAxisHelicoid.cm1_horizontal_multigraph_to_strip
#print axioms TwoAxisHelicoid.cm1_horizontal_lift_eqOn_of_preconnected
#print axioms TwoAxisHelicoid.cm1_wall_tilt_from_common_point
#print axioms TwoAxisHelicoid.cm1_tilted_wall_sharpen_horizontal_gradient
#print axioms TwoAxisHelicoid.cm1_regraph_2valued_wall_wide
