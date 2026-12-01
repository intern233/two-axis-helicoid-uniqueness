import TwoAxisHelicoid.TubeFalseBranchTwinCount
import TwoAxisHelicoid.HarmonicRegularLocus

/-!
# False branch points, part 3: conformal twins

branch-point-study §4.2-4.3, with the skeptic's repair of the Lean plan C2: twin maps take
values in the good set `W`, not in an arbitrary neighbourhood of the closed disk.

Let `X : ℂ → ℝ³` be harmonic on the open unit disk `D`. Put
* `B = tube_twin_branch X`: points of `D` where `DX` is not injective (branch points);
* `W = tube_twin_good X = {z ∈ D | X z ∉ X(B)} = D ∖ (B ∪ E)` with `E = X⁻¹(X(B)) ∖ B`.

`tube_twin_map X z z'` says: `z ∈ W` and on a neighbourhood `U` of `z` there is a continuous
injective `τ : U → W` with `τ z = z'`, `X ∘ τ = X` and `det Dτ > 0`. This is the study's
relation `z ~ z'` with the target restriction `τ : U → W`. `tube_twin_rel X z z'` asks for twin maps in
both directions; it is an equivalence relation on `W` by construction (`tube_twin_refl`,
`tube_twin_rel.symm`, `tube_twin_trans`).

* `tube_twin_analytic_left_inverse`: at a regular point `q` of an analytic `X`, there is a left
  inverse `g` of `X` on an open neighbourhood of `q`, analytic at `X q` (analytic inverse
  function theorem: `ContDiffAt.to_localInverse` at `ω`).
* `tube_twin_map_closure` (**closure of the twin relation**, the "T is closed" step of §4.3):
  if `z, q ∈ W`, `X z = X q`, and twin maps exist between points arbitrarily close to `z` and
  `q`, then `z ~ q`. The map is `τ = g_q ∘ X`; `X ∘ τ - X` is real-analytic on a disk about `z`
  and vanishes near a nearby twin, so it vanishes on the disk (identity theorem
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`); the Jacobian of `τ` is
  continuous and nonvanishing on the disk and positive at one point, hence positive.
* `tube_twin_persist`: twins persist: if `z ~ z'` via `τ`, then `y ~ τ y` for `y` near `z`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-! ### The branch set, the good set and twin maps -/

/-- The branch points of `X` in the open unit disk. -/
def tube_twin_branch (X : ℂ → Fin 3 → ℝ) : Set ℂ :=
  {z | z ∈ ball (0:ℂ) 1 ∧ ¬ Function.Injective (fderiv ℝ X z)}

/-- The good set `W = D ∖ X⁻¹(X(B))`. -/
def tube_twin_good (X : ℂ → Fin 3 → ℝ) : Set ℂ :=
  {z | z ∈ ball (0:ℂ) 1 ∧ X z ∉ X '' tube_twin_branch X}

/-- A one-sided conformal twin map from `z` to `z'`, with values in the good set. -/
def tube_twin_map (X : ℂ → Fin 3 → ℝ) (z z' : ℂ) : Prop :=
  z ∈ tube_twin_good X ∧ ∃ U ∈ 𝓝 z, ∃ τ : ℂ → ℂ, τ z = z' ∧ ContinuousOn τ U ∧ InjOn τ U ∧
    MapsTo τ U (tube_twin_good X) ∧ (∀ y ∈ U, X (τ y) = X y) ∧
    ∀ y ∈ U, 0 < (fderiv ℝ τ y).det

/-- Conformal twins: twin maps in both directions. -/
def tube_twin_rel (X : ℂ → Fin 3 → ℝ) (z z' : ℂ) : Prop :=
  tube_twin_map X z z' ∧ tube_twin_map X z' z

theorem tube_twin_good_regular {X : ℂ → Fin 3 → ℝ} {z : ℂ} (hz : z ∈ tube_twin_good X) :
    Function.Injective (fderiv ℝ X z) := by
  by_contra h
  exact hz.2 ⟨z, ⟨hz.1, h⟩, rfl⟩

/-- `W` is saturated: membership only depends on the value of `X`. -/
theorem tube_twin_good_of_eq {X : ℂ → Fin 3 → ℝ} {y y' : ℂ} (hy : y ∈ ball (0:ℂ) 1)
    (hy' : y' ∈ tube_twin_good X) (h : X y = X y') : y ∈ tube_twin_good X := by
  refine ⟨hy, ?_⟩
  rw [h]
  exact hy'.2

theorem tube_twin_map.value {X : ℂ → Fin 3 → ℝ} {z z' : ℂ} (h : tube_twin_map X z z') :
    X z' = X z ∧ z' ∈ tube_twin_good X := by
  obtain ⟨-, U, hU, τ, e, -, -, m, x, -⟩ := h
  have hzU : z ∈ U := mem_of_mem_nhds hU
  rw [← e]
  exact ⟨x z hzU, m hzU⟩

theorem tube_twin_rel.symm {X : ℂ → Fin 3 → ℝ} {z z' : ℂ} (h : tube_twin_rel X z z') : tube_twin_rel X z' z :=
  ⟨h.2, h.1⟩

theorem tube_twin_jacobian_id : planeRealJacobian (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  simp [planeRealJacobian]

theorem tube_twin_refl {X : ℂ → Fin 3 → ℝ} (good : IsOpen (tube_twin_good X)) {z : ℂ}
    (hz : z ∈ tube_twin_good X) : tube_twin_rel X z z := by
  have hmap : tube_twin_map X z z :=
    ⟨hz, tube_twin_good X, good.mem_nhds hz, id, rfl, continuousOn_id, injOn_id _,
      fun _ hy => hy, fun _ _ => rfl, fun y _ => by
        rw [fderiv_id, complex_real_det_eq, tube_twin_jacobian_id]
        exact one_pos⟩
  exact ⟨hmap, hmap⟩

theorem tube_twin_differentiable_of_det {τ : ℂ → ℂ} {y : ℂ} (h : 0 < (fderiv ℝ τ y).det) :
    DifferentiableAt ℝ τ y := by
  by_contra hd
  rw [fderiv_zero_of_not_differentiableAt hd, complex_real_det_eq] at h
  simp [planeRealJacobian] at h

theorem tube_twin_map_trans {X : ℂ → Fin 3 → ℝ} {z z' z'' : ℂ} (h₁ : tube_twin_map X z z')
    (h₂ : tube_twin_map X z' z'') : tube_twin_map X z z'' := by
  obtain ⟨hz, U₁, hU₁, τ₁, e₁, c₁, i₁, m₁, x₁, d₁⟩ := h₁
  obtain ⟨-, U₂, hU₂, τ₂, e₂, c₂, i₂, m₂, x₂, d₂⟩ := h₂
  have τc : ContinuousAt τ₁ z := c₁.continuousAt hU₁
  have hint : interior U₂ ∈ 𝓝 (τ₁ z) := by
    rw [e₁]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU₂)
  have hpre : τ₁ ⁻¹' interior U₂ ∈ 𝓝 z := τc.preimage_mem_nhds hint
  refine ⟨hz, U₁ ∩ τ₁ ⁻¹' interior U₂, inter_mem hU₁ hpre, τ₂ ∘ τ₁, by simp [e₁, e₂], ?_, ?_,
    ?_, ?_, ?_⟩
  · exact c₂.comp (c₁.mono inter_subset_left) fun y hy => interior_subset hy.2
  · intro a ha b hb hab
    exact i₁ ha.1 hb.1 (i₂ (interior_subset ha.2) (interior_subset hb.2) hab)
  · exact fun y hy => m₂ (interior_subset hy.2)
  · intro y hy
    simp only [Function.comp_apply]
    rw [x₂ _ (interior_subset hy.2), x₁ y hy.1]
  · intro y hy
    have hd₁ := tube_twin_differentiable_of_det (d₁ y hy.1)
    have hd₂ := tube_twin_differentiable_of_det (d₂ _ (interior_subset hy.2))
    rw [fderiv_comp y hd₂ hd₁, complex_real_det_eq, tube_twin_jacobian_comp]
    rw [← complex_real_det_eq, ← complex_real_det_eq]
    exact mul_pos (d₂ _ (interior_subset hy.2)) (d₁ y hy.1)

theorem tube_twin_trans {X : ℂ → Fin 3 → ℝ} {z z' z'' : ℂ} (h₁ : tube_twin_rel X z z')
    (h₂ : tube_twin_rel X z' z'') : tube_twin_rel X z z'' :=
  ⟨tube_twin_map_trans h₁.1 h₂.1, tube_twin_map_trans h₂.2 h₁.2⟩

/-! ### Analytic left inverses at regular points -/

/-- **Analytic left inverse at a regular point.** -/
theorem tube_twin_analytic_left_inverse {X : ℂ → Fin 3 → ℝ} {q : ℂ} (hX : AnalyticAt ℝ X q)
    (hi : Function.Injective (fderiv ℝ X q)) :
    ∃ (g : (Fin 3 → ℝ) → ℂ) (U : Set ℂ), IsOpen U ∧ q ∈ U ∧ AnalyticAt ℝ g (X q) ∧
      ∀ y ∈ U, g (X y) = y := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hcomp : P.comp (fderiv ℝ X q) = ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.ext fun v => hP v
  have hpf : ContDiffAt ℝ ω (P ∘ X) q := ((P.analyticAt (X q)).comp hX).contDiffAt
  have hd : HasFDerivAt (P ∘ X) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) q := by
    have hd := P.hasFDerivAt.comp q hX.differentiableAt.hasFDerivAt
    rw [hcomp] at hd
    exact hd
  let e := hpf.toOpenPartialHomeomorph (P ∘ X) hd (by simp)
  have hx : q ∈ e.source := hpf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hg : ContDiffAt ℝ ω e.symm (P (X q)) := hpf.to_localInverse hd (by simp)
  exact ⟨e.symm ∘ P, e.source, e.open_source, hx,
    (hg.comp (X q) P.contDiff.contDiffAt).analyticAt, fun y hy => e.left_inv hy⟩

theorem tube_twin_analytic {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z) {y : ℂ}
    (hy : y ∈ ball (0:ℂ) 1) : AnalyticAt ℝ X y :=
  analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harm y hy j)

/-- `X` is injective on a neighbourhood of every good point. -/
theorem tube_twin_local_injective {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z) {z : ℂ}
    (hz : z ∈ tube_twin_good X) : ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn X U := by
  obtain ⟨g, U, Uo, zU, -, left⟩ :=
    tube_twin_analytic_left_inverse (tube_twin_analytic harm hz.1) (tube_twin_good_regular hz)
  exact ⟨U, Uo, zU, fun a ha b hb hab => by rw [← left a ha, ← left b hb, hab]⟩

theorem tube_twin_jacobian_continuous :
    Continuous (fun L : ℂ →L[ℝ] ℂ => planeRealJacobian L) := by
  have e1 : Continuous fun L : ℂ →L[ℝ] ℂ => L 1 := (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).continuous
  have eI : Continuous fun L : ℂ →L[ℝ] ℂ => L I := (ContinuousLinearMap.apply ℝ ℂ I).continuous
  exact ((Complex.continuous_re.comp e1).mul (Complex.continuous_im.comp eI)).sub
    ((Complex.continuous_im.comp e1).mul (Complex.continuous_re.comp eI))

/-! ### Closure of the twin relation -/

/-- **Limits of twins are twins.** -/
theorem tube_twin_map_closure {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (good : IsOpen (tube_twin_good X)) {z q : ℂ} (hz : z ∈ tube_twin_good X)
    (hq : q ∈ tube_twin_good X) (same : X z = X q)
    (approx : ∀ V ∈ 𝓝 z, ∀ V' ∈ 𝓝 q, ∃ y ∈ V, ∃ y' ∈ V', tube_twin_map X y y') :
    tube_twin_map X z q := by
  have an : ∀ y ∈ ball (0:ℂ) 1, AnalyticAt ℝ X y := fun y hy => tube_twin_analytic harm hy
  obtain ⟨g, Uq, Uqo, qUq, gan, gleft⟩ :=
    tube_twin_analytic_left_inverse (an q hq.1) (tube_twin_good_regular hq)
  obtain ⟨Uz, Uzo, zUz, injz⟩ := tube_twin_local_injective harm hz
  have ganN : ∀ᶠ p in 𝓝 (X z), AnalyticAt ℝ g p := by
    rw [same]; exact gan.eventually_analyticAt
  set τ : ℂ → ℂ := fun y => g (X y) with hτ
  have τz : τ z = q := by
    change g (X z) = q
    rw [same]
    exact gleft q qUq
  have τcont : ContinuousAt τ z := by
    have hg : ContinuousAt g (X z) := by rw [same]; exact gan.continuousAt
    exact ContinuousAt.comp (f := X) (g := g) (x := z) hg (an z hz.1).continuousAt
  have N1 : tube_twin_good X ∈ 𝓝 z := good.mem_nhds hz
  have N2 : Uz ∈ 𝓝 z := Uzo.mem_nhds zUz
  have N3 : X ⁻¹' {p | AnalyticAt ℝ g p} ∈ 𝓝 z :=
    (an z hz.1).continuousAt.preimage_mem_nhds ganN
  have N4 : τ ⁻¹' (Uq ∩ tube_twin_good X) ∈ 𝓝 z := by
    apply τcont.preimage_mem_nhds
    rw [τz]
    exact inter_mem (Uqo.mem_nhds qUq) (good.mem_nhds hq)
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem N1 N2) (inter_mem N3 N4))
  have inΔ : ∀ y ∈ ball z δ, y ∈ tube_twin_good X ∧ y ∈ Uz ∧ AnalyticAt ℝ g (X y) ∧
      τ y ∈ Uq ∧ τ y ∈ tube_twin_good X := fun y hy =>
    ⟨(hδ hy).1.1, (hδ hy).1.2, (hδ hy).2.1, (hδ hy).2.2.1, (hδ hy).2.2.2⟩
  have τan : ∀ y ∈ ball z δ, AnalyticAt ℝ τ y := fun y hy =>
    AnalyticAt.comp (g := g) (f := X) (inΔ y hy).2.2.1 (an y (inΔ y hy).1.1)
  set G : ℂ → Fin 3 → ℝ := fun y => X (τ y) - X y with hG
  have Gan : AnalyticOnNhd ℝ G (ball z δ) := by
    intro y hy
    have h1 : AnalyticAt ℝ X (τ y) := an _ (inΔ y hy).2.2.2.2.1
    exact (AnalyticAt.comp (g := X) (f := τ) h1 (τan y hy)).sub (an y (inΔ y hy).1.1)
  -- a nearby twin map
  obtain ⟨y, hyΔ, y', hy'U, hyy'⟩ := approx (ball z δ) (ball_mem_nhds z δpos) Uq
    (Uqo.mem_nhds qUq)
  obtain ⟨-, U₁, hU₁, τ₁, e₁, c₁, -, -, x₁, d₁⟩ := hyy'
  have agree : τ =ᶠ[𝓝 y] τ₁ := by
    have hc : ContinuousAt τ₁ y := c₁.continuousAt hU₁
    have hin : ∀ᶠ ŷ in 𝓝 y, τ₁ ŷ ∈ Uq :=
      hc.preimage_mem_nhds (by rw [e₁]; exact Uqo.mem_nhds hy'U)
    filter_upwards [hin, hU₁] with ŷ h1 h2
    change g (X ŷ) = τ₁ ŷ
    rw [← x₁ ŷ h2]
    exact gleft _ h1
  have Gzero : G =ᶠ[𝓝 y] 0 := by
    filter_upwards [agree, hU₁] with ŷ h1 h2
    change X (τ ŷ) - X ŷ = 0
    rw [h1, x₁ ŷ h2, sub_self]
  have Geq := Gan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball z δ).isPreconnected hyΔ Gzero
  have Xτ : ∀ ŷ ∈ ball z δ, X (τ ŷ) = X ŷ := fun ŷ hŷ => sub_eq_zero.mp (Geq hŷ)
  -- the Jacobian of `τ`
  set d : ℂ → ℝ := fun ŷ => planeRealJacobian (fderiv ℝ τ ŷ) with hd
  have dcont : ContinuousOn d (ball z δ) := by
    intro ŷ hŷ
    have hf : ContinuousAt (fderiv ℝ τ) ŷ := (τan ŷ hŷ).fderiv.continuousAt
    exact (tube_twin_jacobian_continuous.continuousAt.comp hf).continuousWithinAt
  have dne : ∀ ŷ ∈ ball z δ, d ŷ ≠ 0 := by
    intro ŷ hŷ
    apply tube_twin_jacobian_ne_zero
    have hloc : (X ∘ τ) =ᶠ[𝓝 ŷ] X := by
      filter_upwards [isOpen_ball.mem_nhds hŷ] with u hu
      exact Xτ u hu
    have hchain : fderiv ℝ X ŷ = (fderiv ℝ X (τ ŷ)).comp (fderiv ℝ τ ŷ) := by
      rw [← hloc.fderiv_eq, fderiv_comp ŷ (an _ (inΔ ŷ hŷ).2.2.2.2.1).differentiableAt
        (τan ŷ hŷ).differentiableAt]
    have hinj := tube_twin_good_regular (inΔ ŷ hŷ).1
    rw [hchain, ContinuousLinearMap.coe_comp] at hinj
    exact Function.Injective.of_comp hinj
  have dy : 0 < d y := by
    change 0 < planeRealJacobian (fderiv ℝ τ y)
    rw [agree.fderiv_eq, ← complex_real_det_eq]
    exact d₁ y (mem_of_mem_nhds hU₁)
  have dpos : ∀ ŷ ∈ ball z δ, 0 < d ŷ := by
    intro ŷ hŷ
    by_contra hle
    push Not at hle
    obtain ⟨u, hu, hu0⟩ := (convex_ball z δ).isPreconnected.intermediate_value hŷ hyΔ dcont
      ⟨hle, dy.le⟩
    exact dne u hu hu0
  refine ⟨hz, ball z δ, ball_mem_nhds z δpos, τ, τz,
    fun ŷ hŷ => (τan ŷ hŷ).continuousAt.continuousWithinAt, ?_,
    fun ŷ hŷ => (inΔ ŷ hŷ).2.2.2.2, Xτ, fun ŷ hŷ => ?_⟩
  · intro a ha b hb hab
    apply injz (inΔ a ha).2.1 (inΔ b hb).2.1
    rw [← Xτ a ha, ← Xτ b hb, hab]
  · rw [complex_real_det_eq]
    exact dpos ŷ hŷ

/-! ### Persistence -/

/-- **Twins persist.** -/
theorem tube_twin_persist {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z) {z z' : ℂ}
    (h : tube_twin_rel X z z') :
    ∃ τ : ℂ → ℂ, τ z = z' ∧ ContinuousAt τ z ∧ ∀ᶠ y in 𝓝 z, tube_twin_rel X y (τ y) := by
  obtain ⟨⟨hz, U, hU, τ, e, c, i, m, x, d⟩, ⟨-, V, hV, σ, e', c', i', m', x', d'⟩⟩ := h
  obtain ⟨Uz, Uzo, zUz, injz⟩ := tube_twin_local_injective harm hz
  have τc : ContinuousAt τ z := c.continuousAt hU
  have σc : ContinuousAt σ z' := c'.continuousAt hV
  refine ⟨τ, e, τc, ?_⟩
  have N1 : ∀ᶠ y in 𝓝 z, y ∈ interior U :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  have hint : interior V ∈ 𝓝 (τ z) := by
    rw [e]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)
  have N2 : ∀ᶠ y in 𝓝 z, τ y ∈ interior V := τc.preimage_mem_nhds hint
  have N3 : ∀ᶠ y in 𝓝 z, σ (τ y) ∈ Uz := by
    have hc : ContinuousAt (fun y => σ (τ y)) z :=
      ContinuousAt.comp (f := τ) (g := σ) (x := z) (by rw [e]; exact σc) τc
    exact hc.preimage_mem_nhds (show Uz ∈ 𝓝 (σ (τ z)) by rw [e, e']; exact Uzo.mem_nhds zUz)
  have N4 : ∀ᶠ y in 𝓝 z, y ∈ Uz := Uzo.mem_nhds zUz
  have N5 : ∀ᶠ y in 𝓝 z, y ∈ ball (0:ℂ) 1 := isOpen_ball.mem_nhds hz.1
  filter_upwards [N1, N2, N3, N4, N5] with y h1 h2 h3 h4 h5
  have yU : y ∈ U := interior_subset h1
  have τyV : τ y ∈ V := interior_subset h2
  have hyW : y ∈ tube_twin_good X := tube_twin_good_of_eq h5 (m yU) (x y yU).symm
  have στ : σ (τ y) = y := injz h3 h4 (by rw [x' (τ y) τyV, x y yU])
  exact ⟨⟨hyW, U, mem_interior_iff_mem_nhds.mp h1, τ, rfl, c, i, m, x, d⟩,
    ⟨m yU, V, mem_interior_iff_mem_nhds.mp h2, σ, στ, c', i', m', x', d'⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_twin_refl
#print axioms TwoAxisHelicoid.tube_twin_trans
#print axioms TwoAxisHelicoid.tube_twin_analytic_left_inverse
#print axioms TwoAxisHelicoid.tube_twin_local_injective
#print axioms TwoAxisHelicoid.tube_twin_map_closure
#print axioms TwoAxisHelicoid.tube_twin_persist
