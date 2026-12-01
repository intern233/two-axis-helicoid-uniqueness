import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import TwoAxisHelicoid.EmbeddedMinimalParametrization

/-!
# CM II Lemma 2.15: the normal gauge, local step

For the first-hit function of CM II Lemma 2.15 (and the normal graphs of CM II (4.13)), the
height `t` at which the normal line `z ↦ X z + t n z` of one sheet meets another parametrized
sheet `Y` must depend smoothly on the base point. If the normal line at `z₀` meets `Y`
transversally at `Y w₀ = X z₀ + t₀ n z₀`, i.e. `(v, s) ↦ DY(w₀) v - s n(z₀)` is invertible,
the inverse function theorem applied to

  `Ψ(z, w, s) = (z, Y w - X z - s n z)`

gives smooth `w(z)`, `t(z)` with `X z + t(z) n z = Y (w z)` near `z₀`
(`local_normal_graph_of_transverse`). The invertibility of the derivative of `Ψ` is the
block-triangular `skewProd` of the identity and the transversality map.

When the hit sheet belongs to an embedded minimal surface, the normal graph `X + t n` is a
reparametrization of that surface, hence minimal (`local_normal_graph_minimal`); this is the
`minimal` hypothesis of CM II Lemma 2.6 for the first-hit function.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology
open scoped ContDiff

/-- **Local normal graph.** A transversal intersection of the normal line of `X` at `z₀` with
the parametrized surface `Y` persists smoothly in `z`. -/
theorem local_normal_graph_of_transverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X n Y : ℂ → E} {z₀ w₀ : ℂ} {t₀ : ℝ}
    (hX : ContDiffAt ℝ ∞ X z₀) (hn : ContDiffAt ℝ ∞ n z₀) (hY : ContDiffAt ℝ ∞ Y w₀)
    (hit : X z₀ + t₀ • n z₀ = Y w₀)
    (T : (ℂ × ℝ) ≃L[ℝ] E) (hT : ∀ v : ℂ, ∀ s : ℝ, T (v, s) = fderiv ℝ Y w₀ v - s • n z₀) :
    ∃ w : ℂ → ℂ, ∃ t : ℂ → ℝ, w z₀ = w₀ ∧ t z₀ = t₀ ∧ ContDiffAt ℝ ∞ w z₀ ∧
      ContDiffAt ℝ ∞ t z₀ ∧ ∀ᶠ z in 𝓝 z₀, X z + t z • n z = Y (w z) := by
  let a : ℂ × (ℂ × ℝ) := (z₀, (w₀, t₀))
  let Ψ : ℂ × (ℂ × ℝ) → ℂ × E := fun p => (p.1, Y p.2.1 - X p.1 - p.2.2 • n p.1)
  have hΨa : Ψ a = (z₀, 0) := by
    show (z₀, Y w₀ - X z₀ - t₀ • n z₀) = (z₀, 0)
    refine Prod.ext rfl ?_
    show Y w₀ - X z₀ - t₀ • n z₀ = 0
    rw [← hit]
    abel
  -- smoothness of `Ψ`
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℝ) => Y p.2.1) a :=
    hY.comp a (contDiffAt_snd.fst)
  have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℝ) => X p.1) a := hX.comp a contDiffAt_fst
  have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℝ) => p.2.2 • n p.1) a :=
    (contDiffAt_snd.snd).smul (hn.comp a contDiffAt_fst)
  have hΨ : ContDiffAt ℝ ∞ Ψ a := contDiffAt_fst.prodMk ((h1.sub h2).sub h3)
  -- the derivative of `Ψ`
  let P1 : (ℂ × (ℂ × ℝ)) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℝ)
  let Pw : (ℂ × (ℂ × ℝ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ))
  let Ps : (ℂ × (ℂ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ))
  have d1 : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => Y p.2.1) ((fderiv ℝ Y w₀).comp Pw) a :=
    (hY.differentiableAt (by simp)).hasFDerivAt.comp a Pw.hasFDerivAt
  have d2 : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => X p.1) ((fderiv ℝ X z₀).comp P1) a :=
    (hX.differentiableAt (by simp)).hasFDerivAt.comp a P1.hasFDerivAt
  have dn : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => n p.1) ((fderiv ℝ n z₀).comp P1) a :=
    (hn.differentiableAt (by simp)).hasFDerivAt.comp a P1.hasFDerivAt
  have d3 : HasFDerivAt (fun p : ℂ × (ℂ × ℝ) => p.2.2 • n p.1)
      (t₀ • (fderiv ℝ n z₀).comp P1 + Ps.smulRight (n z₀)) a :=
    Ps.hasFDerivAt.smul dn
  have dΨ : HasFDerivAt Ψ (P1.prod (((fderiv ℝ Y w₀).comp Pw - (fderiv ℝ X z₀).comp P1) -
      (t₀ • (fderiv ℝ n z₀).comp P1 + Ps.smulRight (n z₀)))) a :=
    P1.hasFDerivAt.prodMk ((d1.sub d2).sub d3)
  let DΨ : (ℂ × (ℂ × ℝ)) ≃L[ℝ] (ℂ × E) :=
    ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl ℝ ℂ) T
      (-(fderiv ℝ X z₀ + t₀ • fderiv ℝ n z₀))
  have hL : P1.prod (((fderiv ℝ Y w₀).comp Pw - (fderiv ℝ X z₀).comp P1) -
      (t₀ • (fderiv ℝ n z₀).comp P1 + Ps.smulRight (n z₀))) =
      (DΨ : (ℂ × (ℂ × ℝ)) →L[ℝ] (ℂ × E)) := by
    refine ContinuousLinearMap.ext (fun p => ?_)
    show (p.1, (fderiv ℝ Y w₀ p.2.1 - fderiv ℝ X z₀ p.1) -
        (t₀ • fderiv ℝ n z₀ p.1 + p.2.2 • n z₀)) =
      (p.1, T p.2 + -(fderiv ℝ X z₀ p.1 + t₀ • fderiv ℝ n z₀ p.1))
    refine Prod.ext rfl ?_
    show (fderiv ℝ Y w₀ p.2.1 - fderiv ℝ X z₀ p.1) - (t₀ • fderiv ℝ n z₀ p.1 + p.2.2 • n z₀) =
      T (p.2.1, p.2.2) + -(fderiv ℝ X z₀ p.1 + t₀ • fderiv ℝ n z₀ p.1)
    rw [hT]
    abel
  have hDΨ : HasFDerivAt Ψ (DΨ : (ℂ × (ℂ × ℝ)) →L[ℝ] (ℂ × E)) a := dΨ.congr_fderiv hL
  -- the local inverse
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hΨ.toOpenPartialHomeomorph Ψ hDΨ hne
  let g := hΨ.localInverse hDΨ hne
  have gsmooth : ContDiffAt ℝ ∞ g (Ψ a) := hΨ.to_localInverse hDΨ hne
  have ga : g (Ψ a) = a := hΨ.localInverse_apply_image hDΨ hne
  have target : φ.target ∈ 𝓝 (Ψ a) :=
    φ.open_target.mem_nhds (hΨ.image_mem_toOpenPartialHomeomorph_target hDΨ hne)
  have rightInv : ∀ y ∈ φ.target, Ψ (g y) = y := fun y hy => φ.right_inv hy
  have hpath : ContDiffAt ℝ ∞ (fun z : ℂ => ((z, 0) : ℂ × E)) z₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have gAt : ContDiffAt ℝ ∞ g ((fun z : ℂ => ((z, 0) : ℂ × E)) z₀) := by
    have e : ((fun z : ℂ => ((z, 0) : ℂ × E)) z₀) = Ψ a := hΨa.symm
    rw [e]
    exact gsmooth
  have hcomp : ContDiffAt ℝ ∞ (fun z : ℂ => g (z, 0)) z₀ := gAt.comp z₀ hpath
  have g0 : g (z₀, 0) = a := by rw [← hΨa, ga]
  refine ⟨fun z => (g (z, 0)).2.1, fun z => (g (z, 0)).2.2, ?_, ?_, hcomp.snd.fst,
    hcomp.snd.snd, ?_⟩
  · show (g (z₀, 0)).2.1 = w₀
    rw [g0]
  · show (g (z₀, 0)).2.2 = t₀
    rw [g0]
  · have hcont : ContinuousAt (fun z : ℂ => ((z, 0) : ℂ × E)) z₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have inTarget : ∀ᶠ z in 𝓝 z₀, ((z, 0) : ℂ × E) ∈ φ.target := by
      apply hcont.preimage_mem_nhds
      rw [← hΨa]
      exact target
    filter_upwards [inTarget] with z hz
    have h := rightInv _ hz
    have hfst : (g (z, 0)).1 = z := congrArg Prod.fst h
    have hsnd : Y (g (z, 0)).2.1 - X (g (z, 0)).1 - (g (z, 0)).2.2 • n (g (z, 0)).1 = 0 :=
      congrArg Prod.snd h
    rw [hfst, sub_sub, sub_eq_zero] at hsnd
    exact hsnd.symm

/-- **The normal graph over a transversal hit is minimal.** If the hit sheet is a smooth
parametrization `Y ∘ σ` of an embedded minimal surface, the normal graph `X + t n` lies on the
surface near `z₀` and has vanishing mean curvature at `z₀`. -/
theorem local_normal_graph_minimal {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : Topology.IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {X n : ℂ → Fin 3 → ℝ} {σ : ℂ → M} {z₀ w₀ : ℂ} {t₀ : ℝ}
    (hX : ContDiffAt ℝ ∞ X z₀) (hn : ContDiffAt ℝ ∞ n z₀) (hY : ContDiffAt ℝ ∞ (Y ∘ σ) w₀)
    (hit : X z₀ + t₀ • n z₀ = Y (σ w₀))
    (T : (ℂ × ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT : ∀ v : ℂ, ∀ s : ℝ, T (v, s) = fderiv ℝ (Y ∘ σ) w₀ v - s • n z₀) :
    ∃ t : ℂ → ℝ, t z₀ = t₀ ∧ ContDiffAt ℝ ∞ t z₀ ∧
      (∀ᶠ z in 𝓝 z₀, X z + t z • n z ∈ Set.range Y) ∧
      coordinateMeanCurvature (fun z => X z + t z • n z) z₀ = 0 := by
  obtain ⟨w, t, _, ht0, hw, ht, rel⟩ :=
    local_normal_graph_of_transverse (Y := Y ∘ σ) hX hn hY hit T hT
  refine ⟨t, ht0, ht, ?_, ?_⟩
  · filter_upwards [rel] with z hz
    exact ⟨σ (w z), hz.symm⟩
  · have graphSmooth : ContDiffAt ℝ ∞ (fun z => X z + t z • n z) z₀ := hX.add (ht.smul hn)
    have same : (fun z => X z + t z • n z) =ᶠ[𝓝 z₀] Y ∘ (σ ∘ w) := by
      filter_upwards [rel] with z hz
      exact hz
    have surfaceSmooth : ContDiffAt ℝ ∞ (Y ∘ (σ ∘ w)) z₀ := graphSmooth.congr_of_eventuallyEq same.symm
    rw [coordinateMeanCurvature_congr same]
    exact embedded_minimal_surface_parameter embedded regular minimal surfaceSmooth

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_normal_graph_of_transverse
#print axioms TwoAxisHelicoid.local_normal_graph_minimal
