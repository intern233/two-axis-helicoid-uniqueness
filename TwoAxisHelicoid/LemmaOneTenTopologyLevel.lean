import TwoAxisHelicoid.LemmaOneTenTopologyPlane
import TwoAxisHelicoid.LemmaOneTenTopologyLift
import TwoAxisHelicoid.LemmaOneTenTopologyClosing
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# CM II Lemma 1.10, topology T1–T4 on the surface

The hypotheses are those of `PlanarLemmaOneTenCore` (TwoAxisHelicoid/LemmaOneTenReduction.lean): a Gauss
polar immersion `F` of `D_{9s}`, injective, with unit normal within `1/10` of `e` on
`2s ≤ |z| ≤ 8s` (`flat`), with `‖Π(F z - F 0)‖ > 2s` on `7s ≤ |z| < 8s` (`far`) and
`‖Π(F z - F 0)‖ ≤ |z|` (`near`). Write `f = lemma110TopProjection unit F`.

* T1 (`lemma110_top_level_bounds`): the level set `L = {z ∈ D̄_{7s} | ‖f z‖ = 2s}` lies in the
  annulus `2s ≤ |z| < 7s`, where `f` is a local diffeomorphism (`lemma110_top_level_chart`);
  `L` is compact (`lemma110_top_level_compact`).
* `lemma110_top_first_crossing`: the first point `t₀` of the positive real axis with
  `‖f t₀‖ = 2s`; `‖f‖ < 2s` on `[0, t₀)`.
* T2–T4 (`lemma110_top_level_curve`): the lift `Γ` of `t ↦ 2s e^{it}` through `f`, starting at
  `t₀`, is smooth, stays in `L`, and is `2π`-periodic (by embeddedness).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Filter Metric Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- The level set `{‖f‖ = 2s}` in `D̄_{7s}`. -/
def lemma110TopLevel {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) (F : ℂ → Fin 3 → ℝ) (s : ℝ) :
    Set ℂ :=
  {z | z ∈ closedBall (0:ℂ) (7*s) ∧ ‖lemma110TopProjection unit F z‖ = 2*s}

/-- **T1.** The level set lies in the annulus `2s ≤ |z| < 7s`. -/
theorem lemma110_top_level_bounds {F : ℂ → Fin 3 → ℝ} {s : ℝ} {e : SurfaceEuclideanSpace}
    (hs : 0 < s) (unit : ‖e‖ = 1)
    (far : ∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖)
    (near : ∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖)
    {z : ℂ} (hz : z ∈ lemma110TopLevel unit F s) : 2*s ≤ ‖z‖ ∧ ‖z‖ < 7*s := by
  obtain ⟨hz7, hz2⟩ := hz
  rw [mem_closedBall_zero_iff] at hz7
  rw [lemma110_top_projection_norm] at hz2
  refine ⟨?_, ?_⟩
  · rw [← hz2]
    exact near z (mem_ball_zero_iff.mpr (by linarith))
  · by_contra h
    have h7 : 7*s ≤ ‖z‖ := le_of_not_gt h
    have := far z h7 (by linarith)
    linarith

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {s : ℝ}
  {e : SurfaceEuclideanSpace}

/-- `f` is a local diffeomorphism on the annulus `2s ≤ |z| < 7s`. -/
theorem lemma110_top_level_chart (h : GaussPolarImmersion F b κ (9*s)) (hs : 0 < s)
    (unit : ‖e‖ = 1)
    (flat : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10)
    {z : ℂ} (hz2 : 2*s ≤ ‖z‖) (hz7 : ‖z‖ < 7*s) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, z ∈ ψ.source ∧ ⇑ψ = lemma110TopProjection unit F ∧
      ψ.source ⊆ ball 0 (7*s) ∧ ContDiffAt ℝ ∞ ψ.symm (ψ z) :=
  h.lemma110_top_chart unit (mem_ball_zero_iff.mpr (by linarith))
    ((flat z hz2 (by linarith)).trans (by norm_num)) isOpen_ball (mem_ball_zero_iff.mpr hz7)

theorem lemma110_top_level_compact (h : GaussPolarImmersion F b κ (9*s)) (hs : 0 < s)
    (unit : ‖e‖ = 1) : IsCompact (lemma110TopLevel unit F s) := by
  have sub : closedBall (0:ℂ) (7*s) ⊆ ball 0 (9*s) := closedBall_subset_ball (by linarith)
  have cont : ContinuousOn (fun z => ‖lemma110TopProjection unit F z‖) (closedBall (0:ℂ) (7*s)) :=
    ((h.lemma110_top_projection_continuousOn unit).mono sub).norm
  have closed : IsClosed (lemma110TopLevel unit F s) :=
    cont.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_singleton (x := 2*s))
  exact (isCompact_closedBall 0 (7*s)).of_isClosed_subset closed (fun z hz => hz.1)

/-- The first crossing of the level `2s` along the positive real axis. -/
theorem lemma110_top_first_crossing (h : GaussPolarImmersion F b κ (9*s)) (hs : 0 < s)
    (unit : ‖e‖ = 1)
    (far : ∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 7*s ∧ ‖lemma110TopProjection unit F (t₀ : ℂ)‖ = 2*s ∧
      ∀ t ∈ Ico (0:ℝ) t₀, ‖lemma110TopProjection unit F (t : ℂ)‖ < 2*s := by
  let g : ℝ → ℝ := fun t => ‖lemma110TopProjection unit F (t : ℂ)‖
  have gAt : ∀ t : ℝ, |t| < 9*s → ContinuousAt g t := by
    intro t ht
    have hmem : (t : ℂ) ∈ ball (0:ℂ) (9*s) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have hφ := (h.lemma110_top_projection_hasFDerivAt unit hmem).2.continuousAt
    exact (hφ.comp Complex.continuous_ofReal.continuousAt).norm
  let S := {t ∈ Icc (0:ℝ) (7*s) | 2*s ≤ g t}
  have closedS : IsClosed S := by
    have cont : ContinuousOn g (Icc 0 (7*s)) := fun t ht =>
      (gAt t (by rw [abs_of_nonneg ht.1]; linarith [ht.2])).continuousWithinAt
    exact cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have norm7 : ‖((7*s : ℝ) : ℂ)‖ = 7*s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have mem7 : 7*s ∈ S := by
    refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
    have big := far ((7*s : ℝ) : ℂ) (by rw [norm7]) (by rw [norm7]; linarith)
    show 2*s ≤ ‖lemma110TopProjection unit F ((7*s : ℝ) : ℂ)‖
    rw [lemma110_top_projection_norm]
    exact big.le
  have bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have t₀S : sInf S ∈ S := closedS.csInf_mem ⟨_, mem7⟩ bdd
  have below : ∀ t ∈ Ico (0:ℝ) (sInf S), g t < 2*s := by
    intro t ht
    by_contra hge
    rw [not_lt] at hge
    have tS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans t₀S.1.2⟩, hge⟩
    exact absurd (csInf_le bdd tS) (not_le.mpr ht.2)
  have g0 : g 0 = 0 := by
    show ‖lemma110TopProjection unit F ((0:ℝ) : ℂ)‖ = 0
    rw [Complex.ofReal_zero, lemma110TopProjection, sub_self, map_zero, norm_zero]
  have pos : 0 < sInf S := by
    rcases t₀S.1.1.eq_or_lt with h0 | h0
    · exfalso
      have h2 := t₀S.2
      rw [← h0, g0] at h2
      linarith
    · exact h0
  refine ⟨sInf S, pos, t₀S.1.2, le_antisymm ?_ t₀S.2, below⟩
  have hc : ContinuousAt g (sInf S) := gAt _ (by rw [abs_of_pos pos]; linarith [t₀S.1.2])
  have ev : ∀ᶠ t in 𝓝[<] (sInf S), g t ≤ 2*s := by
    filter_upwards [Ioo_mem_nhdsLT pos] with t ht
    exact (below t ⟨ht.1.le, ht.2⟩).le
  exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) ev

/-- **T2–T4: the level circle through the first crossing.** The lift `Γ` of `t ↦ 2s e^{it}`
through `f`, starting at the first crossing `t₀` of the positive real axis, is smooth, lies in
the level set and is `2π`-periodic. -/
theorem lemma110_top_level_curve (h : GaussPolarImmersion F b κ (9*s)) (hs : 0 < s)
    (unit : ‖e‖ = 1) (injective : InjOn F (ball (0:ℂ) (9*s)))
    (flat : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10)
    (far : ∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖)
    (near : ∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖) :
    ∃ (Γ : ℝ → ℂ) (t₀ : ℝ), ContDiff ℝ ∞ Γ ∧ Periodic Γ (2 * Real.pi) ∧
      (∀ t, Γ t ∈ lemma110TopLevel unit F s) ∧
      (∀ t, lemma110TopProjection unit F (Γ t) = circleMap 0 (2*s) t) ∧
      0 < t₀ ∧ t₀ ≤ 7*s ∧ (t₀ : ℂ) ∈ range Γ ∧
      ∀ t ∈ Ico (0:ℝ) t₀, ‖lemma110TopProjection unit F (t : ℂ)‖ < 2*s := by
  obtain ⟨t₀, pos, le7, level₀, below⟩ := h.lemma110_top_first_crossing hs unit far
  have bounds : ∀ z ∈ lemma110TopLevel unit F s, 2*s ≤ ‖z‖ ∧ ‖z‖ < 7*s := fun z hz =>
    lemma110_top_level_bounds hs unit far near hz
  have compact := h.lemma110_top_level_compact hs unit
  have chartL : ∀ z ∈ lemma110TopLevel unit F s, ∃ ψ : OpenPartialHomeomorph ℂ ℂ,
      z ∈ ψ.source ∧ ⇑ψ = lemma110TopProjection unit F ∧
      ∀ w ∈ ψ.source, ‖lemma110TopProjection unit F w‖ = 2*s → w ∈ lemma110TopLevel unit F s := by
    intro z hz
    obtain ⟨ψ, hzψ, hψ, sub, -⟩ := h.lemma110_top_level_chart hs unit flat (bounds z hz).1
      (bounds z hz).2
    exact ⟨ψ, hzψ, hψ, fun w hw hw2 => ⟨ball_subset_closedBall (sub hw), hw2⟩⟩
  have z₀L : (t₀ : ℂ) ∈ lemma110TopLevel unit F s := by
    refine ⟨?_, level₀⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
    exact le7
  have base : lemma110TopProjection unit F (t₀ : ℂ) =
      circleMap 0 (2*s) (arg (lemma110TopProjection unit F (t₀ : ℂ))) := by
    have polar := norm_mul_exp_arg_mul_I (lemma110TopProjection unit F (t₀ : ℂ))
    rw [level₀] at polar
    rw [circleMap_zero]
    exact polar.symm
  obtain ⟨Γ, continuousΓ, start, liftΓ⟩ := lemma110_top_level_lift compact (fun z hz => hz.2)
    chartL (continuous_circleMap 0 (2*s))
    (fun t => by rw [norm_circleMap_zero, abs_of_pos (by linarith)]) z₀L base
  have injL : ∀ z ∈ lemma110TopLevel unit F s,
      LocallyInjectiveAt (lemma110TopProjection unit F) z := by
    intro z hz
    obtain ⟨ψ, hzψ, hψ, -⟩ := chartL z hz
    refine ⟨ψ.source, ψ.open_source.mem_nhds hzψ, ?_⟩
    rw [← hψ]
    exact ψ.injOn
  have subBall : lemma110TopLevel unit F s ⊆ ball (0:ℂ) (9*s) := fun z hz =>
    closedBall_subset_ball (by linarith) hz.1
  have separate : ∀ z ∈ lemma110TopLevel unit F s, ∀ w ∈ lemma110TopLevel unit F s,
      lemma110TopProjection unit F z = lemma110TopProjection unit F w →
      lemma110TopHeight e F z = lemma110TopHeight e F w → z = w := fun z hz w hw hφ hh =>
    injective (subBall hz) (subBall hw) (lemma110_top_eq_of_projection_height unit hφ hh)
  have periodic := lemma110_top_lift_periodic compact injL
    ((h.lemma110_top_height_continuousOn e).mono subBall) separate continuousΓ
    (fun t => (liftΓ t).1) (fun t => (liftΓ t).2)
  have smooth : ContDiff ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hL := (liftΓ t).1
    obtain ⟨ψ, hsrc, hψ, -, hinv⟩ := h.lemma110_top_level_chart hs unit flat (bounds _ hL).1
      (bounds _ hL).2
    have ev : ∀ᶠ τ in 𝓝 t, Γ τ ∈ ψ.source :=
      continuousΓ.continuousAt.eventually_mem (ψ.open_source.mem_nhds hsrc)
    have eq : (fun τ => ψ.symm (circleMap 0 (2*s) τ)) =ᶠ[𝓝 t] Γ := by
      filter_upwards [ev] with τ hτ
      rw [← (liftΓ τ).2, ← hψ, ψ.left_inv hτ]
    have h₁ : ContDiffAt ℝ ∞ ψ.symm (circleMap 0 (2*s) t) := by
      rw [← (liftΓ t).2, ← hψ]
      exact hinv
    exact (h₁.comp t (contDiff_circleMap 0 (2*s)).contDiffAt).congr_of_eventuallyEq eq.symm
  exact ⟨Γ, t₀, smooth, periodic, fun t => (liftΓ t).1, fun t => (liftΓ t).2, pos, le7,
    ⟨_, start⟩, below⟩

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_level_bounds
#print axioms TwoAxisHelicoid.GaussPolarImmersion.lemma110_top_first_crossing
#print axioms TwoAxisHelicoid.GaussPolarImmersion.lemma110_top_level_curve
