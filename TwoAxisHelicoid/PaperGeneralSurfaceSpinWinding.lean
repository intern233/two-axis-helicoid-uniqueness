import TwoAxisHelicoid.PaperGenusOneCurveLocality
import TwoAxisHelicoid.PaperQuadraticLineRootCover
import TwoAxisHelicoid.PaperTorusCurveQuadratic
import Mathlib.Topology.VectorBundle.Constructions

/-!
# General 2-Sheeted Covering Monodromy & Curve-Level Spin Winding on Every Riemann Surface

1. **General 2-sheeted covering monodromy on `geometricSingularH1 X`** (`doubleCoverMonodromyH1`):
   works on **any** topological space `X : Type`, with exact loop evaluation
   (`doubleCoverMonodromyH1_loop`, `doubleCoverMonodromyH1_circle`) and continuous-map naturality
   (`doubleCoverMonodromyH1_natural`) on all of `geometricSingularH1`.
2. **Intrinsic coordinate-free curve-level spin winding on EVERY Riemann surface `Y`**
   (`surfaceCurveSpinValue`):
   * `paper_definition_8_1_part_4_general_surface_curve`: existence of a closed nonvanishing
     lifting tangent vector field `v` (`HasSurfaceClosedSpinLift`) and universal independence of
     `(v, g)` on **every** Riemann surface `Y` (all genera, compact or noncompact, all open subsets).
   * `paper_lemma_8_2_part_3_general_surface_curve`: curve-level restriction compatibility on
     **every** open subset `U ⊂ Y` of **every** Riemann surface `Y`.
   * `paper_lemma_8_2_part_4_general_surface_curve`: curve-level spin-isomorphism invariance on
     **every** Riemann surface `Y`.
   * `paper_lemma_8_2_part_5_general_surface_curve`: curve-level biholomorphic naturality for
     **every** biholomorphism `F₀ : Y₁ ≃ₘ^ω Y` between **any** two Riemann surfaces.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Convexity CategoryTheory CategoryTheory.Limits
  AlgebraicTopology
open scoped Topology ContDiff Manifold Bundle Simplicial
set_option maxHeartbeats 4000000

/-! ## Section 1: General 2-Sheeted Covering Monodromy on `geometricSingularH1 X` -/

section DoubleCoverMonodromy

variable {X : Type} [TopologicalSpace X]
variable {R : Type*} [TopologicalSpace R]

/-- Fiber difference in `ℤ/2` between two points in the same fiber of a 2-sheeted cover. -/
def doubleCoverFiberDiff (r₁ r₂ : R) : ZMod 2 :=
  by classical exact if r₁ = r₂ then 0 else 1

theorem doubleCoverFiberDiff_self (r : R) : doubleCoverFiberDiff r r = 0 := by
  classical simp [doubleCoverFiberDiff]

theorem doubleCoverFiberDiff_comm (r₁ r₂ : R) :
    doubleCoverFiberDiff r₁ r₂ = doubleCoverFiberDiff r₂ r₁ := by
  classical
  by_cases h : r₁ = r₂
  · subst h; simp [doubleCoverFiberDiff]
  · simp [doubleCoverFiberDiff, h, Ne.symm h]

theorem doubleCoverFiberDiff_deck {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r) (r : R) :
    doubleCoverFiberDiff (τ r) r = 1 := by
  classical simp [doubleCoverFiberDiff, hfree r]

theorem doubleCoverFiberDiff_add {p : R → X} {τ : R ≃ₜ R}
    (hfree : ∀ r, τ r ≠ r) (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂)
    {r₁ r₂ r₃ : R} (h12 : p r₁ = p r₂) (h23 : p r₂ = p r₃) :
    doubleCoverFiberDiff r₁ r₃ = doubleCoverFiberDiff r₁ r₂ + doubleCoverFiberDiff r₂ r₃ := by
  rcases (hfib r₁ r₂).mp h12 with rfl | rfl
  · simp [doubleCoverFiberDiff_self]
  · rcases (hfib r₃ r₂).mp h23.symm with rfl | rfl
    · simp [doubleCoverFiberDiff_self]
    · rw [doubleCoverFiberDiff_self, doubleCoverFiberDiff_deck hfree,
        doubleCoverFiberDiff_comm r₂ (τ r₂), doubleCoverFiberDiff_deck hfree]
      decide

theorem doubleCover_lifts_eq_or_deck {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {p : R → X} (hp : IsCoveringMap p) {τ : R ≃ₜ R}
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂)
    {F₁ F₂ : C(Z, R)} (hproj : p ∘ F₁ = p ∘ F₂) (z₀ : Z) :
    (∀ z, F₁ z = F₂ z) ∨ (∀ z, F₁ z = τ (F₂ z)) := by
  have hp0 : p (F₁ z₀) = p (F₂ z₀) := congrFun hproj z₀
  rcases (hfib (F₁ z₀) (F₂ z₀)).mp hp0 with h0 | h0
  · left
    intro z
    exact congrFun (hp.eq_of_comp_eq F₁.continuous F₂.continuous hproj z₀ h0) z
  · right
    have hproj' : p ∘ F₁ = p ∘ (τ ∘ F₂) := by
      funext z
      have hτ : p (τ (F₂ z)) = p (F₂ z) := (hfib (τ (F₂ z)) (F₂ z)).mpr (Or.inr rfl)
      exact (congrFun hproj z).trans hτ.symm
    intro z
    exact congrFun (hp.eq_of_comp_eq F₁.continuous (τ.continuous.comp F₂.continuous) hproj' z₀ h0) z

/-- Chosen vertex lift for a surjective 2-sheeted covering map `p : R → X`. -/
def doubleCoverVertexLift (p : R → X) (hsurj : Function.Surjective p) (x : X) : R :=
  (hsurj x).choose

theorem doubleCoverVertexLift_proj (p : R → X) (hsurj : Function.Surjective p) (x : X) :
    p (doubleCoverVertexLift p hsurj x) = x :=
  (hsurj x).choose_spec

/-- Canonical continuous lift of any singular `n`-simplex starting at `doubleCoverVertexLift`. -/
def doubleCoverSimplexLift (p : R → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) : C(StdSimplex ℝ (Fin (n + 1)), R) :=
  (hp.existsUnique_continuousMap_lifts σ (.single 0)
    (doubleCoverVertexLift p hsurj (σ (.single 0)))
    (doubleCoverVertexLift_proj p hsurj _)).exists.choose

theorem doubleCoverSimplexLift_initial (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    doubleCoverSimplexLift p hp hsurj σ (.single 0) =
      doubleCoverVertexLift p hsurj (σ (.single 0)) :=
  (hp.existsUnique_continuousMap_lifts σ (.single 0)
    (doubleCoverVertexLift p hsurj (σ (.single 0)))
    (doubleCoverVertexLift_proj p hsurj _)).exists.choose_spec.1

theorem doubleCoverSimplexLift_proj (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    p ∘ doubleCoverSimplexLift p hp hsurj σ = σ :=
  (hp.existsUnique_continuousMap_lifts σ (.single 0)
    (doubleCoverVertexLift p hsurj (σ (.single 0)))
    (doubleCoverVertexLift_proj p hsurj _)).exists.choose_spec.2

/-- 1-cochain value on a singular 1-simplex `σ : Δ¹ → X`. -/
def doubleCoverEdgeValue (p : R → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (σ : C(StdSimplex ℝ (Fin 2), X)) : ZMod 2 :=
  doubleCoverFiberDiff (doubleCoverSimplexLift p hp hsurj σ (.single 1))
    (doubleCoverVertexLift p hsurj (σ (.single 1)))

/-- Lift-independence of `doubleCoverEdgeValue`: computable from ANY continuous lift `F` of `σ`. -/
theorem doubleCoverEdgeValue_eq_lift (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂)
    (σ : C(StdSimplex ℝ (Fin 2), X)) (F : C(StdSimplex ℝ (Fin 2), R)) (hF : p ∘ F = σ) :
    doubleCoverEdgeValue p hp hsurj σ =
      doubleCoverFiberDiff (F (.single 1)) (doubleCoverVertexLift p hsurj (σ (.single 1))) +
      doubleCoverFiberDiff (F (.single 0)) (doubleCoverVertexLift p hsurj (σ (.single 0))) := by
  let L := doubleCoverSimplexLift p hp hsurj σ
  have hproj : p ∘ F = p ∘ L := hF.trans (doubleCoverSimplexLift_proj p hp hsurj σ).symm
  rcases doubleCover_lifts_eq_or_deck hp hfib hproj (.single 0) with h | h
  · rw [h (.single 1), h (.single 0), doubleCoverSimplexLift_initial,
      doubleCoverFiberDiff_self, add_zero]
    rfl
  · rw [h (.single 1), h (.single 0), doubleCoverSimplexLift_initial,
      doubleCoverFiberDiff_deck hfree]
    have h1 : doubleCoverFiberDiff (τ (L (.single 1))) (doubleCoverVertexLift p hsurj (σ (.single 1))) =
        doubleCoverFiberDiff (τ (L (.single 1))) (L (.single 1)) +
        doubleCoverFiberDiff (L (.single 1)) (doubleCoverVertexLift p hsurj (σ (.single 1))) :=
      doubleCoverFiberDiff_add hfree hfib
        ((hfib (τ (L (.single 1))) (L (.single 1))).mpr (Or.inr rfl))
        ((congrFun (doubleCoverSimplexLift_proj p hp hsurj σ) (.single 1)).trans
          (doubleCoverVertexLift_proj p hsurj _).symm)
    rw [h1, doubleCoverFiberDiff_deck hfree]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    unfold doubleCoverEdgeValue
    calc
      doubleCoverFiberDiff (L (.single 1)) (doubleCoverVertexLift p hsurj (σ (.single 1)))
          = doubleCoverFiberDiff (L (.single 1)) (doubleCoverVertexLift p hsurj (σ (.single 1))) + (1 + 1) := by
            rw [h2, add_zero]
      _ = 1 + doubleCoverFiberDiff (L (.single 1)) (doubleCoverVertexLift p hsurj (σ (.single 1))) + 1 := by
            ring

theorem doubleCoverEdgeValue_triangle (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂)
    (σ : C(StdSimplex ℝ (Fin 3), X)) :
    doubleCoverEdgeValue p hp hsurj (σ.comp (singularSimplexFace 0)) -
      doubleCoverEdgeValue p hp hsurj (σ.comp (singularSimplexFace 1)) +
      doubleCoverEdgeValue p hp hsurj (σ.comp (singularSimplexFace 2)) = 0 := by
  let F := doubleCoverSimplexLift p hp hsurj σ
  have hF := doubleCoverSimplexLift_proj p hp hsurj σ
  let c (j : Fin 3) : ZMod 2 :=
    doubleCoverFiberDiff (F (.single j)) (doubleCoverVertexLift p hsurj (σ (.single j)))
  have edge (i : Fin 3) : doubleCoverEdgeValue p hp hsurj (σ.comp (singularSimplexFace i)) =
      c (i.succAbove 1) + c (i.succAbove 0) := by
    have h := doubleCoverEdgeValue_eq_lift p hp hsurj hfree hfib (σ.comp (singularSimplexFace i))
      (F.comp (singularSimplexFace i)) (by funext x; exact congrFun hF (singularSimplexFace i x))
    simpa only [singularSimplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      StdSimplex.map_single] using h
  rw [edge 0, edge 1, edge 2]
  have h2 (a : ZMod 2) : a + a = 0 := by rcases zmod_two_cases a with rfl | rfl <;> decide
  have hneg (a : ZMod 2) : -a = a := by rcases zmod_two_cases a with rfl | rfl <;> decide
  simp only [Fin.succAbove]
  rw [sub_eq_add_neg, neg_add, hneg, hneg]
  calc c 2 + c 1 + (c 2 + c 0) + (c 1 + c 0)
      = (c 2 + c 2) + (c 1 + c 1) + (c 0 + c 0) := by ring
    _ = 0 := by simp [h2]

/-- Cochain on singular 1-chains induced by a 2-sheeted covering map `p : R → X`. -/
def doubleCoverCochain (p : R → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    (geometricSingularComplex X).X 1 ⟶ spinCoefficient :=
  Sigma.desc fun σ =>
    doubleCoverEdgeValue p hp hsurj
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) • (𝟙 spinCoefficient)

@[reassoc (attr := simp)]
theorem doubleCoverCochain_ι (p : R → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (σ : (geometricSingularSet X) _⦋1⦌) :
    (geometricSingularSet X).ιChainComplex σ ≫ doubleCoverCochain p hp hsurj =
      doubleCoverEdgeValue p hp hsurj
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) • (𝟙 spinCoefficient) := by
  simp [doubleCoverCochain, SSet.ιChainComplex]

theorem doubleCoverCochain_boundary (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂) :
    (geometricSingularComplex X).d 2 1 ≫ doubleCoverCochain p hp hsurj = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, doubleCoverCochain_ι]
  rw [Fin.sum_univ_three]
  norm_num
  rw [← sub_eq_add_neg, ← sub_smul, ← add_smul]
  have htri := doubleCoverEdgeValue_triangle p hp hsurj hfree hfib
    ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋2⦌)) σ)
  change (doubleCoverEdgeValue p hp hsurj
      (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋2⦌)) σ).comp (singularSimplexFace 0)) -
    doubleCoverEdgeValue p hp hsurj
      (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋2⦌)) σ).comp (singularSimplexFace 1)) +
    doubleCoverEdgeValue p hp hsurj
      (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋2⦌)) σ).comp (singularSimplexFace 2))) •
      (𝟙 spinCoefficient) = 0
  rw [htri, zero_smul]

/-- **General 2-sheeted covering monodromy on `H₁(X; ℤ/2)`** for ANY topological space `X : Type`. -/
def doubleCoverMonodromyH1 (p : R → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂) :
    geometricSingularH1 X ⟶ spinCoefficient :=
  (geometricSingularComplex X).homologyι 1 ≫
    (geometricSingularComplex X).descOpcycles (doubleCoverCochain p hp hsurj) 2 (by simp)
      (doubleCoverCochain_boundary p hp hsurj hfree hfib)

theorem doubleCoverMonodromyH1_cycles (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂) :
    (geometricSingularComplex X).homologyπ 1 ≫
        doubleCoverMonodromyH1 p hp hsurj hfree hfib =
      (geometricSingularComplex X).iCycles 1 ≫ doubleCoverCochain p hp hsurj := by
  unfold doubleCoverMonodromyH1
  rw [← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.p_descOpcycles]

/-- Evaluation of `doubleCoverMonodromyH1` on ANY continuous loop `γ : Path x x` from ANY lift `F`. -/
theorem doubleCoverMonodromyH1_loop (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂)
    {x : X} (γ : Path x x) (F : C(unitInterval, R)) (hF : ∀ s, p (F s) = γ s) :
    doubleCoverMonodromyH1 p hp hsurj hfree hfib (geometricLoopHomologyClass γ) =
      doubleCoverFiberDiff (F 1) (F 0) := by
  have hmap : geometricLoopHomologyMap γ ≫ doubleCoverMonodromyH1 p hp hsurj hfree hfib =
      doubleCoverEdgeValue p hp hsurj
        (γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩) •
          (𝟙 spinCoefficient) := by
    unfold geometricLoopHomologyMap
    rw [Category.assoc, doubleCoverMonodromyH1_cycles, ← Category.assoc,
      HomologicalComplex.liftCycles_i, doubleCoverCochain_ι]
    simp [geometricLoopSingularSimplex]
  have hval : doubleCoverMonodromyH1 p hp hsurj hfree hfib (geometricLoopHomologyClass γ) =
      doubleCoverEdgeValue p hp hsurj
        (γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩) := by
    have h := congrArg (fun f : spinCoefficient ⟶ spinCoefficient => f 1) hmap
    simpa [geometricLoopHomologyClass] using h
  rw [hval]
  let G : C(StdSimplex ℝ (Fin 2), R) :=
    F.comp ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩
  have hG : p ∘ G = γ.toContinuousMap.comp
      ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ := by
    funext t
    exact hF (StdSimplex.homeomorphI t)
  rw [doubleCoverEdgeValue_eq_lift p hp hsurj hfree hfib _ G hG]
  change doubleCoverFiberDiff (F (StdSimplex.homeomorphI (.single 1)))
      (doubleCoverVertexLift p hsurj (γ (StdSimplex.homeomorphI (.single 1)))) +
    doubleCoverFiberDiff (F (StdSimplex.homeomorphI (.single 0)))
      (doubleCoverVertexLift p hsurj (γ (StdSimplex.homeomorphI (.single 0)))) =
    doubleCoverFiberDiff (F 1) (F 0)
  rw [StdSimplex.homeomorphI_single_one, StdSimplex.homeomorphI_single_zero, γ.source, γ.target]
  rw [doubleCoverFiberDiff_comm (F 0) (doubleCoverVertexLift p hsurj x)]
  exact (doubleCoverFiberDiff_add hfree hfib
    ((hF 1).trans (γ.target.trans (doubleCoverVertexLift_proj p hsurj x).symm))
    ((doubleCoverVertexLift_proj p hsurj x).trans (γ.source.symm.trans (hF 0).symm))).symm

/-- Evaluation of `doubleCoverMonodromyH1` on ANY circle map `u : C(OrientationCircle, X)`. -/
theorem doubleCoverMonodromyH1_circle (p : R → X) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {τ : R ≃ₜ R} (hfree : ∀ r, τ r ≠ r)
    (hfib : ∀ r₁ r₂, p r₁ = p r₂ ↔ r₁ = r₂ ∨ r₁ = τ r₂)
    (u : C(OrientationCircle, X)) (F : C(unitInterval, R))
    (hF : ∀ s : unitInterval, p (F s) = u (s.1 : OrientationCircle)) :
    doubleCoverMonodromyH1 p hp hsurj hfree hfib (geometricCircleHomologyClass u) =
      doubleCoverFiberDiff (F 1) (F 0) :=
  doubleCoverMonodromyH1_loop p hp hsurj hfree hfib (geometricOrientationCircleLoop u) F hF

/-- Two closed 1-cochains on `X` that differ by the coboundary of a 0-cochain `η : X → ℤ/2`
induce the exact same homomorphism on `geometricSingularH1 X`. -/
private theorem singularH1_eq_of_coboundary_diff
    {φ₁ φ₂ : (geometricSingularComplex X).X 1 ⟶ spinCoefficient}
    (h₁ : (geometricSingularComplex X).d 2 1 ≫ φ₁ = 0)
    (h₂ : (geometricSingularComplex X).d 2 1 ≫ φ₂ = 0)
    (η : X → ZMod 2)
    (hdiff : ∀ σ : (geometricSingularSet X) _⦋1⦌,
      (geometricSingularSet X).ιChainComplex σ ≫ (φ₁ - φ₂) =
        (η (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) (.single 1)) -
         η (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) (.single 0))) •
          (𝟙 spinCoefficient)) :
    (geometricSingularComplex X).homologyι 1 ≫
        (geometricSingularComplex X).descOpcycles φ₁ 2 (by simp) h₁ =
    (geometricSingularComplex X).homologyι 1 ≫
        (geometricSingularComplex X).descOpcycles φ₂ 2 (by simp) h₂ := by
  let α : (geometricSingularComplex X).X 0 ⟶ spinCoefficient :=
    Sigma.desc fun σ₀ =>
      η (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) σ₀) (.single 0)) • (𝟙 spinCoefficient)
  have hα_ι (σ₀ : (geometricSingularSet X) _⦋0⦌) :
      (geometricSingularSet X).ιChainComplex σ₀ ≫ α =
        η (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) σ₀) (.single 0)) •
          (𝟙 spinCoefficient) := by
    simp [α, SSet.ιChainComplex]
  have hdα : φ₁ - φ₂ = (geometricSingularComplex X).d 1 0 ≫ α := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [hdiff σ, ← Category.assoc, SSet.ιChainComplex_d]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, hα_ι]
    rw [Fin.sum_univ_two]
    norm_num
    rw [← sub_eq_add_neg, ← sub_smul]
    have hf0 : ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) ((geometricSingularSet X).δ 0 σ)) (.single 0) =
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) (.single 1) := by
      change ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) (singularSimplexFace 0 (.single 0)) = _
      simp [singularSimplexFace, StdSimplex.map_single]
    have hf1 : ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) ((geometricSingularSet X).δ 1 σ)) (.single 0) =
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) (.single 0) := by
      change ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ) (singularSimplexFace 1 (.single 0)) = _
      simp [singularSimplexFace, StdSimplex.map_single]
    rw [hf0, hf1]
  have hcyc : (geometricSingularComplex X).iCycles 1 ≫ φ₁ =
      (geometricSingularComplex X).iCycles 1 ≫ φ₂ := by
    apply sub_eq_zero.mp
    rw [← Preadditive.comp_sub, hdα, ← Category.assoc, HomologicalComplex.iCycles_d, zero_comp]
  apply (cancel_epi ((geometricSingularComplex X).homologyπ 1)).mp
  rw [← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.p_descOpcycles, ← Category.assoc, HomologicalComplex.homology_π_ι,
    Category.assoc, HomologicalComplex.p_descOpcycles]
  exact hcyc

/-- **Functoriality / pullback naturality** of `doubleCoverMonodromyH1` on ALL of
`geometricSingularH1` for any continuous map `f : C(X₁, X₂)` covered by a continuous fiberwise
injective map `Φ : R₁ → R₂`. -/
theorem doubleCoverMonodromyH1_natural {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {R₁ R₂ : Type*} [TopologicalSpace R₁] [TopologicalSpace R₂]
    (p₁ : R₁ → X₁) (hp₁ : IsCoveringMap p₁) (hsurj₁ : Function.Surjective p₁)
    {τ₁ : R₁ ≃ₜ R₁} (hfree₁ : ∀ r, τ₁ r ≠ r)
    (hfib₁ : ∀ r₁ r₂, p₁ r₁ = p₁ r₂ ↔ r₁ = r₂ ∨ r₁ = τ₁ r₂)
    (p₂ : R₂ → X₂) (hp₂ : IsCoveringMap p₂) (hsurj₂ : Function.Surjective p₂)
    {τ₂ : R₂ ≃ₜ R₂} (hfree₂ : ∀ r, τ₂ r ≠ r)
    (hfib₂ : ∀ r₁ r₂, p₂ r₁ = p₂ r₂ ↔ r₁ = r₂ ∨ r₁ = τ₂ r₂)
    (f : C(X₁, X₂)) (Φ : C(R₁, R₂))
    (hcov : ∀ r, p₂ (Φ r) = f (p₁ r)) (hinj : ∀ r, Φ (τ₁ r) ≠ Φ r)
    (c : geometricSingularH1 X₁) :
    doubleCoverMonodromyH1 p₂ hp₂ hsurj₂ hfree₂ hfib₂ (geometricSingularH1Map f c) =
      doubleCoverMonodromyH1 p₁ hp₁ hsurj₁ hfree₁ hfib₁ c := by
  have hΦ_diff {r a : R₁} (hp : p₁ r = p₁ a) :
      doubleCoverFiberDiff (Φ r) (Φ a) = doubleCoverFiberDiff r a := by
    rcases (hfib₁ r a).mp hp with rfl | rfl
    · simp [doubleCoverFiberDiff_self]
    · rw [doubleCoverFiberDiff_deck hfree₁]
      classical simp [doubleCoverFiberDiff, hinj a]
  let φ₁ : (geometricSingularComplex X₁).X 1 ⟶ spinCoefficient :=
    (geometricSingularMap f).f 1 ≫ doubleCoverCochain p₂ hp₂ hsurj₂
  let φ₂ : (geometricSingularComplex X₁).X 1 ⟶ spinCoefficient :=
    doubleCoverCochain p₁ hp₁ hsurj₁
  have h₁ : (geometricSingularComplex X₁).d 2 1 ≫ φ₁ = 0 := by
    dsimp only [φ₁]
    rw [← Category.assoc, ← (geometricSingularMap f).comm 2 1, Category.assoc,
      doubleCoverCochain_boundary p₂ hp₂ hsurj₂ hfree₂ hfib₂, comp_zero]
  have h₂ : (geometricSingularComplex X₁).d 2 1 ≫ φ₂ = 0 :=
    doubleCoverCochain_boundary p₁ hp₁ hsurj₁ hfree₁ hfib₁
  let η : X₁ → ZMod 2 := fun x =>
    doubleCoverFiberDiff (Φ (doubleCoverVertexLift p₁ hsurj₁ x))
      (doubleCoverVertexLift p₂ hsurj₂ (f x))
  have hhom_eq : geometricSingularH1Map f ≫ doubleCoverMonodromyH1 p₂ hp₂ hsurj₂ hfree₂ hfib₂ =
      (geometricSingularComplex X₁).homologyι 1 ≫
        (geometricSingularComplex X₁).descOpcycles φ₁ 2 (by simp) h₁ := by
    apply (cancel_epi ((geometricSingularComplex X₁).homologyπ 1)).mp
    unfold geometricSingularH1Map
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
      doubleCoverMonodromyH1_cycles, ← Category.assoc, HomologicalComplex.cyclesMap_i,
      Category.assoc]
    symm
    rw [← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
      HomologicalComplex.p_descOpcycles]
  have hdiff : ∀ σ : (geometricSingularSet X₁) _⦋1⦌,
      (geometricSingularSet X₁).ιChainComplex σ ≫ (φ₁ - φ₂) =
        (η (((TopCat.toSSetObjEquiv (TopCat.of X₁) (.op ⦋1⦌)) σ) (.single 1)) -
         η (((TopCat.toSSetObjEquiv (TopCat.of X₁) (.op ⦋1⦌)) σ) (.single 0))) •
          (𝟙 spinCoefficient) := by
    intro σ
    let s := (TopCat.toSSetObjEquiv (TopCat.of X₁) (.op ⦋1⦌)) σ
    have hmap_ι : (geometricSingularSet X₁).ιChainComplex σ ≫ (geometricSingularMap f).f 1 =
        (geometricSingularSet X₂).ιChainComplex (geometricSimplex (f.comp s)) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact geometricSimplexChain_map f s
    rw [Preadditive.comp_sub, ← Category.assoc, hmap_ι, doubleCoverCochain_ι,
      doubleCoverCochain_ι]
    rw [← sub_smul]
    congr 1
    let L := doubleCoverSimplexLift p₁ hp₁ hsurj₁ s
    have hLproj : p₂ ∘ (Φ.comp L) = f.comp s := by
      funext t
      exact (hcov (L t)).trans (congrArg f (congrFun (doubleCoverSimplexLift_proj p₁ hp₁ hsurj₁ s) t))
    have hcomp_val : ((TopCat.toSSetObjEquiv (TopCat.of X₂) (.op ⦋1⦌)) (geometricSimplex (f.comp s))) =
        f.comp s := Equiv.apply_symm_apply _ _
    rw [hcomp_val, doubleCoverEdgeValue_eq_lift p₂ hp₂ hsurj₂ hfree₂ hfib₂ (f.comp s) (Φ.comp L) hLproj]
    have hL0 : L (.single 0) = doubleCoverVertexLift p₁ hsurj₁ (s (.single 0)) :=
      doubleCoverSimplexLift_initial p₁ hp₁ hsurj₁ s
    have h1 : doubleCoverFiberDiff (Φ (L (.single 1))) (doubleCoverVertexLift p₂ hsurj₂ (f (s (.single 1)))) =
        doubleCoverFiberDiff (Φ (L (.single 1))) (Φ (doubleCoverVertexLift p₁ hsurj₁ (s (.single 1)))) +
        η (s (.single 1)) :=
      doubleCoverFiberDiff_add hfree₂ hfib₂
        ((hcov _).trans ((congrArg f ((congrFun (doubleCoverSimplexLift_proj p₁ hp₁ hsurj₁ s) (.single 1)).trans
          (doubleCoverVertexLift_proj p₁ hsurj₁ _).symm)).trans (hcov _).symm))
        ((hcov _).trans ((congrArg f (doubleCoverVertexLift_proj p₁ hsurj₁ _)).trans
          (doubleCoverVertexLift_proj p₂ hsurj₂ _).symm))
    have hp1 : p₁ (L (.single 1)) = p₁ (doubleCoverVertexLift p₁ hsurj₁ (s (.single 1))) :=
      (congrFun (doubleCoverSimplexLift_proj p₁ hp₁ hsurj₁ s) (.single 1)).trans
        (doubleCoverVertexLift_proj p₁ hsurj₁ _).symm
    change doubleCoverFiberDiff (Φ (L (.single 1))) (doubleCoverVertexLift p₂ hsurj₂ (f (s (.single 1)))) +
      doubleCoverFiberDiff (Φ (L (.single 0))) (doubleCoverVertexLift p₂ hsurj₂ (f (s (.single 0)))) -
      doubleCoverEdgeValue p₁ hp₁ hsurj₁ s = η (s (.single 1)) - η (s (.single 0))
    rw [h1, hΦ_diff hp1, hL0]
    change (doubleCoverEdgeValue p₁ hp₁ hsurj₁ s + η (s (.single 1))) + η (s (.single 0)) -
      doubleCoverEdgeValue p₁ hp₁ hsurj₁ s = η (s (.single 1)) - η (s (.single 0))
    have h2 (a : ZMod 2) : a + a = 0 := by rcases zmod_two_cases a with rfl | rfl <;> decide
    have hneg (a : ZMod 2) : -a = a := by rcases zmod_two_cases a with rfl | rfl <;> decide
    rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg]
    calc doubleCoverEdgeValue p₁ hp₁ hsurj₁ s + η (s (.single 1)) + η (s (.single 0)) +
          doubleCoverEdgeValue p₁ hp₁ hsurj₁ s
        = (doubleCoverEdgeValue p₁ hp₁ hsurj₁ s + doubleCoverEdgeValue p₁ hp₁ hsurj₁ s) +
          (η (s (.single 1)) + η (s (.single 0))) := by ring
      _ = η (s (.single 1)) + η (s (.single 0)) := by rw [h2, zero_add]
  have heq := hhom_eq.trans (singularH1_eq_of_coboundary_diff h₁ h₂ η hdiff)
  exact congrArg (fun g : geometricSingularH1 X₁ ⟶ spinCoefficient => g c) heq

end DoubleCoverMonodromy

/-! ## Section 2: Intrinsic Curve-Level Spin Winding on EVERY Riemann Surface `Y` -/

section GeneralSurfaceCurveSpin

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Chart-coordinate velocity of a closed curve `u : C(OrientationCircle, Y)` at time `t : ℝ`. -/
def surfaceCurveVelocity (u : C(OrientationCircle, Y)) (t : ℝ) : ℂ :=
  deriv (fun r : ℝ => chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) t

theorem surfaceCurveVelocity_periodic (u : C(OrientationCircle, Y)) (t : ℝ) :
    surfaceCurveVelocity u (t + 1) = surfaceCurveVelocity u t := by
  unfold surfaceCurveVelocity
  have ht : ((t + 1 : ℝ) : OrientationCircle) = (t : OrientationCircle) := by simp
  rw [ht]
  have hfun : (fun r : ℝ => chartAt ℂ (u (t : OrientationCircle)) (u ((r + 1 : ℝ) : OrientationCircle))) =
      (fun r : ℝ => chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) := by
    funext r; congr 1; simp
  have hcomp := deriv_comp_add_const
    (fun r : ℝ => chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) (1 : ℝ) t
  rw [← hcomp]
  exact congrFun (congrArg deriv hfun) t

theorem chart_transition_holomorphic_at {y₀ y : Y}
    (hy : y ∈ (chartAt ℂ y₀).source) :
    ContDiffAt ℂ ω ((chartAt ℂ y₀) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ y₀) ((chartAt ℂ y).symm (chartAt ℂ y y)) := by
    rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y₀) hy
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ y).symm (chartAt ℂ y y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y)
      ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
  exact (h1.comp (chartAt ℂ y y) h2).contDiffAt

/-- Relation between the chart derivative in a fixed chart `chartAt ℂ y₀` and the tangent-bundle
trivialization of `surfaceCurveVelocity`. -/
private theorem tangent_triv_surfaceCurveVelocity
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    {y₀ : Y} {t : ℝ} (ht : u (t : OrientationCircle) ∈ (chartAt ℂ y₀).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
      (⟨u (t : OrientationCircle), surfaceCurveVelocity u t⟩ : TangentBundle 𝓘(ℂ) Y)).2 =
    deriv (fun r : ℝ => chartAt ℂ y₀ (u (r : OrientationCircle))) t := by
  let y := u (t : OrientationCircle)
  let c₀ := chartAt ℂ y₀
  let cy := chartAt ℂ y
  let g : ℂ → ℂ := c₀ ∘ cy.symm
  let f : ℝ → ℂ := fun r => cy (u (r : OrientationCircle))
  have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
  have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
    (hf_cd.differentiableAt (by simp)).hasDerivAt
  have hg_cd : ContDiffAt ℂ ω g (f t) := chart_transition_holomorphic_at ht
  have hg_fd : HasFDerivAt g (fderiv ℂ g (f t)) (f t) :=
    (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have hcomp_fd := (hg_fd.restrictScalars ℝ).comp t hf.hasFDerivAt
  have hcomp_d : HasDerivAt (g ∘ f) (fderiv ℂ g (f t) (surfaceCurveVelocity u t)) t := by
    convert hcomp_fd.hasDerivAt using 1
    simp
  have hev : (fun r : ℝ => c₀ (u (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
    have hsrc : ∀ᶠ r : ℝ in 𝓝 t, u (r : OrientationCircle) ∈ cy.source :=
      smooth.continuous.continuousAt (cy.open_source.mem_nhds (mem_chart_source ℂ y))
    filter_upwards [hsrc] with r hr
    change c₀ (u (r : OrientationCircle)) = c₀ (cy.symm (cy (u (r : OrientationCircle))))
    rw [cy.left_inv hr]
  have hd_eq : deriv (fun r : ℝ => c₀ (u (r : OrientationCircle))) t =
      fderiv ℂ g (f t) (surfaceCurveVelocity u t) :=
    (hcomp_d.congr_of_eventuallyEq hev).deriv
  rw [hd_eq]
  change (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ y) (achart ℂ y₀) y
      (surfaceCurveVelocity u t) = fderiv ℂ g (f t) (surfaceCurveVelocity u t)
  simp [tangentBundleCore, g, f, c₀, cy, fderivWithin_univ]
  exact Or.inl rfl

/-- The intrinsic velocity tangent vector field `s ↦ ⟨u(s), u'(s)⟩` along a `C¹` closed curve `u`. -/
def surfaceCurveVelocityField (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle))) :
    C(unitInterval, TangentBundle 𝓘(ℂ) Y) where
  toFun s := ⟨u (s.1 : OrientationCircle), surfaceCurveVelocity u s.1⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [FiberBundle.continuousAt_totalSpace]
    have hbase : ContinuousAt (fun s : unitInterval => u (s.1 : OrientationCircle)) s₀ :=
      smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt
    refine ⟨hbase, ?_⟩
    let y₀ := u (s₀.1 : OrientationCircle)
    let c₀ := chartAt ℂ y₀
    have hsrc : ∀ᶠ s : unitInterval in 𝓝 s₀, u (s.1 : OrientationCircle) ∈ c₀.source :=
      hbase (c₀.open_source.mem_nhds (mem_chart_source ℂ y₀))
    have hf_cd : ContDiffAt ℝ 1 (fun r : ℝ => c₀ (u (r : OrientationCircle))) s₀.1 :=
      (contMDiffAt_iff_target.mp (smooth s₀.1)).2.contDiffAt
    have hfd_cont : ContinuousAt (fderiv ℝ (fun r : ℝ => c₀ (u (r : OrientationCircle)))) s₀.1 :=
      (hf_cd.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt
    have hd_cont : ContinuousAt (fun s : unitInterval =>
        deriv (fun r : ℝ => c₀ (u (r : OrientationCircle))) s.1) s₀ := by
      have h1 : ContinuousAt (fun r : ℝ =>
          fderiv ℝ (fun x : ℝ => c₀ (u (x : OrientationCircle))) r (1 : ℝ)) s₀.1 :=
        ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt).comp hfd_cont
      exact h1.comp continuous_subtype_val.continuousAt
    refine hd_cont.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s hs
    exact tangent_triv_surfaceCurveVelocity u smooth hs

theorem surfaceCurveVelocityField_closed (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle))) :
    surfaceCurveVelocityField u smooth 1 = surfaceCurveVelocityField u smooth 0 := by
  have h01 : ((1 : unitInterval).1 : OrientationCircle) = ((0 : unitInterval).1 : OrientationCircle) := by
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have hv : surfaceCurveVelocity u 1 = surfaceCurveVelocity u 0 := by
    simpa using surfaceCurveVelocity_periodic u 0
  refine Bundle.TotalSpace.ext (congrArg u h01) (heq_of_eq ?_)
  exact hv

/-- Intrinsic condition that a closed nonvanishing tangent field `v` along `u` admits a closed
continuous spin lift `g` in `(E, μ)` with `μ(g(s))(v(s)) ∈ (0, +∞)`. -/
def HasSurfaceClosedSpinLift (E : Y → Type*) [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (u : C(OrientationCircle, Y))
    (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y)) : Prop :=
  ∃ g : C(unitInterval, Bundle.TotalSpace ℂ E),
    (∀ s, (g s).1 = u (s.1 : OrientationCircle)) ∧
    g 1 = g 0 ∧
    ∀ s, ∃ r : ℝ, 0 < r ∧ (show ℂ →L[ℂ] ℂ from (μ (g s)).2) (show ℂ from (v s).2) = (r : ℂ)

/-- Complex ratio `u'(s) / v(s)` (normalized to `Circle`), proved chart-independent and continuous
for any closed nonvanishing tangent field `v` along a regular `C¹` closed curve `u`. -/
def surfaceCurveTangentRatio (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0)
    (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y))
    (hv_base : ∀ s, (v s).1 = u (s.1 : OrientationCircle))
    (hv_ne : ∀ s, (show ℂ from (v s).2) ≠ 0) : C(unitInterval, Circle) :=
  ⟨fun s => unitComplexDirection (surfaceCurveVelocity u s.1 / (show ℂ from (v s).2))
      (div_ne_zero (regular s.1) (hv_ne s)), by
    apply unitComplexDirection_continuous _ (fun s => div_ne_zero (regular s.1) (hv_ne s))
    rw [continuous_iff_continuousAt]
    intro s₀
    let y₀ := u (s₀.1 : OrientationCircle)
    let c₀ := chartAt ℂ y₀
    let t₀ := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
    have hv_cont : ContinuousAt (fun s : unitInterval => (t₀ (v s)).2) s₀ := by
      have h := ((FiberBundle.continuousAt_totalSpace ℂ _).mp (v.continuous.continuousAt (x := s₀))).2
      have hb : (v s₀).1 = y₀ := hv_base s₀
      simpa only [t₀, hb] using h
    have hu_cont : ContinuousAt (fun s : unitInterval =>
        (t₀ (surfaceCurveVelocityField u smooth s)).2) s₀ :=
      ((FiberBundle.continuousAt_totalSpace ℂ _).mp
        ((surfaceCurveVelocityField u smooth).continuous.continuousAt (x := s₀))).2
    have hv0_ne : (t₀ (v s₀)).2 ≠ 0 := by
      have hb : (v s₀).1 = y₀ := hv_base s₀
      have hsrc : (v s₀).1 ∈ t₀.baseSet := by rw [hb]; exact mem_baseSet_trivializationAt ℂ _ y₀
      intro h0
      apply hv_ne s₀
      have hmk : v s₀ = ⟨(v s₀).1, (v s₀).2⟩ := rfl
      have hzero : (t₀ ⟨(v s₀).1, (0 : TangentSpace 𝓘(ℂ) (v s₀).1)⟩).2 = 0 :=
        (t₀.linear ℂ hsrc).map_zero
      have heq : (v s₀).2 = (0 : TangentSpace 𝓘(ℂ) (v s₀).1) :=
        calc (v s₀).2 = t₀.symm (v s₀).1 (t₀ ⟨(v s₀).1, (v s₀).2⟩).2 :=
              (t₀.symm_apply_apply_mk hsrc (v s₀).2).symm
          _ = t₀.symm (v s₀).1 (t₀ ⟨(v s₀).1, (0 : TangentSpace 𝓘(ℂ) (v s₀).1)⟩).2 := by
              rw [← hmk, h0, hzero]
          _ = (0 : TangentSpace 𝓘(ℂ) (v s₀).1) := t₀.symm_apply_apply_mk hsrc 0
      exact heq
    have hdiv_cont : ContinuousAt (fun s : unitInterval =>
        (t₀ (surfaceCurveVelocityField u smooth s)).2 / (t₀ (v s)).2) s₀ :=
      hu_cont.div hv_cont hv0_ne
    have hsrc : ∀ᶠ s : unitInterval in 𝓝 s₀, u (s.1 : OrientationCircle) ∈ c₀.source :=
      (smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt)
        (c₀.open_source.mem_nhds (mem_chart_source ℂ y₀))
    refine hdiv_cont.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s hs
    have hbase_s : (v s).1 = u (s.1 : OrientationCircle) := hv_base s
    have hlin_s : ∀ w : ℂ, (t₀ ⟨u (s.1 : OrientationCircle), w⟩).2 =
        w * (t₀ ⟨u (s.1 : OrientationCircle), (1 : ℂ)⟩).2 := by
      intro w
      have hsm := (t₀.linear ℂ hs).map_smul w ((1 : ℂ) : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle)))
      change (t₀ ⟨u (s.1 : OrientationCircle), w * (1 : ℂ)⟩).2 =
        w * (t₀ ⟨u (s.1 : OrientationCircle), (1 : ℂ)⟩).2 at hsm
      rwa [mul_one] at hsm
    have h1_ne : (t₀ ⟨u (s.1 : OrientationCircle), (1 : ℂ)⟩).2 ≠ 0 := by
      intro h0
      have hzero : (t₀ ⟨u (s.1 : OrientationCircle), (0 : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle)))⟩).2 = 0 :=
        (t₀.linear ℂ hs).map_zero
      have h1 : ((1 : ℂ) : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle))) =
          t₀.symm (u (s.1 : OrientationCircle))
            (t₀ ⟨u (s.1 : OrientationCircle), ((1 : ℂ) : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle)))⟩).2 :=
        (t₀.symm_apply_apply_mk hs _).symm
      rw [h0, ← hzero, t₀.symm_apply_apply_mk hs 0] at h1
      exact one_ne_zero (α := ℂ) h1
    have hv_eq : (t₀ (v s)).2 = (show ℂ from (v s).2) * (t₀ ⟨u (s.1 : OrientationCircle), (1 : ℂ)⟩).2 := by
      have : v s = ⟨u (s.1 : OrientationCircle), (show ℂ from (v s).2)⟩ :=
        Bundle.TotalSpace.ext hbase_s (heq_of_eq rfl)
      rw [this]
      exact hlin_s (show ℂ from (v s).2)
    have hu_eq : (t₀ (surfaceCurveVelocityField u smooth s)).2 =
        surfaceCurveVelocity u s.1 * (t₀ ⟨u (s.1 : OrientationCircle), (1 : ℂ)⟩).2 :=
      hlin_s (surfaceCurveVelocity u s.1)
    rw [hu_eq, hv_eq, mul_div_mul_right _ _ h1_ne]⟩

theorem surfaceCurveTangentRatio_closed (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0)
    (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y))
    (hv_base : ∀ s, (v s).1 = u (s.1 : OrientationCircle))
    (hv_closed : v 1 = v 0) (hv_ne : ∀ s, (show ℂ from (v s).2) ≠ 0) :
    surfaceCurveTangentRatio u smooth regular v hv_base hv_ne 1 =
      surfaceCurveTangentRatio u smooth regular v hv_base hv_ne 0 := by
  have hv1 : surfaceCurveVelocity u 1 = surfaceCurveVelocity u 0 := by
    simpa using surfaceCurveVelocity_periodic u 0
  have hv2 : (show ℂ from (v 1).2) = (show ℂ from (v 0).2) :=
    congrArg (fun p : TangentBundle 𝓘(ℂ) Y => (show ℂ from p.2)) hv_closed
  apply Circle.ext
  unfold surfaceCurveTangentRatio
  dsimp only [ContinuousMap.coe_mk]
  simp only [unitComplexDirection, Set.Icc.coe_one, Set.Icc.coe_zero, hv1, hv2]

theorem complex_smul_tangentBundle_continuous
    (α : C(unitInterval, ℂ)) (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y)) :
    Continuous (fun s : unitInterval =>
      (⟨(v s).1, α s * (show ℂ from (v s).2)⟩ : TangentBundle 𝓘(ℂ) Y)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [FiberBundle.continuousAt_totalSpace]
  have hv := (FiberBundle.continuousAt_totalSpace ℂ _).mp (v.continuous.continuousAt (x := s₀))
  refine ⟨hv.1, ?_⟩
  let t₀ := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) (v s₀).1
  have hsrc : ∀ᶠ s in 𝓝 s₀, (v s).1 ∈ t₀.baseSet :=
    hv.1 (t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ _ _))
  refine (α.continuous.continuousAt.mul hv.2).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with s hs
  exact (t₀.linear ℂ hs).map_smul (α s) (v s).2

/-- Pairing between cotangent and tangent trivializations in the same chart `chartAt ℂ y₀` is
invariant: `(k₀ ⟨y, η⟩).2 ((t₀ ⟨y, w⟩).2) = η w`. -/
theorem cotangent_tangent_triv_apply {y₀ y : Y} (hy : y ∈ (chartAt ℂ y₀).source)
    (η : SurfaceCanonicalFiber y) (w : TangentSpace 𝓘(ℂ) y) :
    (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) y₀ ⟨y, η⟩).2
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀ ⟨y, w⟩).2) = η w := by
  let t₀ := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
  change (ContinuousLinearMap.inCoordinates ℂ (TangentSpace (M := Y) 𝓘(ℂ))
    ℂ (Bundle.Trivial Y ℂ) y₀ y y₀ y η) ((t₀ ⟨y, w⟩).2) = η w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ y
    (η (t₀.symmL ℂ y (t₀ ⟨y, w⟩).2)) = η w
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, t₀.symmL_apply hy,
    t₀.symm_apply_apply_mk hy w]
  rfl

private abbrev CurveSpinPullback (γ : C(unitInterval, Y)) (E : Y → Type*) :=
  (γ : unitInterval → Y) *ᵖ E

private instance curveSpinPullback_addCommGroup (γ : C(unitInterval, Y)) (E : Y → Type*)
    [∀ b, AddCommGroup (E b)] : ∀ s, AddCommGroup (CurveSpinPullback γ E s) :=
  fun s => inferInstanceAs (AddCommGroup (E (γ s)))

/-- Along any regular `C¹` closed curve `u` on ANY Riemann surface `Y`, every smooth spin
structure `(E, μ)` admits a continuous section `g₀` over `[0, 1]` satisfying
`μ(g₀ s)(u'(s)) = 1`. -/
theorem surfaceCurve_exists_velocity_spin_root
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    ∃ g₀ : C(unitInterval, Bundle.TotalSpace ℂ E),
      (∀ s, (g₀ s).1 = u (s.1 : OrientationCircle)) ∧
      ∀ s, (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (surfaceCurveVelocity u s.1) = 1 := by
  let γ : C(unitInterval, Y) :=
    ⟨fun s => u (s.1 : OrientationCircle), smooth.continuous.comp continuous_subtype_val⟩
  let Q : Bundle.TotalSpace ℂ (CurveSpinPullback γ E) → ℂ := fun p =>
    (show ℂ →L[ℂ] ℂ from (μ ⟨γ p.1, p.2⟩).2) (surfaceCurveVelocity u p.1.1)
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let y₀ := γ p₀.1
    let k₀ := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) y₀
    let t₀ := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
    have hμ_cont : Continuous (fun p : Bundle.TotalSpace ℂ (CurveSpinPullback γ E) => μ ⟨γ p.1, p.2⟩) :=
      hμ.2.2.2.continuous.comp (Pullback.continuous_lift ℂ E γ)
    have hμ_triv : ContinuousAt (fun p : Bundle.TotalSpace ℂ (CurveSpinPullback γ E) => (k₀ (μ ⟨γ p.1, p.2⟩)).2) p₀ := by
      have h1 := ((FiberBundle.continuousAt_totalSpace (ℂ →L[ℂ] ℂ) _).mp
        (hμ_cont.continuousAt (x := p₀))).2
      have hb : (μ ⟨γ p₀.1, p₀.2⟩).1 = y₀ := hμ.1 _
      simpa only [k₀, hb] using h1
    have hv_triv : ContinuousAt (fun p : Bundle.TotalSpace ℂ (CurveSpinPullback γ E) =>
        (t₀ (surfaceCurveVelocityField u smooth p.1)).2) p₀ := by
      have h1 := ((FiberBundle.continuousAt_totalSpace ℂ _).mp
        ((surfaceCurveVelocityField u smooth).continuous.continuousAt (x := p₀.1))).2
      exact h1.comp (FiberBundle.continuous_proj ℂ (CurveSpinPullback γ E)).continuousAt
    have heval : ContinuousAt (fun p : Bundle.TotalSpace ℂ (CurveSpinPullback γ E) =>
        (k₀ (μ ⟨γ p.1, p.2⟩)).2 (t₀ (surfaceCurveVelocityField u smooth p.1)).2) p₀ :=
      (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hμ_triv.prodMk hv_triv)
    have hsrc : ∀ᶠ p : Bundle.TotalSpace ℂ (CurveSpinPullback γ E) in 𝓝 p₀, γ p.1 ∈ (chartAt ℂ y₀).source :=
      (γ.continuous.comp (FiberBundle.continuous_proj ℂ (CurveSpinPullback γ E))).continuousAt
        ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀))
    refine heval.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with p hp
    let y := γ p.1
    have hb : (μ ⟨y, p.2⟩).1 = y := hμ.1 _
    let η : SurfaceCanonicalFiber y := (μ ⟨y, p.2⟩).2
    have hμ_eq : μ ⟨y, p.2⟩ = ⟨y, η⟩ := Bundle.TotalSpace.ext hb (heq_of_eq rfl)
    rw [hμ_eq]
    exact (cotangent_tangent_triv_apply hp η (surfaceCurveVelocity u p.1.1)).symm
  have hQ_hom : ∀ (s : unitInterval) (a : ℂ) (v : CurveSpinPullback γ E s),
      Q ⟨s, a • v⟩ = a ^ 2 * Q ⟨s, v⟩ := by
    intro s a v
    let w : E (γ s) := v
    change (show ℂ →L[ℂ] ℂ from (μ ⟨γ s, a • w⟩).2) (surfaceCurveVelocity u s.1) =
      a ^ 2 * (show ℂ →L[ℂ] ℂ from (μ ⟨γ s, w⟩).2) (surfaceCurveVelocity u s.1)
    rw [hμ.2.1 (γ s) a w]
    rfl
  have hQ_surj : ∀ s : unitInterval, Function.Surjective (fun v : CurveSpinPullback γ E s => Q ⟨s, v⟩) := by
    intro s c
    let η : SurfaceCanonicalFiber (γ s) :=
      (c / surfaceCurveVelocity u s.1) • ContinuousLinearMap.id ℂ ℂ
    obtain ⟨w, hw⟩ := hμ.2.2.1 ⟨γ s, η⟩
    have hb : w.1 = γ s := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
    cases w with
    | mk b v =>
      dsimp only at hb
      subst b
      refine ⟨v, ?_⟩
      have hfib : (show ℂ →L[ℂ] ℂ from (μ ⟨γ s, v⟩).2) = η :=
        congrArg (fun z : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from z.2)) hw
      change (show ℂ →L[ℂ] ℂ from (μ ⟨γ s, v⟩).2) (surfaceCurveVelocity u s.1) = c
      rw [hfib]
      simp [η, div_mul_cancel₀ c (regular s.1)]
  have hcov : IsCoveringMap (quadraticLineRootProjection (CurveSpinPullback γ E) Q) :=
    quadraticLineRootProjection_isCoveringMap (CurveSpinPullback γ E) Q hQ_cont hQ_hom hQ_surj
  obtain ⟨r₀, hr₀⟩ := quadraticLineRootProjection_surjective (CurveSpinPullback γ E) Q hQ_surj (0 : unitInterval)
  let idPath : Path (0 : unitInterval) (1 : unitInterval) :=
    { toFun := id, continuous_toFun := continuous_id, source' := rfl, target' := rfl }
  let F : C(unitInterval, QuadraticLineRoots (CurveSpinPullback γ E) Q) := hcov.liftPath idPath r₀ hr₀.symm
  have hFlifts : ∀ s : unitInterval, (F s).1.1 = s := fun s =>
    congrFun (hcov.liftPath_lifts idPath r₀ hr₀.symm) s
  let g₀ : C(unitInterval, Bundle.TotalSpace ℂ E) :=
    ⟨fun s => ⟨γ (F s).1.1, (F s).1.2⟩,
      (Pullback.continuous_lift ℂ E γ).comp (continuous_subtype_val.comp F.continuous)⟩
  refine ⟨g₀, fun s => congrArg γ (hFlifts s), fun s => ?_⟩
  have hQ1 : Q (F s).1 = 1 := (F s).2
  change (show ℂ →L[ℂ] ℂ from (μ ⟨γ (F s).1.1, (F s).1.2⟩).2) (surfaceCurveVelocity u s.1) = 1
  simpa only [Q, hFlifts s] using hQ1

/-- **Existence of a closed lifting tangent vector field `(v, g)`** along ANY regular `C¹` closed
curve `u` on ANY Riemann surface `Y`! -/
theorem surfaceCurve_exists_closed_spin_lift
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    ∃ (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y)),
      (∀ s, (v s).1 = u (s.1 : OrientationCircle)) ∧
      v 1 = v 0 ∧
      (∀ s, (show ℂ from (v s).2) ≠ 0) ∧
      HasSurfaceClosedSpinLift E μ u v := by
  obtain ⟨g₀, hg₀_base, hg₀_one⟩ := surfaceCurve_exists_velocity_spin_root E μ hμ u smooth regular
  have hbase01 : (g₀ 1).1 = (g₀ 0).1 := by
    rw [hg₀_base 1, hg₀_base 0]
    congr 1
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have hv01 : surfaceCurveVelocity u 1 = surfaceCurveVelocity u 0 := by
    simpa using surfaceCurveVelocity_periodic u 0
  by_cases hclosed : g₀ 1 = g₀ 0
  · refine ⟨surfaceCurveVelocityField u smooth, fun _ => rfl,
      surfaceCurveVelocityField_closed u smooth, fun s => regular s.1,
      ⟨g₀, hg₀_base, hclosed, fun s => ⟨1, zero_lt_one, hg₀_one s⟩⟩⟩
  · have hsame_sq : μ (g₀ 1) = μ (g₀ 0) := by
      refine Bundle.TotalSpace.ext ((hμ.1 (g₀ 1)).trans (hbase01.trans (hμ.1 (g₀ 0)).symm)) (heq_of_eq ?_)
      apply ContinuousLinearMap.ext
      intro w
      let w' : ℂ := w
      have h1 : (show ℂ →L[ℂ] ℂ from (μ (g₀ 1)).2) (surfaceCurveVelocity u 1) = 1 := hg₀_one 1
      have h0 : (show ℂ →L[ℂ] ℂ from (μ (g₀ 0)).2) (surfaceCurveVelocity u 0) = 1 := hg₀_one 0
      rw [hv01] at h1
      have hw : w' = (w' / surfaceCurveVelocity u 0) • surfaceCurveVelocity u 0 := by
        simp [div_mul_cancel₀ w' (regular 0)]
      change (show ℂ →L[ℂ] ℂ from (μ (g₀ 1)).2) w' = (show ℂ →L[ℂ] ℂ from (μ (g₀ 0)).2) w'
      conv_lhs => rw [hw, map_smul]
      conv_rhs => rw [hw, map_smul]
      rw [h1, h0]
    let α : C(unitInterval, ℂ) :=
      ⟨fun s => Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
    let β : C(unitInterval, ℂ) :=
      ⟨fun s => Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
    let v : C(unitInterval, TangentBundle 𝓘(ℂ) Y) :=
      ⟨fun s => ⟨u (s.1 : OrientationCircle), α s * surfaceCurveVelocity u s.1⟩,
        complex_smul_tangentBundle_continuous α (surfaceCurveVelocityField u smooth)⟩
    let g : C(unitInterval, Bundle.TotalSpace ℂ E) :=
      ⟨fun s => complexLineScale E (β s, g₀ s),
        (complexLineScale_continuous E).comp (β.continuous.prodMk g₀.continuous)⟩
    have hα0 : α 0 = 1 := by simp [α]
    have hα1 : α 1 = 1 := by
      change Complex.exp (-((2 * Real.pi * 1 : ℝ) : ℂ) * I) = 1
      rw [mul_one, neg_mul, Complex.exp_neg,
        show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
        Complex.exp_two_pi_mul_I, inv_one]
    have hβ0 : β 0 = 1 := by simp [β]
    have hβ1 : β 1 = -1 := by
      change Complex.exp (((Real.pi * 1 : ℝ) : ℂ) * I) = -1
      rw [mul_one, Complex.exp_pi_mul_I]
    have hβsq_α (s : unitInterval) : β s ^ 2 * α s = 1 := by
      change Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * I) ^ 2 *
        Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I) = 1
      rw [sq, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : ((Real.pi * s.1 : ℝ) : ℂ) * I + ((Real.pi * s.1 : ℝ) : ℂ) * I +
          -((2 * Real.pi * s.1 : ℝ) : ℂ) * I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    have hg_closed : g 1 = g 0 := by
      cases h1 : g₀ 1 with
      | mk b₁ w₁ =>
        cases h0 : g₀ 0 with
        | mk b₀ w₀ =>
          have hbeq : b₁ = b₀ := by simpa [h1, h0] using hbase01
          subst hbeq
          have hne_w : w₁ ≠ w₀ := fun hw => hclosed (by rw [h1, h0, hw])
          have hμ_fib : (show ℂ →L[ℂ] ℂ from (μ ⟨b₁, w₁⟩).2) = (show ℂ →L[ℂ] ℂ from (μ ⟨b₁, w₀⟩).2) := by
            rw [← h1, ← h0]
            exact congrArg (fun z : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from z.2)) hsame_sq
          let Q₁ : Bundle.TotalSpace ℂ E → ℂ := fun z =>
            (show ℂ →L[ℂ] ℂ from (μ z).2) (1 : ℂ)
          have hQ1_hom : ∀ (b : Y) (a : ℂ) (w : E b), Q₁ ⟨b, a • w⟩ = a ^ 2 * Q₁ ⟨b, w⟩ := by
            intro b a w
            change (show ℂ →L[ℂ] ℂ from (μ ⟨b, a • w⟩).2) 1 =
              a ^ 2 * (show ℂ →L[ℂ] ℂ from (μ ⟨b, w⟩).2) 1
            rw [hμ.2.1 b a w]; rfl
          have hQ1_surj : ∀ b : Y, Function.Surjective (fun w : E b => Q₁ ⟨b, w⟩) := by
            intro b c
            obtain ⟨z, hz⟩ := hμ.2.2.1 ⟨b, c • ContinuousLinearMap.id ℂ ℂ⟩
            have hzb : z.1 = b := (hμ.1 z).symm.trans (congrArg Bundle.TotalSpace.proj hz)
            cases z with
            | mk b' v' =>
              dsimp only at hzb; subst hzb
              refine ⟨v', ?_⟩
              have hf := congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hz
              change (show ℂ →L[ℂ] ℂ from (μ ⟨b', v'⟩).2) 1 = c
              rw [hf]; simp
          have hQ1_eq : Q₁ ⟨b₁, w₁⟩ = Q₁ ⟨b₁, w₀⟩ := by simp [Q₁, hμ_fib]
          have hneg : w₁ = -w₀ :=
            (quadraticLine_same_square E Q₁ hQ1_hom hQ1_surj b₁ w₁ w₀ hQ1_eq).resolve_left hne_w
          change complexLineScale E (β 1, g₀ 1) = complexLineScale E (β 0, g₀ 0)
          rw [h1, h0, hβ1, hβ0, hneg]
          simp [complexLineScale]
    refine ⟨v, fun _ => rfl, ?_, fun s => mul_ne_zero (Complex.exp_ne_zero _) (regular s.1),
      ⟨g, fun s => hg₀_base s, hg_closed, fun s => ⟨1, zero_lt_one, ?_⟩⟩⟩
    · refine Bundle.TotalSpace.ext (by
        change u ((1 : ℝ) : OrientationCircle) = u ((0 : ℝ) : OrientationCircle)
        congr 1; simp [AddCircle.coe_period]) (heq_of_eq ?_)
      change α 1 * surfaceCurveVelocity u 1 = α 0 * surfaceCurveVelocity u 0
      rw [hα1, hα0, hv01]
    · change (show ℂ →L[ℂ] ℂ from (μ ⟨(g₀ s).1, β s • (g₀ s).2⟩).2) (α s * surfaceCurveVelocity u s.1) = 1
      rw [hμ.2.1 (g₀ s).1 (β s) (g₀ s).2]
      have hlin := map_smul (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (α s) (surfaceCurveVelocity u s.1)
      change β s ^ 2 * (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (α s * surfaceCurveVelocity u s.1) = 1
      rw [show α s * surfaceCurveVelocity u s.1 = α s • surfaceCurveVelocity u s.1 from rfl, hlin]
      simp only [smul_eq_mul]
      rw [hg₀_one s, mul_one, hβsq_α s]

/-- **Universal independence of the lifting tangent field `(v, g)`** on ANY Riemann surface `Y`! -/
theorem surfaceCurve_winding_independent
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0)
    (v₁ v₂ : C(unitInterval, TangentBundle 𝓘(ℂ) Y))
    (hv₁_base : ∀ s, (v₁ s).1 = u (s.1 : OrientationCircle))
    (hv₁_closed : v₁ 1 = v₁ 0) (hv₁_ne : ∀ s, (show ℂ from (v₁ s).2) ≠ 0)
    (hv₂_base : ∀ s, (v₂ s).1 = u (s.1 : OrientationCircle))
    (hv₂_closed : v₂ 1 = v₂ 0) (hv₂_ne : ∀ s, (show ℂ from (v₂ s).2) ≠ 0)
    (h₁ : HasSurfaceClosedSpinLift E μ u v₁) (h₂ : HasSurfaceClosedSpinLift E μ u v₂) :
    (circleLoopWinding (surfaceCurveTangentRatio u smooth regular v₁ hv₁_base hv₁_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v₁ hv₁_base hv₁_closed hv₁_ne) : ZMod 2) =
    (circleLoopWinding (surfaceCurveTangentRatio u smooth regular v₂ hv₂_base hv₂_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v₂ hv₂_base hv₂_closed hv₂_ne) : ZMod 2) := by
  obtain ⟨g₁, hg₁_base, hg₁_closed, hg₁_pos⟩ := h₁
  obtain ⟨g₂, hg₂_base, hg₂_closed, hg₂_pos⟩ := h₂
  have hg₂_ne (s : unitInterval) : (g₂ s).2 ≠ 0 := by
    intro h0
    obtain ⟨r, hr, hpos⟩ := hg₂_pos s
    have hzero : (show ℂ →L[ℂ] ℂ from (μ (g₂ s)).2) = 0 := by
      have hh := hμ.2.1 (g₂ s).1 0 (0 : E (g₂ s).1)
      rw [zero_smul, zero_pow (by norm_num : 2 ≠ 0)] at hh
      have hg2_eq : g₂ s = ⟨(g₂ s).1, (0 : E (g₂ s).1)⟩ :=
        Bundle.TotalSpace.ext rfl (heq_of_eq h0)
      rw [hg2_eq]
      exact hh.trans (by ext; change (0 : ℂ) * _ = 0; ring)
    rw [hzero] at hpos
    simp at hpos
    exact hr.ne' (Complex.ofReal_eq_zero.mp hpos.symm)
  have hg₁_ne (s : unitInterval) : (g₁ s).2 ≠ 0 := by
    intro h0
    obtain ⟨r, hr, hpos⟩ := hg₁_pos s
    have hzero : (show ℂ →L[ℂ] ℂ from (μ (g₁ s)).2) = 0 := by
      have hh := hμ.2.1 (g₁ s).1 0 (0 : E (g₁ s).1)
      rw [zero_smul, zero_pow (by norm_num : 2 ≠ 0)] at hh
      have hg1_eq : g₁ s = ⟨(g₁ s).1, (0 : E (g₁ s).1)⟩ :=
        Bundle.TotalSpace.ext rfl (heq_of_eq h0)
      rw [hg1_eq]
      exact hh.trans (by ext; change (0 : ℂ) * _ = 0; ring)
    rw [hzero] at hpos
    simp at hpos
    exact hr.ne' (Complex.ofReal_eq_zero.mp hpos.symm)
  let β_fun : unitInterval → ℂ := fun s =>
    (trivializationAt ℂ E (u (s.1 : OrientationCircle)) (g₁ s)).2 /
    (trivializationAt ℂ E (u (s.1 : OrientationCircle)) (g₂ s)).2
  have htriv_ne (s : unitInterval) (g : C(unitInterval, Bundle.TotalSpace ℂ E))
      (hbase : (g s).1 = u (s.1 : OrientationCircle)) (hne : (g s).2 ≠ 0) :
      (trivializationAt ℂ E (u (s.1 : OrientationCircle)) (g s)).2 ≠ 0 := by
    let e := trivializationAt ℂ E (u (s.1 : OrientationCircle))
    have hmem : (g s).1 ∈ e.baseSet := by rw [hbase]; exact mem_baseSet_trivializationAt ℂ E _
    intro h0
    apply hne
    have hmk : g s = ⟨(g s).1, (g s).2⟩ := rfl
    calc (g s).2 = e.symm (g s).1 (e ⟨(g s).1, (g s).2⟩).2 :=
          (e.symm_apply_apply_mk hmem (g s).2).symm
      _ = e.symm (g s).1 (e ⟨(g s).1, (0 : E (g s).1)⟩).2 := by
          rw [← hmk, h0, (e.linear ℂ hmem).map_zero]
      _ = 0 := e.symm_apply_apply_mk hmem 0
  have hβ_ne (s : unitInterval) : β_fun s ≠ 0 :=
    div_ne_zero (htriv_ne s g₁ (hg₁_base s) (hg₁_ne s)) (htriv_ne s g₂ (hg₂_base s) (hg₂_ne s))
  have hβ_smul (s : unitInterval) :
      (show ℂ →L[ℂ] ℂ from (μ (g₁ s)).2) = β_fun s ^ 2 • (show ℂ →L[ℂ] ℂ from (μ (g₂ s)).2) := by
    let y := u (s.1 : OrientationCircle)
    let e := trivializationAt ℂ E y
    have hy : y ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E y
    have hg1 : g₁ s = ⟨y, e.symm y (e (g₁ s)).2⟩ := by
      have h1 : (g₁ s).1 = y := hg₁_base s
      cases h : g₁ s with
      | mk b w =>
        rw [h] at h1; dsimp only at h1; subst h1
        exact Bundle.TotalSpace.ext rfl (heq_of_eq (e.symm_apply_apply_mk hy w).symm)
    have hg2 : g₂ s = ⟨y, e.symm y (e (g₂ s)).2⟩ := by
      have h2 : (g₂ s).1 = y := hg₂_base s
      cases h : g₂ s with
      | mk b w =>
        rw [h] at h2; dsimp only at h2; subst h2
        exact Bundle.TotalSpace.ext rfl (heq_of_eq (e.symm_apply_apply_mk hy w).symm)
    have hvec : e.symm y (e (g₁ s)).2 = β_fun s • e.symm y (e (g₂ s)).2 := by
      have he2 : (e (g₂ s)).2 ≠ 0 := htriv_ne s g₂ (hg₂_base s) (hg₂_ne s)
      have hscal : (e (g₁ s)).2 = β_fun s * (e (g₂ s)).2 := (div_mul_cancel₀ _ he2).symm
      rw [hscal]
      simpa [e.symmL_apply hy, smul_eq_mul] using (e.symmL ℂ y).map_smul (β_fun s) (e (g₂ s)).2
    rw [hg1, hvec, hμ.2.1 y (β_fun s) (e.symm y (e (g₂ s)).2), ← hg2]
  have hβ_cont : Continuous β_fun := by
    rw [continuous_iff_continuousAt]
    intro s₀
    let y₀ := u (s₀.1 : OrientationCircle)
    let e₀ := trivializationAt ℂ E y₀
    have hc1 : ContinuousAt (fun s => (e₀ (g₁ s)).2) s₀ := by
      have h := ((FiberBundle.continuousAt_totalSpace ℂ _).mp (g₁.continuous.continuousAt (x := s₀))).2
      simpa only [e₀, hg₁_base s₀] using h
    have hc2 : ContinuousAt (fun s => (e₀ (g₂ s)).2) s₀ := by
      have h := ((FiberBundle.continuousAt_totalSpace ℂ _).mp (g₂.continuous.continuousAt (x := s₀))).2
      simpa only [e₀, hg₂_base s₀] using h
    have h2ne : (e₀ (g₂ s₀)).2 ≠ 0 := htriv_ne s₀ g₂ (hg₂_base s₀) (hg₂_ne s₀)
    have hdiv := hc1.div hc2 h2ne
    have hsrc : ∀ᶠ s in 𝓝 s₀, u (s.1 : OrientationCircle) ∈ e₀.baseSet :=
      (smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt)
        (e₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E y₀))
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s hs
    let y := u (s.1 : OrientationCircle)
    let es := trivializationAt ℂ E y
    have hys : y ∈ es.baseSet := mem_baseSet_trivializationAt ℂ E y
    let L := es.coordChangeL ℂ e₀ y
    have hL (z : ℂ) : L z = z * L 1 := by
      simpa [smul_eq_mul] using L.map_smul z (1 : ℂ)
    have hL1 : L 1 ≠ 0 := by
      intro h0
      have h1 : e₀.coordChangeL ℂ es y (L 1) = 1 := by
        dsimp only [L]
        rw [es.coordChangeL_apply e₀ ⟨hys, hs⟩, e₀.coordChangeL_apply es ⟨hs, hys⟩,
          e₀.symm_apply_apply_mk hs (es.symm y 1), es.apply_mk_symm hys]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have h1 : (e₀ (g₁ s)).2 = L (es (g₁ s)).2 := by
      have hb : (g₁ s).1 = y := hg₁_base s
      cases h : g₁ s with
      | mk b w =>
        rw [h] at hb; dsimp only at hb; subst hb
        dsimp only [L]
        rw [es.coordChangeL_apply e₀ ⟨hys, hs⟩, es.symm_apply_apply_mk hys w]
    have h2 : (e₀ (g₂ s)).2 = L (es (g₂ s)).2 := by
      have hb : (g₂ s).1 = y := hg₂_base s
      cases h : g₂ s with
      | mk b w =>
        rw [h] at hb; dsimp only at hb; subst hb
        dsimp only [L]
        rw [es.coordChangeL_apply e₀ ⟨hys, hs⟩, es.symm_apply_apply_mk hys w]
    dsimp only [β_fun, Pi.div_apply]
    rw [h1, h2, hL (es (g₁ s)).2, hL (es (g₂ s)).2, mul_div_mul_right _ _ hL1]
  have hβ_closed : β_fun 1 = β_fun 0 := by
    have h01 : ((1 : unitInterval).1 : OrientationCircle) = ((0 : unitInterval).1 : OrientationCircle) := by
      change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
      simp [AddCircle.coe_period]
    simp only [β_fun, h01, hg₁_closed, hg₂_closed]
  let R₁ := surfaceCurveTangentRatio u smooth regular v₁ hv₁_base hv₁_ne
  let R₂ := surfaceCurveTangentRatio u smooth regular v₂ hv₂_base hv₂_ne
  have hR₁c := surfaceCurveTangentRatio_closed u smooth regular v₁ hv₁_base hv₁_closed hv₁_ne
  have hR₂c := surfaceCurveTangentRatio_closed u smooth regular v₂ hv₂_base hv₂_closed hv₂_ne
  let Q := circleLoopQuotient R₁ R₂
  have hQc := circleLoopQuotient_closed R₁ R₂ hR₁c hR₂c
  let U : C(unitInterval, Circle) :=
    ⟨fun s => unitComplexDirection (β_fun s) (hβ_ne s),
      unitComplexDirection_continuous hβ_cont hβ_ne⟩
  have hUc : U 1 = U 0 := by
    apply Circle.ext
    change (unitComplexDirection (β_fun 1) (hβ_ne 1) : ℂ) =
      (unitComplexDirection (β_fun 0) (hβ_ne 0) : ℂ)
    simp [unitComplexDirection, hβ_closed]
  have hUsq (s : unitInterval) : U s ^ 2 = Q s := by
    obtain ⟨r₁, hr₁, hp₁⟩ := hg₁_pos s
    obtain ⟨r₂, hr₂, hp₂⟩ := hg₂_pos s
    let z₁ : ℂ := (v₁ s).2
    let z₂ : ℂ := (v₂ s).2
    have hrel : (r₁ : ℂ) = β_fun s ^ 2 * (z₁ / z₂) * (r₂ : ℂ) := by
      rw [← hp₁, hβ_smul s]
      have hv12 : z₁ = (z₁ / z₂) • z₂ := by rw [smul_eq_mul]; exact (div_mul_cancel₀ z₁ (hv₂_ne s)).symm
      change β_fun s ^ 2 * (show ℂ →L[ℂ] ℂ from (μ (g₂ s)).2) z₁ = _
      have hp2' : (show ℂ →L[ℂ] ℂ from (μ (g₂ s)).2) z₂ = (r₂ : ℂ) := hp₂
      conv_lhs => rw [hv12, map_smul, smul_eq_mul, hp2']
      ring
    have hrat : z₂ / z₁ = ((r₂ / r₁ : ℝ) : ℂ) * β_fun s ^ 2 := by
      have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
      have hv1ne : z₁ ≠ 0 := hv₁_ne s
      have hv2ne : z₂ ≠ 0 := hv₂_ne s
      push_cast
      field_simp [hr1c, hv1ne, hv2ne] at hrel ⊢
      linear_combination hrel
    have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
    apply Circle.ext
    have hQval : (Q s : ℂ) = (unitComplexDirection (z₂ / z₁)
        (div_ne_zero (hv₂_ne s) (hv₁_ne s)) : ℂ) := by
      change (unitComplexDirection (surfaceCurveVelocity u s.1 / z₁)
          (div_ne_zero (regular s.1) (hv₁_ne s)) /
        unitComplexDirection (surfaceCurveVelocity u s.1 / z₂)
          (div_ne_zero (regular s.1) (hv₂_ne s)) : Circle) =
        (unitComplexDirection (z₂ / z₁) (div_ne_zero (hv₂_ne s) (hv₁_ne s)) : ℂ)
      rw [Circle.coe_div]
      simp only [unitComplexDirection, norm_div, Complex.ofReal_div]
      have hvn := regular s.1
      have hv1 : z₁ ≠ 0 := hv₁_ne s
      have hv2 : z₂ ≠ 0 := hv₂_ne s
      have hn0 : (‖surfaceCurveVelocity u s.1‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvn)
      have hn1 : (‖z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv1)
      have hn2 : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv2)
      field_simp [hvn, hv1, hv2, hn0, hn1, hn2]
    rw [hQval, sq, Circle.coe_mul, ← sq]
    change (β_fun s / (‖β_fun s‖ : ℂ)) ^ 2 = (z₂ / z₁) / (‖z₂ / z₁‖ : ℂ)
    rw [hrat, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    push_cast
    have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hr2c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
    have hbn : (‖β_fun s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hβ_ne s))
    field_simp [hr1c, hr2c, hbn]
  have hev : Even (circleLoopWinding Q hQc) :=
    (circleLoopWinding_even_iff_square_lift Q hQc).mpr ⟨U, hUsq, hUc⟩
  have hzero : (circleLoopWinding Q hQc : ZMod 2) = 0 :=
    ZMod.intCast_eq_zero_iff_even.mpr hev
  have hquot := circleLoopWinding_quotient R₁ R₂ hR₁c hR₂c
  have hsub : (circleLoopWinding R₁ hR₁c : ZMod 2) - (circleLoopWinding R₂ hR₂c : ZMod 2) = 0 := by
    rw [← Int.cast_sub, ← hquot]
    exact hzero
  exact sub_eq_zero.mp hsub

/-- **Intrinsic curve-level spin value `q_S(u) = wind(u', v) + 1 ∈ ℤ/2`** defined on **EVERY**
Riemann surface `Y` (all genera, compact or noncompact, all open subsets) and **EVERY** regular
`C¹` closed curve `u : C(OrientationCircle, Y)`. -/
def surfaceCurveSpinValue
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) : ZMod 2 :=
  let h := surfaceCurve_exists_closed_spin_lift E μ hμ u smooth regular
  (circleLoopWinding
    (surfaceCurveTangentRatio u smooth regular h.choose h.choose_spec.1 h.choose_spec.2.2.1)
    (surfaceCurveTangentRatio_closed u smooth regular h.choose h.choose_spec.1 h.choose_spec.2.1
      h.choose_spec.2.2.1) : ZMod 2) + 1

/-- **Definition 8.1(4) (Curve-Level, EVERY Riemann Surface `Y`)**:
1. A closed nonvanishing lifting tangent vector field `v` (`HasSurfaceClosedSpinLift E μ u v`)
   exists; and
2. For **every** closed nonvanishing lifting tangent vector field `v` along `u`,
   `surfaceCurveSpinValue E μ hμ u smooth regular = wind(u', v) + 1 (mod 2)`. -/
theorem paper_definition_8_1_part_4_general_surface_curve
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    (∃ v : C(unitInterval, TangentBundle 𝓘(ℂ) Y),
      (∀ s, (v s).1 = u (s.1 : OrientationCircle)) ∧
      v 1 = v 0 ∧ (∀ s, (show ℂ from (v s).2) ≠ 0) ∧
      HasSurfaceClosedSpinLift E μ u v) ∧
    (∀ (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y))
      (hv_base : ∀ s, (v s).1 = u (s.1 : OrientationCircle))
      (hv_closed : v 1 = v 0) (hv_ne : ∀ s, (show ℂ from (v s).2) ≠ 0),
      HasSurfaceClosedSpinLift E μ u v →
      surfaceCurveSpinValue E μ hμ u smooth regular =
        (circleLoopWinding (surfaceCurveTangentRatio u smooth regular v hv_base hv_ne)
          (surfaceCurveTangentRatio_closed u smooth regular v hv_base hv_closed hv_ne) : ZMod 2) + 1) := by
  refine ⟨surfaceCurve_exists_closed_spin_lift E μ hμ u smooth regular, ?_⟩
  intro v hv_base hv_closed hv_ne hlift
  let h := surfaceCurve_exists_closed_spin_lift E μ hμ u smooth regular
  unfold surfaceCurveSpinValue
  dsimp only
  rw [surfaceCurve_winding_independent E μ hμ u smooth regular
    h.choose v h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1
    hv_base hv_closed hv_ne h.choose_spec.2.2.2 hlift]

/-- Characterization of `surfaceCurveSpinValue` directly from any velocity-root lift `g₀`
(`μ(g₀ s)(u'(s)) = 1`): `surfaceCurveSpinValue = diff (g₀ 1) (g₀ 0) + 1`. -/
theorem surfaceCurveSpinValue_eq_velocity_root_monodromy
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0)
    (g₀ : C(unitInterval, Bundle.TotalSpace ℂ E))
    (hg₀_base : ∀ s, (g₀ s).1 = u (s.1 : OrientationCircle))
    (hg₀_one : ∀ s, (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (surfaceCurveVelocity u s.1) = 1) :
    surfaceCurveSpinValue E μ hμ u smooth regular = doubleCoverFiberDiff (g₀ 1) (g₀ 0) + 1 := by
  have hbase01 : (g₀ 1).1 = (g₀ 0).1 := by
    rw [hg₀_base 1, hg₀_base 0]; congr 1
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have hv01 : surfaceCurveVelocity u 1 = surfaceCurveVelocity u 0 := by
    simpa using surfaceCurveVelocity_periodic u 0
  by_cases hclosed : g₀ 1 = g₀ 0
  · rw [hclosed, doubleCoverFiberDiff_self, zero_add]
    rw [(paper_definition_8_1_part_4_general_surface_curve E μ hμ u smooth regular).2
      (surfaceCurveVelocityField u smooth) (fun _ => rfl) (surfaceCurveVelocityField_closed u smooth)
      (fun s => regular s.1) ⟨g₀, hg₀_base, hclosed, fun s => ⟨1, zero_lt_one, hg₀_one s⟩⟩]
    have hconst : surfaceCurveTangentRatio u smooth regular (surfaceCurveVelocityField u smooth)
        (fun _ => rfl) (fun s => regular s.1) = ContinuousMap.const unitInterval (1 : Circle) := by
      ext s
      unfold surfaceCurveTangentRatio surfaceCurveVelocityField
      dsimp only [ContinuousMap.coe_mk, ContinuousMap.const_apply]
      simp [unitComplexDirection, div_self (regular s.1)]
    have h0 : circleLoopWinding (surfaceCurveTangentRatio u smooth regular
        (surfaceCurveVelocityField u smooth) (fun _ => rfl) (fun s => regular s.1))
        (surfaceCurveTangentRatio_closed u smooth regular (surfaceCurveVelocityField u smooth)
          (fun _ => rfl) (surfaceCurveVelocityField_closed u smooth) (fun s => regular s.1)) = 0 := by
      apply Int.cast_injective (α := ℝ)
      rw [circleLoopWinding_eq_lift _ _ (ContinuousMap.const unitInterval (0 : ℝ)) (fun s => by
        have hs := congrArg (fun f : C(unitInterval, Circle) => f s) hconst
        rw [hs]; simp)]
      simp
    simp [h0]
  · have hdiff1 : doubleCoverFiberDiff (g₀ 1) (g₀ 0) = 1 := by
      classical simp [doubleCoverFiberDiff, hclosed]
    rw [hdiff1]
    have hsame_sq : μ (g₀ 1) = μ (g₀ 0) := by
      refine Bundle.TotalSpace.ext ((hμ.1 (g₀ 1)).trans (hbase01.trans (hμ.1 (g₀ 0)).symm)) (heq_of_eq ?_)
      apply ContinuousLinearMap.ext
      intro w
      let w' : ℂ := w
      have h1 : (show ℂ →L[ℂ] ℂ from (μ (g₀ 1)).2) (surfaceCurveVelocity u 1) = 1 := hg₀_one 1
      have h0 : (show ℂ →L[ℂ] ℂ from (μ (g₀ 0)).2) (surfaceCurveVelocity u 0) = 1 := hg₀_one 0
      rw [hv01] at h1
      have hw : w' = (w' / surfaceCurveVelocity u 0) • surfaceCurveVelocity u 0 := by
        simp [div_mul_cancel₀ w' (regular 0)]
      change (show ℂ →L[ℂ] ℂ from (μ (g₀ 1)).2) w' = (show ℂ →L[ℂ] ℂ from (μ (g₀ 0)).2) w'
      conv_lhs => rw [hw, map_smul]
      conv_rhs => rw [hw, map_smul]
      rw [h1, h0]
    let α : C(unitInterval, ℂ) :=
      ⟨fun s => Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
    let β : C(unitInterval, ℂ) :=
      ⟨fun s => Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
    let v : C(unitInterval, TangentBundle 𝓘(ℂ) Y) :=
      ⟨fun s => ⟨u (s.1 : OrientationCircle), α s * surfaceCurveVelocity u s.1⟩,
        complex_smul_tangentBundle_continuous α (surfaceCurveVelocityField u smooth)⟩
    let g : C(unitInterval, Bundle.TotalSpace ℂ E) :=
      ⟨fun s => complexLineScale E (β s, g₀ s),
        (complexLineScale_continuous E).comp (β.continuous.prodMk g₀.continuous)⟩
    have hα0 : α 0 = 1 := by simp [α]
    have hα1 : α 1 = 1 := by
      change Complex.exp (-((2 * Real.pi * 1 : ℝ) : ℂ) * I) = 1
      rw [mul_one, neg_mul, Complex.exp_neg,
        show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
        Complex.exp_two_pi_mul_I, inv_one]
    have hβ0 : β 0 = 1 := by simp [β]
    have hβ1 : β 1 = -1 := by
      change Complex.exp (((Real.pi * 1 : ℝ) : ℂ) * I) = -1
      rw [mul_one, Complex.exp_pi_mul_I]
    have hβsq_α (s : unitInterval) : β s ^ 2 * α s = 1 := by
      change Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * I) ^ 2 *
        Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I) = 1
      rw [sq, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : ((Real.pi * s.1 : ℝ) : ℂ) * I + ((Real.pi * s.1 : ℝ) : ℂ) * I +
          -((2 * Real.pi * s.1 : ℝ) : ℂ) * I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    have hg_closed : g 1 = g 0 := by
      cases h1 : g₀ 1 with
      | mk b₁ w₁ =>
        cases h0 : g₀ 0 with
        | mk b₀ w₀ =>
          have hbeq : b₁ = b₀ := by simpa [h1, h0] using hbase01
          subst hbeq
          have hne_w : w₁ ≠ w₀ := fun hw => hclosed (by rw [h1, h0, hw])
          have hμ_fib : (show ℂ →L[ℂ] ℂ from (μ ⟨b₁, w₁⟩).2) = (show ℂ →L[ℂ] ℂ from (μ ⟨b₁, w₀⟩).2) := by
            rw [← h1, ← h0]
            exact congrArg (fun z : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from z.2)) hsame_sq
          let Q₁ : Bundle.TotalSpace ℂ E → ℂ := fun z => (show ℂ →L[ℂ] ℂ from (μ z).2) (1 : ℂ)
          have hQ1_hom : ∀ (b : Y) (a : ℂ) (w : E b), Q₁ ⟨b, a • w⟩ = a ^ 2 * Q₁ ⟨b, w⟩ := by
            intro b a w
            change (show ℂ →L[ℂ] ℂ from (μ ⟨b, a • w⟩).2) 1 =
              a ^ 2 * (show ℂ →L[ℂ] ℂ from (μ ⟨b, w⟩).2) 1
            rw [hμ.2.1 b a w]; rfl
          have hQ1_surj : ∀ b : Y, Function.Surjective (fun w : E b => Q₁ ⟨b, w⟩) := by
            intro b c
            obtain ⟨z, hz⟩ := hμ.2.2.1 ⟨b, c • ContinuousLinearMap.id ℂ ℂ⟩
            have hzb : z.1 = b := (hμ.1 z).symm.trans (congrArg Bundle.TotalSpace.proj hz)
            cases z with
            | mk b' v' =>
              dsimp only at hzb; subst hzb
              refine ⟨v', ?_⟩
              have hf := congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hz
              change (show ℂ →L[ℂ] ℂ from (μ ⟨b', v'⟩).2) 1 = c
              rw [hf]; simp
          have hneg : w₁ = -w₀ :=
            (quadraticLine_same_square E Q₁ hQ1_hom hQ1_surj b₁ w₁ w₀ (by simp [Q₁, hμ_fib])).resolve_left hne_w
          change complexLineScale E (β 1, g₀ 1) = complexLineScale E (β 0, g₀ 0)
          rw [h1, h0, hβ1, hβ0, hneg]; simp [complexLineScale]
    have hv_closed : v 1 = v 0 := by
      refine Bundle.TotalSpace.ext (by
        change u ((1 : ℝ) : OrientationCircle) = u ((0 : ℝ) : OrientationCircle)
        congr 1; simp [AddCircle.coe_period]) (heq_of_eq ?_)
      change α 1 * surfaceCurveVelocity u 1 = α 0 * surfaceCurveVelocity u 0
      rw [hα1, hα0, hv01]
    have hv_ne : ∀ s, (show ℂ from (v s).2) ≠ 0 := fun s =>
      mul_ne_zero (Complex.exp_ne_zero _) (regular s.1)
    have hlift : HasSurfaceClosedSpinLift E μ u v :=
      ⟨g, fun s => hg₀_base s, hg_closed, fun s => ⟨1, zero_lt_one, by
        change (show ℂ →L[ℂ] ℂ from (μ ⟨(g₀ s).1, β s • (g₀ s).2⟩).2) (α s * surfaceCurveVelocity u s.1) = 1
        rw [hμ.2.1 (g₀ s).1 (β s) (g₀ s).2]
        have hlin := map_smul (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (α s) (surfaceCurveVelocity u s.1)
        change β s ^ 2 * (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (α s * surfaceCurveVelocity u s.1) = 1
        rw [show α s * surfaceCurveVelocity u s.1 = α s • surfaceCurveVelocity u s.1 from rfl, hlin]
        simp only [smul_eq_mul]
        rw [hg₀_one s, mul_one, hβsq_α s]⟩⟩
    rw [(paper_definition_8_1_part_4_general_surface_curve E μ hμ u smooth regular).2
      v (fun _ => rfl) hv_closed hv_ne hlift]
    let θ : C(unitInterval, ℝ) := ⟨fun s => 2 * Real.pi * s.1, by fun_prop⟩
    have hθ (s : unitInterval) : Circle.exp (θ s) =
        surfaceCurveTangentRatio u smooth regular v (fun _ => rfl) hv_ne s := by
      apply Circle.ext
      have hdiv : surfaceCurveVelocity u s.1 / (α s * surfaceCurveVelocity u s.1) =
          Complex.exp ((2 * Real.pi * s.1 : ℝ) * I) := by
        rw [mul_comm (α s), div_mul_cancel_left₀ (regular s.1)]
        change (Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I))⁻¹ = _
        rw [neg_mul, Complex.exp_neg, inv_inv]
      change Complex.exp ((2 * Real.pi * s.1 : ℝ) * I) =
        (surfaceCurveVelocity u s.1 / (α s * surfaceCurveVelocity u s.1)) /
          (‖surfaceCurveVelocity u s.1 / (α s * surfaceCurveVelocity u s.1)‖ : ℂ)
      rw [hdiv, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
    have hw1 : circleLoopWinding (surfaceCurveTangentRatio u smooth regular v (fun _ => rfl) hv_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v (fun _ => rfl) hv_closed hv_ne) = 1 := by
      apply Int.cast_injective (α := ℝ)
      rw [circleLoopWinding_eq_lift _ _ θ hθ, Int.cast_one]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      change (2 * Real.pi * 1 - 2 * Real.pi * 0) / (2 * Real.pi) = 1
      field_simp [hpi]; ring
    rw [hw1]; norm_num

/-- **Lemma 8.2(3) (Curve-Level, EVERY Riemann Surface `Y` and EVERY Open Subset `U ⊂ Y`)**:
restricting a smooth spin structure `(E, μ)` from `Y` to any open subset `U : Opens Y` preserves
`surfaceCurveSpinValue` on every regular `C¹` closed curve in `U`. -/
theorem paper_lemma_8_2_part_3_general_surface_curve
    (U : TopologicalSpace.Opens Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    let uY : C(OrientationCircle, Y) := (openSubsetContinuousInclusion U).comp u
    let smoothY : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uY (t : OrientationCircle)) :=
      ((openSubsetRealInclusion U).contMDiff.of_le (by simp)).comp smooth
    let regularY : ∀ t : ℝ, surfaceCurveVelocity uY t ≠ 0 := regular
    surfaceCurveSpinValue E μ hμ uY smoothY regularY =
      surfaceCurveSpinValue (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
        (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) u smooth regular := by
  intro uY smoothY regularY
  obtain ⟨v, hv_base, hv_closed, hv_ne, g, hg_base, hg_closed, hg_pos⟩ :=
    surfaceCurve_exists_closed_spin_lift (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
      (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) u smooth regular
  let vY : C(unitInterval, TangentBundle 𝓘(ℂ) Y) :=
    ⟨fun s => ⟨(v s).1.1, (v s).2⟩, by
      have hsm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : U → Y) := (openSubsetHolomorphicInclusion U).contMDiff
      have htm := (hsm.contMDiff_tangentMap (by simp : ω + 1 ≤ ω)).continuous.comp v.continuous
      refine htm.congr fun s => ?_
      change (⟨(v s).1.1, mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) (v s).1 (v s).2⟩ :
        TangentBundle 𝓘(ℂ) Y) = ⟨(v s).1.1, (v s).2⟩
      rw [mfderiv_openSubset_val U (v s).1]
      rfl⟩
  let gY : C(unitInterval, Bundle.TotalSpace ℂ E) :=
    ⟨fun s => ⟨(g s).1.1, (g s).2⟩,
      (Pullback.continuous_lift ℂ E (openSubsetContinuousInclusion U)).comp g.continuous⟩
  have hvY_base : ∀ s, (vY s).1 = uY (s.1 : OrientationCircle) := fun s => congrArg Subtype.val (hv_base s)
  have hvY_closed : vY 1 = vY 0 := by
    refine Bundle.TotalSpace.ext (congrArg (fun p : TangentBundle 𝓘(ℂ) U => p.1.1) hv_closed) ?_
    exact heq_of_eq (congrArg (fun p : TangentBundle 𝓘(ℂ) U => (show ℂ from p.2)) hv_closed)
  have hvY_ne : ∀ s, (show ℂ from (vY s).2) ≠ 0 := hv_ne
  have hliftY : HasSurfaceClosedSpinLift E μ uY vY := by
    refine ⟨gY, fun s => congrArg Subtype.val (hg_base s), ?_, fun s => ?_⟩
    · exact congrArg (fun p : Bundle.TotalSpace ℂ (OpenSubsetSpinFiber U E) =>
        (⟨p.1.1, p.2⟩ : Bundle.TotalSpace ℂ E)) hg_closed
    · obtain ⟨r, hr, hpos⟩ := hg_pos s
      refine ⟨r, hr, ?_⟩
      change (spinSquareFiber μ (g s).1.1 (g s).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) (g s).1) (show ℂ from (v s).2)) = _ at hpos
      rw [mfderiv_openSubset_val U (g s).1] at hpos
      exact hpos
  rw [(paper_definition_8_1_part_4_general_surface_curve E μ hμ uY smoothY regularY).2
      vY hvY_base hvY_closed hvY_ne hliftY,
    (paper_definition_8_1_part_4_general_surface_curve (OpenSubsetSpinFiber U E)
      (openSubsetSpinSquare U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)
      u smooth regular).2 v hv_base hv_closed hv_ne ⟨g, hg_base, hg_closed, hg_pos⟩]
  congr 2

/-- **Lemma 8.2(4) (Curve-Level, EVERY Riemann Surface `Y`)**: smoothly isomorphic spin structures
on ANY Riemann surface `Y` have identical `surfaceCurveSpinValue` on every regular `C¹` closed curve. -/
theorem paper_lemma_8_2_part_4_general_surface_curve
    (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (hiso : SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    surfaceCurveSpinValue E₁ μ₁ hμ₁ u smooth regular =
      surfaceCurveSpinValue E₂ μ₂ hμ₂ u smooth regular := by
  obtain ⟨G, hGlin, hGμ, -, -⟩ := hiso
  obtain ⟨v, hv_base, hv_closed, hv_ne, g₁, hg₁_base, hg₁_closed, hg₁_pos⟩ :=
    surfaceCurve_exists_closed_spin_lift E₁ μ₁ hμ₁ u smooth regular
  let g₂ : C(unitInterval, Bundle.TotalSpace ℂ E₂) :=
    ⟨fun s => G (g₁ s), G.continuous.comp g₁.continuous⟩
  have hg₂_base : ∀ s, (g₂ s).1 = u (s.1 : OrientationCircle) := by
    intro s
    obtain ⟨f, hf⟩ := hGlin (g₁ s).1
    have h1 : G (g₁ s) = ⟨(g₁ s).1, f (g₁ s).2⟩ := hf (g₁ s).2
    exact (congrArg Bundle.TotalSpace.proj h1).trans (hg₁_base s)
  have hlift₂ : HasSurfaceClosedSpinLift E₂ μ₂ u v :=
    ⟨g₂, hg₂_base, congrArg G hg₁_closed, fun s => by
      obtain ⟨r, hr, hpos⟩ := hg₁_pos s
      refine ⟨r, hr, ?_⟩
      change (show ℂ →L[ℂ] ℂ from (μ₂ (G (g₁ s))).2) (show ℂ from (v s).2) = (r : ℂ)
      rw [hGμ (g₁ s)]
      exact hpos⟩
  rw [(paper_definition_8_1_part_4_general_surface_curve E₁ μ₁ hμ₁ u smooth regular).2
      v hv_base hv_closed hv_ne ⟨g₁, hg₁_base, hg₁_closed, hg₁_pos⟩,
    (paper_definition_8_1_part_4_general_surface_curve E₂ μ₂ hμ₂ u smooth regular).2
      v hv_base hv_closed hv_ne hlift₂]

/-- **Lemma 8.2(5) (Curve-Level, EVERY Biholomorphism `F₀ : Y₁ ≃ₘ^ω Y` Between ANY Two Riemann
Surfaces)**: `surfaceCurveSpinValue (F₀^* E) u = surfaceCurveSpinValue E (F₀ ∘ u)`. -/
theorem paper_lemma_8_2_part_5_general_surface_curve {Y₁ : Type*}
    [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (F₀ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y₁))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    let v_curve : C(OrientationCircle, Y) := (⟨F₀, F₀.continuous⟩ : C(Y₁, Y)).comp u
    ∃ (smooth' : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => v_curve (t : OrientationCircle)))
      (regular' : ∀ t : ℝ, surfaceCurveVelocity v_curve t ≠ 0),
      surfaceCurveSpinValue (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ' u smooth regular =
      surfaceCurveSpinValue E μ hμ v_curve smooth' regular' := by
  intro hμ' v_curve
  have hF_real : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 F₀ := by
    intro y
    obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (F₀.contMDiff y)
    exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have smooth' : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => v_curve (t : OrientationCircle)) :=
    hF_real.comp smooth
  have hvel (t : ℝ) : surfaceCurveVelocity v_curve t =
      (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (t : OrientationCircle)) (surfaceCurveVelocity u t)) := by
    let y := u (t : OrientationCircle)
    let z := F₀ y
    let f : ℝ → ℂ := fun r => chartAt ℂ y (u (r : OrientationCircle))
    let g : ℂ → ℂ := chartAt ℂ z ∘ F₀ ∘ (chartAt ℂ y).symm
    have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
    have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
      (hf_cd.differentiableAt (by simp)).hasDerivAt
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F₀ y := F₀.contMDiff.mdifferentiable (by simp) y
    let L_F : ℂ →L[ℂ] ℂ :=
      (tangentSpaceCastModel 𝓘(ℂ) z).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ y).comp (tangentSpaceCastModel 𝓘(ℂ) y).symm.toContinuousLinearMap)
    have hg_fd : HasFDerivAt g L_F (f t) := by
      have h1 : HasFDerivWithinAt g L_F univ (f t) := by
        simpa only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
          g, f, z, y, L_F] using hmd.hasMFDerivAt.2
      exact hasFDerivWithinAt_univ.mp h1
    have hcomp_d : HasDerivAt (g ∘ f)
        (L_F (surfaceCurveVelocity u t)) t := by
      simpa [ContinuousLinearMap.comp_apply] using
        ((hg_fd.restrictScalars ℝ).comp t hf.hasFDerivAt).hasDerivAt
    have hev : (fun r : ℝ => chartAt ℂ z (v_curve (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
      have hsrc : ∀ᶠ r : ℝ in 𝓝 t, u (r : OrientationCircle) ∈ (chartAt ℂ y).source :=
        smooth.continuous.continuousAt ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
      filter_upwards [hsrc] with r hr
      change chartAt ℂ z (F₀ (u (r : OrientationCircle))) =
        chartAt ℂ z (F₀ ((chartAt ℂ y).symm (chartAt ℂ y (u (r : OrientationCircle)))))
      rw [(chartAt ℂ y).left_inv hr]
    exact (hcomp_d.congr_of_eventuallyEq hev).deriv
  have hmf_inj (y : Y₁) : Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ y) := by
    intro a b hab
    have hinv := biholomorphic_mfderiv_left_inverse F₀ y
    have h1 := congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm (F₀ y)) hab
    have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm (F₀ y) (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ y a) = a :=
      congrArg (fun f : ℂ →L[ℂ] ℂ => f a) hinv
    have h3 : mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀.symm (F₀ y) (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ y b) = b :=
      congrArg (fun f : ℂ →L[ℂ] ℂ => f b) hinv
    rwa [h2, h3] at h1
  have regular' : ∀ t : ℝ, surfaceCurveVelocity v_curve t ≠ 0 := by
    intro t h0
    rw [hvel t] at h0
    exact regular t (hmf_inj (u (t : OrientationCircle)) (h0.trans (map_zero _).symm))
  refine ⟨smooth', regular', ?_⟩
  obtain ⟨v, hv_base, hv_closed, hv_ne, g, hg_base, hg_closed, hg_pos⟩ :=
    surfaceCurve_exists_closed_spin_lift (BiholomorphicSpinPullbackFiber F₀ E)
      (surfaceSpinPullbackTotal F₀ E μ) hμ' u smooth regular
  let v' : C(unitInterval, TangentBundle 𝓘(ℂ) Y) :=
    ⟨fun s => tangentMap 𝓘(ℂ) 𝓘(ℂ) F₀ (v s),
      (F₀.contMDiff.contMDiff_tangentMap (by simp : ω + 1 ≤ ω)).continuous.comp v.continuous⟩
  let g' : C(unitInterval, Bundle.TotalSpace ℂ E) :=
    ⟨fun s => ⟨F₀ (g s).1, (g s).2⟩,
      (Pullback.continuous_lift ℂ E (⟨F₀, F₀.continuous⟩ : C(Y₁, Y))).comp g.continuous⟩
  have hv'_base : ∀ s, (v' s).1 = v_curve (s.1 : OrientationCircle) := fun s =>
    congrArg F₀ (hv_base s)
  have hv'_closed : v' 1 = v' 0 := congrArg (tangentMap 𝓘(ℂ) 𝓘(ℂ) F₀) hv_closed
  have hv'_ne : ∀ s, (show ℂ from (v' s).2) ≠ 0 := fun s h0 =>
    hv_ne s (hmf_inj (v s).1 (h0.trans (map_zero _).symm))
  have hlift' : HasSurfaceClosedSpinLift E μ v_curve v' := by
    refine ⟨g', fun s => congrArg F₀ (hg_base s), ?_, fun s => ?_⟩
    · exact congrArg (fun p : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber F₀ E) =>
        (⟨F₀ p.1, p.2⟩ : Bundle.TotalSpace ℂ E)) hg_closed
    · obtain ⟨r, hr, hpos⟩ := hg_pos s
      refine ⟨r, hr, ?_⟩
      have hvs : (v s).1 = (g s).1 := (hv_base s).trans (hg_base s).symm
      change (show ℂ →L[ℂ] ℂ from (μ ⟨F₀ (g s).1, (g s).2⟩).2)
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (g s).1 (show ℂ from (v s).2)) = (r : ℂ) at hpos
      change (show ℂ →L[ℂ] ℂ from (μ ⟨F₀ (g s).1, (g s).2⟩).2)
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (v s).1 (show ℂ from (v s).2)) = (r : ℂ)
      rw [hvs]
      exact hpos
  rw [(paper_definition_8_1_part_4_general_surface_curve (BiholomorphicSpinPullbackFiber F₀ E)
      (surfaceSpinPullbackTotal F₀ E μ) hμ' u smooth regular).2
      v hv_base hv_closed hv_ne ⟨g, hg_base, hg_closed, hg_pos⟩,
    (paper_definition_8_1_part_4_general_surface_curve E μ hμ v_curve smooth' regular').2
      v' hv'_base hv'_closed hv'_ne hlift']
  have hratio : surfaceCurveTangentRatio v_curve smooth' regular' v' hv'_base hv'_ne =
      surfaceCurveTangentRatio u smooth regular v hv_base hv_ne := by
    ext s
    unfold surfaceCurveTangentRatio
    dsimp only [ContinuousMap.coe_mk]
    let one_s : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle)) := (1 : ℂ)
    set c : ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle)) one_s
    have h1 : surfaceCurveVelocity v_curve s.1 = surfaceCurveVelocity u s.1 * c := by
      rw [hvel s.1]
      have hsm := (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle))).map_smul (surfaceCurveVelocity u s.1) one_s
      have hw : surfaceCurveVelocity u s.1 • one_s =
          (surfaceCurveVelocity u s.1 : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle))) := by
        change surfaceCurveVelocity u s.1 * (1 : ℂ) = surfaceCurveVelocity u s.1; ring
      have hsm' : (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle)))
            (surfaceCurveVelocity u s.1 : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle))) =
          surfaceCurveVelocity u s.1 • mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle)) one_s := by
        simpa only [hw] using hsm
      exact hsm'
    have h2 : (show ℂ from (v' s).2) = (show ℂ from (v s).2) * c := by
      change (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (v s).1 (v s).2) = _
      rw [hv_base s]
      have hsm := (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle))).map_smul (show ℂ from (v s).2) one_s
      have hw : (show ℂ from (v s).2) • one_s =
          ((show ℂ from (v s).2) : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle))) := by
        change (show ℂ from (v s).2) * (1 : ℂ) = (show ℂ from (v s).2); ring
      have hsm' : (mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle)))
            ((show ℂ from (v s).2) : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle))) =
          (show ℂ from (v s).2) • mfderiv 𝓘(ℂ) 𝓘(ℂ) F₀ (u (s.1 : OrientationCircle)) one_s := by
        simpa only [hw] using hsm
      exact hsm'
    have hne1 : c ≠ 0 := by
      intro h0
      have h10 : one_s = (0 : TangentSpace 𝓘(ℂ) (u (s.1 : OrientationCircle))) :=
        hmf_inj _ (h0.trans (map_zero _).symm)
      exact one_ne_zero (α := ℂ) h10
    set z : ℂ := (v s).2
    set z' : ℂ := (v' s).2
    change (surfaceCurveVelocity v_curve s.1 / z') / (‖surfaceCurveVelocity v_curve s.1 / z'‖ : ℂ) =
      (surfaceCurveVelocity u s.1 / z) / (‖surfaceCurveVelocity u s.1 / z‖ : ℂ)
    rw [h1, show z' = z * c from h2, mul_div_mul_right _ _ hne1]
  congr 2
  have h1 : ∀ (a b : C(unitInterval, Circle)) (ha : a 1 = a 0) (hb : b 1 = b 0),
      a = b → circleLoopWinding a ha = circleLoopWinding b hb := by
    rintro a _ ha hb rfl; rfl
  exact h1 _ _ _ _ hratio.symm

end GeneralSurfaceCurveSpin

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.doubleCoverMonodromyH1
#print axioms TwoAxisHelicoid.Paper.doubleCoverMonodromyH1_loop
#print axioms TwoAxisHelicoid.Paper.doubleCoverMonodromyH1_natural
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_general_surface_curve
#print axioms TwoAxisHelicoid.Paper.surfaceCurveSpinValue_eq_velocity_root_monodromy
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_general_surface_curve
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_4_general_surface_curve
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_general_surface_curve
