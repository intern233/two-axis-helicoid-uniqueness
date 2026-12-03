import TwoAxisHelicoid.TwoAxisSlabExteriorRegularity
import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
import TwoAxisHelicoid.TwoAxisRegularClosureAndSlab
import TwoAxisHelicoid.TwoAxisSingularConicalWedge
import TwoAxisHelicoid.TwoAxisQuadraticDecayDichotomy
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for slab-exterior regularity, flat-plane trapping &
one-sided closedness, leaf-closure saturation, singular conical regularity wedges, and the
quadratic curvature-decay / nonzero blowdown singularity dichotomy. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedHorizontalTwoPlanesExteriorRegular : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (_cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V),
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e3 c₁ → IsFlatBlowdownPlane A e3 c₂ →
        ∀ p : E3,
          let ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
          M_slab * max |p 2 - c₁| |p 2 - c₂| < ρ →
          p ∉ S ∧
          ∃ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
            dist (a n • coordinateToEuclidean (s.position q)) p < δ →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ 30 / ρ

private def expectedHorizontalSlabCylinderBound : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (_cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V),
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e3 c₁ → IsFlatBlowdownPlane A e3 c₂ →
        ∀ p ∈ S, c₁ ≤ p 2 → p 2 ≤ c₂ →
          Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≤ M_slab * (c₂ - c₁)

private def expectedOriginInSingularSet : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (_ha_pos : ∀ n, 0 < a n) (_shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B),
    (0 : E3) ∈ S

private def expectedClosedRegularSlabMinMaxPlanes : Prop :=
  ∀ {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (_hF_ne : F.Nonempty) (_hF_sub : F ⊆ L \ S) (_hF_closed : IsClosed F)
    (_hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (_hn₀ : ‖n₀‖ = 1) {c₁ c₂ : ℝ}
    (_hF_slab : ∀ y ∈ F, c₁ ≤ ⟪y, n₀⟫ ∧ ⟪y, n₀⟫ ≤ c₂),
    ∃ h₁ h₂ : ℝ, c₁ ≤ h₁ ∧ h₁ ≤ h₂ ∧ h₂ ≤ c₂ ∧
      IsFlatBlowdownPlane A n₀ h₁ ∧ {y : E3 | ⟪y, n₀⟫ = h₁} ⊆ F ∧
      IsFlatBlowdownPlane A n₀ h₂ ∧ {y : E3 | ⟪y, n₀⟫ = h₂} ⊆ F

private def expectedRegularClosureLeafSaturated : Prop :=
  ∀ {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {E : Set E3} (_hE_sub : E ⊆ L \ S) (_hE_sat : ∀ x ∈ E, A.leaf x ⊆ E)
    {y : E3} (_hy_cl : y ∈ closure E) (_hy_reg : y ∈ L \ S),
    A.leaf y ⊆ closure E

private def expectedLeafClosureHalfspaceContainsFlatPlane : Prop :=
  ∀ {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (_hx : x ∈ L \ S) (_hdisj : Disjoint (closure (A.leaf x)) S)
    {n₀ : E3} (_hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (_hhalf : ∀ y ∈ A.leaf x, c₀ ≤ ⟪y, n₀⟫),
    ∃ h₀ : ℝ, c₀ ≤ h₀ ∧ IsFlatBlowdownPlane A n₀ h₀ ∧ {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ closure (A.leaf x)

private def expectedSingularConicalWedge : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ : E3} (_hx₀_S : x₀ ∈ S) (_hx₀_ne : x₀ ≠ 0),
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3)
      (α_cone C_cone : ℝ),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧ 0 < α_cone ∧ 0 < C_cone ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ ∧ ‖fderiv ℝ u_ext w‖ ≤ 1 / 100) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        let y_z : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
        (∀ y ∈ ball y_z (α_cone * ‖z‖), y ∉ S) ∧
        (∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
          a n • coordinateToEuclidean (s.position q) ∈ ball y_z (α_cone * ‖z‖) →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ C_cone / ‖z‖))

private def expectedSingularAvoidsConicalWedge : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ : E3} (_hx₀_S : x₀ ∈ S) (_hx₀_ne : x₀ ≠ 0),
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3) (α_cone : ℝ),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧ 0 < α_cone ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ∀ t : ℝ, |t| < α_cone * ‖z‖ →
        x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z + t]) ∉ S)

private def expectedQuadraticDecayDichotomy : Prop :=
  ∀ s : PaperSurface,
    (∃ C > 0, ∃ R₀ > 0, ∀ q : s.carrier,
      R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
        ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C) ∨
    (∃ (a : ℕ → ℝ) (S L : Set E3) (l : Ultrafilter ℕ),
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a n • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s a l S L) ∧
      (∃ x₀ ∈ S, ‖x₀‖ = 1))

private def expectedQuadraticDecayImpliesOrigin : Prop :=
  ∀ (s : PaperSurface) {C R₀ : ℝ} (_hC : 0 < C)
    (_hquad : ∀ q : s.carrier, R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C)
    {a : ℕ → ℝ} (_hpos : ∀ n, 0 < a n) (_hshrink : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (_hblowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        K < surfaceCurvatureScale (fun w => a n • s.position w) q),
    S ⊆ {(0 : E3)}

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.horizontal_two_planes_exterior_regular, ``expectedHorizontalTwoPlanesExteriorRegular),
      (`TwoAxisHelicoid.Paper.horizontal_slab_singular_cylinder_bound, ``expectedHorizontalSlabCylinderBound),
      (`TwoAxisHelicoid.Paper.origin_in_blowdown_singular_set, ``expectedOriginInSingularSet),
      (`TwoAxisHelicoid.Paper.closed_regular_subset_slab_contains_min_max_planes, ``expectedClosedRegularSlabMinMaxPlanes),
      (`TwoAxisHelicoid.Paper.regular_closure_leaf_saturated, ``expectedRegularClosureLeafSaturated),
      (`TwoAxisHelicoid.Paper.leaf_closure_halfspace_contains_flat_plane, ``expectedLeafClosureHalfspaceContainsFlatPlane),
      (`TwoAxisHelicoid.Paper.paper_singular_blowdown_conical_wedge, ``expectedSingularConicalWedge),
      (`TwoAxisHelicoid.Paper.singular_set_avoids_conical_wedge, ``expectedSingularAvoidsConicalWedge),
      (`TwoAxisHelicoid.Paper.paper_quadratic_decay_or_nonzero_blowdown_singularity, ``expectedQuadraticDecayDichotomy),
      (`TwoAxisHelicoid.Paper.quadratic_decay_implies_blowdown_S_subset_origin, ``expectedQuadraticDecayImpliesOrigin)] do
    let some info := env.find? proof | throwError "TRACK_A2_SLAB_CONICAL_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_SLAB_CONICAL_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_SLAB_CONICAL_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_SLAB_CONICAL_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_SLAB_CONICAL_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_SLAB_CONICAL_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_SLAB_CONICAL_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_SLAB_CONICAL_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_SLAB_CONICAL_TYPES_CHECKED"
