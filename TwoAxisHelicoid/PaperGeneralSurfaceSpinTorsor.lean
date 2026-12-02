import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding

/-!
# General `H¹(Y; ℤ/2)` Spin-Torsor Difference on EVERY Riemann Surface

For any two smooth spin structures `(E₁, μ₁)` and `(E₂, μ₂)` on ANY Riemann surface `Y : Type`
(arbitrary genus, compact or noncompact, any open subset), we construct the complex line bundle
`Hom(E₁, E₂)` (`spinHomVectorBundleCore E₁ E₂`), its canonical fiberwise quadratic isomorphism
pairing `Q = spinHomQuadratic E₁ E₂ μ₁ μ₂`, the 2-sheeted covering space of fiberwise spin
isomorphisms `Q = 1`, and its `H¹(Y; ℤ/2)` monodromy class
`surfaceSpinDifferenceH1 E₁ E₂ μ₁ μ₂ hμ₁ hμ₂ : geometricSingularH1 Y ⟶ spinCoefficient`.

We then prove unconditionally (`surfaceCurveSpinValue_add_difference`) that for EVERY regular `C¹`
closed curve `u : C(OrientationCircle, Y)` on EVERY Riemann surface `Y`,
`surfaceCurveSpinValue E₂ μ₂ hμ₂ u = surfaceCurveSpinValue E₁ μ₁ hμ₁ u + δ(E₁, E₂)([u])`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology Convexity
open scoped Topology ContDiff Manifold Bundle BigOperators

section GeneralSurfaceSpinTorsor

private theorem triv_coordChangeL_comp {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E]
    (e₁ e₂ e₃ : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e₁.IsLinear ℂ] [e₂.IsLinear ℂ] [e₃.IsLinear ℂ]
    {b : B} (h₁ : b ∈ e₁.baseSet) (h₂ : b ∈ e₂.baseSet) (h₃ : b ∈ e₃.baseSet) (v : F) :
    e₂.coordChangeL ℂ e₃ b (e₁.coordChangeL ℂ e₂ b v) = e₁.coordChangeL ℂ e₃ b v := by
  rw [e₁.coordChangeL_apply e₂ ⟨h₁, h₂⟩, e₂.coordChangeL_apply e₃ ⟨h₂, h₃⟩,
    e₂.symm_apply_apply_mk h₂ (e₁.symm b v), e₁.coordChangeL_apply e₃ ⟨h₁, h₃⟩]

private theorem triv_coordChangeL_self {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E]
    (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear ℂ] {b : B} (h : b ∈ e.baseSet) (v : F) :
    e.coordChangeL ℂ e b v = v := by
  rw [e.coordChangeL_apply e ⟨h, h⟩, e.apply_mk_symm h]

private theorem triv_coordChangeL_one_mul_symm {B : Type*} [TopologicalSpace B]
    {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    (e₁ e₂ : Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B))
    [e₁.IsLinear ℂ] [e₂.IsLinear ℂ] {b : B} (h₁ : b ∈ e₁.baseSet) (h₂ : b ∈ e₂.baseSet) :
    e₁.coordChangeL ℂ e₂ b 1 * e₂.coordChangeL ℂ e₁ b 1 = 1 := by
  have hcomp := triv_coordChangeL_comp e₁ e₂ e₁ h₁ h₂ h₁ (1 : ℂ)
  rw [triv_coordChangeL_self e₁ h₁] at hcomp
  have hmul : e₂.coordChangeL ℂ e₁ b (e₁.coordChangeL ℂ e₂ b 1) =
      e₁.coordChangeL ℂ e₂ b 1 * e₂.coordChangeL ℂ e₁ b 1 := by
    simpa [smul_eq_mul] using (e₂.coordChangeL ℂ e₁ b).map_smul (e₁.coordChangeL ℂ e₂ b 1) (1 : ℂ)
  rw [hmul] at hcomp
  exact hcomp

private theorem triv_coordChangeL_one_continuousOn {B : Type*} [TopologicalSpace B]
    {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    (e₁ e₂ : Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B))
    [e₁.IsLinear ℂ] [e₂.IsLinear ℂ] :
    ContinuousOn (fun b => e₁.coordChangeL ℂ e₂ b 1) (e₁.baseSet ∩ e₂.baseSet) := by
  have h1 : ContinuousOn (fun b : B => (⟨b, e₁.symm b 1⟩ : Bundle.TotalSpace ℂ E)) e₁.baseSet :=
    e₁.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := (1 : ℂ))))
      (fun b hb => ⟨hb, mem_univ (1 : ℂ)⟩)
  have h2 : ContinuousOn (fun b : B => (e₂ ⟨b, e₁.symm b 1⟩).2) (e₁.baseSet ∩ e₂.baseSet) :=
    continuous_snd.comp_continuousOn
      (e₂.continuousOn.comp (h1.mono inter_subset_left) (fun b hb => by
        rw [e₂.mem_source]; exact hb.2))
  exact h2.congr fun b hb => e₁.coordChangeL_apply e₂ hb 1

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Local quadratic scalar coefficient of `(E, μ)` in the trivializations at `q`. -/
private def spinLocalCoeff (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (q y : Y) : ℂ :=
  (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
    (μ ⟨y, (trivializationAt ℂ E q).symm y 1⟩)).2 1

private theorem spinLocalCoeff_ne_zero (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) (q y : Y)
    (he : y ∈ (trivializationAt ℂ E q).baseSet)
    (hk : y ∈ (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q).baseSet) :
    spinLocalCoeff E μ q y ≠ 0 := by
  let e := trivializationAt ℂ E q
  let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
  intro h0
  obtain ⟨w, hw⟩ := hμ.2.2.1 ⟨y, k.symm y (ContinuousLinearMap.id ℂ ℂ)⟩
  have hwb : w.1 = y := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
  cases w with
  | mk b v =>
    dsimp only at hwb; subst b
    have hv : v = (e ⟨y, v⟩).2 • e.symm y 1 := by
      calc v = e.symm y (e ⟨y, v⟩).2 := (e.symm_apply_apply_mk he v).symm
        _ = (e ⟨y, v⟩).2 • e.symm y 1 := by
          simpa [e.symmL_apply he] using (e.symmL ℂ y).map_smul (e ⟨y, v⟩).2 (1 : ℂ)
    have hμv : (show ℂ →L[ℂ] ℂ from (μ ⟨y, v⟩).2) =
        (e ⟨y, v⟩).2 ^ 2 • (show ℂ →L[ℂ] ℂ from (μ ⟨y, e.symm y 1⟩).2) := by
      conv_lhs => rw [hv]
      exact hμ.2.1 y (e ⟨y, v⟩).2 (e.symm y 1)
    have hkv : (k (μ ⟨y, v⟩)).2 = (e ⟨y, v⟩).2 ^ 2 • (k (μ ⟨y, e.symm y 1⟩)).2 := by
      have hb1 : (μ ⟨y, v⟩).1 = y := hμ.1 _
      have hb2 : (μ ⟨y, e.symm y 1⟩).1 = y := hμ.1 _
      cases hm1 : μ ⟨y, v⟩ with
      | mk b₁ η₁ =>
        cases hm2 : μ ⟨y, e.symm y 1⟩ with
        | mk b₂ η₂ =>
          rw [hm1] at hb1 hμv; rw [hm2] at hb2 hμv
          dsimp only at hb1 hb2 hμv; subst b₁ b₂
          have hη : η₁ = (e ⟨y, v⟩).2 ^ 2 • η₂ := hμv
          rw [hη]
          exact (k.linear ℂ hk).map_smul _ _
    have hkv1 : (k (μ ⟨y, v⟩)).2 1 = 1 := by
      rw [hw]
      change (k ⟨y, k.symm y (ContinuousLinearMap.id ℂ ℂ)⟩).2 1 = 1
      rw [k.apply_mk_symm hk]
      simp
    rw [hkv] at hkv1
    change (e ⟨y, v⟩).2 ^ 2 * spinLocalCoeff E μ q y = 1 at hkv1
    rw [h0, mul_zero] at hkv1
    exact zero_ne_one hkv1

private theorem spinLocalCoeff_continuousOn (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) (q : Y) :
    ContinuousOn (spinLocalCoeff E μ q)
      ((trivializationAt ℂ E q).baseSet ∩
        (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q).baseSet) := by
  let e := trivializationAt ℂ E q
  let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
  have h1 : ContinuousOn (fun y : Y => (⟨y, e.symm y 1⟩ : Bundle.TotalSpace ℂ E)) e.baseSet :=
    e.continuousOn_symm.comp
      (continuousOn_id.prodMk (continuousOn_const (c := (1 : ℂ))))
      (fun y hy => ⟨hy, mem_univ (1 : ℂ)⟩)
  have h2 : ContinuousOn (fun y : Y => μ ⟨y, e.symm y 1⟩) (e.baseSet ∩ k.baseSet) :=
    hμ.2.2.2.continuous.comp_continuousOn (h1.mono inter_subset_left)
  have h3 : ContinuousOn (fun y : Y => (k (μ ⟨y, e.symm y 1⟩)).2) (e.baseSet ∩ k.baseSet) :=
    continuous_snd.comp_continuousOn
      (k.continuousOn.comp h2 (fun y hy => by
        rw [k.mem_source, hμ.1]; exact hy.2))
  exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous).comp_continuousOn h3

/-- `FiberBundleCore` of `Hom(E₁, E₂)` built directly from the local trivializations of `E₁, E₂`. -/
def spinHomBundleCore (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] :
    FiberBundleCore Y Y ℂ where
  baseSet i := (trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₂ i).baseSet
  isOpen_baseSet i :=
    (trivializationAt ℂ E₁ i).open_baseSet.inter (trivializationAt ℂ E₂ i).open_baseSet
  indexAt y := y
  mem_baseSet_at y := ⟨mem_baseSet_trivializationAt ℂ E₁ y, mem_baseSet_trivializationAt ℂ E₂ y⟩
  coordChange i j y lam :=
    ((trivializationAt ℂ E₂ i).coordChangeL ℂ (trivializationAt ℂ E₂ j) y 1) *
    ((trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) y 1)⁻¹ * lam
  coordChange_self i y hy lam := by
    have h1 := triv_coordChangeL_self (trivializationAt ℂ E₁ i) hy.1 (1 : ℂ)
    have h2 := triv_coordChangeL_self (trivializationAt ℂ E₂ i) hy.2 (1 : ℂ)
    simp [h1, h2]
  continuousOn_coordChange i j := by
    have h1 := (triv_coordChangeL_one_continuousOn (trivializationAt ℂ E₁ i)
      (trivializationAt ℂ E₁ j)).mono
      (show ((trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₂ i).baseSet) ∩
            ((trivializationAt ℂ E₁ j).baseSet ∩ (trivializationAt ℂ E₂ j).baseSet) ⊆
          (trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₁ j).baseSet from
        fun _ h => ⟨h.1.1, h.2.1⟩)
    have h2 := (triv_coordChangeL_one_continuousOn (trivializationAt ℂ E₂ i)
      (trivializationAt ℂ E₂ j)).mono
      (show ((trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₂ i).baseSet) ∩
            ((trivializationAt ℂ E₁ j).baseSet ∩ (trivializationAt ℂ E₂ j).baseSet) ⊆
          (trivializationAt ℂ E₂ i).baseSet ∩ (trivializationAt ℂ E₂ j).baseSet from
        fun _ h => ⟨h.1.2, h.2.2⟩)
    have h1' : ContinuousOn (fun p : Y × ℂ =>
        (trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) p.1 1)
        ((((trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₂ i).baseSet) ∩
         ((trivializationAt ℂ E₁ j).baseSet ∩ (trivializationAt ℂ E₂ j).baseSet)) ×ˢ univ) :=
      h1.comp continuous_fst.continuousOn (fun _ h => h.1)
    have h2' : ContinuousOn (fun p : Y × ℂ =>
        (trivializationAt ℂ E₂ i).coordChangeL ℂ (trivializationAt ℂ E₂ j) p.1 1)
        ((((trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₂ i).baseSet) ∩
         ((trivializationAt ℂ E₁ j).baseSet ∩ (trivializationAt ℂ E₂ j).baseSet)) ×ˢ univ) :=
      h2.comp continuous_fst.continuousOn (fun _ h => h.1)
    have h1ne : ∀ p ∈ (((trivializationAt ℂ E₁ i).baseSet ∩ (trivializationAt ℂ E₂ i).baseSet) ∩
         ((trivializationAt ℂ E₁ j).baseSet ∩ (trivializationAt ℂ E₂ j).baseSet)) ×ˢ (univ : Set ℂ),
        (trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) p.1 1 ≠ 0 := by
      intro p hp h0
      have hback := triv_coordChangeL_comp (trivializationAt ℂ E₁ i) (trivializationAt ℂ E₁ j)
        (trivializationAt ℂ E₁ i) hp.1.1.1 hp.1.2.1 hp.1.1.1 (1 : ℂ)
      rw [h0, map_zero, triv_coordChangeL_self (trivializationAt ℂ E₁ i) hp.1.1.1] at hback
      exact one_ne_zero hback.symm
    exact (h2'.mul (h1'.inv₀ h1ne)).mul continuous_snd.continuousOn
  coordChange_comp i j k y hy lam := by
    have h1 := triv_coordChangeL_comp (trivializationAt ℂ E₁ i) (trivializationAt ℂ E₁ j)
      (trivializationAt ℂ E₁ k) hy.1.1.1 hy.1.2.1 hy.2.1 (1 : ℂ)
    have h2 := triv_coordChangeL_comp (trivializationAt ℂ E₂ i) (trivializationAt ℂ E₂ j)
      (trivializationAt ℂ E₂ k) hy.1.1.2 hy.1.2.2 hy.2.2 (1 : ℂ)
    have hmul1 (a b : Y) (z : ℂ) :
        (trivializationAt ℂ E₁ a).coordChangeL ℂ (trivializationAt ℂ E₁ b) y z =
          z * (trivializationAt ℂ E₁ a).coordChangeL ℂ (trivializationAt ℂ E₁ b) y 1 := by
      simpa [smul_eq_mul] using ((trivializationAt ℂ E₁ a).coordChangeL ℂ
        (trivializationAt ℂ E₁ b) y).map_smul z (1 : ℂ)
    have hmul2 (a b : Y) (z : ℂ) :
        (trivializationAt ℂ E₂ a).coordChangeL ℂ (trivializationAt ℂ E₂ b) y z =
          z * (trivializationAt ℂ E₂ a).coordChangeL ℂ (trivializationAt ℂ E₂ b) y 1 := by
      simpa [smul_eq_mul] using ((trivializationAt ℂ E₂ a).coordChangeL ℂ
        (trivializationAt ℂ E₂ b) y).map_smul z (1 : ℂ)
    rw [hmul1 j k] at h1
    rw [hmul2 j k] at h2
    rw [← h1, ← h2, mul_inv]
    ring

/-- The canonical `ℂ`-vector-bundle structure on `spinHomBundleCore`. -/
def spinHomVectorBundleCore (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] :
    VectorBundleCore ℂ Y ℂ Y where
  baseSet := (spinHomBundleCore E₁ E₂).baseSet
  isOpen_baseSet := (spinHomBundleCore E₁ E₂).isOpen_baseSet
  indexAt := (spinHomBundleCore E₁ E₂).indexAt
  mem_baseSet_at := (spinHomBundleCore E₁ E₂).mem_baseSet_at
  coordChange i j y :=
    (((trivializationAt ℂ E₂ i).coordChangeL ℂ (trivializationAt ℂ E₂ j) y 1) *
      ((trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) y 1)⁻¹) •
      ContinuousLinearMap.id ℂ ℂ
  coordChange_self i y hy v := (spinHomBundleCore E₁ E₂).coordChange_self i y hy v
  continuousOn_coordChange i j := by
    have hc := (spinHomBundleCore E₁ E₂).continuousOn_coordChange i j
    have h1 : ContinuousOn (fun y : Y =>
        ((trivializationAt ℂ E₂ i).coordChangeL ℂ (trivializationAt ℂ E₂ j) y 1) *
        ((trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) y 1)⁻¹)
        ((spinHomBundleCore E₁ E₂).baseSet i ∩ (spinHomBundleCore E₁ E₂).baseSet j) := by
      have hcomp := hc.comp (continuousOn_id.prodMk (continuousOn_const (c := (1 : ℂ))))
        (fun y hy => ⟨hy, mem_univ (1 : ℂ)⟩)
      exact hcomp.congr fun y _ => by
        change _ = ((trivializationAt ℂ E₂ i).coordChangeL ℂ (trivializationAt ℂ E₂ j) y 1) *
          ((trivializationAt ℂ E₁ i).coordChangeL ℂ (trivializationAt ℂ E₁ j) y 1)⁻¹ * 1
        exact (mul_one _).symm
    exact h1.smul continuousOn_const
  coordChange_comp i j k y hy v := (spinHomBundleCore E₁ E₂).coordChange_comp i j k y hy v

/-- Explicit projection from a fiber element of `spinHomVectorBundleCore E₁ E₂` to `ℂ`. -/
private def spinHomVal {E₁ E₂ : Y → Type*}
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    {b : Y} (v : (spinHomVectorBundleCore E₁ E₂).Fiber b) : ℂ := v

/-- Quadratic pairing `Q(y, λ) = (q₂(y) / q₁(y)) * λ²` on `Hom(E₁, E₂)`, whose root cover
`Q = 1` is the 2-sheeted covering of fiberwise spin isomorphisms `E₁ ≃ E₂`. -/
def spinHomQuadratic (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (p : Bundle.TotalSpace ℂ (spinHomVectorBundleCore E₁ E₂).Fiber) : ℂ :=
  (spinLocalCoeff E₂ μ₂ p.1 p.1 / spinLocalCoeff E₁ μ₁ p.1 p.1) * (spinHomVal p.2) ^ 2

private theorem spinLocalCoeff_single_change (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) (q y : Y)
    (hqe : y ∈ (trivializationAt ℂ E q).baseSet)
    (hk : y ∈ (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q).baseSet) :
    spinLocalCoeff E μ q y =
      ((trivializationAt ℂ E q).coordChangeL ℂ (trivializationAt ℂ E y) y 1) ^ 2 *
      spinLocalCoeff E μ y y *
      ((trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) y).coordChangeL ℂ
        (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q) y
        (ContinuousLinearMap.id ℂ ℂ)) 1 := by
  let kq := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
  let ky := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) y
  have hky : y ∈ ky.baseSet := mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) _ y
  let Lc := ky.coordChangeL ℂ kq y
  have hLc_eval (η : SurfaceCanonicalFiber y) :
      (kq ⟨y, η⟩).2 1 = (ky ⟨y, η⟩).2 1 * (Lc (ContinuousLinearMap.id ℂ ℂ)) 1 := by
    have hη : (ky ⟨y, η⟩).2 = (ky ⟨y, η⟩).2 1 • ContinuousLinearMap.id ℂ ℂ := by
      apply ContinuousLinearMap.ext; intro z
      have hsm := ((ky ⟨y, η⟩).2).map_smul z (1 : ℂ)
      change (ky ⟨y, η⟩).2 (z * 1) = z * (ky ⟨y, η⟩).2 1 at hsm
      rw [mul_one] at hsm
      change (ky ⟨y, η⟩).2 z = (ky ⟨y, η⟩).2 1 * z
      rw [hsm, mul_comm]
    have h1' : (kq ⟨y, η⟩).2 = Lc (ky ⟨y, η⟩).2 := by
      dsimp only [Lc]
      rw [ky.coordChangeL_apply kq ⟨hky, hk⟩, ky.symm_apply_apply_mk hky η]
    conv_lhs => rw [h1', hη, map_smul]
    rfl
  let eq := trivializationAt ℂ E q
  let ey := trivializationAt ℂ E y
  have hyy : y ∈ ey.baseSet := mem_baseSet_trivializationAt ℂ E y
  let c : ℂ := eq.coordChangeL ℂ ey y 1
  have hv : eq.symm y 1 = c • ey.symm y 1 := by
    have hc : (ey ⟨y, eq.symm y 1⟩).2 = c := (eq.coordChangeL_apply ey ⟨hqe, hyy⟩ 1).symm
    calc eq.symm y 1 = ey.symm y (ey ⟨y, eq.symm y 1⟩).2 := (ey.symm_apply_apply_mk hyy _).symm
      _ = ey.symm y c := by rw [hc]
      _ = c • ey.symm y 1 := by
        simpa [ey.symmL_apply hyy] using (ey.symmL ℂ y).map_smul c (1 : ℂ)
  have hμv : (show ℂ →L[ℂ] ℂ from (μ ⟨y, eq.symm y 1⟩).2) =
      c ^ 2 • (show ℂ →L[ℂ] ℂ from (μ ⟨y, ey.symm y 1⟩).2) := by
    conv_lhs => rw [hv]
    exact hμ.2.1 y c (ey.symm y 1)
  unfold spinLocalCoeff
  have hb1 : (μ ⟨y, eq.symm y 1⟩).1 = y := hμ.1 _
  have hb2 : (μ ⟨y, ey.symm y 1⟩).1 = y := hμ.1 _
  cases hm1 : μ ⟨y, eq.symm y 1⟩ with
  | mk b₁ η₁ =>
    cases hm2 : μ ⟨y, ey.symm y 1⟩ with
    | mk b₂ η₂ =>
      rw [hm1] at hb1 hμv; rw [hm2] at hb2 hμv
      dsimp only at hb1 hb2 hμv; subst b₁ b₂
      have hη : η₁ = c ^ 2 • η₂ := hμv
      change (kq ⟨y, η₁⟩).2 1 = c ^ 2 * (ky ⟨y, η₂⟩).2 1 * (Lc (ContinuousLinearMap.id ℂ ℂ)) 1
      rw [hLc_eval η₁, hη, (ky.linear ℂ hky).map_smul]
      change (c ^ 2 * (ky ⟨y, η₂⟩).2 1) * (Lc (ContinuousLinearMap.id ℂ ℂ)) 1 = _
      ring

private theorem spinLocalCoeff_ratio_change (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
    [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
    [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (q y : Y)
    (h1 : y ∈ (trivializationAt ℂ E₁ q).baseSet)
    (h2 : y ∈ (trivializationAt ℂ E₂ q).baseSet)
    (hk : y ∈ (trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q).baseSet) :
    spinLocalCoeff E₂ μ₂ q y / spinLocalCoeff E₁ μ₁ q y =
      (((trivializationAt ℂ E₂ q).coordChangeL ℂ (trivializationAt ℂ E₂ y) y 1) *
       ((trivializationAt ℂ E₁ q).coordChangeL ℂ (trivializationAt ℂ E₁ y) y 1)⁻¹) ^ 2 *
      (spinLocalCoeff E₂ μ₂ y y / spinLocalCoeff E₁ μ₁ y y) := by
  let kq := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
  let ky := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) y
  have hky : y ∈ ky.baseSet := mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) _ y
  let Lc := ky.coordChangeL ℂ kq y
  have hLc_ne : (Lc (ContinuousLinearMap.id ℂ ℂ)) 1 ≠ 0 := by
    intro h0
    have hz : Lc (ContinuousLinearMap.id ℂ ℂ) = 0 := by
      apply ContinuousLinearMap.ext; intro z
      have := (Lc (ContinuousLinearMap.id ℂ ℂ)).map_smul z (1 : ℂ)
      rw [h0] at this; simpa using this
    have hback := triv_coordChangeL_comp ky kq ky hky hk hky (ContinuousLinearMap.id ℂ ℂ)
    rw [show ky.coordChangeL ℂ kq y (ContinuousLinearMap.id ℂ ℂ) = Lc (ContinuousLinearMap.id ℂ ℂ) from rfl,
      hz, map_zero, triv_coordChangeL_self ky hky] at hback
    exact one_ne_zero (congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hback.symm)
  dsimp only [Lc, ky, kq] at hLc_ne
  rw [spinLocalCoeff_single_change E₂ μ₂ hμ₂ q y h2 hk,
    spinLocalCoeff_single_change E₁ μ₁ hμ₁ q y h1 hk]
  have hc1_ne : (trivializationAt ℂ E₁ q).coordChangeL ℂ (trivializationAt ℂ E₁ y) y 1 ≠ 0 := by
    intro h0
    have hback := triv_coordChangeL_comp (trivializationAt ℂ E₁ q) (trivializationAt ℂ E₁ y)
      (trivializationAt ℂ E₁ q) h1 (mem_baseSet_trivializationAt ℂ E₁ y) h1 (1 : ℂ)
    rw [h0, map_zero, triv_coordChangeL_self (trivializationAt ℂ E₁ q) h1] at hback
    exact one_ne_zero hback.symm
  have hq1_ne : spinLocalCoeff E₁ μ₁ y y ≠ 0 :=
    spinLocalCoeff_ne_zero E₁ μ₁ hμ₁ y y (mem_baseSet_trivializationAt ℂ E₁ y) hky
  field_simp [hLc_ne, hc1_ne, hq1_ne]

private theorem continuousAt_div_mul_sq {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {f g : B → ℂ} {proj : X → B} {h : X → ℂ} {x : X}
    (hf : ContinuousAt f (proj x)) (hg : ContinuousAt g (proj x))
    (hproj : ContinuousAt proj x) (hh : ContinuousAt h x) (hgx : g (proj x) ≠ 0) :
    ContinuousAt (fun p => (f (proj p) / g (proj p)) * h p ^ 2) x :=
  ((hf.comp hproj).div (hg.comp hproj) hgx).mul (hh.pow 2)

private theorem quad_ratio_cancel (a₁ b₁ a₂ b₂ R lam : ℂ) (hc1 : a₁ * b₁ = 1) (hc2 : a₂ * b₂ = 1) :
    R * lam ^ 2 = ((a₂ * a₁⁻¹) ^ 2 * R) * (b₂ * b₁⁻¹ * lam) ^ 2 := by
  have hprod : (a₂ * a₁⁻¹) * (b₂ * b₁⁻¹) = 1 := by
    calc (a₂ * a₁⁻¹) * (b₂ * b₁⁻¹) = (a₂ * b₂) * (a₁ * b₁)⁻¹ := by rw [mul_inv]; ring
      _ = 1 * 1⁻¹ := by rw [hc2, hc1]
      _ = 1 := by simp
  symm
  calc ((a₂ * a₁⁻¹) ^ 2 * R) * (b₂ * b₁⁻¹ * lam) ^ 2
      = ((a₂ * a₁⁻¹) * (b₂ * b₁⁻¹)) ^ 2 * (R * lam ^ 2) := by ring
    _ = R * lam ^ 2 := by rw [hprod, one_pow, one_mul]

private theorem spinHomQuadratic_continuous (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
    [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
    [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂) :
    Continuous (spinHomQuadratic E₁ E₂ μ₁ μ₂) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let q := p₀.1
  let Z := spinHomVectorBundleCore E₁ E₂
  let eH := Z.localTriv q
  let kq := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
  let U := (trivializationAt ℂ E₁ q).baseSet ∩ (trivializationAt ℂ E₂ q).baseSet ∩ kq.baseSet
  have hU_open : IsOpen U :=
    ((trivializationAt ℂ E₁ q).open_baseSet.inter (trivializationAt ℂ E₂ q).open_baseSet).inter
      kq.open_baseSet
  have hqU : q ∈ U := ⟨⟨mem_baseSet_trivializationAt ℂ E₁ q, mem_baseSet_trivializationAt ℂ E₂ q⟩,
    mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) _ q⟩
  have hq1_cont : ContinuousAt (spinLocalCoeff E₁ μ₁ q) q :=
    (spinLocalCoeff_continuousOn E₁ μ₁ hμ₁ q).continuousAt
      (((trivializationAt ℂ E₁ q).open_baseSet.inter kq.open_baseSet).mem_nhds ⟨hqU.1.1, hqU.2⟩)
  have hq2_cont : ContinuousAt (spinLocalCoeff E₂ μ₂ q) q :=
    (spinLocalCoeff_continuousOn E₂ μ₂ hμ₂ q).continuousAt
      (((trivializationAt ℂ E₂ q).open_baseSet.inter kq.open_baseSet).mem_nhds ⟨hqU.1.2, hqU.2⟩)
  have hq1_ne : spinLocalCoeff E₁ μ₁ q q ≠ 0 :=
    spinLocalCoeff_ne_zero E₁ μ₁ hμ₁ q q hqU.1.1 hqU.2
  have hproj : ContinuousAt (fun p : Bundle.TotalSpace ℂ Z.Fiber => p.1) p₀ :=
    (FiberBundle.continuous_proj ℂ Z.Fiber).continuousAt
  have hp₀_src : p₀ ∈ eH.source := by
    change p₀.1 ∈ Z.baseSet q
    exact hqU.1
  have htriv : ContinuousAt (fun p : Bundle.TotalSpace ℂ Z.Fiber => (eH p).2) p₀ :=
    continuous_snd.continuousAt.comp (eH.continuousOn.continuousAt (eH.open_source.mem_nhds hp₀_src))
  have hloc : ContinuousAt (fun p : Bundle.TotalSpace ℂ Z.Fiber =>
      (spinLocalCoeff E₂ μ₂ q p.1 / spinLocalCoeff E₁ μ₁ q p.1) * (eH p).2 ^ 2) p₀ :=
    continuousAt_div_mul_sq hq2_cont hq1_cont hproj htriv hq1_ne
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [hproj (hU_open.mem_nhds hqU)] with p hp
  have hrat := spinLocalCoeff_ratio_change E₁ E₂ μ₁ μ₂ hμ₁ hμ₂ q p.1 hp.1.1 hp.1.2 hp.2
  have heH : (eH p).2 =
      ((trivializationAt ℂ E₂ p.1).coordChangeL ℂ (trivializationAt ℂ E₂ q) p.1 1) *
      ((trivializationAt ℂ E₁ p.1).coordChangeL ℂ (trivializationAt ℂ E₁ q) p.1 1)⁻¹ *
      spinHomVal p.2 := by
    have hloc_p := Z.localTriv_apply (i := q) p
    exact (congrArg Prod.snd hloc_p).trans rfl
  have hc1 := triv_coordChangeL_one_mul_symm (trivializationAt ℂ E₁ q)
    (trivializationAt ℂ E₁ p.1) hp.1.1 (mem_baseSet_trivializationAt ℂ E₁ p.1)
  have hc2 := triv_coordChangeL_one_mul_symm (trivializationAt ℂ E₂ q)
    (trivializationAt ℂ E₂ p.1) hp.1.2 (mem_baseSet_trivializationAt ℂ E₂ p.1)
  rw [spinHomQuadratic, hrat, heH]
  exact quad_ratio_cancel _ _ _ _ _ _ hc1 hc2

private theorem spinHomQuadratic_hom (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (b : Y) (a : ℂ) (v : (spinHomVectorBundleCore E₁ E₂).Fiber b) :
    spinHomQuadratic E₁ E₂ μ₁ μ₂ ⟨b, a • v⟩ = a ^ 2 * spinHomQuadratic E₁ E₂ μ₁ μ₂ ⟨b, v⟩ := by
  unfold spinHomQuadratic
  have hsm : spinHomVal (E₁ := E₁) (E₂ := E₂) (a • v) = a * spinHomVal v := rfl
  rw [hsm]
  ring

private theorem spinHomQuadratic_surj (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
    [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
    [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂) (b : Y) :
    Function.Surjective (fun v : (spinHomVectorBundleCore E₁ E₂).Fiber b =>
      spinHomQuadratic E₁ E₂ μ₁ μ₂ ⟨b, v⟩) := by
  intro c
  have h1 : spinLocalCoeff E₁ μ₁ b b ≠ 0 := spinLocalCoeff_ne_zero E₁ μ₁ hμ₁ b b
    (mem_baseSet_trivializationAt ℂ E₁ b) (mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) _ b)
  have h2 : spinLocalCoeff E₂ μ₂ b b ≠ 0 := spinLocalCoeff_ne_zero E₂ μ₂ hμ₂ b b
    (mem_baseSet_trivializationAt ℂ E₂ b) (mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) _ b)
  have hrat : spinLocalCoeff E₂ μ₂ b b / spinLocalCoeff E₁ μ₁ b b ≠ 0 := div_ne_zero h2 h1
  let z : ℂ := c / (spinLocalCoeff E₂ μ₂ b b / spinLocalCoeff E₁ μ₁ b b)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = z := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
      rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hz]
  refine ⟨w, ?_⟩
  unfold spinHomQuadratic
  change (spinLocalCoeff E₂ μ₂ b b / spinLocalCoeff E₁ μ₁ b b) * w ^ 2 = c
  rw [hw]
  exact mul_div_cancel₀ c hrat

/-- **General `H¹(Y; ℤ/2)` spin-torsor difference class** `δ(E₁, E₂) : H₁(Y; ℤ/2) → ℤ/2` on
**EVERY** Riemann surface `Y : Type`. -/
def surfaceSpinDifferenceH1 (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
    [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
    [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂) :
    geometricSingularH1 Y ⟶ spinCoefficient :=
  doubleCoverMonodromyH1
    (quadraticLineRootProjection (spinHomVectorBundleCore E₁ E₂).Fiber (spinHomQuadratic E₁ E₂ μ₁ μ₂))
    (quadraticLineRootProjection_isCoveringMap _ _
      (spinHomQuadratic_continuous E₁ E₂ μ₁ μ₂ hμ₁ hμ₂)
      (spinHomQuadratic_hom E₁ E₂ μ₁ μ₂)
      (spinHomQuadratic_surj E₁ E₂ μ₁ μ₂ hμ₁ hμ₂))
    (quadraticLineRootProjection_surjective _ _ (spinHomQuadratic_surj E₁ E₂ μ₁ μ₂ hμ₁ hμ₂))
    (quadraticLineRootDeck_free _ _ (spinHomQuadratic_hom E₁ E₂ μ₁ μ₂))
    (quadraticLineRootProjection_fibers _ _
      (spinHomQuadratic_hom E₁ E₂ μ₁ μ₂) (spinHomQuadratic_surj E₁ E₂ μ₁ μ₂ hμ₁ hμ₂))

/-- **Exact `H¹(Y; ℤ/2)` spin-torsor formula on EVERY Riemann surface `Y`**: for ANY two smooth
spin structures `(E₁, μ₁), (E₂, μ₂)` and EVERY regular `C¹` closed curve `u`,
`q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])`. -/
theorem surfaceCurveSpinValue_add_difference (E₁ E₂ : Y → Type*)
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
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    surfaceCurveSpinValue E₂ μ₂ hμ₂ u smooth regular =
      surfaceCurveSpinValue E₁ μ₁ hμ₁ u smooth regular +
        surfaceSpinDifferenceH1 E₁ E₂ μ₁ μ₂ hμ₁ hμ₂ (geometricCircleHomologyClass u) := by
  obtain ⟨g₁, hg₁_base, hg₁_one⟩ := surfaceCurve_exists_velocity_spin_root E₁ μ₁ hμ₁ u smooth regular
  let Q := spinHomQuadratic E₁ E₂ μ₁ μ₂
  have hQ_cont := spinHomQuadratic_continuous E₁ E₂ μ₁ μ₂ hμ₁ hμ₂
  have hQ_hom := spinHomQuadratic_hom E₁ E₂ μ₁ μ₂
  have hQ_surj := spinHomQuadratic_surj E₁ E₂ μ₁ μ₂ hμ₁ hμ₂
  have hcov := quadraticLineRootProjection_isCoveringMap _ Q hQ_cont hQ_hom hQ_surj
  obtain ⟨r₀, hr₀⟩ := quadraticLineRootProjection_surjective _ Q hQ_surj (u 0)
  let F : C(unitInterval, QuadraticLineRoots (spinHomVectorBundleCore E₁ E₂).Fiber Q) :=
    hcov.liftPath (geometricOrientationCircleLoop u) r₀ hr₀.symm
  have hF_proj : ∀ s : unitInterval, (F s).1.1 = u (s.1 : OrientationCircle) := fun s =>
    congrFun (hcov.liftPath_lifts (geometricOrientationCircleLoop u) r₀ hr₀.symm) s
  have hδ : surfaceSpinDifferenceH1 E₁ E₂ μ₁ μ₂ hμ₁ hμ₂ (geometricCircleHomologyClass u) =
      doubleCoverFiberDiff (F 1) (F 0) :=
    doubleCoverMonodromyH1_circle _ hcov (quadraticLineRootProjection_surjective _ Q hQ_surj)
      (quadraticLineRootDeck_free _ Q hQ_hom) (quadraticLineRootProjection_fibers _ Q hQ_hom hQ_surj)
      u F hF_proj
  let g₂_fun : unitInterval → Bundle.TotalSpace ℂ E₂ := fun s =>
    let y := u (s.1 : OrientationCircle)
    let c₁ := (trivializationAt ℂ E₁ y (g₁ s)).2
    let lam : ℂ := spinHomVal (F s).1.2
    ⟨y, (trivializationAt ℂ E₂ y).symm y (lam * c₁)⟩
  have hg₂_cont : Continuous g₂_fun := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [FiberBundle.continuousAt_totalSpace]
    have hbase : ContinuousAt (fun s : unitInterval => u (s.1 : OrientationCircle)) s₀ :=
      smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt
    refine ⟨hbase, ?_⟩
    let q := u (s₀.1 : OrientationCircle)
    let e₁ := trivializationAt ℂ E₁ q
    let e₂ := trivializationAt ℂ E₂ q
    let eH := trivializationAt ℂ (spinHomVectorBundleCore E₁ E₂).Fiber q
    have hc1 : ContinuousAt (fun s => (e₁ (g₁ s)).2) s₀ := by
      have h := ((FiberBundle.continuousAt_totalSpace ℂ _).mp (g₁.continuous.continuousAt (x := s₀))).2
      simpa only [e₁, hg₁_base s₀] using h
    have hcH : ContinuousAt (fun s => (eH (F s).1).2) s₀ := by
      have h := ((FiberBundle.continuousAt_totalSpace ℂ _).mp
        ((continuous_subtype_val.comp F.continuous).continuousAt (x := s₀))).2
      simpa only [eH, Function.comp_apply, hF_proj s₀] using h
    have hU_open : IsOpen (e₁.baseSet ∩ e₂.baseSet) := e₁.open_baseSet.inter e₂.open_baseSet
    have hqU : q ∈ e₁.baseSet ∩ e₂.baseSet :=
      ⟨mem_baseSet_trivializationAt ℂ E₁ q, mem_baseSet_trivializationAt ℂ E₂ q⟩
    refine (hcH.mul hc1).congr_of_eventuallyEq ?_
    filter_upwards [hbase (hU_open.mem_nhds hqU)] with s hs
    let y := u (s.1 : OrientationCircle)
    have hbase1 : (g₁ s).1 = y := hg₁_base s
    have hbaseF : (F s).1.1 = y := hF_proj s
    have he2_apply : (e₂ (g₂_fun s)).2 =
        ((trivializationAt ℂ E₂ y).coordChangeL ℂ e₂ y 1) *
        (spinHomVal (F s).1.2 * (trivializationAt ℂ E₁ y (g₁ s)).2) := by
      change (e₂ ⟨y, (trivializationAt ℂ E₂ y).symm y
        (spinHomVal (F s).1.2 * (trivializationAt ℂ E₁ y (g₁ s)).2)⟩).2 = _
      rw [← (trivializationAt ℂ E₂ y).coordChangeL_apply (R := ℂ) e₂
        ⟨mem_baseSet_trivializationAt ℂ E₂ y, hs.2⟩]
      simpa [smul_eq_mul, mul_comm] using ((trivializationAt ℂ E₂ y).coordChangeL ℂ e₂ y).map_smul
        (spinHomVal (F s).1.2 * (trivializationAt ℂ E₁ y (g₁ s)).2) (1 : ℂ)
    have he1_apply : (e₁ (g₁ s)).2 =
        ((trivializationAt ℂ E₁ y).coordChangeL ℂ e₁ y 1) * (trivializationAt ℂ E₁ y (g₁ s)).2 := by
      have hg1_eq : (e₁ (g₁ s)).2 = (trivializationAt ℂ E₁ y).coordChangeL ℂ e₁ y (trivializationAt ℂ E₁ y (g₁ s)).2 := by
        cases h : g₁ s with
        | mk b w =>
          rw [h] at hbase1; dsimp only at hbase1; subst b
          rw [(trivializationAt ℂ E₁ y).coordChangeL_apply e₁ ⟨mem_baseSet_trivializationAt ℂ E₁ y, hs.1⟩,
            (trivializationAt ℂ E₁ y).symm_apply_apply_mk (mem_baseSet_trivializationAt ℂ E₁ y) w]
      rw [hg1_eq]
      simpa [smul_eq_mul, mul_comm] using ((trivializationAt ℂ E₁ y).coordChangeL ℂ e₁ y).map_smul
        (trivializationAt ℂ E₁ y (g₁ s)).2 (1 : ℂ)
    have heH_apply : (eH (F s).1).2 =
        ((trivializationAt ℂ E₂ y).coordChangeL ℂ e₂ y 1) *
        ((trivializationAt ℂ E₁ y).coordChangeL ℂ e₁ y 1)⁻¹ * spinHomVal (F s).1.2 := by
      have hloc_F := congrArg Prod.snd ((spinHomVectorBundleCore E₁ E₂).localTriv_apply (i := q) (F s).1)
      have haux : ∀ (b : Y) (v : (spinHomVectorBundleCore E₁ E₂).Fiber b), b = y →
          ((spinHomVectorBundleCore E₁ E₂).coordChange b q b) v =
            ((trivializationAt ℂ E₂ y).coordChangeL ℂ e₂ y 1) *
            ((trivializationAt ℂ E₁ y).coordChangeL ℂ e₁ y 1)⁻¹ * spinHomVal v := by
        rintro _ v rfl; rfl
      exact hloc_F.trans (haux (F s).1.1 (F s).1.2 hbaseF)
    have hc1_ne : (trivializationAt ℂ E₁ y).coordChangeL ℂ e₁ y 1 ≠ 0 := by
      intro h0
      have hback := triv_coordChangeL_comp (trivializationAt ℂ E₁ y) e₁ (trivializationAt ℂ E₁ y)
        (mem_baseSet_trivializationAt ℂ E₁ y) hs.1 (mem_baseSet_trivializationAt ℂ E₁ y) (1 : ℂ)
      rw [h0, map_zero, triv_coordChangeL_self (trivializationAt ℂ E₁ y) (mem_baseSet_trivializationAt ℂ E₁ y)] at hback
      exact one_ne_zero hback.symm
    dsimp only [Pi.mul_apply]
    rw [he2_apply, heH_apply, he1_apply]
    field_simp [hc1_ne]
  let g₂ : C(unitInterval, Bundle.TotalSpace ℂ E₂) := ⟨g₂_fun, hg₂_cont⟩
  have hg₂_one (s : unitInterval) :
      (show ℂ →L[ℂ] ℂ from (μ₂ (g₂ s)).2) (surfaceCurveVelocity u s.1) = 1 := by
    let y := u (s.1 : OrientationCircle)
    let e₁ := trivializationAt ℂ E₁ y
    let e₂ := trivializationAt ℂ E₂ y
    let ky := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) y
    have hy1 : y ∈ e₁.baseSet := mem_baseSet_trivializationAt ℂ E₁ y
    have hy2 : y ∈ e₂.baseSet := mem_baseSet_trivializationAt ℂ E₂ y
    have hyk : y ∈ ky.baseSet := mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) _ y
    have hμ_same : (show ℂ →L[ℂ] ℂ from (μ₂ (g₂ s)).2) = (show ℂ →L[ℂ] ℂ from (μ₁ (g₁ s)).2) := by
      apply complex_covector_eq_of_unit
      have hF1 : (spinLocalCoeff E₂ μ₂ y y / spinLocalCoeff E₁ μ₁ y y) * (spinHomVal (F s).1.2) ^ 2 = 1 := by
        have h : (spinLocalCoeff E₂ μ₂ (F s).1.1 (F s).1.1 / spinLocalCoeff E₁ μ₁ (F s).1.1 (F s).1.1) *
            (spinHomVal (F s).1.2) ^ 2 = 1 := (F s).2
        rw [hF_proj s] at h
        exact h
      have ht1 : (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y ⟨y, (1 : ℂ)⟩).2 = 1 := by
        change (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ y) (achart ℂ y) y 1 = 1
        simp only [tangentBundleCore, achart_def, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
        have hev : ((chartAt ℂ y) ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 (chartAt ℂ y y)] id := by
          filter_upwards [(chartAt ℂ y).open_target.mem_nhds
            ((chartAt ℂ y).map_source (mem_chart_source ℂ y))] with w hw
          exact (chartAt ℂ y).right_inv hw
        rw [hev.fderiv_eq, fderiv_id]; rfl
      have h2_val : (show ℂ →L[ℂ] ℂ from (μ₂ (g₂ s)).2) 1 =
          (spinHomVal (F s).1.2 * (e₁ (g₁ s)).2) ^ 2 * spinLocalCoeff E₂ μ₂ y y := by
        have hv : e₂.symm y (spinHomVal (F s).1.2 * (e₁ (g₁ s)).2) =
            (spinHomVal (F s).1.2 * (e₁ (g₁ s)).2) • e₂.symm y 1 := by
          simpa [e₂.symmL_apply hy2] using (e₂.symmL ℂ y).map_smul _ (1 : ℂ)
        change (show ℂ →L[ℂ] ℂ from (μ₂ ⟨y, e₂.symm y (spinHomVal (F s).1.2 * (e₁ (g₁ s)).2)⟩).2) 1 = _
        rw [hv, hμ₂.2.1 y]
        change (spinHomVal (F s).1.2 * (e₁ (g₁ s)).2) ^ 2 *
          (show ℂ →L[ℂ] ℂ from (μ₂ ⟨y, e₂.symm y 1⟩).2) 1 = _
        congr 1
        have hpt : μ₂ ⟨y, e₂.symm y 1⟩ = ⟨y, (μ₂ ⟨y, e₂.symm y 1⟩).2⟩ :=
          Bundle.TotalSpace.ext (hμ₂.1 _) (heq_of_eq rfl)
        have hpair := cotangent_tangent_triv_apply (mem_chart_source ℂ y) (μ₂ ⟨y, e₂.symm y 1⟩).2 (1 : ℂ)
        rw [ht1] at hpair
        unfold spinLocalCoeff
        conv_rhs => rw [hpt]
        exact hpair.symm
      have h1_val : (show ℂ →L[ℂ] ℂ from (μ₁ (g₁ s)).2) 1 =
          (e₁ (g₁ s)).2 ^ 2 * spinLocalCoeff E₁ μ₁ y y := by
        have hg1_eq : g₁ s = ⟨y, (e₁ (g₁ s)).2 • e₁.symm y 1⟩ := by
          have hb : (g₁ s).1 = y := hg₁_base s
          cases h : g₁ s with
          | mk b w =>
            rw [h] at hb; dsimp only at hb; subst b
            refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
            calc w = e₁.symm y (e₁ ⟨y, w⟩).2 := (e₁.symm_apply_apply_mk hy1 w).symm
              _ = (e₁ ⟨y, w⟩).2 • e₁.symm y 1 := by
                simpa [e₁.symmL_apply hy1] using (e₁.symmL ℂ y).map_smul _ (1 : ℂ)
        conv_lhs => rw [hg1_eq]
        rw [hμ₁.2.1 y]
        change (e₁ (g₁ s)).2 ^ 2 * (show ℂ →L[ℂ] ℂ from (μ₁ ⟨y, e₁.symm y 1⟩).2) 1 = _
        congr 1
        have hpt : μ₁ ⟨y, e₁.symm y 1⟩ = ⟨y, (μ₁ ⟨y, e₁.symm y 1⟩).2⟩ :=
          Bundle.TotalSpace.ext (hμ₁.1 _) (heq_of_eq rfl)
        have hpair := cotangent_tangent_triv_apply (mem_chart_source ℂ y) (μ₁ ⟨y, e₁.symm y 1⟩).2 (1 : ℂ)
        rw [ht1] at hpair
        unfold spinLocalCoeff
        conv_rhs => rw [hpt]
        exact hpair.symm
      have hq1_ne : spinLocalCoeff E₁ μ₁ y y ≠ 0 := spinLocalCoeff_ne_zero E₁ μ₁ hμ₁ y y hy1 hyk
      rw [h2_val, h1_val]
      have hq2_eq : (spinHomVal (F s).1.2) ^ 2 * spinLocalCoeff E₂ μ₂ y y = spinLocalCoeff E₁ μ₁ y y := by
        field_simp [hq1_ne] at hF1
        linear_combination hF1
      calc (spinHomVal (F s).1.2 * (e₁ (g₁ s)).2) ^ 2 * spinLocalCoeff E₂ μ₂ y y
          = (e₁ (g₁ s)).2 ^ 2 * ((spinHomVal (F s).1.2) ^ 2 * spinLocalCoeff E₂ μ₂ y y) := by ring
        _ = (e₁ (g₁ s)).2 ^ 2 * spinLocalCoeff E₁ μ₁ y y := by rw [hq2_eq]
    rw [hμ_same]
    exact hg₁_one s
  rw [surfaceCurveSpinValue_eq_velocity_root_monodromy E₂ μ₂ hμ₂ u smooth regular g₂ (fun _ => rfl) hg₂_one,
    surfaceCurveSpinValue_eq_velocity_root_monodromy E₁ μ₁ hμ₁ u smooth regular g₁ hg₁_base hg₁_one, hδ]
  have h01 : ((1 : unitInterval).1 : OrientationCircle) = 0 := by
    rw [Set.Icc.coe_one]
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have h00 : ((0 : unitInterval).1 : OrientationCircle) = 0 := by
    rw [Set.Icc.coe_zero]; rfl
  have hbase_F : (F 1).1.1 = (F 0).1.1 := by rw [hF_proj 1, hF_proj 0, h01, h00]
  let y₀ := u 0
  let e₁ := trivializationAt ℂ E₁ y₀
  let e₂ := trivializationAt ℂ E₂ y₀
  have hy1 : y₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt ℂ E₁ y₀
  have hy2 : y₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt ℂ E₂ y₀
  have hc1_ne : (e₁ (g₁ 0)).2 ≠ 0 := by
    intro h0
    have hz : (g₁ 0).2 = 0 := by
      have hb : (g₁ 0).1 = y₀ := by rw [hg₁_base 0, h00]
      cases h : g₁ 0 with
      | mk b w =>
        rw [h] at hb; dsimp only at hb; subst b
        calc w = e₁.symm y₀ (e₁ ⟨y₀, w⟩).2 := (e₁.symm_apply_apply_mk hy1 w).symm
          _ = e₁.symm y₀ (e₁ ⟨y₀, (0 : E₁ y₀)⟩).2 := by
              rw [← h, h0, (e₁.linear ℂ hy1).map_zero]
          _ = 0 := e₁.symm_apply_apply_mk hy1 0
    have hμ0 := hg₁_one 0
    have hzero : (show ℂ →L[ℂ] ℂ from (μ₁ (g₁ 0)).2) = 0 := by
      have hh := hμ₁.2.1 (g₁ 0).1 0 (0 : E₁ (g₁ 0).1)
      rw [zero_smul, zero_pow (by norm_num : 2 ≠ 0)] at hh
      have heq : g₁ 0 = ⟨(g₁ 0).1, (0 : E₁ (g₁ 0).1)⟩ := Bundle.TotalSpace.ext rfl (heq_of_eq hz)
      rw [heq]; exact hh.trans (by ext; change (0 : ℂ) * _ = 0; ring)
    rw [hzero] at hμ0; simp at hμ0
  have hF0_ne : spinHomVal (F 0).1.2 ≠ 0 := quadraticLineRoot_ne_zero _ Q hQ_hom (F 0)
  have hg1_dich : (e₁ (g₁ 1)).2 = (e₁ (g₁ 0)).2 ∨ (e₁ (g₁ 1)).2 = -(e₁ (g₁ 0)).2 := by
    have hv01 : surfaceCurveVelocity u 1 = surfaceCurveVelocity u 0 := by
      simpa using surfaceCurveVelocity_periodic u 0
    have hμeq : (show ℂ →L[ℂ] ℂ from (μ₁ (g₁ 1)).2) = (show ℂ →L[ℂ] ℂ from (μ₁ (g₁ 0)).2) := by
      apply complex_covector_eq_of_unit
      have h1 := hg₁_one 1; have h0 := hg₁_one 0
      rw [Set.Icc.coe_one, hv01] at h1
      rw [Set.Icc.coe_zero] at h0
      have hw : (1 : ℂ) = (surfaceCurveVelocity u 0)⁻¹ • surfaceCurveVelocity u 0 := by
        simp [inv_mul_cancel₀ (regular 0)]
      conv_lhs => rw [hw, map_smul]
      conv_rhs => rw [hw, map_smul]
      rw [h1, h0]
    let Q₁ : Bundle.TotalSpace ℂ E₁ → ℂ := fun z => (show ℂ →L[ℂ] ℂ from (μ₁ z).2) 1
    have hQ1_hom : ∀ (b : Y) (a : ℂ) (w : E₁ b), Q₁ ⟨b, a • w⟩ = a ^ 2 * Q₁ ⟨b, w⟩ := by
      intro b a w
      change (show ℂ →L[ℂ] ℂ from (μ₁ ⟨b, a • w⟩).2) 1 = a ^ 2 * (show ℂ →L[ℂ] ℂ from (μ₁ ⟨b, w⟩).2) 1
      rw [hμ₁.2.1 b a w]; rfl
    have hQ1_surj : ∀ b : Y, Function.Surjective (fun w : E₁ b => Q₁ ⟨b, w⟩) := by
      intro b c
      obtain ⟨z, hz⟩ := hμ₁.2.2.1 ⟨b, c • ContinuousLinearMap.id ℂ ℂ⟩
      have hzb : z.1 = b := (hμ₁.1 z).symm.trans (congrArg Bundle.TotalSpace.proj hz)
      cases z with
      | mk b' v' =>
        dsimp only at hzb; subst b'
        refine ⟨v', ?_⟩
        have hf := congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hz
        change (show ℂ →L[ℂ] ℂ from (μ₁ ⟨b, v'⟩).2) 1 = c; rw [hf]; simp
    cases h1 : g₁ 1 with
    | mk b₁ w₁ =>
      cases h0 : g₁ 0 with
      | mk b₀ w₀ =>
        have hb1 : b₁ = y₀ := by
          have := hg₁_base 1; rw [h1, h01] at this; exact this
        have hb0 : b₀ = y₀ := by
          have := hg₁_base 0; rw [h0, h00] at this; exact this
        subst b₁ b₀
        have hqeq : Q₁ ⟨y₀, w₁⟩ = Q₁ ⟨y₀, w₀⟩ := by
          rw [← h1, ← h0]
          exact congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hμeq
        rcases quadraticLine_same_square E₁ Q₁ hQ1_hom hQ1_surj y₀ w₁ w₀ hqeq with rfl | rfl
        · exact Or.inl rfl
        · right; exact (e₁.linear ℂ hy1).map_neg w₀
  have hF_dich : spinHomVal (F 1).1.2 = spinHomVal (F 0).1.2 ∨
      spinHomVal (F 1).1.2 = -spinHomVal (F 0).1.2 := by
    rcases (quadraticLineRootProjection_fibers _ Q hQ_hom hQ_surj (F 1) (F 0)).mp hbase_F with hEq | hDeck
    · left; exact congrArg (fun r => spinHomVal r.1.2) hEq
    · right; exact congrArg (fun r => spinHomVal r.1.2) hDeck
  have hg2_1 : g₂ 1 = ⟨y₀, e₂.symm y₀ (spinHomVal (F 1).1.2 * (e₁ (g₁ 1)).2)⟩ := by
    dsimp only [g₂, g₂_fun, ContinuousMap.coe_mk]
    rw [h01]
  have hg2_0 : g₂ 0 = ⟨y₀, e₂.symm y₀ (spinHomVal (F 0).1.2 * (e₁ (g₁ 0)).2)⟩ := by
    dsimp only [g₂, g₂_fun, ContinuousMap.coe_mk]
    rw [h00]
  have hg2_iff : g₂ 1 = g₂ 0 ↔
      spinHomVal (F 1).1.2 * (e₁ (g₁ 1)).2 = spinHomVal (F 0).1.2 * (e₁ (g₁ 0)).2 := by
    rw [hg2_1, hg2_0]
    constructor
    · intro hEq
      have hv := (Bundle.TotalSpace.mk_injective y₀) hEq
      have h1 := congrArg (fun w => (e₂ ⟨y₀, w⟩).2) hv
      simpa only [e₂.apply_mk_symm hy2] using h1
    · intro hEq
      exact congrArg (fun w => (⟨y₀, w⟩ : Bundle.TotalSpace ℂ E₂)) (congrArg (e₂.symm y₀) hEq)
  have hg1_iff : g₁ 1 = g₁ 0 ↔ (e₁ (g₁ 1)).2 = (e₁ (g₁ 0)).2 := by
    cases h1 : g₁ 1 with
    | mk b₁ w₁ =>
      cases h0 : g₁ 0 with
      | mk b₀ w₀ =>
        have hb1 : b₁ = y₀ := by
          have := hg₁_base 1; rw [h1, h01] at this; exact this
        have hb0 : b₀ = y₀ := by
          have := hg₁_base 0; rw [h0, h00] at this; exact this
        subst b₁ b₀
        constructor
        · intro hEq; exact congrArg (fun z => (e₁ z).2) hEq
        · intro hEq
          have hw : w₁ = w₀ := by
            calc w₁ = e₁.symm y₀ (e₁ ⟨y₀, w₁⟩).2 := (e₁.symm_apply_apply_mk hy1 w₁).symm
              _ = e₁.symm y₀ (e₁ ⟨y₀, w₀⟩).2 := by rw [hEq]
              _ = w₀ := e₁.symm_apply_apply_mk hy1 w₀
          rw [hw]
  have hF_iff : F 1 = F 0 ↔ spinHomVal (F 1).1.2 = spinHomVal (F 0).1.2 := by
    constructor
    · intro hEq; exact congrArg (fun r => spinHomVal r.1.2) hEq
    · intro hEq
      apply Subtype.ext
      exact Bundle.TotalSpace.ext hbase_F (heq_of_eq hEq)
  unfold doubleCoverFiberDiff
  rcases hg1_dich with h1e | h1n <;> rcases hF_dich with hFe | hFn
  · have a1 : g₁ 1 = g₁ 0 := hg1_iff.mpr h1e
    have aF : F 1 = F 0 := hF_iff.mpr hFe
    have a2 : g₂ 1 = g₂ 0 := hg2_iff.mpr (by rw [h1e, hFe])
    split_ifs; decide
  · have a1 : g₁ 1 = g₁ 0 := hg1_iff.mpr h1e
    have aF : F 1 ≠ F 0 := fun h => hF0_ne (by
      have h' := hF_iff.mp h; rw [hFn] at h'; linear_combination -(1/2 : ℂ) * h')
    have a2 : g₂ 1 ≠ g₂ 0 := fun h => mul_ne_zero hF0_ne hc1_ne (by
      have h' := hg2_iff.mp h; rw [h1e, hFn] at h'; linear_combination -(1/2 : ℂ) * h')
    split_ifs <;> first | contradiction | decide
  · have a1 : g₁ 1 ≠ g₁ 0 := fun h => hc1_ne (by
      have h' := hg1_iff.mp h; rw [h1n] at h'; linear_combination -(1/2 : ℂ) * h')
    have aF : F 1 = F 0 := hF_iff.mpr hFe
    have a2 : g₂ 1 ≠ g₂ 0 := fun h => mul_ne_zero hF0_ne hc1_ne (by
      have h' := hg2_iff.mp h; rw [h1n, hFe] at h'; linear_combination -(1/2 : ℂ) * h')
    split_ifs <;> first | contradiction | decide
  · have a1 : g₁ 1 ≠ g₁ 0 := fun h => hc1_ne (by
      have h' := hg1_iff.mp h; rw [h1n] at h'; linear_combination -(1/2 : ℂ) * h')
    have aF : F 1 ≠ F 0 := fun h => hF0_ne (by
      have h' := hF_iff.mp h; rw [hFn] at h'; linear_combination -(1/2 : ℂ) * h')
    have a2 : g₂ 1 = g₂ 0 := hg2_iff.mpr (by rw [h1n, hFn]; ring)
    split_ifs; decide

end GeneralSurfaceSpinTorsor

end TwoAxisHelicoid.Paper
