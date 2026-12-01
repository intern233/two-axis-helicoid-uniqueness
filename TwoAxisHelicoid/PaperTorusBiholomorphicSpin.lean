import TwoAxisHelicoid.PaperLemma83
import TwoAxisHelicoid.PaperSpinPullbackPreservesSquare
import TwoAxisHelicoid.PaperIntrinsicTorusSpin
import TwoAxisHelicoid.PaperTorusHomologyNaturality
import TwoAxisHelicoid.PaperTorusDisjointHomology
import TwoAxisHelicoid.PaperGeometricLoopHomology
import TwoAxisHelicoid.PointedTorusUniformization
import Mathlib.Analysis.Complex.Liouville

/-!
# Biholomorphic Affine Lift and Spin Quadratic Naturality on Period Tori

This module proves:
* `torus_biholomorphism_affine_lift`: every biholomorphism `ψ : PeriodTorus L₁ ≃ₘ^ω PeriodTorus L₂`
  lifts to a nonconstant complex affine map `z ↦ α z + β` on `ℂ` with `α * L₁.lattice ⊆ L₂.lattice`
  and `mfderiv ψ q = α • id`.
* `torus_spin_biholomorphic_pullback_quadratic`: for any smooth spin structure `(E, μ)` on
  `PeriodTorus L₂`, the intrinsic singular-`H₁` quadratic form of its biholomorphic pullback
  `ψ^* (E, μ)` equals the pullback of the quadratic form of `(E, μ)` along `ψ_*`.
* Helper lemmas for `SurfaceSpinIsomorphic` transitivity, biholomorphic pullback, and
  `φ.symm` cancellation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold Bundle BigOperators
set_option maxHeartbeats 4000000

section SpinIsoHelpers

private theorem complex_exists_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hz]

/-- Package a biholomorphic homeomorphism into a `Diffeomorph`. -/
def biholomorphOfHomeomorph {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (H : Y ≃ₜ Z) (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) (hHi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H.symm) :
    Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z where
  toEquiv := H.toEquiv
  contMDiff_toFun := hH
  contMDiff_invFun := hHi

/-- Transitivity of `SurfaceSpinIsomorphic`. -/
theorem surfaceSpinIsomorphic_trans {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (E F G : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F]
    [∀ b, TopologicalSpace (G b)] [∀ b, AddCommGroup (G b)] [∀ b, Module ℂ (G b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ G)] [FiberBundle ℂ G]
    {μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)}
    {ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y := Y)}
    {ξ : Bundle.TotalSpace ℂ G → SurfaceCotangentTotal (Y := Y)}
    (h1 : SurfaceSpinIsomorphic E F μ ν) (h2 : SurfaceSpinIsomorphic F G ν ξ) :
    SurfaceSpinIsomorphic E G μ ξ := by
  obtain ⟨K1, hK1, hμ1, hs1, hi1⟩ := h1
  obtain ⟨K2, hK2, hμ2, hs2, hi2⟩ := h2
  refine ⟨K1.trans K2, fun b => ?_, fun v => ?_, hs2.comp hs1, hi1.comp hi2⟩
  · obtain ⟨k1, hk1⟩ := hK1 b
    obtain ⟨k2, hk2⟩ := hK2 b
    refine ⟨k1.trans k2, fun v => ?_⟩
    change K2 (K1 ⟨b, v⟩) = ⟨b, k2 (k1 v)⟩
    rw [hk1 v, hk2 (k1 v)]
  · change ξ (K2 (K1 v)) = μ v
    rw [hμ2 (K1 v), hμ1 v]

/-- Biholomorphic pullback preserves `SurfaceSpinIsomorphic`. -/
theorem surfaceSpinIsomorphic_pullback {Y Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z)
    (E F : Z → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [∀ b, Module ℝ (F b)] [∀ b, IsScalarTower ℝ ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
    [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    {μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Z)}
    {ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y := Z)}
    (h : SurfaceSpinIsomorphic E F μ ν) :
    SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber φ E) (BiholomorphicSpinPullbackFiber φ F)
      (surfaceSpinPullbackTotal φ E μ) (surfaceSpinPullbackTotal φ F ν) := by
  obtain ⟨G, hG, hμG, hsG, hiG⟩ := h
  choose g hg using hG
  have hGi (z : Z) (v : F z) : G.symm ⟨z, v⟩ = ⟨z, (g z).symm v⟩ := by
    apply G.injective
    rw [G.apply_symm_apply, hg z, (g z).apply_symm_apply]
  let P_to : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ F) :=
    fun v => ⟨v.1, g (φ v.1) v.2⟩
  let P_inv : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ F) →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) :=
    fun v => ⟨v.1, (g (φ v.1)).symm v.2⟩
  have hP_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ P_to := by
    intro v
    have hcomp := (hsG.comp (biholomorphicSpinPullback_total_smooth φ E)).contMDiffAt (x := v)
    have h2 := (Bundle.contMDiffAt_totalSpace.mp hcomp).2
    refine Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, ?_⟩
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    let xw : E (φ x.1) := x.2
    let vw : E (φ v.1) := v.2
    have hGx : G ⟨φ x.1, xw⟩ = ⟨φ x.1, g (φ x.1) xw⟩ := hg (φ x.1) xw
    have hGv : (G ⟨φ v.1, vw⟩).1 = φ v.1 := by rw [hg (φ v.1) vw]
    change (trivializationAt ℂ F (φ v.1) ⟨φ x.1, g (φ x.1) xw⟩).2 =
      (trivializationAt ℂ F (G ⟨φ v.1, vw⟩).1 (G ⟨φ x.1, xw⟩)).2
    rw [hGv, hGx]
  have hPi_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ P_inv := by
    intro v
    have hcomp := (hiG.comp (biholomorphicSpinPullback_total_smooth φ F)).contMDiffAt (x := v)
    have h2 := (Bundle.contMDiffAt_totalSpace.mp hcomp).2
    refine Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, ?_⟩
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    let xw : F (φ x.1) := x.2
    let vw : F (φ v.1) := v.2
    have hGx : G.symm ⟨φ x.1, xw⟩ = ⟨φ x.1, (g (φ x.1)).symm xw⟩ := hGi (φ x.1) xw
    have hGv : (G.symm ⟨φ v.1, vw⟩).1 = φ v.1 := by rw [hGi (φ v.1) vw]
    change (trivializationAt ℂ E (φ v.1) ⟨φ x.1, (g (φ x.1)).symm xw⟩).2 =
      (trivializationAt ℂ E (G.symm ⟨φ v.1, vw⟩).1 (G.symm ⟨φ x.1, xw⟩)).2
    rw [hGv, hGx]
  let K : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) ≃ₜ
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ F) :=
    { toFun := P_to
      invFun := P_inv
      left_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((g (φ v.1)).symm_apply_apply v.2))
      right_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((g (φ v.1)).apply_symm_apply v.2))
      continuous_toFun := hP_sm.continuous
      continuous_invFun := hPi_sm.continuous }
  refine ⟨K, fun y => ⟨g (φ y), fun _ => rfl⟩, fun v => ?_, hP_sm, hPi_sm⟩
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  let vw : E (φ v.1) := v.2
  change (ν ⟨φ v.1, g (φ v.1) vw⟩).2.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ v.1) =
    (μ ⟨φ v.1, vw⟩).2.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ v.1)
  have hEq : ν ⟨φ v.1, g (φ v.1) vw⟩ = μ ⟨φ v.1, vw⟩ := by
    rw [← hg (φ v.1) vw]; exact hμG ⟨φ v.1, vw⟩
  have h2 := congrArg (fun p : SurfaceCotangentTotal (Y := Z) => (show ℂ →L[ℂ] ℂ from p.2)) hEq
  exact congrArg (fun f : ℂ →L[ℂ] ℂ => f.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ v.1)) h2

private def fiberCastEquiv {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) :
    E z₁ ≃ₗ[ℂ] E z₂ := by
  subst h
  exact LinearEquiv.refl ℂ (E z₁)

private theorem fiberCastEquiv_heq {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) (v : E z₁) :
    HEq (fiberCastEquiv E h v) v := by
  subst h
  rfl

private theorem fiberCastEquiv_symm_heq {Z : Type*} (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] {z₁ z₂ : Z} (h : z₁ = z₂) (v : E z₂) :
    HEq ((fiberCastEquiv E h).symm v) v := by
  subst h
  rfl

instance biholomorphicSpinPullback_isScalarTower {Y Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z) (E : Z → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] (b : Y) :
    IsScalarTower ℝ ℂ (BiholomorphicSpinPullbackFiber φ E b) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (E (φ b)))

/-- Pulling back by `φ` and then by `φ.symm` returns a spin structure smoothly isomorphic
to the original one. -/
theorem surfaceSpinIsomorphic_pullback_symm_cancel {Y Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z)
    (E : Z → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Z))
    (hμ : IsSurfaceSpinSquare E μ) :
    SurfaceSpinIsomorphic
      (BiholomorphicSpinPullbackFiber φ.symm (BiholomorphicSpinPullbackFiber φ E)) E
      (surfaceSpinPullbackTotal φ.symm (BiholomorphicSpinPullbackFiber φ E)
        (surfaceSpinPullbackTotal φ E μ)) μ := by
  let e_fib (z : Z) :
      BiholomorphicSpinPullbackFiber φ.symm (BiholomorphicSpinPullbackFiber φ E) z ≃ₗ[ℂ] E z :=
    fiberCastEquiv E (φ.apply_symm_apply z)
  let F_to : Bundle.TotalSpace ℂ
      (BiholomorphicSpinPullbackFiber φ.symm (BiholomorphicSpinPullbackFiber φ E)) →
      Bundle.TotalSpace ℂ E :=
    fun v => ⟨v.1, e_fib v.1 v.2⟩
  let F_inv : Bundle.TotalSpace ℂ E →
      Bundle.TotalSpace ℂ
        (BiholomorphicSpinPullbackFiber φ.symm (BiholomorphicSpinPullbackFiber φ E)) :=
    fun v => ⟨v.1, (e_fib v.1).symm v.2⟩
  have hF_eq : F_to = (fun w : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) =>
        (⟨φ w.1, w.2⟩ : Bundle.TotalSpace ℂ E)) ∘
      (fun v : Bundle.TotalSpace ℂ
          (BiholomorphicSpinPullbackFiber φ.symm (BiholomorphicSpinPullbackFiber φ E)) =>
        (⟨φ.symm v.1, v.2⟩ : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E))) := by
    funext ⟨z, w⟩
    refine Bundle.TotalSpace.ext (φ.apply_symm_apply z).symm ?_
    exact fiberCastEquiv_heq E (φ.apply_symm_apply z) w
  have hF_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F_to := by
    rw [hF_eq]
    exact (biholomorphicSpinPullback_total_smooth φ E).comp
      (biholomorphicSpinPullback_total_smooth φ.symm (BiholomorphicSpinPullbackFiber φ E))
  have hFi_sm : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F_inv := by
    intro v
    have hid := (Bundle.contMDiffAt_totalSpace.mp
      (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (id : Bundle.TotalSpace ℂ E → _) v)).2
    refine Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _, ?_⟩
    refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    have hx : (⟨φ (φ.symm x.1), (e_fib x.1).symm x.2⟩ : Bundle.TotalSpace ℂ E) = x := by
      refine Bundle.TotalSpace.ext (φ.apply_symm_apply x.1) ?_
      exact fiberCastEquiv_symm_heq E (φ.apply_symm_apply x.1) x.2
    change (trivializationAt ℂ E (φ (φ.symm v.1))
        ⟨φ (φ.symm x.1), (e_fib x.1).symm x.2⟩).2 =
      (trivializationAt ℂ E v.1 x).2
    rw [φ.apply_symm_apply v.1, hx]
  let K : Bundle.TotalSpace ℂ
      (BiholomorphicSpinPullbackFiber φ.symm (BiholomorphicSpinPullbackFiber φ E)) ≃ₜ
      Bundle.TotalSpace ℂ E :=
    { toFun := F_to
      invFun := F_inv
      left_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((e_fib v.1).symm_apply_apply v.2))
      right_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((e_fib v.1).apply_symm_apply v.2))
      continuous_toFun := hF_sm.continuous
      continuous_invFun := hFi_sm.continuous }
  refine ⟨K, fun z => ⟨e_fib z, fun _ => rfl⟩, fun v => ?_, hF_sm, hFi_sm⟩
  cases v with
  | mk z w =>
    have hbase : (μ ⟨z, e_fib z w⟩).1 = z := hμ.1 ⟨z, e_fib z w⟩
    refine Bundle.TotalSpace.ext hbase ?_
    refine heq_of_eq ?_
    let w' : E (φ (φ.symm z)) := w
    have hpt : (⟨φ (φ.symm z), w'⟩ : Bundle.TotalSpace ℂ E) = ⟨z, e_fib z w⟩ := by
      refine Bundle.TotalSpace.ext (φ.apply_symm_apply z) ?_
      exact (fiberCastEquiv_heq E (φ.apply_symm_apply z) w).symm
    have hmu : (show ℂ →L[ℂ] ℂ from (μ ⟨φ (φ.symm z), w'⟩).2) =
        (show ℂ →L[ℂ] ℂ from (μ ⟨z, e_fib z w⟩).2) :=
      congrArg (fun p : SurfaceCotangentTotal (Y := Z) => (show ℂ →L[ℂ] ℂ from p.2))
        (congrArg μ hpt)
    have hchain : ∀ u : ℂ,
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm z)) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm z) u) = u := by
      intro u
      have hcomp : mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ ∘ φ.symm) z =
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm z)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm z) :=
        mfderiv_comp z (φ.contMDiff.mdifferentiable (by simp) _)
          (φ.symm.contMDiff.mdifferentiable (by simp) _)
      have hid : (φ ∘ φ.symm : Z → Z) = id := funext φ.apply_symm_apply
      rw [hid, mfderiv_id] at hcomp
      exact congrArg (fun f : ℂ →L[ℂ] ℂ => f u) hcomp.symm
    apply ContinuousLinearMap.ext
    intro (u : ℂ)
    change (show ℂ →L[ℂ] ℂ from (μ ⟨z, e_fib z w⟩).2) u =
      (show ℂ →L[ℂ] ℂ from (μ ⟨φ (φ.symm z), w'⟩).2)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm z)) ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm z) u))
    rw [hchain u, hmu]

end SpinIsoHelpers

section TorusBiholomorphism

private theorem sub_mem_lattice_of_proj_eq (L : PeriodPair) {u v : ℂ}
    (h : periodTorusProjection L u = periodTorusProjection L v) :
    u - v ∈ L.lattice := by
  have h1 : v - u ∈ L.lattice := (periodTorusProjection_eq_iff L u v).mp h
  simpa using L.lattice.neg_mem h1

/-- Every biholomorphism between two period tori lifts to a nonconstant complex affine map
`z ↦ α z + β` on `ℂ` mapping `L₁.lattice` into `L₂.lattice`. -/
theorem torus_biholomorphism_affine_lift (L₁ L₂ : PeriodPair)
    (ψ : PeriodTorus L₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₂) :
    ∃ (α β : ℂ), α ≠ 0 ∧
      (∀ z : ℂ, periodTorusProjection L₂ (α * z + β) = ψ (periodTorusProjection L₁ z)) ∧
      (∀ v : L₁.lattice, α * v.1 ∈ L₂.lattice) ∧
      (∀ q : PeriodTorus L₁, mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ q = α • ContinuousLinearMap.id ℂ ℂ) := by
  have hcov₂ : IsCoveringMap (periodTorusProjection L₂) := periodTorusProjection_isCoveringMap L₂
  obtain ⟨z₀, hz₀⟩ := (Quotient.mk_surjective : Function.Surjective (periodTorusProjection L₂))
    (ψ (periodTorusProjection L₁ 0))
  let f : C(ℂ, PeriodTorus L₂) :=
    ⟨ψ ∘ periodTorusProjection L₁,
      ψ.continuous.comp (periodTorusProjection_contMDiff L₁).continuous⟩
  obtain ⟨Ψ, ⟨_, hΨproj⟩, _⟩ := hcov₂.existsUnique_continuousMap_lifts f 0 z₀ hz₀
  have hproj (z : ℂ) : periodTorusProjection L₂ (Ψ z) = ψ (periodTorusProjection L₁ z) :=
    congrFun hΨproj z
  have hΨ_diff : Differentiable ℂ Ψ := by
    intro z
    let q := ψ (periodTorusProjection L₁ z)
    let e := chartAt ℂ q
    have hq : q ∈ e.source := mem_chart_source ℂ q
    have hf_at : ContinuousAt (fun w => ψ (periodTorusProjection L₁ w)) z := f.continuous.continuousAt
    have hcont : ContinuousAt (fun w => e (ψ (periodTorusProjection L₁ w)) - Ψ w) z :=
      (ContinuousAt.comp (g := e) (f := fun w => ψ (periodTorusProjection L₁ w))
        (e.continuousAt hq) hf_at).sub Ψ.continuous.continuousAt
    have hmem : ∀ᶠ w in 𝓝 z, e (ψ (periodTorusProjection L₁ w)) - Ψ w ∈ L₂.lattice := by
      filter_upwards [f.continuous.continuousAt.eventually (e.open_source.mem_nhds hq)] with w hw
      apply sub_mem_lattice_of_proj_eq L₂
      have h1 : periodTorusProjection L₂ (e (ψ (periodTorusProjection L₁ w))) =
          ψ (periodTorusProjection L₁ w) := by
        rw [← periodTorus_chart_symm_eq_projection L₂ q]
        exact e.left_inv hw
      exact h1.trans (hproj w).symm
    have hconst : ∀ᶠ w in 𝓝 z,
        e (ψ (periodTorusProjection L₁ w)) - Ψ w =
        e (ψ (periodTorusProjection L₁ z)) - Ψ z := by
      have hz_mem : e (ψ (periodTorusProjection L₁ z)) - Ψ z ∈ L₂.lattice := hmem.self_of_nhds
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
        (isOpen_discrete ({⟨e (ψ (periodTorusProjection L₁ z)) - Ψ z, hz_mem⟩} : Set L₂.lattice))
      have hU_mem : e (ψ (periodTorusProjection L₁ z)) - Ψ z ∈ U := by
        have : (⟨e (ψ (periodTorusProjection L₁ z)) - Ψ z, hz_mem⟩ : L₂.lattice) ∈
            Subtype.val ⁻¹' U := by
          rw [hU_eq]; rfl
        exact this
      filter_upwards [hmem, hcont.eventually (hU_open.mem_nhds hU_mem)] with w hwm hwU
      have hpt : (⟨e (ψ (periodTorusProjection L₁ w)) - Ψ w, hwm⟩ : L₂.lattice) ∈
          Subtype.val ⁻¹' U := hwU
      rw [hU_eq] at hpt
      exact congrArg Subtype.val hpt
    have hhol_e : DifferentiableAt ℂ (fun w => e (ψ (periodTorusProjection L₁ w))) z := by
      have he1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e q :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)) hq
      have hcomp := he1.comp z
        ((ψ.contMDiff.comp (periodTorusProjection_contMDiff L₁)).contMDiffAt (x := z))
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
    have heq_Ψ : Ψ =ᶠ[𝓝 z]
        (fun w => e (ψ (periodTorusProjection L₁ w)) - (e (ψ (periodTorusProjection L₁ z)) - Ψ z)) := by
      filter_upwards [hconst] with w hw
      linear_combination -hw
    exact (hhol_e.sub (differentiableAt_const _)).congr_of_eventuallyEq heq_Ψ
  have hshift_const (v : L₁.lattice) : ∀ z : ℂ, Ψ (z + v.1) - Ψ z = Ψ v.1 - Ψ 0 := by
    let g : ℂ → ℂ := fun z => Ψ (z + v.1) - Ψ z
    have hg_cont : Continuous g :=
      (Ψ.continuous.comp (continuous_id.add continuous_const)).sub Ψ.continuous
    have hg_mem (z : ℂ) : g z ∈ L₂.lattice := by
      apply sub_mem_lattice_of_proj_eq L₂
      rw [hproj (z + v.1), hproj z, periodTorusProjection_add_lattice L₁ z v.1 v.2]
    let g' : ℂ → L₂.lattice := fun z => ⟨g z, hg_mem z⟩
    have hg'_cont : Continuous g' := hg_cont.subtype_mk _
    have hclopen : IsClopen (g' ⁻¹' {g' 0}) :=
      ⟨(isClosed_discrete _).preimage hg'_cont, (isOpen_discrete _).preimage hg'_cont⟩
    have hne : (g' ⁻¹' {g' 0}).Nonempty := ⟨0, rfl⟩
    have hall : g' ⁻¹' {g' 0} = univ :=
      (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    intro z
    have hz : z ∈ g' ⁻¹' {g' 0} := by rw [hall]; exact mem_univ z
    have hval := congrArg Subtype.val hz
    simpa [g', g] using hval
  have hderiv_per (v : L₁.lattice) (z : ℂ) : deriv Ψ (z + v.1) = deriv Ψ z := by
    have heq : (fun w => Ψ (w + v.1)) = fun w => Ψ w + (Ψ v.1 - Ψ 0) := by
      funext w; linear_combination hshift_const v w
    have h1 : deriv (fun w => Ψ (w + v.1)) z = deriv Ψ (z + v.1) := by
      simpa [mul_one] using (deriv_comp_add_const Ψ v.1 z)
    rw [← h1, heq, deriv_add_const]
  have hderiv_diff : Differentiable ℂ (deriv Ψ) := hΨ_diff.deriv
  have hderiv_bdd : Bornology.IsBounded (range (deriv Ψ)) := by
    let K : Set ℂ :=
      (fun p : ℝ × ℝ => p.1 • L₁.ω₁ + p.2 • L₁.ω₂) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    have hK_cpt : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    have hK_bdd : Bornology.IsBounded (deriv Ψ '' K) :=
      (hK_cpt.image hderiv_diff.continuous).isBounded
    refine hK_bdd.subset ?_
    rintro _ ⟨z, rfl⟩
    let c := L₁.basis.repr z
    let s : ℝ := Int.fract (c 0)
    let t : ℝ := Int.fract (c 1)
    let w : ℂ := s • L₁.ω₁ + t • L₁.ω₂
    let n₀ : ℤ := ⌊c 0⌋
    let n₁ : ℤ := ⌊c 1⌋
    let v : ℂ := n₀ • L₁.ω₁ + n₁ • L₁.ω₂
    have hv : v ∈ L₁.lattice :=
      L₁.lattice.add_mem (L₁.lattice.smul_mem n₀ L₁.ω₁_mem_lattice)
        (L₁.lattice.smul_mem n₁ L₁.ω₂_mem_lattice)
    have hz_eq : z = w + v := by
      have hrep := L₁.basis.sum_repr z
      rw [Fin.sum_univ_two, L₁.basis_zero, L₁.basis_one] at hrep
      rw [← hrep]
      have h0 : c 0 = s + (n₀ : ℝ) := by dsimp [s, n₀]; linarith [Int.fract_add_floor (c 0)]
      have h1 : c 1 = t + (n₁ : ℝ) := by dsimp [t, n₁]; linarith [Int.fract_add_floor (c 1)]
      change c 0 • L₁.ω₁ + c 1 • L₁.ω₂ = (s • L₁.ω₁ + t • L₁.ω₂) + (n₀ • L₁.ω₁ + n₁ • L₁.ω₂)
      rw [h0, h1, add_smul, add_smul, zsmul_eq_mul, zsmul_eq_mul]
      simp only [Complex.real_smul, Complex.ofReal_intCast]
      ring
    refine ⟨w, ⟨(s, t), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩, ?_⟩
    rw [hz_eq, hderiv_per ⟨v, hv⟩ w]
  let α : ℂ := deriv Ψ 0
  let β : ℂ := Ψ 0
  have hderiv_const (z : ℂ) : deriv Ψ z = α :=
    hderiv_diff.apply_eq_apply_of_bounded hderiv_bdd z 0
  have hΨ_eq (z : ℂ) : Ψ z = α * z + β := by
    have hdiff0 : Differentiable ℂ (fun w => Ψ w - (α * w + β)) :=
      hΨ_diff.sub ((differentiable_id.const_mul α).add (differentiable_const β))
    have hder0 (w : ℂ) : deriv (fun u => Ψ u - (α * u + β)) w = 0 := by
      have h1 : HasDerivAt (fun u => Ψ u - (α * u + β)) (deriv Ψ w - (α * 1 + 0)) w :=
        (hΨ_diff w).hasDerivAt.sub (((hasDerivAt_id w).const_mul α).add (hasDerivAt_const w β))
      rw [h1.deriv, hderiv_const w]
      ring
    have hconst0 := is_const_of_deriv_eq_zero hdiff0 hder0 z 0
    simp only [mul_zero, zero_add] at hconst0
    linear_combination hconst0
  have hproj_aff (z : ℂ) : periodTorusProjection L₂ (α * z + β) = ψ (periodTorusProjection L₁ z) := by
    rw [← hΨ_eq z, hproj z]
  have hα_ne : α ≠ 0 := by
    intro h0
    obtain ⟨e, h0e, he⟩ := periodTorusProjection_isLocalHomeomorph L₁ 0
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp e.open_source 0 h0e
    let z₁ : ℂ := ((r / 2 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ e.source := hsub (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith)
    have hz₁_ne : z₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
    have hpsi_eq : ψ (periodTorusProjection L₁ z₁) = ψ (periodTorusProjection L₁ 0) := by
      rw [← hproj_aff, ← hproj_aff, h0, zero_mul, zero_mul]
    have hp_eq : periodTorusProjection L₁ z₁ = periodTorusProjection L₁ 0 := ψ.injective hpsi_eq
    have he_eq : e z₁ = e 0 := by
      have h1 : periodTorusProjection L₁ z₁ = e z₁ := congrFun he z₁
      have h2 : periodTorusProjection L₁ 0 = e 0 := congrFun he 0
      rw [← h1, ← h2, hp_eq]
    exact hz₁_ne (e.injOn hz₁_mem h0e he_eq)
  have hlat (v : L₁.lattice) : α * v.1 ∈ L₂.lattice := by
    have h1 : periodTorusProjection L₂ (α * v.1 + β) = periodTorusProjection L₂ (0 + β) := by
      rw [hproj_aff v.1, zero_add]
      have h0' := hproj_aff 0
      rw [mul_zero, zero_add] at h0'
      rw [h0']
      have hp : periodTorusProjection L₁ v.1 = periodTorusProjection L₁ 0 := by
        simpa using periodTorusProjection_add_lattice L₁ 0 v.1 v.2
      rw [hp]
    have h2 := sub_mem_lattice_of_proj_eq L₂ h1
    simpa using h2
  have hmf (q : PeriodTorus L₁) : mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ q = α • ContinuousLinearMap.id ℂ ℂ := by
    let z := chartAt ℂ q q
    let q₂ := ψ q
    let e₁ := chartAt ℂ q
    let e₂ := chartAt ℂ q₂
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ q := ψ.contMDiff.mdifferentiable (by simp) q
    have h1_cont : ContinuousAt (fun w => ψ (e₁.symm w)) z :=
      ψ.continuous.continuousAt.comp (e₁.symm.continuousAt (e₁.map_source (mem_chart_source ℂ q)))
    have h2_at : ψ (e₁.symm z) = q₂ := by
      change ψ (e₁.symm (e₁ q)) = ψ q
      rw [e₁.left_inv (mem_chart_source ℂ q)]
    have hcont : ContinuousAt (fun w => e₂ (ψ (e₁.symm w)) - (α * w + β)) z :=
      ((e₂.continuousAt (by rw [h2_at]; exact mem_chart_source ℂ q₂)).comp h1_cont).sub
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    have hmem : ∀ᶠ w in 𝓝 z, e₂ (ψ (e₁.symm w)) - (α * w + β) ∈ L₂.lattice := by
      filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source ℂ q)),
        h1_cont.eventually (e₂.open_source.mem_nhds (by dsimp only; rw [h2_at]; exact mem_chart_source ℂ q₂))] with w hw1 hw2
      apply sub_mem_lattice_of_proj_eq L₂
      have hL : periodTorusProjection L₂ (e₂ (ψ (e₁.symm w))) = ψ (e₁.symm w) := by
        rw [← periodTorus_chart_symm_eq_projection L₂ q₂]
        exact e₂.left_inv hw2
      rw [hL, hproj_aff w]
      dsimp only [e₁]
      rw [← periodTorus_chart_symm_eq_projection L₁ q]
    have hconst : ∀ᶠ w in 𝓝 z,
        e₂ (ψ (e₁.symm w)) - (α * w + β) = e₂ (ψ (e₁.symm z)) - (α * z + β) := by
      have hz_mem : e₂ (ψ (e₁.symm z)) - (α * z + β) ∈ L₂.lattice := hmem.self_of_nhds
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
        (isOpen_discrete ({⟨e₂ (ψ (e₁.symm z)) - (α * z + β), hz_mem⟩} : Set L₂.lattice))
      have hU_mem : e₂ (ψ (e₁.symm z)) - (α * z + β) ∈ U := by
        have : (⟨e₂ (ψ (e₁.symm z)) - (α * z + β), hz_mem⟩ : L₂.lattice) ∈ Subtype.val ⁻¹' U := by
          rw [hU_eq]; rfl
        exact this
      filter_upwards [hmem, hcont.eventually (hU_open.mem_nhds hU_mem)] with w hwm hwU
      have hpt : (⟨e₂ (ψ (e₁.symm w)) - (α * w + β), hwm⟩ : L₂.lattice) ∈ Subtype.val ⁻¹' U := hwU
      rw [hU_eq] at hpt
      exact congrArg Subtype.val hpt
    let c₀ : ℂ := β + (e₂ (ψ (e₁.symm z)) - (α * z + β))
    have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) q ψ =ᶠ[𝓝 z] (fun w => α * w + c₀) := by
      filter_upwards [hconst] with w hw
      change e₂ (ψ (e₁.symm w)) = α * w + c₀
      dsimp only [c₀]
      linear_combination hw
    simp only [mfderiv, hmd, ↓reduceIte, mfld_simps, fderivWithin_univ]
    change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) q ψ) z = α • ContinuousLinearMap.id ℂ ℂ
    rw [hev.fderiv_eq]
    have hd : HasDerivAt (fun w : ℂ => α * w + c₀) α z := by
      have h1 : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
      have h2 : HasDerivAt (fun w : ℂ => α * w) (α * 1) z := h1.const_mul α
      have h3 : HasDerivAt (fun w : ℂ => α * w + c₀) (α * 1 + 0) z := h2.add (hasDerivAt_const z c₀)
      simpa only [mul_one, add_zero] using h3
    rw [hd.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change v * α = α * v
    exact mul_comm v α
  exact ⟨α, β, hα_ne, hproj_aff, hlat, hmf⟩

private theorem zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;> decide

private theorem paritySign_add_zmod2 (x y : ZMod 2) :
    paritySign (x + y) = paritySign x * paritySign y := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    simp [paritySign, h2]

/-- Biholomorphic pullback of an arbitrary smooth spin structure between period tori
transports `actualSpinQuadratic` by the induced singular-`H₁` isomorphism. -/
theorem torus_spin_biholomorphic_pullback_quadratic (L₁ L₂ : PeriodPair)
    (ψ : PeriodTorus L₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₂)
    (E : PeriodTorus L₂ → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L₂)
    (hμ : IsSurfaceSpinSquare E μ)
    (a : torusSingularH1 L₁) :
    let hμ' := paper_definition_8_1_part_2 ψ E μ hμ
    actualSpinQuadratic L₁ (BiholomorphicSpinPullbackFiber ψ E) (surfaceSpinPullbackTotal ψ E μ)
      hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1 a =
    actualSpinQuadratic L₂ E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1
      (torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph a) := by
  intro hμ'
  obtain ⟨α, β, hα_ne, hproj, hlat, hmf⟩ := torus_biholomorphism_affine_lift L₁ L₂ ψ
  obtain ⟨s, hs⟩ := complex_exists_sq α
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; exact hα_ne hs.symm
  let χ₂ := actualSpinCharacter L₂ E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1
  let G₂ := actualSpinModel L₂ E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1
  have hG₂lin := actualSpinModel_linear L₂ E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1
  have hG₂sq := actualSpinModel_square L₂ E μ hμ.2.2.2.continuous hμ.1 hμ.2.1 hμ.2.2.1
  choose g₂ hg₂ using hG₂lin
  have hG₂i (z : PeriodTorus L₂) (v : E z) : G₂.symm ⟨z, v⟩ = ⟨z, (g₂ z).symm v⟩ := by
    apply G₂.injective
    rw [G₂.apply_symm_apply, hg₂ z, (g₂ z).apply_symm_apply]
  let χ₁ : L₁.lattice →+ ZMod 2 :=
    { toFun := fun v => χ₂ ⟨α * v.1, hlat v⟩
      map_zero' := by
        have : (⟨α * (0 : L₁.lattice).1, hlat 0⟩ : L₂.lattice) = 0 := Subtype.ext (by simp)
        rw [this, map_zero]
      map_add' := fun u v => by
        have : (⟨α * (u + v).1, hlat (u + v)⟩ : L₂.lattice) =
            ⟨α * u.1, hlat u⟩ + ⟨α * v.1, hlat v⟩ := Subtype.ext (by simp [mul_add])
        rw [this, map_add] }
  have hshift_mem (q : PeriodTorus L₁) :
      α * chartAt ℂ q q + β - chartAt ℂ (ψ q) (ψ q) ∈ L₂.lattice := by
    apply sub_mem_lattice_of_proj_eq L₂
    rw [hproj, periodTorus_chart_representative L₁ q, periodTorus_chart_representative L₂ (ψ q)]
  let σ (q : PeriodTorus L₁) : ℂ :=
    paritySign (χ₂ ⟨α * chartAt ℂ q q + β - chartAt ℂ (ψ q) (ψ q), hshift_mem q⟩)
  have hσ_sq (q : PeriodTorus L₁) : σ q ^ 2 = 1 := paritySign_sq _
  have hσ_mul (q : PeriodTorus L₁) : σ q * σ q = 1 := by simpa [sq] using hσ_sq q
  have hloc_const (q₀ : PeriodTorus L₁) :
      ∃ c : ℂ, ∀ᶠ q in 𝓝 q₀,
        paritySign (χ₂ (multiplierChartShift L₂ (ψ q) (ψ q₀) (ψ q))) * σ q *
          paritySign (χ₁ (multiplierChartShift L₁ q₀ q q)) = c := by
    have hmem_lat (q : PeriodTorus L₁) :
        α * multiplierChartLift L₁ q₀ q + β - multiplierChartLift L₂ (ψ q₀) (ψ q) ∈ L₂.lattice := by
      apply sub_mem_lattice_of_proj_eq L₂
      rw [hproj, multiplierChartLift_proj L₁ q₀ q, multiplierChartLift_proj L₂ (ψ q₀) (ψ q)]
    let δ : PeriodTorus L₁ → L₂.lattice := fun q =>
      ⟨α * multiplierChartLift L₁ q₀ q + β - multiplierChartLift L₂ (ψ q₀) (ψ q), hmem_lat q⟩
    have hδ_cont : ContinuousAt δ q₀ := by
      have hc₁ : ContinuousAt (multiplierChartLift L₁ q₀) q₀ :=
        ((chartAt ℂ q₀).continuousAt (mem_chart_source ℂ q₀)).congr_of_eventuallyEq
          (multiplierChartLift_on_chart L₁ (mem_chart_source ℂ q₀))
      have hc₂ : ContinuousAt (fun q => multiplierChartLift L₂ (ψ q₀) (ψ q)) q₀ :=
        (((chartAt ℂ (ψ q₀)).continuousAt (mem_chart_source ℂ (ψ q₀))).congr_of_eventuallyEq
          (multiplierChartLift_on_chart L₂ (mem_chart_source ℂ (ψ q₀)))).comp
          ψ.continuous.continuousAt
      exact IsInducing.subtypeVal.continuousAt_iff.mpr
        (((continuousAt_const.mul hc₁).add continuousAt_const).sub hc₂)
    have hδ_ev : ∀ᶠ q in 𝓝 q₀, δ q = δ q₀ :=
      hδ_cont.eventually (isOpen_discrete ({δ q₀} : Set L₂.lattice) |>.mem_nhds rfl)
    have hid (q : PeriodTorus L₁) :
        paritySign (χ₂ (multiplierChartShift L₂ (ψ q) (ψ q₀) (ψ q))) * σ q *
          paritySign (χ₁ (multiplierChartShift L₁ q₀ q q)) =
        paritySign (χ₂ (δ q)) := by
      have hlat_eq :
          (⟨α * chartAt ℂ q q + β - chartAt ℂ (ψ q) (ψ q), hshift_mem q⟩ : L₂.lattice) -
          multiplierChartShift L₂ (ψ q) (ψ q₀) (ψ q) -
          ⟨α * (multiplierChartShift L₁ q₀ q q).1, hlat _⟩ = δ q := by
        apply Subtype.ext
        have hlift1 : multiplierChartLift L₁ q q = chartAt ℂ q q := by
          simp [multiplierChartLift, mem_chart_source ℂ q]
        have hlift2 : multiplierChartLift L₂ (ψ q) (ψ q) = chartAt ℂ (ψ q) (ψ q) := by
          simp [multiplierChartLift, mem_chart_source ℂ (ψ q)]
        change (α * chartAt ℂ q q + β - chartAt ℂ (ψ q) (ψ q)) -
            (multiplierChartLift L₂ (ψ q₀) (ψ q) - multiplierChartLift L₂ (ψ q) (ψ q)) -
            α * (multiplierChartLift L₁ q q - multiplierChartLift L₁ q₀ q) =
          α * multiplierChartLift L₁ q₀ q + β - multiplierChartLift L₂ (ψ q₀) (ψ q)
        rw [hlift1, hlift2]
        ring
      have hχ_eq : χ₂ (multiplierChartShift L₂ (ψ q) (ψ q₀) (ψ q)) +
          χ₂ ⟨α * chartAt ℂ q q + β - chartAt ℂ (ψ q) (ψ q), hshift_mem q⟩ +
          χ₁ (multiplierChartShift L₁ q₀ q q) = χ₂ (δ q) := by
        rw [← hlat_eq, map_sub, map_sub, zmod2_sub_eq_add, zmod2_sub_eq_add]
        dsimp only [χ₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        ring
      rw [← hχ_eq, paritySign_add_zmod2, paritySign_add_zmod2]
    refine ⟨paritySign (χ₂ (δ q₀)), ?_⟩
    filter_upwards [hδ_ev] with q hq
    rw [hid q, hq]
  let H0_to : (analyticMultiplierBundleCore L₁ χ₁).TotalSpace →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) :=
    fun v => ⟨v.1, ((σ v.1 * s⁻¹) * (show ℂ from v.2) : ℂ)⟩
  let H0_inv : Bundle.TotalSpace ℂ
      (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) →
      (analyticMultiplierBundleCore L₁ χ₁).TotalSpace :=
    fun v => ⟨v.1, ((σ v.1 * s) * (show ℂ from v.2) : ℂ)⟩
  have hH0_cont : Continuous H0_to := by
    rw [continuous_iff_continuousAt]
    intro v₀
    let q₀ := v₀.1
    obtain ⟨c, hc⟩ := hloc_const q₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj ℂ _).continuousAt, ?_⟩
    have hcoord : ContinuousAt
        (fun v : (analyticMultiplierBundleCore L₁ χ₁).TotalSpace =>
          ((analyticMultiplierBundleCore L₁ χ₁).localTriv q₀ v).2) v₀ :=
      ((FiberBundle.continuousAt_totalSpace ℂ _).mp continuousAt_id).2
    have hconst_mul : ContinuousAt
        (fun v : (analyticMultiplierBundleCore L₁ χ₁).TotalSpace =>
          (c * s⁻¹) * ((analyticMultiplierBundleCore L₁ χ₁).localTriv q₀ v).2) v₀ :=
      continuousAt_const.mul hcoord
    refine hconst_mul.congr_of_eventuallyEq ?_
    filter_upwards [(FiberBundle.continuous_proj ℂ _).continuousAt.eventually hc] with v hv
    change paritySign (χ₂ (multiplierChartShift L₂ (ψ v.1) (ψ q₀) (ψ v.1))) *
        ((σ v.1 * s⁻¹) * (show ℂ from v.2)) =
      (c * s⁻¹) * (paritySign (χ₁ (multiplierChartShift L₁ v.1 q₀ v.1)) * (show ℂ from v.2))
    have hrev : multiplierChartShift L₁ v.1 q₀ v.1 = -multiplierChartShift L₁ q₀ v.1 v.1 := by
      apply Subtype.ext
      change multiplierChartLift L₁ q₀ v.1 - multiplierChartLift L₁ v.1 v.1 =
        -(multiplierChartLift L₁ v.1 v.1 - multiplierChartLift L₁ q₀ v.1)
      ring
    have hχrev : χ₁ (multiplierChartShift L₁ v.1 q₀ v.1) = χ₁ (multiplierChartShift L₁ q₀ v.1 v.1) := by
      rw [hrev, map_neg]
      rcases zmod_two_cases (χ₁ (multiplierChartShift L₁ q₀ v.1 v.1)) with h | h <;> simp [h]
    rw [hχrev, ← hv]
    have hsq1 : paritySign (χ₁ (multiplierChartShift L₁ q₀ v.1 v.1)) *
        paritySign (χ₁ (multiplierChartShift L₁ q₀ v.1 v.1)) = 1 := by
      simpa [sq] using paritySign_sq (χ₁ (multiplierChartShift L₁ q₀ v.1 v.1))
    linear_combination -(paritySign (χ₂ (multiplierChartShift L₂ (ψ v.1) (ψ q₀) (ψ v.1))) *
      σ v.1 * s⁻¹ * (show ℂ from v.2)) * hsq1
  have hH0i_cont : Continuous H0_inv := by
    rw [continuous_iff_continuousAt]
    intro v₀
    let q₀ := v₀.1
    obtain ⟨c, hc⟩ := hloc_const q₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj ℂ _).continuousAt, ?_⟩
    have hcoord : ContinuousAt
        (fun v : Bundle.TotalSpace ℂ
            (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) =>
          (trivializationAt ℂ
            (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) q₀ v).2) v₀ :=
      ((FiberBundle.continuousAt_totalSpace ℂ _).mp continuousAt_id).2
    have hconst_mul : ContinuousAt
        (fun v : Bundle.TotalSpace ℂ
            (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) =>
          (c * s) * (trivializationAt ℂ
            (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) q₀ v).2) v₀ :=
      continuousAt_const.mul hcoord
    refine hconst_mul.congr_of_eventuallyEq ?_
    filter_upwards [(FiberBundle.continuous_proj ℂ _).continuousAt.eventually hc] with v hv
    change paritySign (χ₁ (multiplierChartShift L₁ v.1 q₀ v.1)) *
        ((σ v.1 * s) * (show ℂ from v.2)) =
      (c * s) * (paritySign (χ₂ (multiplierChartShift L₂ (ψ v.1) (ψ q₀) (ψ v.1))) * (show ℂ from v.2))
    have hrev : multiplierChartShift L₁ v.1 q₀ v.1 = -multiplierChartShift L₁ q₀ v.1 v.1 := by
      apply Subtype.ext
      change multiplierChartLift L₁ q₀ v.1 - multiplierChartLift L₁ v.1 v.1 =
        -(multiplierChartLift L₁ v.1 v.1 - multiplierChartLift L₁ q₀ v.1)
      ring
    have hχrev : χ₁ (multiplierChartShift L₁ v.1 q₀ v.1) = χ₁ (multiplierChartShift L₁ q₀ v.1 v.1) := by
      rw [hrev, map_neg]
      rcases zmod_two_cases (χ₁ (multiplierChartShift L₁ q₀ v.1 v.1)) with h | h <;> simp [h]
    rw [hχrev, ← hv]
    have hsq2 : paritySign (χ₂ (multiplierChartShift L₂ (ψ v.1) (ψ q₀) (ψ v.1))) *
        paritySign (χ₂ (multiplierChartShift L₂ (ψ v.1) (ψ q₀) (ψ v.1))) = 1 := by
      simpa [sq] using paritySign_sq (χ₂ (multiplierChartShift L₂ (ψ v.1) (ψ q₀) (ψ v.1)))
    linear_combination -(σ v.1 * paritySign (χ₁ (multiplierChartShift L₁ q₀ v.1 v.1)) * s *
      (show ℂ from v.2)) * hsq2
  let H0 : (analyticMultiplierBundleCore L₁ χ₁).TotalSpace ≃ₜ
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) :=
    { toFun := H0_to
      invFun := H0_inv
      left_inv := fun ⟨q, w⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by
        change (σ q * s) * ((σ q * s⁻¹) * (show ℂ from w)) = (show ℂ from w)
        calc (σ q * s) * ((σ q * s⁻¹) * (show ℂ from w))
            = (σ q * σ q) * (s * s⁻¹) * (show ℂ from w) := by ring
          _ = 1 * 1 * (show ℂ from w) := by rw [hσ_mul q, mul_inv_cancel₀ hs_ne]
          _ = (show ℂ from w) := by ring))
      right_inv := fun ⟨q, w⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by
        change (σ q * s⁻¹) * ((σ q * s) * (show ℂ from w)) = (show ℂ from w)
        calc (σ q * s⁻¹) * ((σ q * s) * (show ℂ from w))
            = (σ q * σ q) * (s⁻¹ * s) * (show ℂ from w) := by ring
          _ = 1 * 1 * (show ℂ from w) := by rw [hσ_mul q, inv_mul_cancel₀ hs_ne]
          _ = (show ℂ from w) := by ring))
      continuous_toFun := hH0_cont
      continuous_invFun := hH0i_cont }
  let P2_to : Bundle.TotalSpace ℂ
      (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) →
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ E) :=
    fun v => ⟨v.1, g₂ (ψ v.1) v.2⟩
  let P2_inv : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ E) →
      Bundle.TotalSpace ℂ
        (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) :=
    fun v => ⟨v.1, (g₂ (ψ v.1)).symm v.2⟩
  have hP2_cont : Continuous P2_to := by
    rw [continuous_iff_continuousAt]
    intro v
    have hcomp : ContinuousAt (fun x : Bundle.TotalSpace ℂ
        (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) =>
        G₂ ⟨ψ x.1, x.2⟩) v := by
      have hproj_c : Continuous (fun x : Bundle.TotalSpace ℂ
          (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) =>
          (⟨ψ x.1, x.2⟩ : (analyticMultiplierBundleCore L₂ χ₂).TotalSpace)) := by
        rw [continuous_iff_continuousAt]
        intro x
        rw [FiberBundle.continuousAt_totalSpace]
        exact ⟨ψ.continuous.continuousAt.comp (FiberBundle.continuous_proj ℂ _).continuousAt,
          ((FiberBundle.continuousAt_totalSpace ℂ _).mp continuousAt_id).2⟩
      exact G₂.continuous.continuousAt.comp hproj_c.continuousAt
    have h2 := ((FiberBundle.continuousAt_totalSpace ℂ _).mp hcomp).2
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj ℂ _).continuousAt, ?_⟩
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    have hGx : G₂ ⟨ψ x.1, x.2⟩ = ⟨ψ x.1, g₂ (ψ x.1) x.2⟩ := hg₂ (ψ x.1) x.2
    have hGv : (G₂ ⟨ψ v.1, v.2⟩).1 = ψ v.1 := by rw [hg₂ (ψ v.1) v.2]
    change (trivializationAt ℂ E (ψ v.1) ⟨ψ x.1, g₂ (ψ x.1) x.2⟩).2 =
      (trivializationAt ℂ E (G₂ ⟨ψ v.1, v.2⟩).1 (G₂ ⟨ψ x.1, x.2⟩)).2
    rw [hGv, hGx]
  have hP2i_cont : Continuous P2_inv := by
    rw [continuous_iff_continuousAt]
    intro v
    have hcomp : ContinuousAt (fun x : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ E) =>
        G₂.symm ⟨ψ x.1, x.2⟩) v := by
      have hproj_c : Continuous (fun x : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ E) =>
          (⟨ψ x.1, x.2⟩ : Bundle.TotalSpace ℂ E)) :=
        (biholomorphicSpinPullback_total_smooth ψ E).continuous
      exact G₂.symm.continuous.continuousAt.comp hproj_c.continuousAt
    have h2 := ((FiberBundle.continuousAt_totalSpace ℂ _).mp hcomp).2
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj ℂ _).continuousAt, ?_⟩
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    let xw : E (ψ x.1) := x.2
    let vw : E (ψ v.1) := v.2
    have hGx : G₂.symm ⟨ψ x.1, xw⟩ = ⟨ψ x.1, (g₂ (ψ x.1)).symm xw⟩ := hG₂i (ψ x.1) xw
    have hGv : (G₂.symm ⟨ψ v.1, vw⟩).1 = ψ v.1 := by rw [hG₂i (ψ v.1) vw]
    change (trivializationAt ℂ (analyticMultiplierBundleCore L₂ χ₂).Fiber (ψ v.1)
        ⟨ψ x.1, (g₂ (ψ x.1)).symm xw⟩).2 =
      (trivializationAt ℂ (analyticMultiplierBundleCore L₂ χ₂).Fiber (G₂.symm ⟨ψ v.1, vw⟩).1
        (G₂.symm ⟨ψ x.1, xw⟩)).2
    rw [hGv, hGx]
  let P2 : Bundle.TotalSpace ℂ
      (BiholomorphicSpinPullbackFiber ψ (analyticMultiplierBundleCore L₂ χ₂).Fiber) ≃ₜ
      Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber ψ E) :=
    { toFun := P2_to
      invFun := P2_inv
      left_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((g₂ (ψ v.1)).symm_apply_apply v.2))
      right_inv := fun v => Bundle.TotalSpace.ext rfl (heq_of_eq ((g₂ (ψ v.1)).apply_symm_apply v.2))
      continuous_toFun := hP2_cont
      continuous_invFun := hP2i_cont }
  let G₁ := H0.trans P2
  have hG₁sq (v : (analyticMultiplierBundleCore L₁ χ₁).TotalSpace) :
      surfaceSpinPullbackTotal ψ E μ (G₁ v) = multiplierSpinCotangentMap L₁ χ₁ v := by
    cases v with
    | mk q w =>
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      let w₂ : (analyticMultiplierBundleCore L₂ χ₂).Fiber (ψ q) := (σ q * s⁻¹) * (show ℂ from w)
      have hμ2 : μ ⟨ψ q, g₂ (ψ q) w₂⟩ = multiplierSpinCotangentMap L₂ χ₂ ⟨ψ q, w₂⟩ := by
        rw [← hg₂ (ψ q) w₂]; exact hG₂sq ⟨ψ q, w₂⟩
      have hμ2f : (show ℂ →L[ℂ] ℂ from (μ ⟨ψ q, g₂ (ψ q) w₂⟩).2) =
          (show ℂ from w₂) ^ 2 • ContinuousLinearMap.id ℂ ℂ :=
        congrArg (fun p : TorusCotangentTotal L₂ => (show ℂ →L[ℂ] ℂ from p.2)) hμ2
      change (show ℂ →L[ℂ] ℂ from (μ ⟨ψ q, g₂ (ψ q) w₂⟩).2).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ q) =
        (show ℂ from w) ^ 2 • ContinuousLinearMap.id ℂ ℂ
      rw [hμ2f, hmf q]
      apply ContinuousLinearMap.ext
      intro (z : ℂ)
      change ((σ q * s⁻¹) * (show ℂ from w)) ^ 2 * (α * z) = (show ℂ from w) ^ 2 * z
      calc ((σ q * s⁻¹) * (show ℂ from w)) ^ 2 * (α * z)
          = σ q ^ 2 * (s⁻¹ ^ 2 * α) * (show ℂ from w) ^ 2 * z := by ring
        _ = 1 * (s⁻¹ ^ 2 * s ^ 2) * (show ℂ from w) ^ 2 * z := by rw [hσ_sq q, hs]
        _ = 1 * ((s⁻¹ * s) ^ 2) * (show ℂ from w) ^ 2 * z := by ring
        _ = (show ℂ from w) ^ 2 * z := by rw [inv_mul_cancel₀ hs_ne]; ring
  have hq₁ := actualSpinQuadratic_model_independent L₁ (BiholomorphicSpinPullbackFiber ψ E)
    (surfaceSpinPullbackTotal ψ E μ) hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1 χ₁ G₁ hG₁sq
  rw [congrFun hq₁ a]
  change torusHomologySpinQuadratic L₁ χ₁ a =
    torusHomologySpinQuadratic L₂ χ₂ (torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph a)
  have hchar_gen (i : Fin 2) :
      singularHomologyCharacter L₂ χ₂
        (torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph (torusH1Generator L₁ i)) =
      singularHomologyCharacter L₁ χ₁ (torusH1Generator L₁ i) := by
    rw [torusH1Generator_character]
    let ν := periodGeneratorPeriod L₁ i
    have hmap : torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph (torusH1Generator L₁ i) =
        torusLoopHomologyClass L₂ ((torusStraightLoop L₁ ν).map ψ.continuous) :=
      geometricLoopHomologyClass_map ⟨ψ, ψ.continuous⟩ (torusStraightLoop L₁ ν)
    rw [hmap]
    have hβ : ψ (periodTorusProjection L₁ 0) = periodTorusProjection L₂ β := by
      have h0 := hproj 0
      rw [mul_zero, zero_add] at h0
      exact h0.symm
    let γ₂ : Path (periodTorusProjection L₂ β) (periodTorusProjection L₂ β) :=
      ((torusStraightLoop L₁ ν).map ψ.continuous).cast hβ.symm hβ.symm
    have hcongr : torusLoopHomologyClass L₂ ((torusStraightLoop L₁ ν).map ψ.continuous) =
        torusLoopHomologyClass L₂ γ₂ :=
      torusLoopHomologyClass_congr L₂ _ γ₂ (fun _ => rfl)
    rw [hcongr]
    let lift : C(unitInterval, ℂ) :=
      ⟨fun t => α * ((t.1 : ℝ) • ν.1) + β,
        (continuous_const.mul (continuous_subtype_val.smul continuous_const)).add continuous_const⟩
    have hlift_proj : periodTorusProjection L₂ ∘ lift = γ₂ :=
      funext fun t => hproj ((t.1 : ℝ) • ν.1)
    have h0 : lift 0 = β := by simp [lift]
    have h1 : lift 1 = β + (⟨α * ν.1, hlat ν⟩ : L₂.lattice).1 := by
      simp [lift, add_comm]
    exact torusLoopHomologyClass_character_lift L₂ χ₂ β γ₂ lift hlift_proj h0 ⟨α * ν.1, hlat ν⟩ h1
  have hchar_all :
      singularHomologyCharacter L₂ χ₂ (torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph a) =
      singularHomologyCharacter L₁ χ₁ a := by
    have hrep := torusH1Coordinates_leftInverse L₁ a
    rw [← hrep]
    change singularHomologyCharacter L₂ χ₂
        (torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph
          ((torusSingularH1Equiv L₁ a).1 • torusH1Generator L₁ 0 +
           (torusSingularH1Equiv L₁ a).2 • torusH1Generator L₁ 1)) =
      singularHomologyCharacter L₁ χ₁
        ((torusSingularH1Equiv L₁ a).1 • torusH1Generator L₁ 0 +
         (torusSingularH1Equiv L₁ a).2 • torusH1Generator L₁ 1)
    simp only [map_add, map_smul, hchar_gen]
  unfold torusHomologySpinQuadratic
  rw [hchar_all]
  have hz : torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph a = 0 ↔ a = 0 :=
    (torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph).map_eq_zero_iff
  by_cases ha : a = 0
  · simp [ha]
  · have hne : torusHomeomorphSingularH1Equiv L₁ L₂ ψ.toHomeomorph a ≠ 0 := by
      rwa [ne_eq, hz]
    simp [ha, hne]

end TorusBiholomorphism

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torus_biholomorphism_affine_lift
#print axioms TwoAxisHelicoid.Paper.torus_spin_biholomorphic_pullback_quadratic
