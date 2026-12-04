import TwoAxisHelicoid.PaperPointedJetCompactness
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology Function
open scoped Topology ContDiff

/-- Smooth pointed compactness of parametrizations defined on expanding coordinate
disks. Every derivative converges along the original ultrafilter. The total
extensions outside the disks have no regularity requirement. -/
theorem smooth_pointed_limit_of_eventual_jet_bounds
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (l : Ultrafilter ι) (F : ι → ℂ → V)
    (smooth : ∀ R : ℝ, 0 < R → ∀ᶠ j in (l : Filter ι),
      ∀ z ∈ ball (0 : ℂ) R, ContDiffAt ℝ ∞ (F j) z)
    (bounds : ∀ k : ℕ, ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ᶠ j in (l : Filter ι),
      ∀ z ∈ ball (0 : ℂ) R, ‖iteratedFDeriv ℝ k (F j) z‖ ≤ B) :
    ∃ g : ℂ → V, ContDiff ℝ ∞ g ∧ TendstoLocallyUniformly F g (l : Filter ι) ∧
      ∀ k : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ k (F j))
        (iteratedFDeriv ℝ k g) (l : Filter ι) := by
  let J := fun k : ℕ => (ℂ [×k]→L[ℝ] V)
  have fd (k : ℕ) : FiniteDimensional ℝ (J k) := by
    induction k with
    | zero =>
      let e := continuousMultilinearCurryFin0 ℝ ℂ V
      exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
    | succ k ih =>
      let _ : FiniteDimensional ℝ (ℂ [×k]→L[ℝ] V) := ih
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => ℂ) V
      let _ : FiniteDimensional ℝ (ℂ →L[ℝ] (ℂ [×k]→L[ℝ] V)) := ContinuousLinearMap.finiteDimensional
      exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  have hk (k : ℕ) : (k : ℕ∞ω) < (∞ : ℕ∞ω) := by exact_mod_cast ENat.natCast_lt_top k
  have hj (k : ℕ) : ∃ P : ℂ → J k, TendstoLocallyUniformly
      (fun j => iteratedFDeriv ℝ k (F j)) P (l : Filter ι) := by
    let _ := fd k
    apply locally_uniform_limit_of_eventual_C1_bounds
    intro R hR
    obtain ⟨a, ha⟩ := bounds k R hR
    obtain ⟨b, hb⟩ := bounds (k+1) R hR
    refine ⟨max 0 (max a b), le_max_left _ _, ?_⟩
    filter_upwards [ha,hb,smooth R hR] with j ja jb js z hz
    refine ⟨(ja z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (js z hz).differentiableAt_iteratedFDeriv (hk k), ?_⟩
    rw [norm_fderiv_iteratedFDeriv]
    exact (jb z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  choose P hP using hj
  let C := fun k : ℕ => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => ℂ) V
  have deriv (k : ℕ) (x : ℂ) : HasFDerivAt (P k) (C k (P (k+1) x)) x := by
    have hu := (C k).isometry.uniformContinuous.comp_tendstoLocallyUniformly (hP (k+1))
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun j => iteratedFDeriv ℝ k (F j)) (tendstoLocallyUniformly_iff_filter.mp hu x)
    · let R := ‖x‖+1
      have hx : x ∈ ball (0 : ℂ) R := by simp [R]
      have h := (smooth R (by dsimp [R]; positivity)).prod_mk (isOpen_ball.mem_nhds hx)
      filter_upwards [h] with p hp
      exact ((hp.1 _ hp.2).differentiableAt_iteratedFDeriv (hk k)).hasFDerivAt
    · exact .of_forall fun y => ((hP k).tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ y)
  let e := continuousMultilinearCurryFin0 ℝ ℂ V
  let g := e ∘ P 0
  have eqP (k : ℕ) : iteratedFDeriv ℝ k g = P k := by
    induction k with
    | zero =>
      funext x
      change e.symm (e (P 0 x)) = _
      exact e.symm_apply_apply _
    | succ k ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      change (C k).symm (fderiv ℝ (P k) x) = P (k+1) x
      rw [(deriv k x).fderiv]
      exact (C k).symm_apply_apply _
  refine ⟨g, contDiff_of_differentiable_iteratedFDeriv (fun k _ => ?_), ?_, fun k => (eqP k) ▸ hP k⟩
  · rw [eqP k]
    exact fun x => (deriv k x).differentiableAt
  · have h := e.isometry.uniformContinuous.comp_tendstoLocallyUniformly (hP 0)
    exact h

#print axioms smooth_pointed_limit_of_eventual_jet_bounds
end TwoAxisHelicoid.Paper
