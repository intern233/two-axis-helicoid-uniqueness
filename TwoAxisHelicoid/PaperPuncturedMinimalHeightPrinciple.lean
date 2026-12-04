import TwoAxisHelicoid.PaperPuncturedLogBarrier
import TwoAxisHelicoid.PaperPuncturedShellMinimum
import TwoAxisHelicoid.PaperPhysicalLogRadiusExactTilt

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- Compact closed Euclidean shells and actual local minimal plaques give a
height minimum principle even with the origin deleted. The plaques need only
exist at points strictly inside the outer sphere. -/
theorem punctured_minimal_height_minimum (F:Set E3) (T:E3→L[ℝ]ℝ) {R L b:ℝ}
    (compact:∀ r:ℝ,0<r → IsCompact {q:E3 | q∈F ∧ r≤‖q‖^2 ∧ ‖q‖^2≤R})
    (lower:∀ q∈F,q≠0 → ‖q‖^2≤R → L≤T q)
    (boundary:∀ q∈F,‖q‖^2=R → b≤T q)
    (plaque:∀ q∈F,q≠0 → ‖q‖^2<R →
      ∃ X:ℂ→E3,X 0=q ∧ (∀ᶠ z in 𝓝 0,X z∈F) ∧ HarmonicAt X 0 ∧
        (⟪fderiv ℝ X 0 1,fderiv ℝ X 0 I⟫=0 ∧ ‖fderiv ℝ X 0 1‖=‖fderiv ℝ X 0 I‖) ∧
        Injective (fderiv ℝ X 0)) :
    ∀ q∈F,q≠0 → ‖q‖^2≤R → b≤T q := by
  have ne {q:E3} (h:0<‖q‖^2) : q≠0 := by rintro rfl; simp at h
  apply fun q hq hn hr => punctured_shell_minimum F (fun y=>‖y‖^2) T (continuous_norm.pow 2) T.continuous compact
    (fun y yf yp yr => lower y yf (ne yp) yr) boundary ?_ q hq (sq_pos_of_pos (norm_pos_iff.mpr hn)) hr
  intro ε ep y yf yp yr hm
  obtain ⟨X,e,inside,harm,iso,im⟩:=plaque y yf (ne yp) yr
  have t:Tendsto X (𝓝 0) (𝓝[F] y):=tendsto_nhdsWithin_iff.mpr ⟨e ▸ harm.1.continuousAt,inside⟩
  have localMin:IsLocalMin (fun w=>T (X w)-ε*(Real.log (‖X w‖^2)+‖X w‖^2)) 0:=by
    change ∀ᶠ w in 𝓝 0,T (X 0)-ε*(Real.log (‖X 0‖^2)+‖X 0‖^2)≤_
    rw [e]; exact t.eventually hm
  let Y:=surfaceCartesianEquiv ∘ X
  obtain ⟨hy,conf⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
  have dY:fderiv ℝ Y 0=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ X 0):=by
    change fderiv ℝ (surfaceCartesianEquiv.toContinuousLinearMap ∘ X) 0=_
    exact (surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 (harm.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have yi:Injective (fderiv ℝ Y 0):=by rw [dY]; exact surfaceCartesianEquiv.injective.comp im
  have sq (w:ℂ):Y w ⬝ᵥ Y w=‖X w‖^2:=by
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  apply punctured_log_barrier_no_local_min hy conf yi (by rw [sq,e]; exact yp) (harm.comp_CLM T) ep
  change IsLocalMin (fun w=>T (X w)-ε*(Real.log (Y w ⬝ᵥ Y w)+(Y w ⬝ᵥ Y w))) 0
  simpa only [sq] using localMin

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_minimal_height_minimum

