import TwoAxisHelicoid.ConformalGraphDifference
import TwoAxisHelicoid.ContactProjectionMinor
import TwoAxisHelicoid.LocalMinimumLaplacian

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Matrix Laplacian InnerProductSpace
open scoped ContDiff Topology

/-- A strictly mean-convex test graph rules out a lower contact of an
actual regular harmonic conformal immersion. Regularity of the horizontal
projection is a consequence of first contact. -/
theorem strict_graph_barrier_no_minimum {X:ℂ→Fin 3→ℝ} {g:ℂ→ℝ} {z:ℂ}
    (harm:∀ j,HarmonicAt (fun w=>X w j) z) (conf:ConformalCoordinateDerivatives X z)
    (im:Injective (fderiv ℝ X z)) (ag:AnalyticAt ℝ g (spatialGraphProjection 0 1 (X z)))
    (strict:0<cartesianMinimalGraphOperator g (spatialGraphProjection 0 1 (X z))) :
    ¬ IsLocalMin (immersionGraphDifference X g) z := by
  intro hm
  let D:=fderiv ℝ X z
  let P:=spatialGraphProjection 0 1
  let G:=fderiv ℝ g (P (X z))
  have ax:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)
  have af:=immersionGraphDifference_analytic ax ag
  have d:=ax.differentiableAt.hasFDerivAt
  have dg:HasFDerivAt (immersionGraphDifference X g)
      (((ContinuousLinearMap.proj 2 : (Fin 3→ℝ)→L[ℝ]ℝ).comp D)-G.comp (P.comp D)) z :=
    ((ContinuousLinearMap.proj 2 : (Fin 3→ℝ)→L[ℝ]ℝ).hasFDerivAt.comp z d).sub
      (ag.differentiableAt.hasFDerivAt.comp z (P.hasFDerivAt.comp z d))
  have zero := dg.fderiv.symm.trans hm.fderiv_eq_zero
  have injP:Injective (P.comp D):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v eq
    apply im
    rw [map_zero]
    funext j
    fin_cases j
    · exact congrArg re eq
    · exact congrArg Complex.im eq
    · have dv:=DFunLike.congr_fun zero v
      change D v 2-G ((P.comp D) v)=0 at dv
      rw [eq,map_zero,sub_zero] at dv
      exact dv
  have J:horizontalMinor (planePartial 1 X z) (planePartial I X z)≠0:=by
    change D 1 0*D I 1-D I 0*D 1 1≠0
    rw [mul_comm (D I 0)]
    exact coordinate_minor_of_projection_injective D 0 1 injP
  have nlap:=analytic_plane_laplacian_nonnegative_at_minimum af hm
  have E:0≤planePartial 1 X z ⬝ᵥ planePartial 1 X z:=by simpa only [star_trivial] using dotProduct_star_self_nonneg (planePartial 1 X z)
  have h:=harmonic_graph_difference_equation harm conf ag
  dsimp only at h
  have pd (v:ℂ) : planePartial v (immersionGraphDifference X g) z=0:=by
    change fderiv ℝ _ z v=0
    rw [hm.fderiv_eq_zero]; rfl
  rw [pd,pd,mul_zero,mul_zero,add_zero,zero_sub] at h
  exact (not_lt_of_ge (mul_nonneg E nlap)) (h.trans_lt (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero J) strict)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strict_graph_barrier_no_minimum

