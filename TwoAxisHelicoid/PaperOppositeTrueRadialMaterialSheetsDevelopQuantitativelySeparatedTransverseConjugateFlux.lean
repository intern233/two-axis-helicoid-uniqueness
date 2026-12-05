import TwoAxisHelicoid.PaperTheSignedTransverseCompanionDerivativeOnAGenuineContinuousRadialMaterialLift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

private theorem abs_transverse_difference (x y k l:ℝ)(sg:x*y<0) :
    |x|≤|-(1+k^2)*x- -(1+l^2)*y|:=by
  rcases mul_neg_iff.mp sg with ⟨xp,yn⟩|⟨xn,yp⟩
  · rw [abs_of_pos xp]
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_nonneg (sq_nonneg k) xp.le,mul_nonpos_of_nonneg_of_nonpos (show 0≤1+l^2 by positivity) yn.le]
  · rw [abs_of_neg xn]
    apply le_trans _ (le_abs_self _)
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) xn.le,mul_nonneg (show 0≤1+l^2 by positivity) yp.le]

/-- A lower normal-angle bound is needed on just the primary material
sheet. The common original conjugate separates by at least that bound
times the radial displacement. The geometric end hypotheses are used
pointwise on the selected interval. -/
theorem every_pair_of_genuine_oppositely_oriented_radial_material_sheets_has_linear_transverse_conjugate_flux_separation
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}
    (normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    {a:ℝ}(ha:0<a)(b d m:E3)(mu:‖m‖=1)(du:‖d‖=1)(orth:inner ℝ d m=0)
    (p q:ℝ→s.carrier)(h j:ℝ→ℝ){lo hi c:ℝ}(range:lo<hi)
    (cp:∀r∈Icc lo hi,ContinuousAt p r ∧ ContinuousAt q r ∧ ContinuousAt h r ∧ ContinuousAt j r)
    (off:∀r∈Icc lo hi,p r∉K ∧ q r∉K)
    (proj:∀r∈Icc lo hi,∀ᶠ t in 𝓝 r,
      a • coordinateToEuclidean (s.position (p t))=b+t • d+h t • m ∧
      a • coordinateToEuclidean (s.position (q t))=b+t • d+j t • m)
    (opp:∀r∈Icc lo hi,inner ℝ (ν (coordinateToEuclidean (s.position (p r)))) m*
      inner ℝ (ν (coordinateToEuclidean (s.position (q r)))) m<0)
    (tilt:∀r∈Ioo lo hi,c≤|inner ℝ (ν (coordinateToEuclidean (s.position (p r)))) m|) :
    let B:=coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv d)
    let δ:=fun r=>inner ℝ B (a • coordinateToEuclidean (Q (p r)))-inner ℝ B (a • coordinateToEuclidean (Q (q r)))
    c*(hi-lo)≤|δ hi-δ lo| := by
  intro B δ
  let n:=fun u:s.carrier=>inner ℝ (ν (coordinateToEuclidean (s.position u))) m
  let v:=fun r=> -(1+(deriv h r)^2)*n (p r)- -(1+(deriv j r)^2)*n (q r)
  have rate(r:ℝ)(hr:r∈Icc lo hi):HasDerivAt δ (v r) r:=by
    obtain ⟨rp,rq,rh,rj⟩:=cp r hr
    obtain ⟨op,oq⟩:=off r hr
    have sg:=opp r hr
    have np:inner ℝ m (ν (coordinateToEuclidean (s.position (p r))))≠0:=by
      rw [real_inner_comm];exact left_ne_zero_of_mul (ne_of_lt sg)
    have nq:inner ℝ m (ν (coordinateToEuclidean (s.position (q r))))≠0:=by
      rw [real_inner_comm];exact right_ne_zero_of_mul (ne_of_lt sg)
    exact (the_true_conjugate_of_a_continuous_radial_material_graph_has_signed_transverse_real_derivative s normal law ha b d m mu du orth op rp rh np ((proj r hr).mono (fun _ e=>e.1))).sub
      (the_true_conjugate_of_a_continuous_radial_material_graph_has_signed_transverse_real_derivative s normal law ha b d m mu du orth oq rq rj nq ((proj r hr).mono (fun _ e=>e.2)))
  obtain ⟨r,hr,slope⟩:=exists_hasDerivAt_eq_slope δ v range (fun t ht=>(rate t ht).continuousAt.continuousWithinAt)
    (fun t ht=>rate t (Ioo_subset_Icc_self ht))
  have bound:= (tilt r hr).trans (abs_transverse_difference (n (p r)) (n (q r)) (deriv h r) (deriv j r) (opp r (Ioo_subset_Icc_self hr)))
  change c≤|v r| at bound
  rw [slope,abs_div,abs_of_pos (sub_pos.mpr range)] at bound
  exact (le_div_iff₀ (sub_pos.mpr range)).mp bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_pair_of_genuine_oppositely_oriented_radial_material_sheets_has_linear_transverse_conjugate_flux_separation

