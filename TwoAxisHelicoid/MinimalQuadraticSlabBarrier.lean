import TwoAxisHelicoid.ConformalQuadraticBarrier
import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.LocalMinimumLaplacian

namespace TwoAxisHelicoid
open Complex Matrix Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

/-- The quadratic thin-slab barrier on actual Euclidean coordinate
vectors. The dot product, rather than the coordinate sup norm, gives
the physical squared distance. -/
noncomputable def quadraticSlabBarrier (V P : Fin 3 → ℝ) : ℝ :=
  P ⬝ᵥ P-3*(V ⬝ᵥ P)*(V ⬝ᵥ P)

theorem quadraticSlabBarrier_analyticAt {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (analytic : AnalyticAt ℝ X z) (V : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun w => quadraticSlabBarrier V (X w)) z := by
  have q := (spatialDotBilinear.analyticAt_bilinear (X z,X z)).comp₂ analytic analytic
  have h := (spatialDotBilinear V).analyticAt (X z) |>.comp analytic
  exact q.sub ((analyticAt_const.mul h).mul h)

/-- A regular conformal harmonic surface cannot have an interior
minimum of the quadratic barrier where physical distance exceeds
three times the absolute height. No curvature hypothesis is used. -/
theorem minimal_quadratic_slab_no_local_minimum {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (harmonic : HarmonicAt X z)
    (conformal : ConformalCoordinateDerivatives X z)
    (regular : Function.Injective (fderiv ℝ X z))
    {V : Fin 3 → ℝ} (unit : V ⬝ᵥ V=1)
    (thin : 9*(V ⬝ᵥ X z)^2<X z ⬝ᵥ X z) :
    ¬IsLocalMin (fun w => quadraticSlabBarrier V (X w)) z := by
  intro minimum
  have analytic : AnalyticAt ℝ X z := analyticAt_pi_iff.mpr fun j =>
    _root_.HarmonicAt.analyticAt (harmonic.comp_CLM (ContinuousLinearMap.proj j))
  let Q := fun w => X w ⬝ᵥ X w
  let H := fun w => V ⬝ᵥ X w
  have aq : AnalyticAt ℝ Q z :=
    (spatialDotBilinear.analyticAt_bilinear (X z,X z)).comp₂ analytic analytic
  have ah : AnalyticAt ℝ H z := (spatialDotBilinear V).analyticAt (X z) |>.comp analytic
  have hh : HarmonicAt H z := harmonic.comp_CLM (spatialDotBilinear V)
  have dh := (spatialDotBilinear V).hasFDerivAt.comp z analytic.differentiableAt.hasFDerivAt
  have dq := spatialDotBilinear.hasFDerivAt_of_bilinear
    analytic.differentiableAt.hasFDerivAt analytic.differentiableAt.hasFDerivAt
  have critical (v : ℂ) : (X z-(3*(V ⬝ᵥ X z)) • V) ⬝ᵥ planePartial v X z=0 := by
    have df := dq.sub ((dh.const_mul 3).mul dh)
    have zero := congrArg (fun D : ℂ →L[ℝ] ℝ => D v) (minimum.hasFDerivAt_eq_zero df)
    change X z ⬝ᵥ planePartial v X z+planePartial v X z ⬝ᵥ X z-
      (3*(V ⬝ᵥ X z)*(V ⬝ᵥ planePartial v X z)+
        (V ⬝ᵥ X z)*(3*(V ⬝ᵥ planePartial v X z)))=0 at zero
    rw [dotProduct_comm (planePartial v X z) (X z)] at zero
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    linarith
  have heightDerivative (v : ℂ) : planePartial v H z=V ⬝ᵥ planePartial v X z :=
    congrArg (fun D : ℂ →L[ℝ] ℝ => D v) dh.fderiv
  have lap : (Δ (fun w => quadraticSlabBarrier V (X w))) z=
      2*(planePartial 1 X z ⬝ᵥ planePartial 1 X z+
          planePartial I X z ⬝ᵥ planePartial I X z)-
        6*((V ⬝ᵥ planePartial 1 X z)^2+(V ⬝ᵥ planePartial I X z)^2) := by
    have asq := ah.mul ah
    have asm : AnalyticAt ℝ ((3:ℝ) • (fun w => H w*H w)) z := asq.const_smul
    have eq : (fun w => quadraticSlabBarrier V (X w))=
        Q-(3:ℝ) • (fun w => H w*H w) := by funext w; dsimp [quadraticSlabBarrier,Q,H]; ring
    have cq : ContDiffAt ℝ 2 Q z := aq.contDiffAt
    have csq : ContDiffAt ℝ 2 (fun w => H w*H w) z := asq.contDiffAt
    have csm : ContDiffAt ℝ 2 ((3:ℝ) • (fun w => H w*H w)) z := asm.contDiffAt
    rw [eq,cq.laplacian_sub csm,laplacian_smul (3:ℝ) csq]
    change (Δ (fun w => X w ⬝ᵥ X w)) z-3*(Δ (fun w => H w*H w)) z=_
    rw [spatial_laplacian_dot analytic analytic,laplacian_mul_plane ah ah,
      harmonic.2.self_of_nhds,hh.2.self_of_nhds,heightDerivative,heightDerivative]
    simp only [Pi.zero_apply,dotProduct_zero,zero_dotProduct,mul_zero,add_zero,zero_add]
    ring
  rcases harmonicChartNormal_data analytic conformal regular with
    ⟨_,positive,equal,orth,_,normal,normalA,normalB⟩
  have negative := conformal_quadratic_slab_trace_negative positive rfl equal.symm orth
    normal normalA normalB unit (critical 1) (critical I) thin
  have nonnegative := analytic_plane_laplacian_nonnegative_at_minimum
    (quadraticSlabBarrier_analyticAt analytic V) minimum
  rw [lap,←equal] at nonnegative
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_quadratic_slab_no_local_minimum
