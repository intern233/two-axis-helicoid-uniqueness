import TwoAxisHelicoid.PaperProjectedEmbeddedPathSpeed
import TwoAxisHelicoid.PaperRadialExponentialFluxBound

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Control of the projected tangent norm along a genuine lift of the
outward exponential ray gives a uniform bound for the physical flux
increment in terms of the two Euclidean radii. -/
theorem positive_radial_curve_flux_increment (Z:ℂ→E3)(γ:ℝ→E3)(P:E3→L[ℝ]ℂ)(φ:E3→ℝ)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧ Injective (fderiv ℝ Z z))
    (cy:Continuous γ)(mem:∀t,γ t∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (cφ:ContinuousOn φ (range (fun w:complexUnitDisk=>Z (w:ℂ))))
    (law:∀t,ContDiffAt ℝ ∞ γ t→DifferentiableAt ℝ (φ ∘ γ) t ∧ |deriv (φ ∘ γ) t|≤‖deriv γ t‖)
    (p:ℂ)(pr:∀t:ℝ,0≤t→P (γ t)=Real.exp t • p)(D:ℝ)
    (bound:∀t:ℝ,0<t→∀z∈complexUnitDisk,Z z=γ t→∀v:ℂ,‖fderiv ℝ Z z v‖≤D*‖P (fderiv ℝ Z z v)‖)
    {t:ℝ}(ht:0≤t):|φ (γ t)-φ (γ 0)|≤D*(‖P (γ t)‖-‖p‖):=by
  let f:=φ ∘ γ
  have cf:Continuous f:=(continuousOn_iff_continuous_domRestrict.mp cφ).comp (cy.subtype_mk mem)
  have df(q:ℝ)(pq:0<q):DifferentiableAt ℝ f q ∧ |deriv f q|≤(D*‖p‖)*Real.exp q:=by
    have germ:(P ∘ γ)=ᶠ[𝓝 q] (fun t:ℝ=>Real.exp t • p):=by
      filter_upwards [lt_mem_nhds pq] with t pt using pr t pt.le
    have der:HasDerivAt (P ∘ γ) (Real.exp q • p) q:=((Real.hasDerivAt_exp q).smul_const p).congr_of_eventuallyEq germ
    have smooth:ContDiffAt ℝ ∞ (P ∘ γ) q:=(Real.contDiff_exp.smul contDiff_const).contDiffAt.congr_of_eventuallyEq germ
    obtain ⟨sg,speed⟩:=embedded_disk_projected_path_speed Z γ P emb geo cy mem smooth (bound q pq)
    obtain ⟨dif,bd⟩:=law q sg
    refine ⟨dif,(bd.trans speed).trans_eq ?_⟩
    rw [der.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    ring
  have res:=radial_exponential_flux_difference f (D*‖p‖) cf.continuousOn df ht
  rw [pr t ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact res.trans_eq (by ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_radial_curve_flux_increment
