import TwoAxisHelicoid.PaperFiniteSignedNodalDomainsBoundEveryExactHeightFiberIncludingEveryCriticalPoint
import Mathlib.Analysis.Complex.OpenMapping
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric Function InnerProductSpace
open scoped Topology

/-- An arbitrary topological parametrization of a planar material
patch of a genuine analytic height inherits every power chart and
the open mapping property. Finite positive and negative nodal domains
therefore bound its entire exact complex fiber, with no regular-value
qualification. -/
theorem finite_signed_nodal_domains_on_a_planar_patch_of_a_nonconstant_holomorphic_height_give_finite_full_fibers
    {Ω:Set ℂ}(conn:IsPreconnected Ω)(H:ℂ→ℂ)(an:AnalyticOnNhd ℂ H Ω)
    (non:∃a∈Ω,∃b∈Ω,H a≠H b)(f:Schoenflies.Plane→ℂ)(fe:IsOpenEmbedding f)(within:range f⊆Ω)(w:ℂ)
    (plus:((connectedComponentIn {z:Schoenflies.Plane | w.re < (H (f z)).re}) '' {z | w.re < (H (f z)).re}).Finite)
    (minus:((connectedComponentIn {z:Schoenflies.Plane | (H (f z)).re < w.re}) '' {z | (H (f z)).re < w.re}).Finite):
    {p:Schoenflies.Plane | H (f p)=w}.Finite:=by
  have hm:∀D⊆Ω,IsOpen D→IsOpen (H '' D):=by
    apply (an.is_constant_or_isOpen conn).resolve_left
    obtain ⟨a,aa,b,bb,diff⟩:=non
    rintro ⟨c,all⟩
    exact diff ((all a aa).trans (all b bb).symm)
  let G:=H ∘ f
  have gc:Continuous G:=continuous_iff_continuousAt.mpr fun p=>(an _ (within (mem_range_self p))).continuousAt.comp fe.continuous.continuousAt
  have go:IsOpenMap G:=by
    intro Z zo
    rw [show G '' Z=H '' (f '' Z) from (image_image H f Z).symm]
    exact hm _ ((image_subset_range f Z).trans within) (fe.isOpenMap _ zo)
  apply on_a_plane_with_harmonic_power_charts_finite_signed_nodal_domains_force_every_exact_complex_height_fiber_to_be_finite G gc go w _ plus minus
  intro p _
  let e:=fe.toOpenPartialHomeomorph f
  have ps:p∈e.source:=mem_univ p
  have fp:e p=f p:=rfl
  have law: (fun y=>(G y).re) ∘ e.symm=ᶠ[𝓝 (e p)]fun z=>(H z).re:=by
    filter_upwards [e.open_target.mem_nhds (e.map_source ps)] with z zt
    change (H (e (e.symm z))).re=(H z).re
    rw [e.right_inv zt]
  have hh:HarmonicAt ((fun y=>(G y).re) ∘ e.symm) (e p):=(harmonicAt_congr_nhds law).mpr (_root_.AnalyticAt.harmonicAt_re (an _ (within (mem_range_self p))))
  apply local_power_chart_of_harmonic_height (fun y=>(G y).re) p e ps hh
  intro top
  let h:=fun y=>(G y).re
  obtain ⟨V,all,vop,vp⟩:=_root_.mem_nhds_iff.mp (show ∀ᶠ y in 𝓝 p,h y≤h p from top)
  have oph:IsOpenMap h:=Complex.isOpenMap_re.comp go
  obtain ⟨r,rp,small⟩:=Metric.isOpen_iff.mp (oph _ vop) _ (mem_image_of_mem h vp)
  have sm:h p+r/2∈ball (h p) r:=by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos rp)];exact half_lt_self rp
  obtain ⟨q,qV,hv⟩:=small sm
  have bound:=all qV
  change h q≤h p at bound
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_signed_nodal_domains_on_a_planar_patch_of_a_nonconstant_holomorphic_height_give_finite_full_fibers
