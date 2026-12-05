import TwoAxisHelicoid.PaperPositiveDegreeLocalHeightPowerChartsGiveSignedNodalAccessEvenAtCriticalSamples
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology

/-- Finite positive and negative nodal domains in a topological plane force every complex fiber on that real height to be finite, including all of its critical points. The only local input is the ordinary positive-degree harmonic power chart. -/
theorem on_a_plane_with_harmonic_power_charts_finite_signed_nodal_domains_force_every_exact_complex_height_fiber_to_be_finite
    (H:Schoenflies.Plane→ℂ)(cont:Continuous H)(oh:IsOpenMap H)(w:ℂ)
    (charts:∀p:Schoenflies.Plane,H p=w→∃(e:OpenPartialHomeomorph Schoenflies.Plane ℂ)(n:ℕ),0<n ∧ p∈e.source ∧ e p=0 ∧
      ∀ᶠ q in 𝓝 p,(H q).re=(H p).re+(e q^n).re)
    (plus:((connectedComponentIn {z:Schoenflies.Plane | w.re < (H z).re}) '' {z | w.re < (H z).re}).Finite)
    (minus:((connectedComponentIn {z:Schoenflies.Plane | (H z).re < w.re}) '' {z | (H z).re < w.re}).Finite):
    {p:Schoenflies.Plane | H p=w}.Finite:=by
  classical
  let E:={p:Schoenflies.Plane | H p=w}
  let U:={z:Schoenflies.Plane | w.re < (H z).re}
  let V:={z:Schoenflies.Plane | (H z).re < w.re}
  have ou:IsOpen U:=isOpen_lt continuous_const (Complex.continuous_re.comp cont)
  have ov:IsOpen V:=isOpen_lt (Complex.continuous_re.comp cont) continuous_const
  let P:=connectedComponentIn U '' U
  let N:=connectedComponentIn V '' V
  have pc:P.Finite:=plus
  have nc:N.Finite:=minus
  let _:=pc.fintype
  let _:=nc.fintype
  have px(p:E):∃a∈U,∃A:Set Schoenflies.Plane,Schoenflies.IsArcBetween A p.val a ∧ A\{p.val}⊆connectedComponentIn U a:=by
    have pw:H p.val=w:=p.property
    obtain ⟨e,n,np,ps,p0,form⟩:=charts p pw
    simpa only [U,pw,one_mul,sub_pos] using
      a_positive_degree_local_height_power_chart_has_access_arcs_in_both_signed_nodal_domains H p.val e ps p0 np form 1 (by norm_num)
  have nx(p:E):∃a∈V,∃A:Set Schoenflies.Plane,Schoenflies.IsArcBetween A p.val a ∧ A\{p.val}⊆connectedComponentIn V a:=by
    have pw:H p.val=w:=p.property
    obtain ⟨e,n,np,ps,p0,form⟩:=charts p pw
    simpa only [V,pw,neg_one_mul,neg_pos,sub_neg] using
      a_positive_degree_local_height_power_chart_has_access_arcs_in_both_signed_nodal_domains H p.val e ps p0 np form (-1) (by norm_num)
  choose a ap A arA armA using px
  choose b bp B arB armB using nx
  let code:E→P×N:=fun p=>(⟨connectedComponentIn U (a p),mem_image_of_mem _ (ap p)⟩,⟨connectedComponentIn V (b p),mem_image_of_mem _ (bp p)⟩)
  have inj:Injective code:=by
    intro p q same
    by_contra ne
    have diff:p.val≠q.val:=fun eq=>ne (Subtype.ext eq)
    have pos:connectedComponentIn U (a p)=connectedComponentIn U (a q):=congrArg (fun v:P×N=>v.1.val) same
    have neg:connectedComponentIn V (b p)=connectedComponentIn V (b q):=congrArg (fun v:P×N=>v.2.val) same
    obtain ⟨C,arcC,plusC⟩:=two_arc_accessible_points_of_a_connected_open_plane_domain_admit_a_joining_interior_arc
      (ou.connectedComponentIn) isPreconnected_connectedComponentIn diff (by
        intro z hz
        rcases hz with rfl|rfl
        · exact ⟨a p,mem_connectedComponentIn (ap p),A p,arA p,armA p⟩
        · rw [pos];exact ⟨a q,mem_connectedComponentIn (ap q),A q,arA q,armA q⟩)
    obtain ⟨D,arcD,minusD⟩:=two_arc_accessible_points_of_a_connected_open_plane_domain_admit_a_joining_interior_arc
      (ov.connectedComponentIn) isPreconnected_connectedComponentIn diff (by
        intro z hz
        rcases hz with rfl|rfl
        · exact ⟨b p,mem_connectedComponentIn (bp p),B p,arB p,armB p⟩
        · rw [neg];exact ⟨b q,mem_connectedComponentIn (bp q),B q,arB q,armB q⟩)
    apply the_same_two_points_of_one_complex_fiber_cannot_be_joined_by_arcs_in_oppositely_signed_nodal_domains H cont oh arcC arcD (p.property.trans q.property.symm)
    · intro z hz
      rw [p.property]
      exact connectedComponentIn_subset U (a p) (plusC hz)
    · intro z hz
      rw [p.property]
      exact connectedComponentIn_subset V (b p) (minusD hz)
  let _:=Finite.of_injective code inj
  exact Set.toFinite E
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_plane_with_harmonic_power_charts_finite_signed_nodal_domains_force_every_exact_complex_height_fiber_to_be_finite
