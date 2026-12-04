import TwoAxisHelicoid.PaperCompleteAngleOrbitsOpen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- If every complete angular orbit meets a compact transversal, only
finitely many connected components occur, each orbit being precisely
one entire connected component. -/
theorem finite_angular_components_of_compact_transversal
    {M:Type*}[TopologicalSpace M][T2Space M](p:M→ℂ)(cp:Continuous p)(inj:IsLocallyInjective p)
    {r:ℝ}(rp:0<r)(normed:∀v,‖p v‖=r)(Y:M→C(ℝ,M))(base:∀v,Y v 0=v)
    (law:∀v:M,∀t:ℝ,p (Y v t)=Complex.exp ((t:ℂ)*I)*p (Y v 0))
    (K:Set M)(comp:IsCompact K)(hits:∀v:M,∃t:ℝ,Y v t∈K):
    (range (connectedComponent:M→Set M)).Finite ∧ ∀v:M,range (Y v)=connectedComponent v:=by
  classical
  let R(v:M):=range (Y v)
  have op(v:M):IsOpen (R v):=entire_angle_orbit_is_open p cp inj rp normed (Y v) (law v)
  have self(v:M):v∈R v:=⟨0,base v⟩
  have overlap {v w z:M}(a:z∈R v)(b:z∈R w):R v=R w:=by
    obtain ⟨u,hu⟩:=a
    obtain ⟨t,ht⟩:=b
    exact entire_angle_orbit_ranges_eq_of_meet p inj (Y v) (Y w) (law v) (law w) (hu.trans ht.symm)
  have cc(v:M):R v=connectedComponent v:=by
    have co:IsOpen (R v)ᶜ:=isOpen_iff_mem_nhds.mpr (fun w hw=>mem_of_superset ((op w).mem_nhds (self w)) (by
      intro z zw zv
      exact hw (overlap zv zw ▸ self w)))
    exact Subset.antisymm ((isPreconnected_range (Y v).continuous).subset_connectedComponent (self v))
      (IsClopen.connectedComponent_subset ⟨isOpen_compl_iff.mp co,op v⟩ (self v))
  obtain ⟨F,cover⟩:=comp.elim_finite_subcover R op (fun v _=>mem_iUnion.mpr ⟨v,self v⟩)
  refine ⟨(F.finite_toSet.image R).subset ?_,cc⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨t,hit⟩:=hits v
  obtain ⟨w,h⟩:=mem_iUnion.mp (cover hit)
  obtain ⟨wf,hw⟩:=mem_iUnion.mp h
  exact ⟨w,wf,(overlap hw (mem_range_self t)).trans (cc v)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_angular_components_of_compact_transversal
