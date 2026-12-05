import TwoAxisHelicoid.PaperAHolomorphicHalfPlaneBranchInAGenuinePunctureGivesAnActualLocalHomeomorphismAndAProperClosedSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology
/-- One genuine inverse half-plane sheet of a multiple physical height
pole remains disjoint from the entire high component of the marked
positive material ray. This separation holds at every parameter value. -/
theorem a_multiple_physical_height_pole_has_a_proper_noncritical_halfplane_sheet_separate_from_a_whole_positive_material_ray
    {M:Type*}[TopologicalSpace M][T2Space M][CompactlyCoherentSpace M]
    (E:PuncturedComplexEnd M)(h:M→ℝ)(ch:Continuous h)(F:ℂ→ℂ)(mer:MeromorphicAt F 0)
    {n:ℕ}(degree:1<n)(order:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (realpart:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=h (E.coord.symm z))
    (ray:ℝ→M)(cont:Continuous ray)(mark:∀t:ℝ,h (ray t)=t):
    ∃(B:ℝ)(J:ℂ→M),0<B ∧ IsLocalHomeomorphOn J {w:ℂ|B<w.re} ∧ InjOn J {w:ℂ|B<w.re} ∧
      (∀b:ℝ,B<b→IsProperMap (fun w:{w:ℂ|b≤w.re}=>J w.val)) ∧
      (∀w:ℂ,B<w.re→J w∈E.coord.source ∧ h (J w)=w.re ∧ F (E.coord (J w))=w ∧
          AnalyticAt ℂ (E.coord ∘ J) w ∧ deriv (E.coord ∘ J) w≠0) ∧
      ∀w:ℂ,B<w.re→∀t:ℝ,B<t→J w∉connectedComponentIn {p:M|B<h p} (ray t):=by
  have hn:0<n:=by omega
  obtain ⟨B,Q,bp,qcont,root,sheets⟩:=a_physical_pole_supplies_all_root_of_unity_sheets_and_a_continuous_distinguishing_label E h ch F mer hn order realpart
  let U:Set M:={p|B<h p}
  have finite(SetA:Set M)(sub:SetA⊆U):(Q '' SetA).Finite:=by
    apply (Polynomial.nthRootsFinset n (1:ℂ)).finite_toSet.subset
    rintro _ ⟨x,hx,rfl⟩
    exact (Polynomial.mem_nthRootsFinset hn _).mpr (root x (sub hx))
  have same(SetA:Set M)(pre:IsPreconnected SetA)(sub:SetA⊆U):
      (Q '' SetA).Subsingleton:=(pre.image Q (qcont.mono sub)).isDiscrete_iff_subsingleton.mp (finite SetA sub).isDiscrete
  have incl:ray '' Ioi B⊆U:=by rintro _ ⟨t,ht,rfl⟩;change B<h (ray t);rwa [mark]
  let c:=Q (ray (B+1))
  have fixed(t:ℝ)(tb:B<t):Q (ray t)=c:=same _ (isPreconnected_Ioi.image ray cont.continuousOn) incl
    (mem_image_of_mem Q (mem_image_of_mem ray tb)) (mem_image_of_mem Q (mem_image_of_mem ray (show B<B+1 by linarith)))
  let ζ:=exp (2*(Real.pi:ℂ)*I/n)
  have prim:IsPrimitiveRoot ζ n:=Complex.isPrimitiveRoot_exp n hn.ne'
  have diff:ζ≠1:=by
    intro e
    have dvd:=prim.dvd_of_pow_eq_one 1 (by simp [e])
    exact degree.not_ge (Nat.le_of_dvd (by decide) dvd)
  obtain ⟨v,vn,other⟩:∃v:ℂ,v^n=1 ∧ v≠c:=by
    by_cases eq:c=1
    · exact ⟨ζ,prim.pow_eq_one,eq ▸ diff⟩
    · exact ⟨1,one_pow _,Ne.symm eq⟩
  obtain ⟨J,escape,data⟩:=sheets v vn
  obtain ⟨localJ,closed⟩:=a_holomorphic_noncritical_branch_at_a_physical_puncture_is_open_and_its_closed_halfplanes_are_proper E J escape
    (fun w hw=>⟨(data w hw).1,(data w hw).2.2.2.2⟩)
  refine ⟨B,J,bp,localJ,?_,closed,?_,?_⟩
  · intro u hu w hw jw
    exact (data u hu).2.2.2.1.symm.trans ((congrArg (fun p:M=>F (E.coord p)) jw).trans (data w hw).2.2.2.1)
  · intro w hw
    obtain ⟨s,hv,_,f,a,d⟩:=data w hw
    exact ⟨s,hv,f,a,d⟩
  · intro w hw t ht joined
    have tr:ray t∈U:=incl (mem_image_of_mem ray ht)
    have eq:=same (connectedComponentIn U (ray t)) isPreconnected_connectedComponentIn (connectedComponentIn_subset U (ray t))
      (mem_image_of_mem Q joined) (mem_image_of_mem Q (mem_connectedComponentIn tr))
    exact other (((data w hw).2.2.1).symm.trans (eq.trans (fixed t ht)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_multiple_physical_height_pole_has_a_proper_noncritical_halfplane_sheet_separate_from_a_whole_positive_material_ray
