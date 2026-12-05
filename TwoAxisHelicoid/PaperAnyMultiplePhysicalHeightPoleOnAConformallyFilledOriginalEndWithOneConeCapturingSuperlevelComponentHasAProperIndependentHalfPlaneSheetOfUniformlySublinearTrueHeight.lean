import TwoAxisHelicoid.PaperAHolomorphicHalfPlaneBranchInAGenuinePunctureGivesAnActualLocalHomeomorphismAndAProperClosedSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology
/-- A multiple physical height pole produces a true upper half-plane
sheet whose spatial height is uniformly sublinear. The positive cone
component can be chosen separately for each floor. -/
theorem if_one_positive_component_above_every_floor_captures_the_ends_of_all_cones_then_a_multiple_physical_height_pole_has_a_genuine_proper_halfplane_sheet_of_uniformly_sublinear_height
    {M:Type*}[TopologicalSpace M][T2Space M][CompactlyCoherentSpace M]
    (E:PuncturedComplexEnd M)(h:M→ℝ)(ch:Continuous h)(F:ℂ→ℂ)(mer:MeromorphicAt F 0)
    {n:ℕ}(degree:1<n)(order:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (realpart:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=h (E.coord.symm z))
    (size:M→ℝ)(capture:∀B:ℝ,∃o:M,B<h o ∧ ∀K:ℝ,∃T>0,∀p:M,T≤h p → size p≤K*h p → p∈connectedComponentIn {v:M|B<h v} o):
    ∃(B:ℝ)(J:ℂ→M),0<B ∧ IsLocalHomeomorphOn J {w:ℂ|B<w.re} ∧ InjOn J {w:ℂ|B<w.re} ∧
      (∀b:ℝ,B<b→IsProperMap (fun w:{w:ℂ|b≤w.re}=>J w.val)) ∧
      (∀w:ℂ,B<w.re→J w∈E.coord.source ∧ h (J w)=w.re ∧ F (E.coord (J w))=w ∧
          AnalyticAt ℂ (E.coord ∘ J) w ∧ deriv (E.coord ∘ J) w≠0) ∧
      ∀ε>0,∃R>0,∀w:ℂ,B<w.re → R≤size (J w) → |w.re|<ε*size (J w):=by
  have hn:0<n:=by omega
  obtain ⟨B,Q,bp,qcont,root,sheets⟩:=a_physical_pole_supplies_all_root_of_unity_sheets_and_a_continuous_distinguishing_label E h ch F mer hn order realpart
  let U:Set M:={p|B<h p}
  have finite(SetA:Set M)(sub:SetA⊆U):(Q '' SetA).Finite:=by
    apply (Polynomial.nthRootsFinset n (1:ℂ)).finite_toSet.subset
    rintro _ ⟨x,hx,rfl⟩
    exact (Polynomial.mem_nthRootsFinset hn _).mpr (root x (sub hx))
  have same(SetA:Set M)(pre:IsPreconnected SetA)(sub:SetA⊆U):
      (Q '' SetA).Subsingleton:=(pre.image Q (qcont.mono sub)).isDiscrete_iff_subsingleton.mp (finite SetA sub).isDiscrete
  obtain ⟨o,ob,tail⟩:=capture B
  let c:=Q o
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
  · intro ε ep
    obtain ⟨T,tp,get⟩:=tail ε⁻¹
    refine ⟨(T+1)/ε,by positivity,?_⟩
    intro w hw far
    have high:h (J w)=w.re:=(data w hw).2.1
    rw [abs_of_pos (bp.trans hw)]
    by_contra! bad
    have huge:T≤h (J w):=by have e:=(div_le_iff₀ ep).mp far;rw [high];linarith only [bad,e,mul_comm ε (size (J w))]
    have sz:size (J w)≤ε⁻¹*h (J w):=by rw [high,←div_eq_inv_mul];apply (le_div_iff₀ ep).mpr;simpa only [mul_comm ε] using bad
    have joined:=get (J w) huge sz
    have eq:=same (connectedComponentIn U o) isPreconnected_connectedComponentIn (connectedComponentIn_subset U o) (mem_image_of_mem Q joined) (mem_image_of_mem Q (mem_connectedComponentIn ob))
    exact other (((data w hw).2.2.1).symm.trans eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_one_positive_component_above_every_floor_captures_the_ends_of_all_cones_then_a_multiple_physical_height_pole_has_a_genuine_proper_halfplane_sheet_of_uniformly_sublinear_height
