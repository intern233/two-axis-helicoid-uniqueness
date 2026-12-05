import TwoAxisHelicoid.PaperOffCoreHeightCompanionGrowsOnEverySection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology
/-- Clipping a holomorphic coordinate inside a fixed radius produces an entire
closed material level beyond that radius. The conjugate coordinate cannot
have a maximum on a compact component of this level, even at branch points. -/
theorem an_unbounded_component_of_a_holomorphic_end_coordinate_has_a_closed_connected_noncompact_material_level_away_from_the_core
    {M:Type*}[TopologicalSpace M][T2Space M](g:M→ℝ)(gc:Continuous g)(r:ℝ)(W:M→ℂ)
    (cont:ContinuousOn W {q|r≤g q})(B:ℝ)(cap:∀q,g q=r→|(W q).re|≤B)
    (unbound:∀A:ℝ,∃q,r≤g q ∧ A < |(W q).re|)
    (germs:∀q,r<g q→∃e:OpenPartialHomeomorph M ℂ,q∈e.source ∧ AnalyticAt ℂ (W ∘ e.symm) (e q) ∧
      ¬∀ᶠ z in 𝓝 (e q),W (e.symm z)=W q):
    ∃(C:Set M)(c:ℝ),IsClosed C ∧ IsConnected C ∧ ¬IsCompact C ∧ ∀q∈C,r<g q ∧ (W q).re=c := by
  classical
  obtain ⟨p,far,big⟩:=unbound (max B 0)
  let c:=(W p).re
  have nz:c≠0:=abs_pos.mp ((le_max_right B 0).trans_lt big)
  let F:=fun q:M=>if r≤g q then W q else 0
  let h:=fun q:M=>(F q).re
  let E:=h ⁻¹' {c}
  have region:E={q|r≤g q} ∩ (fun q=>(W q).re) ⁻¹' {c}:=by
    ext q
    by_cases inside:r≤g q
    · simp [E,h,F,inside]
    · simp [E,h,F,inside,Ne.symm nz]
  have ec:IsClosed E:=region ▸ (continuous_re.comp_continuousOn cont).preimage_isClosed_of_isClosed (isClosed_le continuous_const gc) isClosed_singleton
  have pe:p∈E:=by rw [region];exact ⟨far,rfl⟩
  have deep(q:M)(qe:q∈E):r<g q ∧ (W q).re=c:=by
    rw [region] at qe
    have val:(W q).re=c:=qe.2
    refine ⟨lt_of_le_of_ne qe.1 (fun eq=>?_),val⟩
    have cb:=cap q eq.symm
    rw [val] at cb
    exact ((le_max_left B 0).trans_lt big).not_ge cb
  let C:=connectedComponentIn E p
  have subset:C⊆E:=connectedComponentIn_subset _ _
  have cc:IsClosed C:=by
    dsimp only [C]
    rw [connectedComponentIn_eq_image pe]
    exact ec.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  refine ⟨C,c,cc,⟨⟨p,mem_connectedComponentIn pe⟩,isPreconnected_connectedComponentIn⟩,?_,fun q hq=>deep q (subset hq)⟩
  intro compact
  have cw:ContinuousOn (fun q=>(F q).im) C:=by
    have raw:ContinuousOn (fun q=>(W q).im) C:=continuous_im.comp_continuousOn (cont.mono fun q hq=>(deep q (subset hq)).1.le)
    exact raw.congr (fun q hq=>by simp only [F,(deep q (subset hq)).1.le,ite_true])
  obtain ⟨q,qc,maximum⟩:=compact.exists_isMaxOn ⟨p,mem_connectedComponentIn pe⟩ cw
  have qfar:=(deep q (subset qc)).1
  obtain ⟨e,src,an,nc⟩:=germs q qfar
  have fEq:F =ᶠ[𝓝 q] W:=by
    filter_upwards [gc.continuousAt.tendsto.eventually_const_lt qfar] with u hu
    simp only [F,hu.le,ite_true]
  have same:F ∘ e.symm =ᶠ[𝓝 (e q)] W ∘ e.symm:=by
    have tend:Tendsto e.symm (𝓝 (e q)) (𝓝 q):=by simpa only [e.left_inv src] using (e.continuousAt_symm (e.map_source src)).tendsto
    exact tend.eventually fEq
  have af:AnalyticAt ℂ (F ∘ e.symm) (e q):=an.congr same.symm
  have nf:¬∀ᶠ z in 𝓝 (e q),F (e.symm z)=F q:=by
    intro bad
    apply nc
    filter_upwards [same,bad] with z ez bz
    exact ez.symm.trans (bz.trans fEq.self_of_nhds)
  obtain ⟨x,xc,increase⟩:=actual_complex_height_conjugate_increases_in_same_component (fun _=>rfl) (show q∈connectedComponentIn (h ⁻¹' {c}) p from qc) e src af nf
  exact increase.not_ge (maximum xc)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_unbounded_component_of_a_holomorphic_end_coordinate_has_a_closed_connected_noncompact_material_level_away_from_the_core
