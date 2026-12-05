import TwoAxisHelicoid.PaperEveryPositiveNodalDomainOnAnActualExteriorHalfPlaneSheetMeetsAnEdgeOrTheCompactInnerArc
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology unitInterval
/-- An arbitrarily small inward deformation preserves the components of
every open set upon restriction to the interior. Compactness of a single
joining path supplies the uniform deformation time. -/
theorem inward_deformation_preserves_open_components_on_the_interior
    {D:Type*}[TopologicalSpace D][LocallyPathConnectedSpace D]
    (W:Set D)(f:unitInterval×D→D)(cf:Continuous f)(zero:∀z,f (0,z)=z)
    (into:∀t:unitInterval,0<(t:ℝ)→∀z,f (t,z)∈W)
    {O:Set D}(op:IsOpen O){x:D}(hx:x∈O∩W):
    connectedComponentIn (O∩W) x=connectedComponentIn O x∩W:=by
  apply Subset.antisymm
  · exact fun z hz=>⟨connectedComponentIn_mono x inter_subset_left hz,(connectedComponentIn_subset (O∩W) x hz).2⟩
  rintro y ⟨hy,yw⟩
  let C:=connectedComponentIn O x
  have pc:IsPathConnected C:=(op.connectedComponentIn.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr hx.1)
  obtain ⟨q,hq⟩:=pc.joinedIn x (mem_connectedComponentIn hx.1) y hy
  let F:=fun z:unitInterval×unitInterval=>f (z.1,q z.2)
  have cF:Continuous F:=cf.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
  have sub:({0}:Set unitInterval) ×ˢ (univ:Set unitInterval) ⊆ F ⁻¹' O:=by
    rintro ⟨s,i⟩ ⟨hs,_⟩
    change s=0 at hs;subst s
    change f (0,q i)∈O
    rw [zero]
    exact connectedComponentIn_subset O x (hq i)
  obtain ⟨U,V,uop,_,uz,uv,inside⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ (op.preimage cF) sub
  obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp (uop.mem_nhds (uz (mem_singleton (0:unitInterval))))
  let a:unitInterval:=⟨min (ε/2) (1/2),⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩⟩
  have ap:0<(a:ℝ):=lt_min (by linarith) (by norm_num)
  have good(s:unitInterval)(hs:s≤a)(i:unitInterval):f (s,q i)∈O:=by
    apply inside (show (s,i)∈U ×ˢ V from ⟨ball ?_,uv (mem_univ i)⟩)
    change |(s:ℝ)-0|<ε
    rw [sub_zero,abs_of_nonneg s.2.1]
    exact (show (s:ℝ)≤(a:ℝ) from hs).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let E:=O∩W
  have pushed(z:D)(i:unitInterval)(eq:q i=z)(zw:z∈W):
      f (a,z)∈connectedComponentIn E z:=by
    let g:=fun t:unitInterval=>f (t,z)
    have cg:Continuous g:=cf.comp (continuous_id.prodMk continuous_const)
    let J:=Icc (0:unitInterval) a
    have cj:IsPreconnected (g '' J):=isPreconnected_Icc.image _ cg.continuousOn
    have g0:g 0=z:=zero z
    have start:z∈g '' J:=⟨0,⟨le_rfl,(show (0:unitInterval)≤a from a.property.1)⟩,g0⟩
    apply cj.subset_connectedComponentIn start _ (mem_image_of_mem g (right_mem_Icc.mpr (show (0:unitInterval)≤a from a.property.1)))
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(show f (t,z)∈O by rw [←eq];exact good t ht.2 i),?_⟩
    by_cases e:(t:ℝ)=0
    · have et:t=0:=Subtype.ext e
      simpa only [et,g0] using zw
    · exact into t (lt_of_le_of_ne t.property.1 (Ne.symm e)) z
  let g:=fun t:unitInterval=>f (a,q t)
  have gc:Continuous g:=cf.comp (continuous_const.prodMk q.continuous)
  have gsub:range g⊆E:=by rintro _ ⟨t,rfl⟩;exact ⟨good a le_rfl t,into a ap _⟩
  have gt:=((isPreconnected_range gc).subset_connectedComponentIn (mem_range_self (0:unitInterval)) gsub) (mem_range_self (1:unitInterval))
  change f (a,q 1)∈connectedComponentIn E (f (a,q 0)) at gt
  rw [q.source,q.target] at gt
  have hx':=connectedComponentIn_eq (pushed x 0 q.source hx.2)
  have hy':=connectedComponentIn_eq (pushed y 1 q.target yw)
  have common:connectedComponentIn E x=connectedComponentIn E y:=hx'.trans ((connectedComponentIn_eq gt).trans hy'.symm)
  rw [common]
  exact mem_connectedComponentIn ⟨connectedComponentIn_subset O x hy,yw⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.inward_deformation_preserves_open_components_on_the_interior
