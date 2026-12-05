import TwoAxisHelicoid.PaperRecurrentExactHeightsInAnAnalyticCollarForceInfinitelyManyWholePlaneComponentsOutsideEachBall
import TwoAxisHelicoid.PaperAtEachPrescribedPhysicalHeightPlaneResidualExactConjugatesOccurEverywhereOnTheIdealCircle
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- In every spatial direction and outside countably many plane heights,
a nonfillable original end has infinitely many distinct whole properly
embedded plane lines outside each ball. At every specified ideal window,
infinitely many such lines attain exactly the same prescribed residual
conjugate value there. The plane heights may also meet the compact core. -/
theorem every_nonfillable_original_surface_has_infinitely_many_whole_proper_plane_lines_through_each_ideal_window_at_each_regular_height
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    letI:=S
    ∃(d:OpenPartialHomeomorph M ℂ)(r R t:ℝ)(F:E3→M→ℂ),0<r ∧ r<t ∧ t≤R ∧
      d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
      Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r) ∧
      (∀m p,(F m p).re=inner ℝ (p:E3) m) ∧
      (∀m,AnalyticOnNhd ℂ (F m ∘ d.symm) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}) ∧
      ∀m:E3,‖m‖=1→∃E:Set ℝ,E.Countable ∧ ∀c∉E,∃G:Set ℝ,IsGδ G ∧ Dense G ∧
        ∀y∈G,∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀b>r,∀B:ℝ,
        let L:={p:M|inner ℝ (p:E3) m=c}
        {C:Set L|∃p∈C,p.val∈d.source ∧ d p.val∈V ∧ ‖d p.val‖ < min t b ∧
          F m p.val=(c:ℂ)+I*(y:ℂ) ∧ C=connectedComponent p ∧ (∀q∈C,B<‖(q.val:E3)‖) ∧
          ∃k:ℝ≃ₜC,IsClosedEmbedding (fun a=>((k a).val.val:E3)) ∧ IsProperMap (fun a=>((k a).val.val:E3))}.Infinite:=by
  let _:=S
  let _:=hS.1
  obtain ⟨d,r,R,rp,rR,ad,core,target,rad,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨K,ck,W,realPart,forms⟩:=actual_end_primitives_for_prescribed_induced_structure ⟨s,hs⟩ normal hS
  obtain ⟨b,rb,off⟩:=cofinal K ck
  let t:=min R b
  have rt:r<t:=lt_min rR rb
  have tr:t≤R:=min_le_left _ _
  let F(m:E3)(p:M):=∑k,(m k:ℂ)*W k p
  have phys(m:E3)(p:M):(F m p).re=inner ℝ (p:E3) m:=by
    simp only [F,PiLp.inner_apply,Real.inner_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realPart]
    exact Finset.sum_congr rfl fun k _=>mul_comm _ _
  have hol(m:E3):AnalyticOnNhd ℂ (F m ∘ d.symm) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}:=by
    intro z hz
    have g:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (F m) (d.symm z):=
      contMDiffAt_finsetSum (fun k _=>contMDiffAt_const.mul (forms k _ (off z hz.1 (hz.2.trans_le (min_le_right _ _)))).1)
    have zt:z∈d.target:=by rw [target];exact ⟨hz.1,hz.2.trans_le tr⟩
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp z (contMDiffAt_symm_of_mem_maximalAtlas ad zt))).analyticAt
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have cm:IsClosed M:=hs ▸ emb.isClosed_range
  let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have sub:Ω⊆d.target:=fun z hz=>(Set.ext_iff.mp target _).mpr ⟨hz.1,hz.2.trans_le tr⟩
  let i(z:Ω):M:=d.symm z
  have ei:IsOpenEmbedding i:=d.symm.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion sub (op.preimage continuous_subtype_val))
  have outer:∃D:ℝ,∀p:M,D<‖(p:E3)‖→p∈range i:=by
    have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
    have subset:range i∈cocompact M:=by
      filter_upwards [src,rad.eventually (Iio_mem_nhds rt)] with p ps small
      have zz:=((Set.ext_iff.mp target _).mp (d.map_source ps)).1
      exact ⟨⟨d p,zz,small⟩,d.left_inv ps⟩
    obtain ⟨K,compact,off⟩:=mem_cocompact.mp subset
    obtain ⟨D,bd⟩:=compact.exists_bound_of_continuousOn (f:=(Subtype.val:M→E3)) continuous_subtype_val.continuousOn
    exact ⟨D,fun p large=>off (fun small=>large.not_ge (bd p small))⟩
  refine ⟨d,r,R,t,F,rp,rt,tr,ad,core,target,rad,phys,hol,?_⟩
  intro m unit
  obtain ⟨O,eq⟩:=exists_isometry_with_prescribed_third_coordinate m unit
  let h(p:M):=inner ℝ (p:E3) m
  have ch:Continuous h:=continuous_subtype_val.inner continuous_const
  let H:=F m ∘ d.symm
  have marks:=each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
    s hs j jp normal hS d rp rR ad target cofinal t rt tr O 0 H (hol m)
    (fun z _ _=>by rw [sub_zero,eq];exact phys m _)
  have ru:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have any(c:ℝ):∃z:Ω,h (i z)=c:=by
    obtain ⟨G,_,dense,each⟩:=marks c
    obtain ⟨y,hy⟩:=dense.nonempty
    obtain ⟨z,_,lo,hi,_,_,_,level,_⟩:=(each y hy (r:ℂ) ru univ univ_mem t rt 0).nonempty
    exact ⟨⟨z,lo,hi.trans_le (min_le_left _ _)⟩,by simpa only [sub_zero,eq] using level⟩
  obtain ⟨z,zero⟩:=any 0
  obtain ⟨w,one⟩:=any 1
  obtain ⟨E,count,line⟩:=recurrent_exact_heights_in_a_cofinal_analytic_collar_force_infinitely_many_whole_plane_components
    (Subtype.val:M→E3) cm.isClosedEmbedding_subtypeVal.isProperMap h ch rp H (hol m) i ei outer (fun z=>phys m _)
    ⟨z,w,by rw [zero,one];norm_num⟩
  refine ⟨E,count,?_⟩
  intro c ce
  obtain ⟨G,gd,dense,each⟩:=marks c
  refine ⟨G,gd,dense,?_⟩
  intro y gy u hu V nv b rb B L
  let P:Set Ω:={z|z.val∈V ∧ ‖z.val‖ < min t b}
  have many(D:ℝ):{z:Ω|z∈P ∧ D<‖(i z:E3)‖ ∧ H z=(c:ℂ)+I*(y:ℂ)}.Infinite:=by
    apply Set.Infinite.of_image (f:=Subtype.val)
    apply (each y gy u hu V nv b rb D).mono
    rintro z ⟨zv,lo,hi,_,_,high,_,hit⟩
    exact ⟨⟨z,lo,hi.trans_le (min_le_left _ _)⟩,⟨⟨zv,hi⟩,high,hit⟩,rfl⟩
  apply (line c ce y P many B).mono
  rintro C ⟨p,pc,⟨z,zp,wherep,hit⟩,same,far,k,pk⟩
  have dz:d p.val=z.val:=wherep ▸ d.right_inv (sub z.property)
  have cl:IsClosed L:=isClosed_singleton.preimage ch
  have cc:IsClosed C:=same ▸ isClosed_connectedComponent
  have closed:IsClosedEmbedding (fun a=>((k a).val.val:E3)):=
    cm.isClosedEmbedding_subtypeVal.comp (cl.isClosedEmbedding_subtypeVal.comp (cc.isClosedEmbedding_subtypeVal.comp k.isClosedEmbedding))
  exact ⟨p,pc,wherep ▸ d.map_target (sub z.property),dz.symm ▸ zp.1,dz.symm ▸ zp.2,wherep ▸ hit,same,far,k,closed,pk⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonfillable_original_surface_has_infinitely_many_whole_proper_plane_lines_through_each_ideal_window_at_each_regular_height

