import TwoAxisHelicoid.PaperEveryNonfillableOriginalSurfaceHasInfinitelyManyWholeProperPlaneSectionsAtEveryRegularHeightThroughEachIdealWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace
def directionalComplexHeightOnOriginalCollar (W:Fin 3→ℂ→ℂ)(m:E3)(z:ℂ):ℂ:=∑k,(m k:ℂ)*W k z
/-- One cofinal physical chart and one analytic vector represent all directional height functions simultaneously. -/
structure OriginalSphereCountingCollar (M:Set E3) where
  region : Set ℂ
  open_region : IsOpen region
  connected_region : IsPreconnected region
  X : ℂ→E3
  embedding : IsEmbedding (fun z:region=>X z.val)
  inside : ∀z∈region,X z∈M
  bound : ℝ
  outer : ∀p∈M,bound < ‖p‖ → ∃z∈region,X z=p
  W : Fin 3→ℂ→ℂ
  analytic : ∀k,AnalyticOnNhd ℂ (W k) region
  physical : ∀m:E3,∀z∈region,(directionalComplexHeightOnOriginalCollar W m z).re=inner ℝ (X z) m
  exact_fibers : ∀m:E3,‖m‖=1 → ∀c:ℝ,∃y:ℝ,{z:ℂ|z∈region ∧ directionalComplexHeightOnOriginalCollar W m z=(c:ℂ)+I*(y:ℂ)}.Infinite
theorem a_nonfillable_original_surface_supplies_one_common_holomorphic_linear_height_collar_with_infinite_exact_fibers_in_every_spatial_direction
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    Nonempty (OriginalSphereCountingCollar M):=by
  obtain ⟨s,hs⟩:=raw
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

  obtain ⟨D,bd⟩:=outer
  refine ⟨⟨Ω,op,complex_open_annulus_isPreconnected rp.le,(fun z=>(d.symm z:E3)),cm.isClosedEmbedding_subtypeVal.isEmbedding.comp ei.isEmbedding,(fun z _=>(d.symm z).property),D,?_,(fun k=>W k ∘ d.symm),?_,(fun m z _=>phys m _),?_⟩⟩
  · intro p mp large
    obtain ⟨z,eq⟩:=bd ⟨p,mp⟩ large
    exact ⟨z.val,z.property,congrArg Subtype.val eq⟩
  · intro k z hz
    have g:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (W k) (d.symm z):=(forms k _ (off z hz.1 (hz.2.trans_le (min_le_right _ _)))).1
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp z (contMDiffAt_symm_of_mem_maximalAtlas ad (sub hz)))).analyticAt
  · intro m unit c
    obtain ⟨O,eq⟩:=exists_isometry_with_prescribed_third_coordinate m unit
    let h(p:M):=inner ℝ (p:E3) m
    have ch:Continuous h:=continuous_subtype_val.inner continuous_const
    let H:=F m ∘ d.symm
    have marks:=each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
      s hs j jp normal hS d rp rR ad target cofinal t rt tr O 0 H (hol m)
      (fun z _ _=>by rw [sub_zero,eq];exact phys m _)
    have ru:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
    obtain ⟨G,_,dense,each⟩:=marks c
    obtain ⟨y,hy⟩:=dense.nonempty
    refine ⟨y,(each y hy (r:ℂ) ru univ univ_mem t rt 0).mono ?_⟩
    rintro z ⟨_,lo,hi,_,_,_,_,value⟩
    exact ⟨⟨lo,hi.trans_le (min_le_left _ _)⟩,value⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonfillable_original_surface_supplies_one_common_holomorphic_linear_height_collar_with_infinite_exact_fibers_in_every_spatial_direction
