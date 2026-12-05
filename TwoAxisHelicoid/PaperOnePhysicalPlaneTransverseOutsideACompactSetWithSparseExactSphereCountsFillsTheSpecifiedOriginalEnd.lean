import TwoAxisHelicoid.PaperARecurrentExactHeightOnOneTransverseExteriorPlaneForcesDivergentWholeComponentCountsOnEveryLargeSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- One specified affine physical plane forces the original complex
filling if its tangencies are spatially bounded and the number of whole
components meeting arbitrarily large exact spheres is uniformly bounded.
The chosen plane may have tangencies in the compact core. -/
theorem paper_construction_2_9_part_2_of_one_eventually_transverse_physical_plane_with_sparse_exact_spheres
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(m:E3)(unit:‖m‖=1)(c:ℝ)
    (transverse:∃D:ℝ,∀p:M,D<‖(p:E3)‖→inner ℝ (p:E3) m=c→N p≠m ∧ N p≠ -m)
    (sparse:let L:={p:M|inner ℝ (p:E3) m=c}
      ∃n:ℕ,∃ᶠ R:ℝ in atTop,(connectedComponent '' {p:L|‖(p.val:E3)‖=R}).encard≤n):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  let _:=hS.1
  by_contra no
  obtain ⟨D,pole⟩:=transverse
  obtain ⟨n,often⟩:=sparse
  obtain ⟨d,r,R,rp,rR,ad,core,target,rad,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have cm:IsClosed M:=hs ▸ emb.isClosed_range
  obtain ⟨K,ck,W,realPart,forms⟩:=actual_end_primitives_for_prescribed_induced_structure ⟨s,hs⟩ normal hS
  let ballK:=(Subtype.val:M→E3) ⁻¹' closedBall (0:E3) D
  have cb:IsCompact ballK:=cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨b,rb,off⟩:=cofinal (K∪ballK) (ck.union cb)
  let t:=min R b
  have rt:r<t:=lt_min rR rb
  have tr:t≤R:=min_le_left _ _
  let F(p:M):=∑k,(m k:ℂ)*W k p
  have phys(p:M):(F p).re=inner ℝ (p:E3) m:=by
    simp only [F,PiLp.inner_apply,Real.inner_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realPart]
    exact Finset.sum_congr rfl fun k _=>mul_comm _ _
  let H:=F ∘ d.symm
  have hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t}:=by
    intro z hz
    have outside:=off z hz.1 (hz.2.trans_le (min_le_right _ _))
    have g:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω F (d.symm z):=
      contMDiffAt_finsetSum (fun k _=>contMDiffAt_const.mul (forms k _ (fun hk=>outside (Or.inl hk))).1)
    have zt:z∈d.target:=by rw [target];exact ⟨hz.1,hz.2.trans_le tr⟩
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp z (contMDiffAt_symm_of_mem_maximalAtlas ad zt))).analyticAt
  let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have sub:Ω⊆d.target:=fun z hz=>(Set.ext_iff.mp target _).mpr ⟨hz.1,hz.2.trans_le tr⟩
  let i(z:Ω):M:=d.symm z
  have ei:IsOpenEmbedding i:=d.symm.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion sub (op.preimage continuous_subtype_val))
  have outer:∃A:ℝ,∀p:M,A<‖(p:E3)‖→p∈range i:=by
    have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
    have subset:range i∈cocompact M:=by
      filter_upwards [src,rad.eventually (Iio_mem_nhds rt)] with p ps small
      have zz:=((Set.ext_iff.mp target _).mp (d.map_source ps)).1
      exact ⟨⟨d p,zz,small⟩,d.left_inv ps⟩
    obtain ⟨K,compact,off⟩:=mem_cocompact.mp subset
    obtain ⟨D,bd⟩:=compact.exists_bound_of_continuousOn (f:=(Subtype.val:M→E3)) continuous_subtype_val.continuousOn
    exact ⟨D,fun p large=>off (fun small=>large.not_ge (bd p small))⟩
  obtain ⟨A,cover⟩:=outer
  let h(p:M):=inner ℝ (p:E3) m
  have ch:Continuous h:=continuous_subtype_val.inner continuous_const
  obtain ⟨O,eq⟩:=exists_isometry_with_prescribed_third_coordinate m unit
  obtain ⟨G,_,dense,each⟩:=each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
    s hs j jp normal hS d rp rR ad target cofinal t rt tr O 0 H hol
    (fun z _ _=>by rw [sub_zero,eq];exact phys _) c
  obtain ⟨y,gy⟩:=dense.nonempty
  have ru:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have many(B:ℝ):{z:Ω|B<‖(i z:E3)‖ ∧ H z=(c:ℂ)+I*(y:ℂ)}.Infinite:=by
    apply Set.Infinite.of_image (f:=Subtype.val)
    apply (each y gy (r:ℂ) ru univ univ_mem t rt B).mono
    rintro z ⟨_,lo,hi,_,_,high,_,hit⟩
    exact ⟨⟨z,lo,hi.trans_le (min_le_left _ _)⟩,⟨high,hit⟩,rfl⟩
  obtain ⟨_,_,_,smooth,immersion,_,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d ad
  let X(z:ℂ):E3:=d.symm z
  have regular(z:Ω)(lev:h (i z)=c):deriv H z≠0:=by
    intro zero
    have zz:z.val∈d.target:=sub z.property
    have xd:DifferentiableAt ℝ X z:=(smooth.contDiffAt (d.open_target.mem_nhds zz)).differentiableAt (by simp)
    have far:D<‖(i z:E3)‖:=lt_of_not_ge (fun le=>off z z.property.1 (z.property.2.trans_le (min_le_right _ _))
      (Or.inr (mem_closedBall_zero_iff.mpr le)))
    have sign:=a_zero_of_a_true_holomorphic_height_differential_is_a_tangency_to_its_physical_plane (X:=X)
      unit (normal.unit _ (i z).property) (hol z z.property).differentiableAt xd (immersion z zz)
      (.of_forall fun w=>(phys (d.symm w)).trans (real_inner_comm _ _))
      (normal.perpendicular X z _ xd.hasFDerivAt (.of_forall fun w=>(d.symm w).property)) zero
    exact sign.elim (pole (i z) far lev).1 (pole (i z) far lev).2
  have large:=one_recurrent_complex_height_with_no_exterior_branch_point_forces_diverging_exact_sphere_counts
    (Subtype.val:M→E3) cm.isClosedEmbedding_subtypeVal.isProperMap h ch op H hol i ei cover (fun z=>phys _) c y regular many n
  obtain ⟨a,small,big⟩:=(often.and_eventually large).exists
  exact big.not_ge small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_one_eventually_transverse_physical_plane_with_sparse_exact_spheres

