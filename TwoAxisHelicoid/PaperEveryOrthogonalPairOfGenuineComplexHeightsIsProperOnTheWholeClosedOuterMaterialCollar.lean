import TwoAxisHelicoid.PaperEveryOriginalTransverseComplexCoordinateIsJointlyProperWithTheSameRealAxisHeight
import TwoAxisHelicoid.PaperUniformEscapeAtTheInnerEdgeMakesTheEntireClosedOuterAnnularCollarMapProper
import TwoAxisHelicoid.PaperEveryPrescribedConnectedOriginalEndChartRealizesOneOrientedPhysicalCompanion
import TwoAxisHelicoid.PaperTheOriginalSurfaceFlattensOutsideEveryAxisConeAndEveryGenuineCompanionIsSublinear
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- All complex heights are realized in one holomorphic orientation on
one actual end chart. Each transverse complex height together with even
the real axial height gives a proper map of every closed outer collar. -/
theorem the_actual_annular_end_has_jointly_proper_axial_and_transverse_holomorphic_coordinates
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=fun z:ℂ=>(d.symm z:E3)
    ∃(m:E3)(F:E3→ℂ→ℂ)(t:ℝ),(m=e1 ∨ m=e3) ∧ t∈Ioc r R ∧
      (∀v:E3,AnalyticOnNhd ℂ (F v) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}) ∧
      (∀v z,(F v z).re=inner ℝ v (X z)) ∧
      (∀ε>0,∃v∈Ioc r t,∀z:ℂ,r<‖z‖→‖z‖<v → |(F m z).im| < ε*‖X z‖) ∧
      ∀u:E3,‖u‖=1 → inner ℝ m u=0 →
        (∀z:ℂ,r<‖z‖→‖z‖<t → ‖X z‖≤4*(|(F m z).re| + ‖F u z‖)) ∧
        ∀b∈Ioo r t,IsProperMap (fun z:{z:ℂ // r<‖z‖ ∧ ‖z‖≤b}=>((F m z).re,F u z)) ∧
          IsProperMap (fun z:{z:ℂ // r<‖z‖ ∧ ‖z‖≤b}=>(F m z,F u z)):=by
  intro X
  obtain ⟨K,Y,V,ck,vc,vu,vo,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨m,axis,_,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  have common:=fun a sh (l:Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop) (P L:Set E3) (A:BlowdownRegularAtlas s a l P L) org blow reg hits outside=>(all a sh finer A org blow reg hits outside).1
  obtain ⟨D,_,bound⟩:=the_real_physical_axis_height_and_each_transverse_complex_height_jointly_control_the_genuine_spatial_radius
    s hs normal hS no horizontal vertical axis (fun a sh l finer P L=>common a sh l finer P L) ck Y V law vc vu vo
  have cls:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have visits(B:ℝ):∃v>r,∀z:ℂ,r<‖z‖→‖z‖<v→B<‖(d.symm z:E3)‖:=by
    obtain ⟨v,rv,away⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
      (cls.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    exact ⟨v,rv,fun z lo hi=>lt_of_not_ge (fun bad=>away z lo hi (mem_closedBall_zero_iff.mpr bad))⟩
  obtain ⟨b,rb,endK⟩:=cofinal (j '' K) (ck.image j.continuous)
  obtain ⟨b',rb',far⟩:=visits D
  let t:=min b (min b' R)
  have rt:r<t:=lt_min rb (lt_min rb' rr)
  have tR:t≤R:=(min_le_right _ _).trans (min_le_right _ _)
  let A:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have op:IsOpen A:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have atarget:A⊆d.target:=by rw [target];exact fun z hz=>⟨hz.1,hz.2.trans_le tR⟩
  have endA(z:ℂ)(hz:z∈A):j.symm (d.symm z)∉K:=by
    intro bad
    exact endK z hz.1 (hz.2.trans_le (min_le_left _ _)) ⟨_,bad,j.apply_symm_apply _⟩
  obtain ⟨σ,sgn,an⟩:=every_prescribed_original_connected_complex_end_chart_realizes_the_same_material_companion
    s hs j jp normal hS d atlas op (complex_open_annulus_isPreconnected rp.le) atarget K Y V vc vu vo law endA
  let q:=j.symm ∘ d.symm
  let F:=fun (v:E3)(z:ℂ)=>((inner ℝ v (X z):ℝ):ℂ)+I*((σ*inner ℝ v (coordinateToEuclidean (Y (q z))):ℝ):ℂ)
  have re(v:E3)(z:ℂ):(F v z).re=inner ℝ v (X z):=by simp [F]
  have phys(z:ℂ):coordinateToEuclidean (s.position (q z))=X z:=(jp (q z)).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
  refine ⟨m,F,t,axis,⟨rt,tR⟩,an,re,?_,?_⟩
  · intro ε ep
    obtain ⟨D',_,boundY⟩:=(nonfillable_original_surface_has_unconditional_off_axis_flattening_and_sublinear_true_conjugates
      s hs normal hS no horizontal vertical axis (fun a sh l finer P L=>common a sh l finer P L)).2 K Y V ck vc vu vo law ε ep
    obtain ⟨v,rv,away⟩:=visits D'
    refine ⟨min v t,⟨lt_min rv rt,min_le_right _ _⟩,?_⟩
    intro z lo h
    have big:=boundY (q z) (by change D'≤‖coordinateToEuclidean (s.position (q z))‖; rw [phys];exact (away z lo (h.trans_le (min_le_left _ _))).le)
    change |inner ℝ m (coordinateToEuclidean (Y (q z)))| < ε*‖coordinateToEuclidean (s.position (q z))‖ at big
    rw [phys] at big
    rcases sgn with rfl|rfl <;> simpa [F] using big
  intro u uu perp
  have bd(z:ℂ)(lo:r<‖z‖)(hi:‖z‖<t):‖X z‖≤4*(|(F m z).re| + ‖F u z‖):=by
    have dg:D<‖X z‖:=far z lo (hi.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h:=bound (q z) (by change D≤‖coordinateToEuclidean (s.position (q z))‖;rw [phys];exact dg.le) u uu perp
    change ‖coordinateToEuclidean (s.position (q z))‖≤4*(|inner ℝ m (coordinateToEuclidean (s.position (q z)))| + _) at h
    simp only [Function.comp_apply,phys] at h
    rw [re]
    rcases sgn with rfl|rfl
    · simpa [F,q] using h
    · have e:F u z=star (((inner ℝ u (X z):ℝ):ℂ)+I*((inner ℝ u (coordinateToEuclidean (Y (q z))):ℝ):ℂ)):=by
        simp [F,Complex.conj_ofReal,Complex.conj_I]
      rw [e,norm_star];exact h
  refine ⟨bd,?_⟩
  intro b hb
  have ca:ContinuousOn (fun z=>((F m z).re,F u z)) A:=(Complex.continuous_re.comp_continuousOn (an m).continuousOn).prodMk (an u).continuousOn
  have cb:ContinuousOn (fun z=>(F m z,F u z)) A:=(an m).continuousOn.prodMk (an u).continuousOn
  constructor
  · apply an_actual_annular_map_escaping_uniformly_at_its_missing_circle_is_proper _ hb.1 hb.2 ca
    intro C
    obtain ⟨v,rv,away⟩:=visits (8*C)
    refine ⟨min v t,lt_min rv rt,?_⟩
    intro z lo hi
    have farX:=away z lo (hi.trans_le (min_le_left _ _))
    have sz:=bd z lo (hi.trans_le (min_le_right _ _))
    change 8*C<‖X z‖ at farX
    rw [Prod.norm_def,Real.norm_eq_abs]
    linarith only [farX,sz,le_max_left |(F m z).re| ‖F u z‖,le_max_right |(F m z).re| ‖F u z‖]
  · apply an_actual_annular_map_escaping_uniformly_at_its_missing_circle_is_proper _ hb.1 hb.2 cb
    intro C
    obtain ⟨v,rv,away⟩:=visits (8*C)
    refine ⟨min v t,lt_min rv rt,?_⟩
    intro z lo hi
    have farX:=away z lo (hi.trans_le (min_le_left _ _))
    have sz:=bd z lo (hi.trans_le (min_le_right _ _))
    change 8*C<‖X z‖ at farX
    rw [Prod.norm_def]
    linarith only [farX,sz,(F m z).abs_re_le_norm,le_max_left ‖F m z‖ ‖F u z‖,le_max_right ‖F m z‖ ‖F u z‖]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_annular_end_has_jointly_proper_axial_and_transverse_holomorphic_coordinates
