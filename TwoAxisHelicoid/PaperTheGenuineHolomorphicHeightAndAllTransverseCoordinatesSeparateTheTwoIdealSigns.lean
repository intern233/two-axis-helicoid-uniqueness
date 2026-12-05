import TwoAxisHelicoid.PaperEveryOrthogonalPairOfGenuineComplexHeightsIsProperOnTheWholeClosedOuterMaterialCollar
import TwoAxisHelicoid.PaperSignedIdealWindowsAllowOnlyTransverseEscapeOrLargeAxialHeightsInTheCorrectRealDirection
import TwoAxisHelicoid.PaperOriginalSignedOpenArcsControlActualPositiveHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem each_signed_material_ideal_window_forces_transverse_escape_and_real_axial_dominance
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
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=fun z:ℂ=>(d.symm z:E3)
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(wPos wNeg:RoundEndIdealCircle r)(F:E3→ℂ→ℂ)(t:ℝ),
      (m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g wPos ∧ g wNeg<0 ∧ t∈Ioc r R ∧
      (∀v:E3,AnalyticOnNhd ℂ (F v) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}) ∧
      (∀v z,(F v z).re=inner ℝ v (X z)) ∧
      ∀u:E3,‖u‖=1 → inner ℝ m u=0 → ∀w:RoundEndIdealCircle r,∀b:ℝ,(b=1 ∧ 0<g w) ∨ (b= -1 ∧ g w<0) →
        (∀B L:ℝ,∃δ>0,∃D:ℝ,∀z:ℂ,r<‖z‖ → ‖z‖<t → D≤‖X z‖ → dist z (w:ℂ)<δ → b*(F m z).re≤L →
          B<‖F u z‖ ∧ ‖X z‖≤8*‖F u z‖) ∧
        ∀η>0,∀B L:ℝ,∃δ>0,∃D:ℝ,∀z:ℂ,r<‖z‖ → ‖z‖<t → D≤‖X z‖ → dist z (w:ℂ)<δ → ‖F u z‖≤B →
          L<b*(F m z).re ∧ ‖X z‖≤8*(b*(F m z).re) ∧ |(F m z).im|≤η*(b*(F m z).re):=by
  intro X
  obtain ⟨K,Y,V,ck,vc,vu,vo,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨m,g,wPos,wNeg,axis,gc,gu,gv,all⟩:=no_fill_entire_material_halfspaces_have_their_signed_ideal_labels
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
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
  refine ⟨m,g,wPos,wNeg,F,t,axis,gc,gu,gv,⟨rt,tR⟩,an,re,?_⟩
  intro u uu perp w b side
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
  have weak(ε:ℝ)(ep:0<ε):∃δ>0,∃D:ℝ,∀z∈A,D≤‖X z‖ → dist z (w:ℂ)<δ → -(ε*‖X z‖)≤b*(F m z).re:=by
    have atz(z:ℂ)(hz:z∈A):(d ∘ j) (q z)=z:=by
      change d (j (j.symm (d.symm z)))=z
      rw [j.apply_symm_apply,d.right_inv (atarget hz)]
    rcases side with ⟨rfl,pos⟩|⟨rfl,neg⟩
    · obtain ⟨δ,dp,B,_,est⟩:=absence_from_open_halfspace_in_all_raw_limits_bounds_original_positive_height s (d ∘ j) (-m) (w:ℂ) (by
        intro a sh l finer P L A org blow reg hits outside x wx
        rw [inner_neg_right,neg_nonpos]
        by_contra! h
        exact pos.not_ge (((all a sh finer A org blow reg hits outside).2.2 x w wx).2 h)) ε ep
      refine ⟨δ,dp,B,?_⟩
      intro z hz far near
      have e:=est (q z) (by change B≤‖coordinateToEuclidean (s.position (q z))‖;rwa [phys]) (by rwa [atz z hz])
      change inner ℝ (coordinateToEuclidean (s.position (q z))) (-m)≤ε*‖coordinateToEuclidean (s.position (q z))‖ at e
      rw [phys,inner_neg_right,real_inner_comm m (X z)] at e
      rw [re,one_mul];linarith
    · obtain ⟨δ,dp,B,_,est⟩:=absence_from_open_halfspace_in_all_raw_limits_bounds_original_positive_height s (d ∘ j) m (w:ℂ) (by
        intro a sh l finer P L A org blow reg hits outside x wx
        by_contra! h
        exact neg.not_ge (((all a sh finer A org blow reg hits outside).2.2 x w wx).1 h)) ε ep
      refine ⟨δ,dp,B,?_⟩
      intro z hz far near
      have e:=est (q z) (by change B≤‖coordinateToEuclidean (s.position (q z))‖;rwa [phys]) (by rwa [atz z hz])
      change inner ℝ (coordinateToEuclidean (s.position (q z))) m≤ε*‖coordinateToEuclidean (s.position (q z))‖ at e
      rw [phys,real_inner_comm m (X z)] at e
      rw [re,neg_one_mul];linarith
  have im(ε:ℝ)(ep:0<ε):∃D:ℝ,∀z∈A,D≤‖X z‖ → |(F m z).im|≤ε*‖X z‖:=by
    obtain ⟨D',_,est⟩:=(nonfillable_original_surface_has_unconditional_off_axis_flattening_and_sublinear_true_conjugates s hs normal hS no horizontal vertical axis (fun a sh l finer P L=>common a sh l finer P L)).2 K Y V ck vc vu vo law ε ep
    refine ⟨D',?_⟩
    intro z _ hz
    have e:=est (q z) (by change D'≤‖coordinateToEuclidean (s.position (q z))‖;rwa [phys])
    change |inner ℝ m (coordinateToEuclidean (Y (q z)))| < ε*‖coordinateToEuclidean (s.position (q z))‖ at e
    rw [phys] at e
    rcases sgn with rfl|rfl <;> simpa [F] using e.le
  obtain ⟨c₁,c₂⟩:=signed_control_and_a_jointly_proper_pair_give_uniform_transverse_escape_and_axial_sector_limits
    (fun z=>‖X z‖) (F m) (F u) b A (fun z=>dist z (w:ℂ)) (fun z h=>bd z h.1 h.2) (side.imp And.left And.left) weak im
  constructor
  · intro B L
    obtain ⟨δ,dp,D',bound⟩:=c₁ B L
    exact ⟨δ,dp,D',fun z zl zh=>bound z ⟨zl,zh⟩⟩
  · intro η ep B L
    obtain ⟨δ,dp,D',bound⟩:=c₂ η ep B L
    exact ⟨δ,dp,D',fun z zl zh=>bound z ⟨zl,zh⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_signed_material_ideal_window_forces_transverse_escape_and_real_axial_dominance
