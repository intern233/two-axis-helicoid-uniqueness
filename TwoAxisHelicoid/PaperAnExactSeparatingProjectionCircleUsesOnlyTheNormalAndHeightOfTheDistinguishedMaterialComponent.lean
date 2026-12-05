import TwoAxisHelicoid.PaperEachTransverseMaterialCylinderInOneLocallyClosedObservationRegionHasSingleGraphComponents
import TwoAxisHelicoid.PaperEveryDistantProjectionCylinderHasAConnectedPunctureEnclosureOnTheSideOfTheDistinguishedCoreComponent
import TwoAxisHelicoid.PaperTheProperProjectedCylinderExhaustionInEveryGenuinePunctureCoordinateHasConnectedEnclosuresOnAllHighLevels
import TwoAxisHelicoid.PaperASingleMaterialJordanCircleContainingAnEnclosingFrontierBoundsADiskAboutTheActualPuncture
import TwoAxisHelicoid.PaperEveryComponentOfATransverseOriginalCylinderAvoidingItsLidsIsOneGlobalMaterialGraph
import TwoAxisHelicoid.AnnularEndInverseEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Height control only on the distinguished material component produces an essential
exact projected circle there. All other material components may have arbitrary heights. -/
theorem a_locally_transverse_flat_core_component_carries_an_exact_projected_material_circle_using_only_its_own_normals
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {M:Type*}[TopologicalSpace M](j:s.carrier≃ₜM)(E:PuncturedComplexEnd M)
    {n:E3}(un:‖n‖=1){δ:ℝ}(dp:0<δ):
    let X:=coordinateToEuclidean ∘ s.position
    ∃b>0,∀a:ℝ,0<a→a<b→
      let Y:=fun q:s.carrier=>a • X q
      let V:=connectedComponentIn (Y ⁻¹' ball 0 4) core
      (∀q∈V,|inner ℝ (Y q) n|<1/8)→
      (∀q∈V,1/2≤‖Y q‖→‖Y q‖≤2→1/2< |inner ℝ n (N (X q))|)→
      ∃g:sphere (0:ℂ) 1→s.carrier,IsEmbedding g ∧
        ∃F:ℂ≃ₜℂ,(0:ℂ)∈F '' ball 0 1 ∧ F '' closedBall 0 1⊆ball 0 δ ∧
        ∀z:sphere (0:ℂ) 1,j (g z)∈E.coord.source ∧ E.coord (j (g z))=F z ∧
          concentrationPlaneProjection un (Y (g z))=z ∧ |inner ℝ (Y (g z)) n|<1/4 ∧ 1≤‖Y (g z)‖ ∧ ‖Y (g z)‖≤2 ∧ g z∈V:=by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨h,hp0,levels⟩:=high_projection_cylinders_have_a_connected_enclosure_in_the_core_containing_component s core j E un dp
  obtain ⟨d,cap⟩:=(E.compact_core.image (cx.comp j.symm.continuous)).isBounded.exists_norm_le
  let H:=max (max h d) 1+1
  have hp:0<H:=by dsimp [H];linarith only [le_max_right (max h d) (1:ℝ)]
  refine ⟨min h H⁻¹,lt_min hp0 (inv_pos.mpr hp),?_⟩
  intro a ap small Y V flat transverse
  have low:H<a⁻¹:=(lt_inv_comm₀ hp ap).mpr (small.trans_le (min_le_right _ _))
  have dA:d<a⁻¹:=by dsimp [H] at low;linarith only [low,le_max_right h d,le_max_left (max h d) (1:ℝ)]
  have tail(q:s.carrier)(far:1≤‖Y q‖):j q∈E.coord.source:=by
    by_contra miss
    have cc:=cap (X (j.symm (j q))) (mem_image_of_mem (X ∘ j.symm) miss)
    rw [j.symm_apply_apply] at cc
    change 1≤‖a • X q‖ at far
    rw [norm_smul,Real.norm_of_nonneg ap.le] at far
    have big:a⁻¹≤‖X q‖:=(inv_le_iff_one_le_mul₀ ap).mpr (by rwa [mul_comm])
    exact dA.not_ge (big.trans cc)
  obtain ⟨D,B,opD,owns,cd,_,conn,edge,marked⟩:=levels a ap (small.trans_le (min_le_left _ _))
  let P:=concentrationPlaneProjection un
  let G:=P ∘ Y
  let ht:=fun q=>inner ℝ (Y q) n
  let Ω:Set ℂ:={z|1/2<‖z‖ ∧ ‖z‖<3/2}
  let U:Set s.carrier:={q|G q∈Ω ∧ |ht q|<1/4} ∩ V
  have cy:Continuous Y:=cx.const_smul a
  have ov:IsOpen V:=(isOpen_ball.preimage cy).connectedComponentIn
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have le(q):‖G q‖≤‖Y q‖:=(concentrationPlaneProjection_properties un).2.2.1 _
  have upper(q):‖Y q‖≤‖G q‖+|ht q|:=by
    let J:=concentrationPlaneInclusion un
    have e:J (G q)=Y q-ht q • n:=by
      change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm
        ((normalReferencePlane n).orthogonalProjectionOnto (Y q))):normalReferencePlane n):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply];rfl
    calc ‖Y q‖ = ‖J (G q)+ht q • n‖ :=by rw [e,sub_add_cancel]
         _ ≤ ‖J (G q)‖+‖ht q • n‖:=norm_add_le _ _
         _ = _:=by rw [norm_smul,Real.norm_eq_abs,un,mul_one,(concentrationPlaneProjection_properties un).2.2.2]
  have shell(q:s.carrier)(z:G q∈Ω)(little:|ht q|≤1/4):1/2≤‖Y q‖ ∧ ‖Y q‖≤2:=⟨z.1.le.trans (le q),by linarith [z.2,upper q]⟩
  have compatible(q:s.carrier)(hq:G q∈Ω)(bh:|ht q|≤1/4): (q∈V ↔ q∈closure V):=by
    refine ⟨fun v=>subset_closure v,?_⟩
    intro cl
    by_contra miss
    have front:q∈frontier V:=⟨cl,fun interior=>miss (interior_subset interior)⟩
    have rad:=open_physical_ball_component_frontier_radius Y cy core 4 front
    linarith only [rad,(shell q hq bh).2]
  have lids(q:s.carrier)(qv:q∈V)(_hq:G q∈Ω):|ht q|≠1/4:=by
    intro h
    have f:=flat q qv
    change |ht q|<1/8 at f;linarith
  have dot(q:s.carrier)(hq:q∈U):1/2≤ |inner ℝ n (N (X q))|:=by
    obtain ⟨lo,hi⟩:=shell q hq.1.1 hq.1.2.le
    exact (transverse q hq.2 lo hi).le
  let m:=j.symm ∘ E.coord.symm
  have src(z:ℂ)(zb:z∈B):z∈E.coord.target:=(marked z zb).1
  have cm:ContinuousOn m B:=j.symm.continuous.comp_continuousOn (E.coord.symm.continuousOn.mono src)
  have circle(z:ℂ)(zb:z∈B):‖G (m z)‖=1 ∧ m z∈U:=by
    have radial:originalProjectionCylinderRadius un (Y (m z))=1:=(marked z zb).2.2.2
    have v:m z∈V:=(marked z zb).2.2.1
    have close:=flat _ v
    change |ht (m z)|<1/8 at close
    change max ‖G (m z)‖ (2*|ht (m z)|)=1 at radial
    have size:‖G (m z)‖=1:=by rcases le_total (2*|ht (m z)|) ‖G (m z)‖ with side|side
                              · rwa [max_eq_left side] at radial
                              · rw [max_eq_right side] at radial;linarith
    exact ⟨size,⟨⟨by rw [size];norm_num,by rw [size];norm_num⟩,by linarith⟩,v⟩
  obtain ⟨z0,zB⟩:=conn.nonempty
  let p:=m z0
  have sub:m '' B⊆connectedComponentIn U p:=(conn.isPreconnected.image m cm).subset_connectedComponentIn
    (mem_image_of_mem m zB) (by rintro _ ⟨z,zb,rfl⟩;exact (circle z zb).2)
  obtain ⟨g,sec,back⟩:=each_transverse_material_component_between_two_relatively_empty_lids_is_one_global_section s normal ap un op
    (complex_open_annulus_isPreconnected (by norm_num)) (δ:=1/2) (by norm_num) V (closure V) ov isClosed_closure compatible lids dot p (circle z0 zB).2
  let I:=sphere (0:ℂ) 1
  have inc:I⊆Ω:=by intro z hz;have eq:=mem_sphere_zero_iff_norm.mp hz;exact ⟨by rw [eq];norm_num,by rw [eq];norm_num⟩
  let k:I→Ω:=Set.inclusion inc
  let f:=g ∘ k
  have cf:Continuous f:=g.continuous.comp (continuous_inclusion inc)
  have proj(z:I):G (f z)=z:=(sec (k z)).1
  have gu(z:I):f z∈U:=connectedComponentIn_subset U p (sec (k z)).2
  have far(z:I):1≤‖Y (f z)‖:=(mem_sphere_zero_iff_norm.mp z.property).symm ▸ (proj z ▸ le (f z))
  let γ:=E.coord ∘ j ∘ f
  have cg:Continuous γ:=E.coord.continuousOn.comp_continuous (j.continuous.comp cf) (fun z=>tail _ (far z))
  have fi:Injective f:=by intro z w eq;apply Subtype.ext;exact (proj z).symm.trans ((congrArg G eq).trans (proj w))
  have gi:Injective γ:=by intro z w eq;exact fi (j.injective (E.coord.injOn (tail _ (far z)) (tail _ (far w)) eq))
  have includes:frontier D⊆range γ:=by
    intro z zd
    have zb:=edge zd
    let w:I:=⟨G (m z),mem_sphere_zero_iff_norm.mpr (circle z zb).1⟩
    have val:f w=m z:=back (m z) (sub (mem_image_of_mem m zb)) _
    refine ⟨w,?_⟩
    change E.coord (j (f w))=z
    rw [val,show j (m z)=E.coord.symm z from j.apply_symm_apply _,E.coord.right_inv (src z zb)]
  obtain ⟨F,par,encl,within⟩:=a_single_puncture_avoiding_jordan_curve_containing_an_enclosing_frontier_encloses_zero_with_its_prescribed_parameter γ ((cg.isClosedEmbedding gi).isEmbedding) (fun z=>E.coord_ne_zero (tail _ (far z))) opD owns
    (isBounded_ball.subset (subset_closure.trans cd)) includes
  exact ⟨f,(cf.isClosedEmbedding fi).isEmbedding,F,encl,within.trans cd,fun z=>⟨tail _ (far z),(par z).symm,proj z,(gu z).1.2,far z,(shell _ (gu z).1.1 (gu z).1.2.le).2,(gu z).2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_locally_transverse_flat_core_component_carries_an_exact_projected_material_circle_using_only_its_own_normals
