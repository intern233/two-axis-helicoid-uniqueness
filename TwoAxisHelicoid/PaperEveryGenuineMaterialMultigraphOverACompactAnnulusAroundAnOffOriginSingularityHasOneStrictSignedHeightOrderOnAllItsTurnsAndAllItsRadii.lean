import TwoAxisHelicoid.PaperThroughoutAnyOffOriginAnnulusInAnArbitraryFrameEveryOriginalOneTurnLiftAroundTheSameNonzeroSingularityHasDistinctMaterialEndsAtOneCommonSlabThickness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology
theorem every_thin_material_graph_of_many_turns_over_an_arbitrarily_oriented_annulus_around_a_true_singularity_has_one_strict_height_order_on_the_entire_rectangle
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {n:E3}(unit:‖n‖=1){c:E3}{lo hi:ℝ}(same:inner ℝ n c=inner ℝ n o)(inside:‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<lo)(small:hi<‖c‖):
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃h>0,∀ᶠ i in atTop,∀A B:ℝ,∀G:ℝ×ℝ→s.carrier,
      let D:=Icc lo hi ×ˢ Icc A B
      let E:=Icc lo hi ×ˢ Icc A (B-1)
      let H:=fun z=>inner ℝ n (X i (G z))
      ContinuousOn G D →
      (∀z∈D,Q (X i (G z))=Q c+z.1 • orientationRay (z.2:OrientationCircle) ∧ |H z-inner ℝ n o|≤h) →
      (∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z):=by
  intro Q X
  obtain ⟨h,hp,returns⟩:=all_one_turn_material_lifts_throughout_one_arbitrarily_oriented_annulus_enclosing_a_genuine_singularity_have_distinct_endpoints_in_one_uniform_slab s ap sh nz blow unit same inside small
  refine ⟨h,hp,?_⟩
  filter_upwards [returns] with i ret
  intro A B G D E H cg tr
  let shift:=fun z:ℝ×ℝ=>(z.1,z.2+1)
  have shiftC:Continuous shift:=continuous_fst.prodMk (continuous_snd.add continuous_const)
  have into(z:ℝ×ℝ)(ze:z∈E):z∈D ∧ shift z∈D:=by
    have j:=ze.2
    exact ⟨⟨ze.1,j.1,by linarith only [j.2]⟩,⟨ze.1,by linarith only [j.1],by linarith only [j.2]⟩⟩
  let J:=fun z=>H (shift z)-H z
  have cx:Continuous (X i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have hc:ContinuousOn H D:=continuous_const.continuousOn.inner (cx.comp_continuousOn cg)
  have jc:ContinuousOn J E:=(hc.comp shiftC.continuousOn fun z hz=>(into z hz).2).sub (hc.mono fun z hz=>(into z hz).1)
  have ne(z:ℝ×ℝ)(ze:z∈E):J z≠0:=by
    intro eq
    let u:=fun t:unitInterval=>(z.1,z.2+t.val)
    have ctu:Continuous u:=continuous_const.prodMk (continuous_const.add continuous_subtype_val)
    have insideD(t:unitInterval):u t∈D:=by
      refine ⟨ze.1,?_,?_⟩
      · linarith only [ze.2.1,t.property.1]
      · linarith only [ze.2.2,t.property.2]
    let e:OrientationCircle ≃ₜ sphere (0:ℂ) 1:=(Homeomorph.addLeft (z.2:OrientationCircle)).trans orientationCircleHomeomorph
    have edge(t:unitInterval):Q (X i (G (u t)))=Q c+z.1 • (e ((t.1:ℝ):OrientationCircle):ℂ):=by
      rw [(tr _ (insideD t)).1]
      change _+z.1 • orientationRay ((z.2+t.1:ℝ):OrientationCircle)=_+z.1 • orientationRay ((z.2:OrientationCircle)+(t.1:OrientationCircle))
      rw [AddCircle.coe_add]
    have ends:=ret z.1 ze.1.1 ze.1.2 e (G ∘ u) (cg.comp_continuous ctu insideD) edge (fun t=>(tr _ (insideD t)).2)
    have equalHeight:H (shift z)=H z:=sub_eq_zero.mp eq
    have eqproj:Q (X i (G (shift z)))=Q (X i (G z)):=by
      rw [(tr _ (into z ze).2).1,(tr _ (into z ze).1).1]
      change _+z.1 • orientationRay ((z.2+1:ℝ):OrientationCircle)=_
      rw [AddCircle.coe_add_period]
    have dist0:= (the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights unit (X i (G (shift z))) (X i (G z))).2
    change dist _ _≤‖Q _-Q _‖+|H (shift z)-H z| at dist0
    rw [eqproj,equalHeight,sub_self,sub_self,norm_zero,abs_zero,add_zero] at dist0
    have phys:IsClosedEmbedding (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
    apply ends
    have hit:=phys.injective (dist_le_zero.mp dist0)
    simpa [u,shift] using hit.symm
  by_cases rise:∀z∈E,0<J z
  · exact Or.inl fun z hz=>sub_pos.mp (rise z hz)
  · push Not at rise
    obtain ⟨v,ev,lv⟩:=rise
    right
    intro z ez
    suffices neg:J z<0 from sub_neg.mp neg
    by_contra! nh
    obtain ⟨w,ew,hit⟩:=(isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value ev ez jc (show (0:ℝ)∈Icc (J v) (J z) from ⟨lv,nh⟩)
    exact ne w ew hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_thin_material_graph_of_many_turns_over_an_arbitrarily_oriented_annulus_around_a_true_singularity_has_one_strict_height_order_on_the_entire_rectangle
