import TwoAxisHelicoid.PaperAnyTwoOriginalMaterialLiftsOfTheSameTrueProjectionPathStartingAtTheSameActualPointAgreeProvidedTheirOwnNormalsRemainTransverse
import TwoAxisHelicoid.PaperThroughoutAnyOffOriginAnnulusInAnArbitraryFrameEveryOriginalOneTurnLiftAroundTheSameNonzeroSingularityHasDistinctMaterialEndsAtOneCommonSlabThickness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- A single nonclosing lift through the base of this rectangle prevents a
return anywhere on it. All intervening tracks are lifted on the same original
surface and remain transverse to the same projection. -/
theorem a_single_nonclosing_base_turn_forces_strict_material_height_monotonicity_on_a_whole_transverse_polar_rectangle
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(unit:‖n‖=1){lo hi B:ℝ}(base:1∈Icc lo hi)(turn:1≤B)
    (G:ℝ×ℝ→s.carrier):
    let D:=Icc lo hi ×ˢ Icc 0 B
    let E:=Icc lo hi ×ˢ Icc 0 (B-1)
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let H:=fun z=>inner ℝ (X (G z)) n
    ContinuousOn G D → (∀z∈D,P (X (G z))=z.1 • orientationRay (z.2:OrientationCircle) ∧
      inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0) →
    G (1,0)≠G (1,1) →
    (∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z):=by
  intro D E X P H gc tr different
  let shift:=fun z:ℝ×ℝ=>(z.1,z.2+1)
  have sc:Continuous shift:=continuous_fst.prodMk (continuous_snd.add continuous_const)
  have into(z:ℝ×ℝ)(ze:z∈E):z∈D ∧ shift z∈D:=by
    exact ⟨⟨ze.1,ze.2.1,by linarith only [ze.2.2]⟩,⟨ze.1,by linarith only [ze.2.1],by linarith only [ze.2.2]⟩⟩
  have proj(z:ℝ×ℝ)(ze:z∈E):P (X (G (shift z)))=P (X (G z)):=by
    rw [(tr _ (into z ze).2).1,(tr _ (into z ze).1).1]
    change z.1 • orientationRay ((z.2+1:ℝ):OrientationCircle)=_
    rw [AddCircle.coe_add_period]
  let w:ℝ×ℝ:=(1,0)
  have we:w∈E:=⟨base,le_rfl,by change 0≤B-1;linarith⟩
  have convex:Convex ℝ E:=(convex_Icc lo hi).prod (convex_Icc 0 (B-1))
  have never(z:ℝ×ℝ)(ze:z∈E):G z≠G (shift z):=by
    intro equality
    obtain ⟨p,path⟩:=(convex.isPathConnected ⟨z,ze⟩).joinedIn z ze w we
    let k:C(unitInterval,s.carrier):=⟨G ∘ p,gc.comp_continuous p.continuous (fun t=>(into _ (path t)).1)⟩
    let b:C(unitInterval,s.carrier):=⟨fun t=>G (shift (p t)),gc.comp_continuous (sc.comp p.continuous) (fun t=>(into _ (path t)).2)⟩
    have eq k₀ := two_true_transverse_original_material_lifts_of_the_same_projected_path_with_the_same_material_seed_coincide_at_every_parameter s normal ap unit k b
      (show k 0=b 0 by simpa [k,b,p.source] using equality) (fun t=>proj _ (path t))
      (fun t=>⟨(tr _ (into _ (path t)).1).2,(tr _ (into _ (path t)).2).2⟩) k₀
    apply different
    simpa [k,b,p.target,w,shift] using eq 1
  have cx:Continuous X:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul a
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  let J:=fun z=>H (shift z)-H z
  have cont:ContinuousOn H D:=(cx.comp_continuousOn gc).inner continuousOn_const
  have cj:ContinuousOn J E:=(cont.comp sc.continuousOn (fun z hz=>(into z hz).2)).sub (cont.mono fun z hz=>(into z hz).1)
  have ne(z:ℝ×ℝ)(ze:z∈E):J z≠0:=by
    intro e
    have hh:H (shift z)=H z:=sub_eq_zero.mp e
    have bd:dist (X (G (shift z))) (X (G z))≤‖P (X (G (shift z)))-P (X (G z))‖+|H (shift z)-H z|:=by
      simpa only [H,real_inner_comm n] using (the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights unit (X (G (shift z))) (X (G z))).2
    rw [proj z ze,hh,sub_self,sub_self,norm_zero,abs_zero,add_zero] at bd
    exact never z ze (emb.injective (dist_le_zero.mp bd)).symm
  by_cases rise:∀z∈E,0<J z
  · exact Or.inl fun z hz=>sub_pos.mp (rise z hz)
  · push Not at rise
    obtain ⟨v,ev,hv⟩:=rise
    right
    intro z ez
    suffices neg:J z<0 from sub_neg.mp neg
    by_contra! nh
    obtain ⟨u,eu,hit⟩:=convex.isPreconnected.intermediate_value ev ez cj (show (0:ℝ)∈Icc (J v) (J z) from ⟨hv,nh⟩)
    exact ne u eu hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_nonclosing_base_turn_forces_strict_material_height_monotonicity_on_a_whole_transverse_polar_rectangle
