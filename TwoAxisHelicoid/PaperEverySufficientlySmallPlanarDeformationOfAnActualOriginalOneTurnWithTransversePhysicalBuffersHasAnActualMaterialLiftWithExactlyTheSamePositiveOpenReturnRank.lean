import TwoAxisHelicoid.PaperAnySmallContinuousDeformationOfTheTrueProjectionOfACompactOriginalMaterialFamilyLiftsJointlyAcrossAProportionalUniformlyTransversePhysicalBuffer
import TwoAxisHelicoid.PaperTwoOrderedTrueNormalMaterialTracksOverAnyOneMovingPhysicalBasePathCarryExactlyTheSameCompleteFiniteOpenFiberRankAtBothEnds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval Manifold ContDiff
theorem a_small_straight_deformation_of_the_true_projection_of_an_actual_material_path_with_a_positive_return_preserves_its_full_finite_monodromy_rank_on_the_deformed_based_loop
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){r:ℝ}(rp:0<r)(γ:C(unitInterval,s.carrier))(target:C(unitInterval,ℂ))(cl:target 1=target 0):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ concentrationPlaneInclusion unit (P (X p))+h • m∈range X}
    P (X (γ 1))=P (X (γ 0)) → H (γ 0)<H (γ 1) → dist (X (γ 1)) (X (γ 0))≤r →
    (∀t:unitInterval,dist (target t) (P (X (γ t)))<r) →
    (∀t:unitInterval,∀v:s.carrier,dist (X v) (X (γ t))≤8*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃κ:C(unitInterval,s.carrier),(∀t:unitInterval,P (X (κ t))=target t ∧ dist (X (κ t)) (X (γ t))<5*r) ∧
      H (κ 0)<H (κ 1) ∧ (E (γ 0) (γ 1)).Finite ∧ (E (κ 0) (κ 1)).Finite ∧ Nat.card (E (γ 0) (γ 1))=Nat.card (E (κ 0) (κ 1)):=by
  intro X P H E loop up small close trans
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  let B:C(unitInterval×unitInterval,ℂ):=⟨fun st=>P (X (γ st.2))+st.1.val • (target st.2-P (X (γ st.2))),by
    have cg:Continuous (fun st:unitInterval×unitInterval=>P (X (γ st.2))):=P.continuous.comp (emb.continuous.comp (γ.continuous.comp continuous_snd))
    exact cg.add ((continuous_subtype_val.comp continuous_fst).smul ((target.continuous.comp continuous_snd).sub cg))⟩
  have first(t:unitInterval):B (0,t)=P (X (γ t)):=by simp [B]
  have last(t:unitInterval):B (1,t)=target t:=by simp [B]
  have based(t:unitInterval):B (t,1)=B (t,0):=by simp only [B,ContinuousMap.coe_mk,loop,cl]
  have near(z t:unitInterval):dist (B (z,t)) (P (X (γ t)))<r:=by
    change dist (P (X (γ t))+z.val • (target t-P (X (γ t)))) (P (X (γ t)))<r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.property.1,←dist_eq_norm]
    exact (mul_le_of_le_one_left (dist_nonneg) z.property.2).trans_lt (close t)
  obtain ⟨F,start,info⟩:=any_continuous_deformation_of_true_projected_material_seeds_remaining_inside_their_uniform_transverse_buffer_disks_has_a_single_jointly_continuous_family_of_actual_original_lifts s normal ap unit rp γ B first near (fun k v d=>trans k v (by linarith only [d,rp]))
  let κ:C(unitInterval,s.carrier):=⟨fun t=>F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let β:C(unitInterval,ℂ):=⟨fun t=>B (t,0),B.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let f:=fun (k:unitInterval)=>(⟨fun t=>H (F (t,k)),(emb.continuous.comp (F.continuous.comp (continuous_id.prodMk continuous_const))).inner continuous_const⟩:C(unitInterval,ℝ))
  let J:=concentrationPlaneInclusion unit
  have ident(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have decomp(t k:unitInterval):J (B (t,k))+f k t • m=X (F (t,k)):=by rw [←(info t k).1,ident];change X (F (t,k))-H (F (t,k)) • m+H (F (t,k)) • m=_;abel
  have base(t:unitInterval):J (β t)+f 0 t • m=X (F (t,0)):=decomp t 0
  have endPt(t:unitInterval):J (β t)+f 1 t • m=X (F (t,1)):=by change J (B (t,0))+_=X _;rw [←based];exact decomp t 1
  have openCap(t k:unitInterval)(edge:k=0 ∨ k=1):X (F (t,k))∈closedBall (X (γ 0)) (6*r):=by
    rcases edge with rfl|rfl
    · exact mem_closedBall.mpr (by linarith only [(info t 0).2,rp])
    · exact mem_closedBall.mpr (by linarith only [dist_triangle (X (F (t,1))) (X (γ 1)) (X (γ 0)),(info t 1).2,small])
  have between(t:unitInterval)(h:ℝ)(band:h∈uIcc (f 0 t) (f 1 t)):J (β t)+h • m∈closedBall (X (γ 0)) (6*r):=by
    rw [←segment_eq_uIcc] at band
    obtain ⟨u,v,up',vp,wgt,eq⟩:=band
    have bound:=(convex_closedBall (X (γ 0)) (6*r)) (openCap t 0 (Or.inl rfl)) (openCap t 1 (Or.inr rfl)) up' vp wgt
    rw [←base,←endPt] at bound
    have mix:u • (J (β t)+f 0 t • m)+v • (J (β t)+f 1 t • m)=(u+v) • J (β t)+(u*f 0 t+v*f 1 t) • m:=by module
    change u*f 0 t+v*f 1 t=h at eq
    rwa [mix,wgt,one_smul,eq] at bound
  have u0:f 0 0=H (γ 0):=by change H (F (0,0))=H (γ 0);rw [start]
  have v0:f 1 0=H (γ 1):=by change H (F (0,1))=H (γ 1);rw [start]
  have β0:β 0=P (X (γ 0)):=first 0
  have β1:β 1=P (X (κ 0)):= (info 1 0).1.symm
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨ord,old,new,count⟩:=two_ordered_transverse_material_sheets_over_a_moving_planar_base_path_preserve_the_full_finite_open_original_fiber_rank_even_when_the_basepoints_differ (Ω:=univ) isOpen_univ J (fun _=>m) X _ emb J.contDiff.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) β (fun _=>mem_univ _) (f 0) (f 1) (by rwa [u0,v0])
    (fun t=>⟨F (t,0),(base t).symm⟩) (fun t=>⟨F (t,1),(endPt t).symm⟩) (fun t h inGap v eq=>by
      have bound:=between t h inGap
      rw [eq] at bound
      exact abs_pos.mp ((by norm_num : 0<(1/2:ℝ)).trans_le (trans 0 v (by linarith only [mem_closedBall.mp bound,rp]))))
  dsimp only at old new count
  rw [u0,v0,β0] at old count
  rw [β1] at new count
  exact ⟨κ,fun t=>⟨(info 1 t).1.trans (last t),(info 1 t).2⟩,ord 1,old,new,count⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_small_straight_deformation_of_the_true_projection_of_an_actual_material_path_with_a_positive_return_preserves_its_full_finite_monodromy_rank_on_the_deformed_based_loop
