import TwoAxisHelicoid.PaperAllActualHeightsInOneSpecifiedTurnGapOfACapturedOriginalCMSpiralAreInBijectionWithTheEntireSetOfItsInterleavingMaterialComponentsOnEveryRadiusAndPhase
import TwoAxisHelicoid.PaperEveryOriginalMaterialHitInOneSpecifiedOpenGapOfAGenuineCapturedSpiralLiesWithinFourTimesThatRayRadiusOfItsActualCurvatureCore
import TwoAxisHelicoid.PaperAnySampleNearASpecifiedNonzeroSingularityReachesOneGenuineMacroscopicCMSpiralWhoseEveryIndividualTurnGapFiberHasUniformlyBoundedRankAmongAllOriginalMaterialInAFixedPhysicalWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
private theorem finite_heights_of_bounded_finite_samples {F:Set ℝ}{M:ℝ}
    (bound:∀j:ℕ,∀b:Fin j→ℝ,Injective b → (∀k,b k∈F) → (j:ℝ)≤M):F.Finite ∧ (Nat.card F:ℝ)≤M:=by
  classical
  have finite:F.Finite:=by
    by_contra fail
    have inst:Infinite F:=Set.infinite_coe_iff.mpr fail
    let f:=Infinite.natEmbedding F
    obtain ⟨j,hj⟩:=exists_nat_gt M
    let b:=fun k:Fin j=>((f k.val).val:ℝ)
    exact hj.not_ge (bound j b (Subtype.val_injective.comp (f.injective.comp Fin.val_injective)) (fun k=>(f k.val).property))
  let _:=finite.fintype
  let e:Fin (Nat.card F)≃F:=by rw [Nat.card_eq_fintype_card];exact (Fintype.equivFin F).symm
  exact ⟨finite,bound _ (fun k=>(e k).val) (Subtype.val_injective.comp e.injective) (fun k=>(e k).property)⟩
theorem uniform_capture_of_all_material_in_a_fixed_window_of_a_true_spiral_forces_one_finite_original_fiber_rank_independent_of_radius_and_angle_across_the_whole_inner_macroscopic_annulus
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n){η:ℝ}(ηp:0<η):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ R C D C₃ r₀ M:ℝ,0<σ ∧ σ≤η ∧ 0<R ∧ 1≤C ∧ 8≤D ∧ 0<C₃ ∧ 0<r₀ ∧ 0<M ∧
      ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ C/κ i q<r₀/2 ∧
        ∃w:OriginalCapturedSpiralGapWitness s (a i) q (C/κ i q) R n σ C D C₃,
          let Z:=fun p=>w.band.frame (a i • s.position p-a i • s.position q)
          let u:=fun x:ℝ×ℝ=>w.band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
          let F:=fun x:ℝ×ℝ=>{b:ℝ|u (x.1,x.2+2*Real.pi)<b ∧ b<u x ∧ ∃v:s.carrier,Z v=otherHalfBandMap (x.1,x.2,b)}
          ∃m:ℕ,(m:ℝ)≤M ∧ ∀r∈Ioc ((3/4:ℝ)*(C/κ i q)) r₀,∀φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2),
            (F (r,φ)).Finite ∧ Nat.card (F (r,φ))=m:=by
  intro X κ
  obtain ⟨σ,R,C,D,C₃,δ,M,sp,sη,slim,prod,rp,c1,d8,c3,δp,mp,all⟩:=every_sample_near_a_genuine_nonzero_singularity_reaches_one_actual_macroscopic_cm_spiral_having_a_uniform_rank_bound_on_all_original_material_in_every_turn_gap_fiber_inside_a_fixed_physical_window s ap shr z nz sing turns ηp
  have cp:0<C:=zero_lt_one.trans_le c1
  have dp:0<D:=by linarith
  let r₀:=min (δ/8) ((7/48:ℝ)*R/D)
  have pos:0<r₀:=lt_min (by positivity) (by positivity)
  have outer:r₀<(7/24:ℝ)*R/D:=by
    apply (min_le_right _ _).trans_lt
    exact (div_lt_div_iff_of_pos_right dp).mpr (mul_lt_mul_of_pos_right (by norm_num) rp)
  refine ⟨σ,R,C,D,C₃,r₀,M,sp,sη,rp,c1,d8,c3,pos,mp,?_⟩
  intro θ ep H
  obtain ⟨h,hp,cores⟩:=all θ ep (max H (2*C/r₀))
  refine ⟨h,hp,?_⟩
  filter_upwards [cores] with i pick p near
  obtain ⟨q,path,large,kp,close,fits,w,allV,rank⟩:=pick p near
  have short:C/κ i q<r₀/2:=by
    have big:2*C<κ i q*r₀:=(div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt large)
    exact (div_lt_iff₀ kp).mpr (by linarith only [big,mul_comm (κ i q) r₀])
  refine ⟨q,path,(le_max_left _ _).trans_lt large,kp,short,w,?_⟩
  intro Z u F
  let V:=connectedComponentIn ((X i) ⁻¹' ball (X i q) w.cut) q
  let low:=w.graph.α+Real.pi/2
  let high:=w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
  let rin:=(3/4:ℝ)*(C/κ i q)
  let rout:=(7/24:ℝ)*R/D
  let gap:=otherHalfBandSpace rin rout low high u
  let E:=gap∩Z '' V
  let comp:=(fun y=>connectedComponentIn E y) '' E
  let FV:=fun x:ℝ×ℝ=>{b:ℝ|u (x.1,x.2+2*Real.pi)<b ∧ b<u x ∧ otherHalfBandMap (x.1,x.2,b)∈Z '' V}
  have byRank:= the_complete_height_fiber_between_specified_turns_of_a_captured_disk_spiral_parametrizes_all_of_its_interleaving_material_components_at_every_radius_and_phase w.disk w.graph w.band w.pointPair.s_pos turns d8 fits
  simp only [sub_self,sub_zero] at byRank
  have allRanks(r:ℝ)(rr:r∈Ioc rin r₀)(φ:ℝ)(angle:φ∈Ioo low high):(F (r,φ)).Finite ∧ (Nat.card (F (r,φ)):ℝ)≤M ∧ Nat.card (F (r,φ))=Nat.card comp:=by
    have strip:(r,φ)∈otherHalfBandStrip rin rout low high:=⟨⟨rr.1,rr.2.trans_lt outer⟩,angle⟩
    have closeV(b:ℝ)(lo:u (r,φ+2*Real.pi)<b)(hi:b<u (r,φ))(v:s.carrier)(hv:Z v=otherHalfBandMap (r,φ,b)):X i v∈ball z δ:=by
      have distb:dist (X i v) (X i q)≤4*r:=any_material_hit_whose_height_lies_between_one_prescribed_pair_of_genuine_disk_spiral_turns_is_at_most_four_projected_radii_from_the_same_curvature_core w turns sp slim prod d8 fits (r,φ) strip b lo hi v hv
      have cap:4*r≤δ/2:=by linarith only [rr.2,min_le_left (δ/8) ((7/48:ℝ)*R/D)]
      exact mem_ball.mpr (by linarith only [dist_triangle (X i v) (X i q) z,distb,cap,close])
    have same:F (r,φ)=FV (r,φ):=by
      ext b
      constructor
      · rintro ⟨lo,hi,v,eq⟩
        exact ⟨lo,hi,v,allV (closeV b lo hi v eq),eq⟩
      · rintro ⟨lo,hi,v,_,eq⟩
        exact ⟨lo,hi,v,eq⟩
    obtain ⟨e,_⟩:=byRank (r,φ) strip
    have isom:Nat.card (F (r,φ))=Nat.card comp:=by
      rw [same]
      have e':FV (r,φ)≃comp:=by simpa only [sub_self,sub_zero] using e
      exact Nat.card_congr e'
    obtain ⟨fin,bd⟩:=finite_heights_of_bounded_finite_samples (F:=F (r,φ)) (M:=M) (by
      intro j b ib exists'
      apply rank (r,φ) strip b ib
      intro k
      obtain ⟨lo,hi,v,hv⟩:=exists' k
      exact ⟨lo,hi,v,closeV _ lo hi v hv,hv⟩)
    exact ⟨fin,bd,isom⟩
  have rad:r₀∈Ioc rin r₀:=⟨by dsimp [rin];linarith only [short,div_pos cp kp,pos],le_rfl⟩
  have ang:low<high:=by
    have hN:(23:ℝ)≤((n-1:ℕ):ℝ):=by exact_mod_cast (show 23≤n-1 by omega)
    dsimp [low,high];nlinarith only [mul_le_mul_of_nonneg_left hN Real.pi_pos.le,Real.pi_pos]
  have mid:(low+high)/2∈Ioo low high:=⟨by linarith only [ang],by linarith only [ang]⟩
  have cap:=allRanks _ rad _ mid
  refine ⟨Nat.card comp,?_,fun r rr φ angle=>⟨(allRanks r rr φ angle).1,(allRanks r rr φ angle).2.2⟩⟩
  rw [←cap.2.2];exact cap.2.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_capture_of_all_material_in_a_fixed_window_of_a_true_spiral_forces_one_finite_original_fiber_rank_independent_of_radius_and_angle_across_the_whole_inner_macroscopic_annulus
