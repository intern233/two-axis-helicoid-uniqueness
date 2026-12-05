import TwoAxisHelicoid.PaperEverySufficientlySmallPlanarDeformationOfAnActualOriginalOneTurnWithTransversePhysicalBuffersHasAnActualMaterialLiftWithExactlyTheSamePositiveOpenReturnRank
import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialTrackWhoseTruePlaneProjectionHasUniformSpeedHasPhysicalSpeedAtMostFourTimesItsProjectedSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
private theorem firstHalf {A:Type*}[TopologicalSpace A]{x z w:A}(f:Path x z)(g:Path z w)(u t:unitInterval)(eq:u.val=t.val/2):(f.trans g) u=f t:=by
  rw [Path.trans_apply,dite_eq_left (show u.val≤1/2 from by linarith only [eq,t.property.2])]
  congr 1
  apply Subtype.ext
  change 2*u.val=t.val
  linarith only [eq]
theorem a_buffered_material_turn_with_a_short_closing_path_lifts_every_sufficiently_close_exactly_parametrized_closed_path_with_the_same_full_positive_return_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){b:ℝ}(bp:0<b){p q e:s.carrier}(raw:Path p q)(closing:Path q e){y:ℂ}(Q:Path y y):
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let P:=concentrationPlaneProjection unit
    let H:=fun w:s.carrier=>inner ℝ (X w) m
    let E:=fun u v:s.carrier=>{h:ℝ|h∈Ioo (H u) (H v) ∧ concentrationPlaneInclusion unit (P (X u))+h • m∈range X}
    P (X e)=P (X p) → H p<H e → dist (X q) (X p)≤b/4 →
    (∀t:unitInterval,dist (Q t) (P (X (raw t)))≤b/4) →
    (∀t:unitInterval,dist (X (closing t)) (X q)≤b/16) →
    (∀t:unitInterval,∀v:s.carrier,dist (X v) (X (raw t))≤8*b → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃κ:C(unitInterval,s.carrier),(∀t:unitInterval,P (X (κ t))=Q t ∧ dist (X (κ t)) (X (raw t))<5*(b/2)) ∧
      H (κ 0)<H (κ 1) ∧ (E p e).Finite ∧ (E (κ 0) (κ 1)).Finite ∧ Nat.card (E p e)=Nat.card (E (κ 0) (κ 1)):=by
  intro X P H E loop up small close short angle
  let ω:=raw.trans closing
  let L:=Q.trans (Path.refl y)
  have oq:dist (X e) (X q)≤b/16:=by simpa only [closing.target] using short 1
  have ep:dist (X e) (X p)≤b/2:=by linarith only [dist_triangle (X e) (X q) (X p),oq,small,bp]
  have endQ:dist y (P (X q))≤b/4:=by simpa only [raw.target,Q.target] using close 1
  have projected(t:unitInterval):dist (P (X (closing t))) (P (X q))≤b/16:=by
    rw [dist_eq_norm,←P.map_sub]
    have z:=short t
    rw [dist_eq_norm] at z
    exact ((concentrationPlaneProjection_properties unit).2.2.1 _).trans z
  have pieces(t:unitInterval):ω t∈Set.range raw ∪ Set.range closing:=Path.trans_range raw closing ▸ (show ω t∈Set.range ω from ⟨t,rfl⟩)
  have normalCap(t:unitInterval)(v:s.carrier)(near:dist (X v) (X (ω t))≤8*(b/2)):
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|:=by
    obtain ⟨s,eq⟩|⟨s,eq⟩:=pieces t
    · exact angle s v (by rw [eq];linarith only [near,bp])
    · apply angle 1 v
      rw [raw.target]
      rw [←eq] at near
      linarith only [dist_triangle (X v) (X (closing s)) (X q),near,short s,bp]
  have closeEnd:P (X (ω 1))=P (X (ω 0)):=by rwa [ω.target,ω.source]
  have above:H (ω 0)<H (ω 1):=by rwa [ω.target,ω.source]
  have gap:dist (X (ω 1)) (X (ω 0))≤b/2:=by rwa [ω.target,ω.source]
  have near(t:unitInterval):dist (L t) (P (X (ω t)))<b/2:=by
    dsimp only [L,ω]
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with h
    · exact (close _).trans_lt (by linarith)
    · let v:unitInterval:=⟨2*t.val-1,by constructor <;> linarith only [not_le.1 h,t.property.2]⟩
      change dist y (P (X (closing v)))<b/2
      linarith only [dist_triangle y (P (X q)) (P (X (closing v))),endQ,(dist_comm (P (X (closing v))) (P (X q))) ▸ projected v,bp]
  obtain ⟨F,info,hi,old,new,count⟩:=a_small_straight_deformation_of_the_true_projection_of_an_actual_material_path_with_a_positive_return_preserves_its_full_finite_monodromy_rank_on_the_deformed_based_loop s normal ap unit (half_pos bp) ω.toContinuousMap L.toContinuousMap (L.target.trans L.source.symm) closeEnd above gap near normalCap
  let l:C(unitInterval,unitInterval):=⟨fun t=>⟨t.val/2,by constructor <;> linarith only [t.property.1,t.property.2]⟩,by fun_prop⟩
  let h:C(unitInterval,unitInterval):=⟨fun t=>⟨(1+t.val)/2,by constructor <;> linarith only [t.property.1,t.property.2]⟩,by fun_prop⟩
  have stopped(t:unitInterval):L (h t)=y:=by
    change (Q.trans (Path.refl y)) (h t)=y
    rw [Path.trans_apply]
    split_ifs with hh
    · convert Q.target using 2
      apply Subtype.ext
      change 2*((1+t.val)/2)=1
      change (1+t.val)/2≤1/2 at hh
      linarith only [t.property.1,hh]
    · rfl
  have right(t:unitInterval):P (X (F (h t)))=y:=(info _).1.trans (stopped t)
  let R:=F.comp h
  have lips:=a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed s normal ap unit R (C:=0) (fun u t=>by change dist (P (X (F (h u)))) (P (X (F (h t))))≤0*dist u t;rw [right,right,dist_self,zero_mul])
    (fun t=>normalCap (h t) (R t) (by have d:dist (X (R t)) (X (ω (h t)))<5*(b/2):=(info (h t)).2;linarith only [d,bp]))
  have inj:Injective X:=(Homeomorph.smulOfNeZero a ap.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have constEnd:F (h 0)=F (h 1):=inj (dist_le_zero.mp (by have d:=lips 0 1;change dist (X (R 0)) (X (R 1))≤(4*0)*dist (0:unitInterval) 1 at d;rw [mul_zero,zero_mul] at d;exact d))
  have middle:l 1=h 0:=Subtype.ext (by norm_num [l,h])
  have start:l 0=0:=Subtype.ext (by norm_num [l])
  have finish:h 1=1:=Subtype.ext (by norm_num [h])
  have endEq:F (l 1)=F 1:=by rwa [middle,←finish]
  let κ:=F.comp l
  have ks:κ 0=F 0:=congrArg F start
  have ke:κ 1=F 1:=endEq
  change (E (ω 0) (ω 1)).Finite at old
  change (E (F 0) (F 1)).Finite at new
  change Nat.card (E (ω 0) (ω 1))=Nat.card (E (F 0) (F 1)) at count
  rw [ω.source,ω.target] at old count
  refine ⟨κ,?_,by rw [ks,ke];exact hi,old,by rw [ks,ke];exact new,by rw [ks,ke];exact count⟩
  intro t
  refine ⟨(info (l t)).1.trans (firstHalf Q (Path.refl y) (l t) t rfl),?_⟩
  have d:dist (X (F (l t))) (X ((raw.trans closing) (l t)))<5*(b/2):=(info (l t)).2
  rwa [firstHalf raw closing (l t) t rfl] at d
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_buffered_material_turn_with_a_short_closing_path_lifts_every_sufficiently_close_exactly_parametrized_closed_path_with_the_same_full_positive_return_rank
