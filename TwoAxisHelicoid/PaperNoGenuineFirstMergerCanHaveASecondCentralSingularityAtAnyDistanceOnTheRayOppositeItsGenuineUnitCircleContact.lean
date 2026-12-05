import TwoAxisHelicoid.PaperTwoCapsOfACentralMaterialDiskCannotBothJoinOneCoreAcrossAnExteriorClosablePerpendicularDiameterOfAnyPrescribedLength
import TwoAxisHelicoid.PaperTheDesignatedSeedComponentOfAnyFirstMergerSupportsASingleSubunitDiskWithAnArbitrarilyLongStraightPerpendicularTransverseMaterialDiameter
import TwoAxisHelicoid.PaperAllActualBallExteriorsOnAnUnmarkedOriginalSurfaceAreConnectedAndEveryFixedCompactMaterialCoreIsEventuallyInsideTheSamePrescribedSubcriticalComponent
import TwoAxisHelicoid.PaperEveryActualUnmarkedBlowdownSeesTheEntireClosedDiskOfEachCentralPlaneInTheSpatialTraceOfTheTrueComponentContainingAnyChosenFixedMaterialPoint
import TwoAxisHelicoid.PaperANonzeroSingularityBeyondTheNegativeUnitDirectionConnectsTheTrueMaterialNearThatUnitDirectionThroughABoundedStrictlyNegativeCorridor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem distance_of_subunit_radial_mark_to_its_unit_endpoint {v:E3}(un:‖v‖=1){b:ℝ}(le:b≤1):dist (b • v) v=1-b := by
  calc
    _ = ‖(b-1) • v‖:=by rw [dist_eq_norm,sub_smul,one_smul]
    _ = _:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr le),un,mul_one];ring

private theorem a_unit_endpoint_has_distance_at_least_one_from_the_perpendicular_midplane {z v:E3}
    (vu:‖v‖=1)(zero:inner ℝ z v=0):1≤dist z v := by
  have h:=abs_real_inner_le_norm (z-v) v
  rw [inner_sub_left,zero,real_inner_self_eq_norm_sq,vu,one_pow,zero_sub,abs_neg,abs_one,mul_one] at h
  exact h

/-- A second singularity arbitrarily far on the opposite ray would supply cap connections between
the real first-merger banks. A perpendicular diameter on the seed sheet crosses that
bridge once and closes in the connected ball exterior, contradicting separation in
the original surface's topological end. -/
theorem no_genuine_first_merger_can_have_a_second_central_singularity_anywhere_beyond_its_opposite_unit_direction
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){w:E3}(ws:w∈D.P)(wl:inner ℝ w m=0)(wu:‖w‖=1){T:ℝ}(big:1<T):(-T) • w∉D.P := by
  classical
  intro ns
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun i (p:s.carrier)=>a i • X p
  let J:=concentrationPlaneInclusion flat.1
  let P:=concentrationPlaneProjection flat.1
  let cc:=fun i b p=>connectedComponentIn ((Y i) ⁻¹' ball (0:E3) b) p
  have ct(i):Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨K,kc,deny⟩:=two_caps_off_a_material_disk_cannot_both_join_the_same_core_across_an_exterior_closable_perpendicular_diameter_of_arbitrary_length s core
  obtain ⟨e,eu,realDir,perp,r,rp,r1,make⟩:=one_designated_first_merger_sheet_covers_each_nearly_unit_disk_and_a_straight_perpendicular_diameter_of_any_prescribed_length D flat ws wl wu
  have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have negu:‖-w‖=1:=(norm_neg w).trans wu
  have negl:inner ℝ (-w) m=0:=by rw [inner_neg_left,wl,neg_zero]
  let rad:ℝ:=1/8
  have positive:0<rad:=by norm_num [rad]
  have loc(v:E3)(vs:v∈D.P)(vu:‖v‖=1):∃h>0,∀ᶠ i in atTop,∀p q:s.carrier,Y i p∈ball v h→Y i q∈ball v h→JoinedIn ((Y i) ⁻¹' ball v rad) p q:=
    every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s D.marks.positive D.marks.shrinks (norm_ne_zero_iff.mp (by rw [vu];norm_num)) (D.singular v vs) rad positive
  obtain ⟨h,hp,right⟩:=loc w ws wu
  obtain ⟨l,lp,left⟩:=a_genuine_singularity_beyond_the_negative_unit_direction_connects_all_samples_near_that_direction_in_a_bounded_strictly_negative_corridor D flat wl wu big ns
  let d:=min rad (min h l)/4
  have dp:0<d:=div_pos (lt_min positive (lt_min hp lp)) (by norm_num)
  have four:4*d=min rad (min h l):=by dsimp only [d];ring
  have dr:4*d≤rad:=four.le.trans (min_le_left _ _)
  have dh:4*d≤h:=four.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dl:4*d≤l:=four.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let b:=1-d
  have bp:0<b:=by dsimp [b,rad] at dr ⊢;linarith
  have b1:b<1:=sub_lt_self _ dp
  let c:=(1+max b r)/2
  have bc:b<c:=by dsimp only [c];linarith only [le_max_left b r,max_lt b1 r1]
  have rc:r<c:=by dsimp only [c];linarith only [le_max_right b r,max_lt b1 r1]
  have c1:c<1:=by dsimp only [c];linarith only [max_lt b1 r1]
  have cp:=bp.trans bc
  let δ:=(1-c)/2
  have δp:0<δ:=half_pos (sub_pos.mpr c1)
  have small:c+δ<1:=by dsimp only [δ];linarith
  have δd:δ<d:=by dsimp only [δ];dsimp only [b] at bc;linarith
  have covered:=in_every_genuine_raw_unmarked_blowdown_the_component_containing_each_fixed_core_point_has_the_whole_closed_central_planar_disk_in_its_spatial_trace s core D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat bp
  have mark(v:E3)(vu:‖v‖=1)(vl:inner ℝ v m=0)(h':ℝ)(margin:4*d≤h'):∀ᶠ i in (D.l:Filter ℕ),∃q∈cc i b core,Y i q∈ball v h':=by
    have normB:‖b • v‖≤b:=by rw [norm_smul,Real.norm_of_nonneg bp.le,vu,mul_one]
    have tr:=covered (b • v) normB (by rw [real_inner_smul_left,vl,mul_zero])
    have nb:b • v∈ball v h':=mem_ball.mpr (by rw [distance_of_subunit_radial_mark_to_its_unit_endpoint vu b1.le];dsimp only [b];linarith)
    filter_upwards [tr _ (isOpen_ball.mem_nhds nb)] with i ⟨_,⟨q,qc,rfl⟩,near⟩
    obtain ⟨p,pn,pc⟩:=mem_closure_iff.mp qc _ (isOpen_ball.preimage (ct i)) near
    exact ⟨p,pc,pn⟩
  have captures:=every_fixed_compact_core_of_an_unmarked_surface_eventually_belongs_to_its_distinguished_component_in_every_fixed_positive_scaled_ball s core D.marks.positive D.marks.shrinks kc bp
  obtain ⟨i,⟨F,cf,inj,open0,seed,values⟩,⟨p,pB,pw⟩,⟨q,qB,qn⟩,ljoin,rjoin,allK⟩:=
    ((make (T+3) (by linarith) c rc c1 δ δp small).and ((mark w wu wl h dh).and ((mark (-w) negu negl l dl).and
    (left.and ((right.filter_mono D.finer).and (captures.filter_mono D.finer)))))).exists
  let W:=closedBall (0:ℂ) c
  let v:=fun t:ℝ=>(((T+3)*t:ℝ):ℂ)*Complex.I
  let V:=v '' Icc (-1:ℝ) 1
  let B:=cc i b core
  let G:={p:s.carrier|(T+2)<‖Y i p‖}
  have pm:(c:ℂ)∈W:=mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real,Real.norm_of_nonneg cp.le])
  have nm:-(c:ℂ)∈W:=mem_closedBall_zero_iff.mpr ((norm_neg _).le.trans (mem_closedBall_zero_iff.mp pm))
  have nearP:Y i (F (c:ℂ))∈ball w h:=by
    have mid:dist (J ((c:ℂ)*e)) w=1-c:=by rw [realDir,distance_of_subunit_radial_mark_to_its_unit_endpoint wu c1.le]
    apply mem_ball.mpr
    have val:=(values (c:ℂ) (Or.inl pm)).2
    exact (dist_triangle _ (J ((c:ℂ)*e)) _).trans_lt (by dsimp only [b] at bc;linarith only [val,mid,dh,dp,bc,δd])
  have nearN:Y i (F (-(c:ℂ)))∈ball (-w) l:=by
    have dir:J ((-(c:ℂ))*e)=c • (-w):=by rw [neg_mul,map_neg,realDir,smul_neg]
    have mid:dist (J ((-(c:ℂ))*e)) (-w)=1-c:=by rw [dir,distance_of_subunit_radial_mark_to_its_unit_endpoint negu c1.le]
    apply mem_ball.mpr
    have val:=(values (-(c:ℂ)) (Or.inl nm)).2
    exact (dist_triangle _ (J ((-(c:ℂ))*e)) _).trans_lt (by dsimp only [b] at bc;linarith only [val,mid,dl,dp,bc,δd])
  obtain ⟨α,al⟩:=ljoin q _ qn nearN
  obtain ⟨β,be⟩:=rjoin p _ pw nearP
  have projection(z:ℂ)(hz:z∈W∪V):‖z‖≤‖Y i (F z)‖:=by
    have e':‖P (Y i (F z))‖=‖z‖:=by rw [(values z hz).1,norm_mul,eu,mul_one]
    exact e'.symm.le.trans ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
  have disB:Disjoint B (F '' V):=by
    apply disjoint_left.mpr
    rintro y yb ⟨z,zv,rfl⟩
    have low:‖Y i (F z)‖<b:=mem_ball_zero_iff.mp (connectedComponentIn_subset ((Y i) ⁻¹' ball 0 b) core yb)
    have zw:z∈W:=mem_closedBall_zero_iff.mpr ((projection _ (Or.inr zv)).trans (low.le.trans bc.le))
    have sb:=seed (mem_image_of_mem F zw)
    have cb: F z∈cc i 1 core:=connectedComponentIn_mono core (preimage_mono (ball_subset_ball b1.le)) yb
    have eq:cc i 1 (D.marks.point i)=cc i 1 core:=(connectedComponentIn_eq sb).trans (connectedComponentIn_eq cb).symm
    have root:D.marks.point i∈cc i 1 (D.marks.point i):=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,sb⟩)
    exact (lt_irrefl (1:ℝ)) ((D.marks.exactOpen i 1).mp (show D.marks.point i∈cc i 1 core by rw [←eq];exact root))
  have go:IsOpen G:=isOpen_lt continuous_const (ct i).norm
  have gp:IsPreconnected G:=by
    have eq:G={p:s.carrier|((T+2))/(a i)<dist (X p) 0}:=by
      ext p
      change (T+2)<‖a i • X p‖ ↔ ((T+2))/(a i)<dist (X p) 0
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (D.marks.positive i).le,div_lt_iff₀ (D.marks.positive i),mul_comm (a i)]
    rw [eq]
    exact every_open_physical_ball_exterior_of_an_unmarked_original_surface_is_preconnected s 0 _
  have coreLow(y:s.carrier)(yb:y∈B):‖Y i y‖<b:=mem_ball_zero_iff.mp (connectedComponentIn_subset _ core yb)
  have disG:Disjoint B G:=disjoint_left.mpr (fun y yb yg=>by have h:(T+2)<‖Y i y‖:=yg;linarith only [coreLow y yb,h,b1,big])
  have ends(t:ℝ)(ht:t∈Icc (-1:ℝ) 1)(et:|t|=1):F (v t)∈G:=by
    have cap:=projection (v t) (Or.inr (mem_image_of_mem _ ht))
    have dist:‖v t‖=T+3:=by
      change ‖(((T+3)*t:ℝ):ℂ)*Complex.I‖=T+3
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,et,mul_one,abs_of_pos (by linarith : 0<T+3)]
    change (T+2)<‖Y i (F (v t))‖
    linarith only [dist,cap]
  have web:Disjoint (F '' W) G:=by
    apply disjoint_left.mpr
    rintro _ ⟨z,zw,rfl⟩ outer
    have l:‖Y i (F z)‖<1:=mem_ball_zero_iff.mp (connectedComponentIn_subset ((Y i) ⁻¹' ball 0 1) (D.marks.point i) (seed (mem_image_of_mem F zw)))
    have h:(T+2)<‖Y i (F z)‖:=outer
    linarith only [l,h,big]
  have stripAway(y:s.carrier){w':E3}(un:‖w'‖=1)(orth:∀t,inner ℝ (J (v t*e)) w'=0)
      (yy:Y i y∈ball w' rad):y∉F '' V∪G:=by
    have near:=mem_ball.mp yy
    have bd:=dist_triangle (Y i y) w' 0
    rw [dist_zero_right,dist_zero_right,un] at bd
    rintro (⟨_,⟨t,ht,rfl⟩,rfl⟩|top)
    · have est:=a_unit_endpoint_has_distance_at_least_one_from_the_perpendicular_midplane un (orth t)
      have x:=dist_triangle (J (v t*e)) (Y i (F (v t))) w'
      rw [dist_comm (J (v t*e)) (Y i (F (v t)))] at x
      have tiny:=(values (v t) (Or.inr (mem_image_of_mem _ ht))).2
      dsimp only [rad] at dr near
      linarith only [tiny,x,near,est,δd,dr]
    · have h:(T+2)<‖Y i y‖:=top
      dsimp only [rad] at near
      linarith only [bd,near,h,big]
  apply deny (show 1<T+3 by linarith) cp c1.le F cf inj open0 (disB.symm.mono_right allK) G go gp (disG.symm.mono_right allK)
    (ends (-1) (by constructor <;> norm_num) (by norm_num)) (ends 1 (by constructor <;> norm_num) (by norm_num)) web B (range α) (range β)
    isPreconnected_connectedComponentIn (isPreconnected_range α.continuous) (isPreconnected_range β.continuous)
    ⟨q,qB,α.source_mem_range⟩ ⟨p,pB,β.source_mem_range⟩ α.target_mem_range β.target_mem_range
  apply disjoint_left.mpr
  rintro y ((yb|⟨t,rfl⟩)|⟨t,rfl⟩) bad
  · exact (bad.elim (fun h=>disjoint_left.mp disB yb h) (fun h=>disjoint_left.mp disG yb h))
  · have cut:inner ℝ (Y i (α t)) w< -(1/2:ℝ) ∧ ‖Y i (α t)‖<T+1:=al t
    rcases bad with ⟨_,⟨u,hu,rfl⟩,eq⟩|hi
    · have val:=(values (v u) (Or.inr (mem_image_of_mem _ hu))).2
      rw [eq,dist_eq_norm] at val
      have est:=abs_real_inner_le_norm (Y i (α t)-J (v u*e)) w
      rw [inner_sub_left,show inner ℝ (J (v u*e)) w=0 from perp ((T+3)*u),sub_zero,wu,mul_one] at est
      dsimp only [rad] at dr
      linarith only [neg_le_abs (inner ℝ (Y i (α t)) w),est,cut.1,val,δd,dr]
    · change T+2<‖Y i (α t)‖ at hi
      linarith only [cut.2,hi]
  · exact stripAway _ wu (fun u=>perp ((T+3)*u)) (be t) bad
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_genuine_first_merger_can_have_a_second_central_singularity_anywhere_beyond_its_opposite_unit_direction
