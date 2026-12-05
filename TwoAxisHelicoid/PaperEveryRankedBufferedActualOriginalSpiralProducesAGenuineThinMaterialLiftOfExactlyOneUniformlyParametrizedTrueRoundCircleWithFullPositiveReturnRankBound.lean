import TwoAxisHelicoid.PaperReplacingOneBufferedMaterialTurnAndItsTrueClosingChordByAnyCloseOnceParametrizedLoopPreservesTheCompletePositiveReturnRankAndLocalizedActualMaterialLift
import TwoAxisHelicoid.PaperOneGenuinePlanarLinearIsometryApproximatesEveryPointOfAnActualOriginalSpiralByItsUniformlyParametrizedTrueRoundCircleAtTheSamePhase
import TwoAxisHelicoid.PaperAnActualAlignedCMSpiralTurnAndBothItsOrderedEndsHavePreciseTrueRoundAnnulusAndShortChordEstimatesUniformForEveryNearbyFixedPhysicalCenter
import TwoAxisHelicoid.PaperAnActualMaterialReturnAlongAStraightTrueProjectedChordStaysWithinFourTimesThatProjectedChordLengthOfItsActualForwardEndpoint
import TwoAxisHelicoid.PaperClosingAnActualOriginalSpatialTurnWithASpecifiedTruePlaneHeightTrackProducesAGenuineMaterialPathWhoseEndpointsHaveTheSameTrueProjectionAndStrictlyDifferentHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem each_ranked_original_spiral_turn_lifts_a_true_uniformly_angular_euclidean_circle_with_positive_bounded_full_material_monodromy_and_a_transverse_tube_at_every_parameter
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){r η:ℝ}(rp:0<r)(lr:ℓ<r)(width:r<R/(2*D))
    (ep:0<η)(es:η≤1/64)(frame:‖graphFrameHorizontal w.band.frame m‖≤η/32){φ:ℝ}
    (start:w.graph.α<φ)(finish:φ+2*Real.pi<w.graph.α+2*Real.pi*(n:ℝ))(c:ℂ):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let π:=fun z:E3=>z-inner ℝ z m • m
    let ξ:=fun θ:ℝ=>(Real.log r:ℂ)+(θ:ℂ)*Complex.I
    let lo:=w.band.u (ξ (φ+2*Real.pi))
    let hi:=w.band.u (ξ φ)
    let Z:=fun v:s.carrier=>w.band.frame (a • s.position v-a • s.position q)
    let F:={b:ℝ|lo<b ∧ b<hi ∧ ∃v:s.carrier,Z v=otherHalfBandMap (r,φ,b)}
    let P:=concentrationPlaneProjection unit
    dist (P (X q)) c≤η*r/32 →
    (∀u∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n,u.re=Real.log r →
      |w.band.u u|≤η*r/8 ∧ ∀v:s.carrier,dist (X v) (X (w.graph.Ψ u))≤8*η*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    F.Finite → ∃(U:ℂ→ₗᵢ[ℝ]ℂ)(forward:Bool)(κ:C(unitInterval,s.carrier)),(∀t:unitInterval,
      P (X (κ t))=c+U (Complex.exp (ξ (φ+2*Real.pi*(if forward then t else unitInterval.symm t).val))) ∧
      |inner ℝ (X (κ t)-X q) m|≤3*(η*r) ∧
      ∀v:s.carrier,dist (X v) (X (κ t))≤5*(η*r) → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) ∧
      inner ℝ (X (κ 0)) m < inner ℝ (X (κ 1)) m ∧
      let E:={h:ℝ|h∈Ioo (inner ℝ (X (κ 0)) m) (inner ℝ (X (κ 1)) m) ∧ π (X (κ 0))+h • m∈range X}
      E.Finite ∧ Nat.card E≤Nat.card F:=by
  intro X π ξ lo hi Z F P center buffer fi
  obtain ⟨γ,param,sep,projected,geo⟩:=each_actual_buffered_original_spiral_turn_stays_in_the_thin_true_round_annulus_about_every_nearby_prescribed_center_and_its_true_endpoint_projection_chord_is_quantitatively_shorter_than_its_material_chord w unit rp ep es frame lr width start finish c center buffer
  obtain ⟨b,b',pair,_,g,last,jump,track,old,count⟩:=on_every_central_ray_of_the_actual_captured_spiral_one_whole_material_turn_and_a_short_true_planar_closing_segment_produce_a_nonzero_true_normal_return_with_full_integer_rank_bounded_by_the_old_rank s normal ap unit w rp lr width ep es frame start finish buffer fi
  obtain ⟨e,δ,same,height,body⟩:=an_actual_return_height_track_after_one_original_material_turn_closes_that_turn_by_a_genuine_path_and_preserves_its_true_normal_endpoint_rank s ap unit (p:=b) (q:=b') g last (fun t=>(track t).2)
  change π (X e)=π (X b) at same
  change inner ℝ (X e) m=g 0 at height
  change ∀t:unitInterval,X (δ t)=π (X b)+(unitInterval.symm t).val • (π (X b')-π (X b))+g (unitInterval.symm t) • m at body
  have zero:γ 0=w.graph.Ψ (ξ φ):=by simpa [ξ] using param 0
  have one:γ 1=w.graph.Ψ (ξ (φ+2*Real.pi)):=by simpa [ξ] using param 1
  have points:(b=γ 0 ∧ b'=γ 1) ∨ (b=γ 1 ∧ b'=γ 0):=by rwa [zero,one]
  let forward:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  let phase:=fun t:unitInterval=>φ+2*Real.pi*t.val
  have re(θ:ℝ):(ξ θ).re=Real.log r:=by simp [ξ]
  have im(θ:ℝ):(ξ θ).im=θ:=by simp [ξ]
  have lp:=w.pointPair.s_pos
  have region(t:unitInterval):ξ (phase t)∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n:=by
    have j:φ≤phase t:=by dsimp [phase];nlinarith only [mul_nonneg Real.pi_pos.le t.property.1]
    have k:phase t≤φ+2*Real.pi:=by dsimp [phase];nlinarith only [mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le]
    exact ⟨(re _).symm ▸ Real.log_lt_log (by positivity:0<ℓ/4) (by linarith only [lp,lr]),(re _).symm ▸ Real.log_lt_log rp width,(im _).symm ▸ start.trans_le j,(im _).symm ▸ k.trans_lt finish⟩
  obtain ⟨U,targetBound⟩:=one_fixed_physical_planar_isometry_controls_the_distance_from_each_original_spiral_sample_to_its_true_round_circle_at_exactly_the_same_argument_and_controls_its_true_normal_height w unit rp ep frame c center
  let u:C(unitInterval,ℂ):=⟨fun t=>c+U (Complex.exp (ξ (phase t))),by dsimp [phase,ξ];fun_prop⟩
  have st:ξ (phase 1)=ξ (phase 0)+logarithmicGraphStep:=by apply Complex.ext <;> simp [ξ,phase,logarithmicGraphStep]
  have cl:u 1=u 0:=by change c+U (Complex.exp (ξ (phase 1)))=c+U (Complex.exp (ξ (phase 0)));rw [st,logarithmicGraph_horizontal_period]
  let Q:Path (u 0) (u 0):=⟨u,rfl,cl⟩
  have samePhase(t:unitInterval):dist (Q t) (P (X (γ t)))≤η*r/4 ∧ |inner ℝ (X (γ t)-X q) m|≤η*r/4:=by
    rw [param]
    exact targetBound _ (region t) (re _) (buffer _ (region t) (re _)).1
  obtain ⟨dir,walk,T,orientation,rawEq,targetEq⟩:∃(dir:Bool)(walk:Path b b')(T:Path (u 0) (u 0)),
      Set.range walk=Set.range γ ∧
      (∀t:unitInterval,walk t=γ (if dir then t else unitInterval.symm t)) ∧
      ∀t:unitInterval,T t=Q (if dir then t else unitInterval.symm t):=by
    rcases points with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨true,forward,Q,rfl,fun _=>rfl,fun _=>rfl⟩
    · exact ⟨false,forward.symm,Q.symm,forward.symm_range,fun _=>rfl,fun _=>rfl⟩
  have walkData(t:unitInterval):|dist (P (X (walk t))) c-r|≤η*r/4 ∧
      ∀v:s.carrier,dist (X v) (X (walk t))≤8*η*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|:=by
    obtain ⟨s,eq⟩:=orientation ▸ (show walk t∈Set.range walk from ⟨t,rfl⟩)
    rw [←eq];exact geo s
  have pq:dist (X b') (X b)≤η*r/4 ∧ dist (P (X b)) (P (X b'))≤η*r/64:=by
    rcases points with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨sep,by rw [dist_comm];exact projected⟩
    · exact ⟨by rw [dist_comm];exact sep,projected⟩
  have drop(x:E3):P (π x)=P x:=by
    change P (x-inner ℝ x m • m)=_
    rw [P.map_sub,P.map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero,sub_zero]
  have loop:P (X e)=P (X b):=by rw [←drop (X e),same,drop]
  have baseAngle(v:s.carrier)(near:dist (X v) (X b)≤8*η*r):1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|:=by
    apply (walkData 0).2
    rwa [walk.source]
  have closeAngle(t:unitInterval):1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (δ t))))|:=by
    apply baseAngle
    rw [body]
    exact (mem_ball.mp (track (unitInterval.symm t)).1).le
  have chord(t:unitInterval):P (X (δ t))=P (X b')+t.val • (P (X b)-P (X b')):=by
    rw [body]
    change P (π (X b)+(1-t.val) • (π (X b')-π (X b))+g (unitInterval.symm t) • m)=_
    rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero,add_zero,P.map_add,P.map_smul,P.map_sub (π (X b')) (π (X b)),drop,drop]
    module
  have travel:=every_point_on_a_continuous_transverse_material_return_along_a_straight_true_projected_segment_lies_within_four_times_its_projected_length_of_its_initial_material_point s normal ap unit δ (P (X b)) chord closeAngle
  have bp:0<η*r:=mul_pos ep rp
  have matchQ(t:unitInterval):dist (T t) (P (X (walk t)))≤η*r/4:=by rw [targetEq,rawEq];exact (samePhase _).1
  obtain ⟨κ,matched,above,_,new,card⟩:=a_buffered_material_turn_with_a_short_closing_path_lifts_every_sufficiently_close_exactly_parametrized_closed_path_with_the_same_full_positive_return_rank s normal ap unit bp walk δ T loop (by change inner ℝ (X b) m < inner ℝ (X e) m;rw [height];exact jump) pq.1
    matchQ (fun t=>by linarith only [travel t,pq.2]) (fun t v near=>(walkData t).2 v (by simpa only [mul_assoc] using near))
  have ident(x:E3):concentrationPlaneInclusion unit (P x)=π x:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto x)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  change {h:ℝ|h∈Ioo (inner ℝ (X (κ 0)) m) (inner ℝ (X (κ 1)) m) ∧ concentrationPlaneInclusion unit (P (X (κ 0)))+h • m∈range X}.Finite at new
  simp only [ident] at new
  refine ⟨U,dir,κ,?_,above,new,?_⟩
  · intro t
    refine ⟨(matched t).1.trans (targetEq t),?_,?_⟩
    · have d:= (matched t).2
      have hz:|inner ℝ (X (walk t)-X q) m|≤η*r/4:=by rw [rawEq];exact (samePhase _).2
      have norm:|inner ℝ (X (κ t)-X (walk t)) m|≤dist (X (κ t)) (X (walk t)):=by
        simpa only [unit,mul_one,dist_eq_norm] using abs_real_inner_le_norm (X (κ t)-X (walk t)) m
      have eq:X (κ t)-X q=(X (κ t)-X (walk t))+(X (walk t)-X q):=by abel
      rw [eq,inner_add_left]
      linarith only [abs_add_le (inner ℝ (X (κ t)-X (walk t)) m) (inner ℝ (X (walk t)-X q) m),norm,d,hz,bp]
    · intro v near
      exact (walkData t).2 v (by linarith only [dist_triangle (X v) (X (κ t)) (X (walk t)),near,(matched t).2,bp])
  · change Nat.card {h:ℝ|h∈Ioo (inner ℝ (X b) m) (inner ℝ (X e) m) ∧ concentrationPlaneInclusion unit (P (X b))+h • m∈range X}=
      Nat.card {h:ℝ|h∈Ioo (inner ℝ (X (κ 0)) m) (inner ℝ (X (κ 1)) m) ∧ concentrationPlaneInclusion unit (P (X (κ 0)))+h • m∈range X} at card
    rw [ident,ident,height] at card
    rw [←card]
    simpa only [Set.mem_Ioo,and_assoc] using count
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_ranked_original_spiral_turn_lifts_a_true_uniformly_angular_euclidean_circle_with_positive_bounded_full_material_monodromy_and_a_transverse_tube_at_every_parameter
