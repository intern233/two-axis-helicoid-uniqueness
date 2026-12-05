import TwoAxisHelicoid.PaperOneGenuineIntermediateZoomAtEveryNonzeroFirstMergerColumnRetainsAllIdealAnglesWithUnboundedExactFiberMultiplicityThroughoutItsEntirePuncturedCentralPlane
import TwoAxisHelicoid.PaperAllRectifiableOriginalPathsOfBoundedSecondaryLengthAvoidingTheActualCurvatureConcentrationsOfAnyOffOriginIntermediateZoomRetainTheirIdealAngle
import TwoAxisHelicoid.PaperTheEntirePuncturedRegularAnnulusAboutEverySpecifiedGenuineNonzeroFlatLevelSingularityHasOneUniqueSignedOddMaterialMonodromyIndependentOfAllRadiiRaysThinnessesScalesAndLowStartingSheets
import TwoAxisHelicoid.PaperInEverySecondaryZoomNearANonzeroOriginalFirstMergerFlatLevelTheEntireTrueCurvatureSingularSetIsOneProperClosedBilipschitzGraphOverItsTrueNormalHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal NNReal unitInterval
/-- Around the same actual column there is an intermediate scale, retaining a true central curvature singularity, on which every prescribed ideal mark occurs on a complete positively advancing unit-radius material turn. The full open rank and speed bound are independent of the mark. -/
theorem FirstMergerRawBlowdown.one_intermediate_zoom_retains_positive_unit_circle_returns_of_one_odd_exact_rank_and_bounded_secondary_speed_through_every_ideal_window
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w m=0)
    (β:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (X i p) m) (inner ℝ (X i q) m) ∧ π (X i p)+h • m∈range (X i)}
    ∃(t:ℕ→ℝ)(e:ℝ)(j₀:ℕ),(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
      (0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ) ∧ (e=1 ∨ e= -1) ∧ Odd j₀ ∧
      ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀v:RoundEndIdealCircle r₀,
        let Z:=fun p:s.carrier=>(t i)⁻¹ • (X i p-w)
        ∃b:C(unitInterval,s.carrier),(∀q:unitInterval,j (b q)∈d.source ∧ dist (d (j (b q))) (v:ℂ)<ε ∧
          P (Z (b q))=orientationRay ((β+e*q.val:ℝ):OrientationCircle) ∧
          |inner ℝ (Z (b q)) m|<ε ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b q))))|) ∧
          inner ℝ (Z (b 0)) m < inner ℝ (Z (b 1)) m ∧ (E i (b 0) (b 1)).Finite ∧ Nat.card (E i (b 0) (b 1))=j₀ ∧
          ∀u v:unitInterval,dist (Z (b u)) (Z (b v))≤(8*Real.pi)*dist u v :=by
  classical
  intro X P π E
  let J:=concentrationPlaneInclusion flat.1
  obtain ⟨A,e,j₀,Ap,sign,odd,ret⟩:=each_actual_nonzero_flat_level_curvature_singularity_has_a_single_unique_orientation_and_odd_complete_material_return_rank_on_its_whole_punctured_true_annulus_for_all_radii_rays_and_arbitrarily_low_original_seeds s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz ws level flat
  let h:=fun n:ℕ=>(n:ℝ)+1
  have hp(n:ℕ):0<h n:=by dsimp only [h];positivity
  have one(n:ℕ):(1:ℝ)≤h n:=by dsimp only [h];linarith only [Nat.cast_nonneg (α:=ℝ) n]
  let c:=min A (‖w‖/2)
  have cp:0<c:=lt_min Ap (half_pos (norm_pos_iff.mpr nz))
  let T:=fun n:ℕ=>c/h n
  have tp(n:ℕ):0<T n:=div_pos cp (hp n)
  have upper(n:ℕ):T n≤c:=div_le_self cp.le (one n)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  let Pred:=fun n i=>a i<T n/h n ∧ (∃q:s.carrier,dist (X i q) w<T n/h n ∧ h n/T n<κ i q) ∧
    ∀v:RoundEndIdealCircle r₀,∃b:C(unitInterval,s.carrier),j (b 0)∈d.source ∧ dist (d (j (b 0))) (v:ℂ)<(h n)⁻¹ ∧
      (∀q:unitInterval,P (X i (b q))=P w+T n • orientationRay ((β+e*q.val:ℝ):OrientationCircle) ∧
       |inner ℝ (X i (b q)) m|<T n/h n ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b q))))|) ∧
       inner ℝ (X i (b 0)) m < inner ℝ (X i (b 1)) m ∧ (E i (b 0) (b 1)).Finite ∧ Nat.card (E i (b 0) (b 1))=j₀ ∧
       ∀u v:unitInterval,dist (X i (b u)) (X i (b v))≤(8*Real.pi*T n)*dist u v
  have each(n:ℕ):∀ᶠ i in (D.l:Filter ℕ),Pred n i:=by
    have rad:=div_pos (tp n) (hp n)
    obtain ⟨δ,δp,turn⟩:=(ret (T n) ⟨tp n,(upper n).trans (min_le_left _ _)⟩).2 β (T n/h n) rad
    let v₀:=orientationRay (β:OrientationCircle)
    have vz:‖v₀‖=1:=orientationRay_norm _
    have less:T n*(1:ℝ)<‖w‖:=by rw [mul_one];exact ((upper n).trans (min_le_right _ _)).trans_lt (half_lt_self (norm_pos_iff.mpr nz))
    have low:=D.all_ideal_marks_occur_uniformly_with_arbitrary_multiplicity_on_each_fixed_rescaled_annulus_about_a_true_nonzero_column normal hS j jp d rpos rR ad target cofinal core lim flat ws level zero_lt_one (tp n) less (div_pos δp (tp n)) (inv_pos.mpr (hp n)) 1
    have center:∀ᶠ i in (D.l:Filter ℕ),∃q:s.carrier,dist (X i q) w<T n/h n ∧ h n/T n<κ i q:=D.finer (D.singular w ws (ball w (T n/h n)) (ball_mem_nhds _ rad) (h n/T n))
    filter_upwards [(D.marks.shrinks.mono_left D.finer).eventually_lt_const rad,center,low,turn] with i scale mark ss lifts
    refine ⟨scale,mark,?_⟩
    intro v
    obtain ⟨F,fc,all⟩:=ss v₀ (by simp [vz]) vz.le v
    obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<F.card by omega)
    obtain ⟨sz,p,hit,src,lab⟩:=all b hb
    have small:|T n*b|<δ:=by rw [abs_mul,abs_of_pos (tp n),mul_comm];exact (lt_div_iff₀ (tp n)).mp sz
    have ht:X i p=w+J (T n • v₀)+(T n*b) • m:=by
      have result:=congrArg ((T n) • ·) hit
      change T n • ((T n)⁻¹ • (X i p-w))=T n • (J v₀+b • m) at result
      rw [smul_smul,mul_inv_cancel₀ (tp n).ne',one_smul,smul_add,smul_smul,←map_smul] at result
      rw [←sub_add_cancel (X i p) w,result]
      abel
    obtain ⟨f,start,body,up,finite,rank,speed,_⟩:=lifts p (T n*b) small ht
    refine ⟨f,start ▸ src,start ▸ lab,fun q=>?_,start ▸ up,start ▸ finite,start ▸ rank,speed⟩
    simpa only [sub_zero] using body q
  obtain ⟨k,kg,rows⟩:=diverging_diagonal_of_eventually_each D.finer Pred each
  have grow:Tendsto (fun i=>h (k i)) (D.l:Filter ℕ) atTop:=(tendsto_atTop_mono (fun n:ℕ=>by dsimp only [h];linarith :∀n:ℕ,(n:ℝ)≤h n) tendsto_natCast_atTop_atTop).comp kg
  have little:Tendsto (fun i=>(h (k i))⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  let t:=fun i=>T (k i)
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=by simpa only [t,T,div_eq_mul_inv,mul_zero] using little.const_mul c
  have scaled:Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0):=squeeze_zero'
    (Eventually.of_forall fun i=>(div_pos (D.marks.positive i) (tp _)).le) (rows.mono fun i good=>by
      rw [div_le_iff₀ (tp (k i))];simpa only [div_eq_inv_mul] using good.1.le) little
  have sing:(0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ):=by
    intro ε ep B
    filter_upwards [rows,little.eventually_lt_const ep,grow.eventually_gt_atTop B] with i good tiny big
    obtain ⟨q,near,high⟩:=good.2.1
    refine ⟨q,?_,?_⟩
    · rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp _)).le,←dist_eq_norm]
      apply lt_trans _ tiny
      rw [←div_eq_inv_mul,div_lt_iff₀ (tp (k i))]
      simpa only [div_eq_inv_mul] using near
    · exact big.trans (by have eq:h (k i)<κ i q*t i:=(div_lt_iff₀ (tp (k i))).mp high;simpa only [mul_comm] using eq)
  refine ⟨t,e,j₀,fun i=>tp _,tz,scaled,sing,sign,odd,?_⟩
  intro ε ep
  obtain ⟨γ,γp,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have cone:=(graph D nz level flat normal (t:=t) (o:=fun _=>w) (Eventually.of_forall (fun i=>tp (k i))) tz tendsto_const_nhds).2.1
  let L:=min (1/2:ℝ) (γ/2)
  have Lp:0<L:=lt_min (by norm_num) (half_pos γp)
  let K:= {x:E3| 1≤‖x‖ ∧ ‖x‖≤3} ∩ {x| |inner ℝ x m|≤L}
  have compact:IsCompact K:=by
    apply (isCompact_closedBall (0:E3) 3).of_isClosed_subset
    · exact ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)).inter (isClosed_le (continuous_id.inner continuous_const).abs continuous_const)
    · exact fun x hx=>mem_closedBall_zero_iff.mpr hx.1.2
  have regular(x:E3)(hx:x∈K):x∉ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ):=by
    intro hit
    have bd:=cone x hit 0 sing
    change γ*dist x 0≤|inner ℝ x m-inner ℝ (0:E3) m| at bd
    simp only [dist_zero_right,inner_zero_left,sub_zero] at bd
    have cap:|inner ℝ x m|≤γ/2:=hx.2.trans (min_le_right _ _)
    linarith only [(mul_le_mul_of_nonneg_left hx.1.1 γp.le),bd,cap,γp]
  let Z:=fun i (p:s.carrier)=>(t i)⁻¹ • (X i p-w)
  have coreAvoid:=blowdown_points_away_from_origin_in_collar d core target lim D.marks.positive (D.marks.shrinks.mono_left D.finer) (half_pos (norm_pos_iff.mpr nz)) zero_lt_one
  have wnorm:=norm_pos_iff.mpr nz
  have loc:=tz.eventually_lt_const (show 0<‖w‖/8 by positivity)
  have pathBound:=all_bounded_secondary_length_original_paths_in_compact_regular_regions_at_a_nonzero_primary_core_retain_their_ideal_angle s rfl j jp normal hS d ad core rpos target lim D.l a t (fun _=>w) D.marks.positive (fun i=>tp (k i)) (D.marks.shrinks.mono_left D.finer) tz nz tendsto_const_nhds compact regular (⟨8*Real.pi,by positivity⟩:ℝ≥0) (half_pos ep)
  filter_upwards [rows,little.eventually_lt_const (lt_min (half_pos ep) Lp),pathBound,coreAvoid,loc] with i row tiny paths away far v
  obtain ⟨b,_,initial,body,up,finite,rank,speed⟩:=row.2.2 v
  have ti:0<t i:=tp _
  have height(q:s.carrier):inner ℝ (Z i q) m=(t i)⁻¹ * inner ℝ (X i q) m:=by dsimp only [Z];rw [real_inner_smul_left,inner_sub_left,level,sub_zero]
  have shape(u:unitInterval):P (Z i (b u))=orientationRay ((β+e*u.val:ℝ):OrientationCircle):=by dsimp only [Z];rw [map_smul,map_sub,(body u).1,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ti.ne',one_smul]
  have thin(u:unitInterval):|inner ℝ (Z i (b u)) m|<(h (k i))⁻¹:=by
    rw [height,abs_mul,abs_of_pos (inv_pos.mpr ti),←div_eq_inv_mul,div_lt_iff₀ ti]
    simpa only [div_eq_inv_mul] using (body u).2.1
  have inK(u:unitInterval):Z i (b u)∈K:=by
    have proj:=concentrationPlaneProjection_properties flat.1
    have lower:=proj.2.2.1 (Z i (b u))
    rw [shape,orientationRay_norm] at lower
    have decomp:J (P (Z i (b u)))=Z i (b u)-inner ℝ (Z i (b u)) m • m:=by
      change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane m).orthogonalProjectionOnto (Z i (b u)))):normalReferencePlane m):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
    have upp:=norm_add_le (J (P (Z i (b u)))) (inner ℝ (Z i (b u)) m • m)
    rw [decomp,sub_add_cancel,norm_smul (inner ℝ (Z i (b u)) m) m,Real.norm_eq_abs,flat.1,mul_one] at upp
    rw [←decomp,proj.2.2.2,shape,orientationRay_norm] at upp
    have cap:|inner ℝ (Z i (b u)) m|≤L:=(thin u).le.trans (tiny.le.trans (min_le_right _ _))
    have half:|inner ℝ (Z i (b u)) m|≤1/2:=cap.trans (min_le_left _ _)
    exact ⟨⟨lower,by linarith only [upp,half]⟩,cap⟩
  have speed'(u v:unitInterval):dist (Z i (b u)) (Z i (b v))≤(8*Real.pi)*dist u v:=by
    dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr ti).le,dist_sub_right,←div_eq_inv_mul,div_le_iff₀ ti]
    exact (speed u v).trans_eq (by dsimp only [t];ring)
  let B:ℝ≥0:=⟨8*Real.pi,by positivity⟩
  have length:eVariationOn (Z i ∘ b) univ≤(B:ℝ≥0∞):=by
    have lip:LipschitzWith B (Z i ∘ b):=LipschitzWith.of_dist_le_mul (fun u v=>speed' u v)
    let u:unitInterval→ℝ:=Subtype.val
    have mono:Monotone u:=fun _ _ h=>h
    have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall fun t=>⟨t.2.1,t.2.2⟩
    have variation:eVariationOn (id:unitInterval→unitInterval) univ=1:=by
      change eVariationOn u univ=1
      have eq:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
      simpa only [ud,inter_self,show u 1=1 from rfl,show u 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using eq
    have result:=lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (s:=(univ:Set unitInterval)))
    simpa only [comp_id,variation,mul_one] using result
  refine ⟨b,fun q=>?_,(height _).symm ▸ (height _).symm ▸ mul_lt_mul_of_pos_left up (inv_pos.mpr ti),finite,rank,speed'⟩
  have upper:‖Z i (b q)‖≤3:=(inK q).1.2
  have lower:‖w‖/2≤‖X i (b q)‖:=by
    have eq:t i • Z i (b q)=X i (b q)-w:=by dsimp only [Z];rw [smul_smul,mul_inv_cancel₀ ti.ne',one_smul]
    have bd:=norm_le_norm_add_norm_sub (X i (b q)) w
    rw [←eq,norm_smul (t i) (Z i (b q)),Real.norm_of_nonneg ti.le] at bd
    nlinarith only [bd,upper,mul_le_mul_of_nonneg_left upper ti.le,far,wnorm]
  have src: j (b q)∈d.source:=(away (j (b q)) (by rw [jp];exact lower)).1
  have track:=paths b length inK q 0
  exact ⟨src,(dist_triangle (d (j (b q))) (d (j (b 0))) (v:ℂ)).trans_lt (by linarith only [track,initial,tiny.trans_le (min_le_left _ _)]),shape q,(thin q).trans ((tiny.trans_le (min_le_left _ _)).trans (half_lt_self ep)),(body q).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_intermediate_zoom_retains_positive_unit_circle_returns_of_one_odd_exact_rank_and_bounded_secondary_speed_through_every_ideal_window
