import TwoAxisHelicoid.PaperEveryNonsimpleCompleteCMColumnHasBothPositiveAndNegativeExcursionsOnActualConstantRadiusMaterialArcsWithBothEndsInTheSameArbitrarilyThinEquatorialBand
import TwoAxisHelicoid.PaperInsideAnyCapturedOriginalDiskAllSheetsOfACalibratedCMTurnGapAlreadyLieTogetherInOneFiveRadiusTransverseSubdiskContainingTheSpecifiedInnerMainSeed
import TwoAxisHelicoid.PaperEveryGenuineSpiralColumnOfRankGreaterThanOneForcesBothPositiveAndNegativeProportionalHeightExcursionsInEachSmallPrescribedSphericalShellOfTheSameOriginalMaterialDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem at_each_non_simple_true_column_and_every_small_prescribed_radius_each_signed_height_has_a_genuine_continuous_spherical_material_excursion_with_arbitrarily_shallow_ends_in_the_same_five_radius_original_disk_as_every_sufficiently_near_seed
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c):
    ∃(d e:ℝ)(j:ℕ),0<d ∧ (e=1 ∨ e= -1) ∧ Odd j ∧
      (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j) ∧
      (j=1 ∨ ∀ρ∈Ioc (0:ℝ) d,∀B>0,∃α>0,
      let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
      ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (X i p) z<α → ∃A:Set s.carrier,
        IsOpen A ∧ IsPathConnected A ∧ p∈A ∧ MapsTo (X i) A (ball z (5*ρ)) ∧
        (∃K:closedBall (0:ℂ) 1≃ₜclosure A,∀u:closedBall (0:ℂ) 1,u.val∈ball (0:ℂ) 1 ↔ (K u).val∈A) ∧
        ∀σ:ℝ,(σ=1 ∨ σ= -1) → ∃r∈Ioo (7*ρ/4) (15*ρ/8),∃γ:ℝ→s.carrier,ContinuousOn γ (Icc (0:ℝ) 1) ∧
          |inner ℝ (X i (γ 0)) m-c|<B ∧ |inner ℝ (X i (γ 1)) m-c|<B ∧
          (∀v∈Icc (0:ℝ) 1,γ v∈A ∧ dist (X i (γ v)) z=r ∧ -B≤σ*(inner ℝ (X i (γ v)) m-c)) ∧
          ∃v∈Icc (0:ℝ) 1,otherHalfLemmaBHMax ρ/8<σ*(inner ℝ (X i (γ v)) m-c)):=by
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let R:=‖z‖/32
  have zn:=norm_pos_iff.mpr nz
  have Rp:0<R:=by dsimp only [R];positivity
  have Rs:R<‖z‖/16:=by dsimp only [R];linarith only [zn]
  obtain ⟨b,d₀,e,j,bp,br,d₀p,db,sg,odd,owner,band⟩:=at_every_genuine_nonzero_column_one_signed_odd_rank_gives_exhaustive_colding_minicozzi_bands_in_the_same_actual_original_disk_containing_all_nearby_material_with_its_entire_frontier_far_from_the_column s normal finer shr A sing regular hits miss nz zs level flat Rp Rs
  let d:=d₀/8
  have dp:0<d:=by dsimp only [d];positivity
  have dd:d≤d₀:=by dsimp only [d];linarith only [d₀p]
  refine ⟨d,e,j,dp,sg,odd,fun r hr=>(owner r ⟨hr.1,hr.2.trans dd⟩).1,?_⟩
  by_cases simple:j=1
  · exact Or.inl simple
  right
  intro ρ hr B Bp
  have rp:=hr.1
  have bd:8*ρ≤d₀:=by have q:=hr.2;change ρ≤d₀/8 at q;linarith only [q]
  have rz:2*ρ<‖z‖:=by linarith only [bd,db,br,Rs,rp,zn]
  obtain ⟨δ,δp,joins⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s A.positive shr nz (sing z zs) ρ rp
  let α:=min δ b
  have αp:0<α:=lt_min δp bp
  let H:=otherHalfLemmaBHMax ρ/2
  have Hp:0<H:=half_pos (otherHalfLemmaBHMax_pos rp)
  have hH:H<ρ:=by have h:=otherHalf_thm14_HMax_lt rp;dsimp only [H];linarith only [rp,h]
  have cs:0<otherHalfCs:=lt_trans (by norm_num) otherHalfCs_gt_two
  let v:=min (ρ/4) (min (ρ/(4*otherHalfCs)) (H/(4*otherHalfCs)))
  let lo:=min (α/4) v
  have lp:0<lo:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have lα:lo≤α/4:=min_le_left _ _
  have ls:lo≤ρ/4:=(min_le_right _ _).trans (min_le_left _ _)
  have c1:otherHalfCs*lo≤ρ/4:=by
    have k:lo≤ρ/(4*otherHalfCs):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h:=(le_div_iff₀ (by positivity:0<4*otherHalfCs)).mp k
    linarith only [h]
  have c2:otherHalfCs*lo≤H/4:=by
    have k:lo≤H/(4*otherHalfCs):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h:=(le_div_iff₀ (by positivity:0<4*otherHalfCs)).mp k
    linarith only [h]
  have radii:3*lo≤2*ρ:=by linarith only [rp,ls]
  obtain ⟨η,ηp,tube⟩:=a_single_thin_height_window_over_the_complete_closed_punctured_annulus_of_a_genuine_nonzero_column_controls_the_unoriented_original_normal_and_curvature_of_every_point_in_each_true_colding_minicozzi_band s normal finer shr A sing regular hits miss nz zs level flat lp rz (by norm_num:0<(1/400:ℝ))
  let μ:=min (H/4) (min (min η B) (min lo (otherHalfEpsS*lo)))
  have μp:0<μ:=lt_min (by positivity) (lt_min (lt_min ηp Bp) (lt_min lp (mul_pos otherHalfEpsS_pos lp)))
  have μH:μ≤H/4:=min_le_left _ _
  have μb:μ ≤ min η B:=(min_le_right _ _).trans (min_le_left _ _)
  have μη:μ≤η:=μb.trans (min_le_left _ _)
  have μB:μ≤B:=μb.trans (min_le_right _ _)
  have μl : μ ≤ min lo (otherHalfEpsS*lo):=(min_le_right _ _).trans (min_le_right _ _)
  have ml:μ≤lo:=μl.trans (min_le_left _ _)
  have pl:=band lo (2*ρ) lp (by linarith only [ls,rp]) (by linarith only [bd,rp]) 5 (by norm_num) μ μp
  rw [show 2*Real.pi*5=10*Real.pi by ring] at pl
  refine ⟨α,αp,?_⟩
  intro X
  filter_upwards [pl,tube,finer joins] with i epoch normals join
  intro p near
  obtain ⟨T,_,_,disk,inside,bdy,u,g,sheets,top,mid,exhaust⟩:=epoch.2 p (near.trans_le (min_le_right _ _))
  let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
  let Y:=fun q:s.carrier=>signedTrueColumnCartesianFrame flat.1 e (X i q-z)
  have size(q:s.carrier):‖coordinateToEuclidean (Y q)‖=dist (X i q) z:=by
    change ‖coordinateToEuclidean (signedTrueColumnCartesianFrame flat.1 e (X i q-z))‖=_
    rw [(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 sg).2.1,dist_eq_norm]
  have geom:=the_actual_spatial_colding_minicozzi_column_frame_preserves_the_original_proper_minimal_immersion_and_transports_its_global_unit_normal_with_exact_signed_vertical_component s normal (A.positive i) flat.1 sg z
  obtain ⟨emb,reg,min,n,nc,units,vertical⟩:=geom
  have tilt':=fun (q:s.carrier)(r:ℝ)(rr:r∈Icc lo (2*ρ))(φ h:ℝ)(hs:|h|<μ)=>normals e sg q r rr φ h (hs.trans_le μη)
  have two:OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u:=a_sufficiently_thin_colding_minicozzi_band_on_the_physical_column_supplies_the_inner_two_valued_graph_with_the_required_cone_and_oscillation_bounds sheets.band radii (by simp) ml
    (by have le:=μl.trans (min_le_right _ _);nlinarith only [le,mul_pos otherHalfEpsS_pos lp]) (fun x hx=>(top x hx).1.le)
  have lip:=the_main_graph_and_every_intermediate_sheet_of_an_arbitrarily_thin_physical_column_band_have_uniformly_small_radial_lipschitz_constants_in_their_entire_actual_domains s normal (A.positive i) flat.1 sg z (by norm_num:0<(1/400:ℝ)) (by norm_num) sheets
    (fun q r rr φ h hs eq=>((tilt' q r rr φ h hs eq).2).imp le_of_lt le_of_lt)
    (fun x hx=>⟨(top x hx).1,by obtain ⟨q,_,eq⟩:=(top x hx).2;exact ⟨q,eq⟩⟩)
    (fun t x hx=>by obtain ⟨q,_,eq⟩:=mid t x hx;exact ⟨q,eq⟩)
  rw [show 4*(1/400:ℝ)=1/100 by norm_num] at lip
  have m1:1≤j:=by obtain ⟨v,hv⟩:=odd;omega
  have en:e≠0:=by rcases sg with se|se <;> simp [se]
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1,one_pow]
  have tr(q:s.carrier)(r:ℝ)(rr:r∈Icc lo (2*ρ))(φ h:ℝ)(hs:|h|<μ)(eq:Y q=otherHalfBandMap (r,φ,h)):n q 2≠0:=by
    intro zero
    rw [vertical] at zero
    have zn':inner ℝ (N (coordinateToEuclidean (s.position q))) m=0:=(mul_eq_zero.mp zero).resolve_left (neg_ne_zero.mpr en)
    rcases (tilt' q r rr φ h hs eq).2 with up|down
    · have h:=abs_real_inner_le_norm (N (coordinateToEuclidean (s.position q))-m) m
      rw [inner_sub_left,zn',mm,flat.1,mul_one] at h
      exact (show (1:ℝ)≤‖N (coordinateToEuclidean (s.position q))-m‖ by simpa only [zero_sub,abs_neg,abs_one] using h).not_gt (up.trans (by norm_num))
    · have h:=abs_real_inner_le_norm (N (coordinateToEuclidean (s.position q))+m) m
      rw [inner_add_left,zn',mm,flat.1,mul_one] at h
      exact (show (1:ℝ)≤‖N (coordinateToEuclidean (s.position q))+m‖ by simpa only [zero_add,abs_one] using h).not_gt (down.trans (by norm_num))
  have o:(lo,0)∈Icc lo (2*ρ) ×ˢ Icc (0:ℝ) (10*Real.pi+2*Real.pi):=⟨⟨le_rfl,sheets.band.radii.le⟩,le_rfl,by linarith only [Real.pi_pos]⟩
  obtain ⟨u0,p₀,_,pEq⟩:=top (lo,0) o
  change Y p₀=otherHalfBandMap (lo,0,u (lo,0)) at pEq
  have pn0:dist (X i p₀) z<α:=by
    rw [←size]
    rw [pEq]
    exact (the_physical_norm_of_a_true_polar_band_point_is_at_most_its_nonnegative_radius_plus_its_absolute_height lo 0 _ lp.le).trans_lt (by linarith only [u0,ml,lα,αp])
  have paths:=fun x y:s.carrier=>PathConnectedSpace.joined x y
  obtain ⟨K,kb⟩:=disk.closedDisk
  have fence(q:s.carrier)(hf:q∈frontier V):5*ρ<dist (coordinateToEuclidean (Y q)) 0:=(by linarith only [bd,db,br,Rp]:5*ρ≤3*R).trans_lt (bdy q hf)
  obtain ⟨t,rt,openD,p₀D,sub,win,edge,kdisc,primary,middle⟩:=all_the_material_sheets_of_a_calibrated_colding_minicozzi_band_in_a_captured_original_disk_lie_in_one_transverse_subdisk_of_radius_between_four_and_five_times_the_calibration_radius_based_at_the_prescribed_inner_main_seed Y emb paths reg min disk.openV K kb lp rp radii c1 (by linarith only [μH,hH,Hp]) fence sheets two top mid p₀ pEq
  let raw:=V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball 0 t
  let W:=connectedComponentIn raw p₀
  obtain ⟨γ,stay⟩:=join p p₀ (mem_ball.mpr (near.trans_le (min_le_left _ _))) (mem_ball.mpr (pn0.trans_le (min_le_left _ _)))
  have trace:range γ⊆raw:=by
    rintro _ ⟨v,rfl⟩
    have within:dist (X i (γ v)) z<ρ:=mem_ball.mp (stay v)
    refine ⟨inside _ (by linarith only [within,bd,db,rp]),mem_ball_zero_iff.mpr ?_⟩
    change ‖coordinateToEuclidean (Y (γ v))‖<t
    rw [size]
    linarith only [within,rt.1,rp]
  have pW:p∈W:=(isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨1,γ.target⟩ trace ⟨0,γ.source⟩
  have conn:IsConnected W:=isConnected_connectedComponentIn_iff.mpr (connectedComponentIn_subset _ _ p₀D)
  have pconn:IsPathConnected W:=openD.isConnected_iff_isPathConnected.mp conn
  obtain ⟨K',kb'⟩:=kdisc
  have primary':∀x∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u x|<μ ∧ ∃q∈W,Y q=otherHalfBandMap (x.1,x.2,u x):=by
    intro x hx
    obtain ⟨h,q,_,eq⟩:=top x hx
    exact ⟨h,q,primary x hx q eq,eq⟩
  have mid':∀t:Fin j,∀x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),∃q∈W,Y q=otherHalfBandMap (x.1,x.2,g t x):=by
    intro k x hx
    obtain ⟨q,_,eq⟩:=mid k x hx
    exact ⟨q,middle k x hx q eq,eq⟩
  have both:=for_either_choice_of_signed_vertical_height_each_non_simple_complete_column_has_one_continuous_material_arc_on_an_exact_sphere_with_shallow_ends_one_sided_trace_and_a_definite_deep_excursion Y emb paths reg min openD K' kb' lp rp Hp le_rfl μp.le μH c1 c2 edge m1 simple sheets two primary' mid' (fun q _ h=>exhaust q h) lip.1 lip.2 n nc units tr
  have inBall:MapsTo (X i) W (ball z (5*ρ)):=by
    intro x hx
    have sz:=mem_ball_zero_iff.mp (win hx)
    change ‖coordinateToEuclidean (Y x)‖<t at sz
    rw [size] at sz;exact mem_ball.mpr (sz.trans rt.2)
  refine ⟨W,openD,pconn,pW,inBall,⟨K',kb'⟩,?_⟩
  intro σ sign
  have ds:(-σ*e=1 ∨ -σ*e= -1):=by rcases sign with hs|hs <;> rcases sg with he|he <;> rw [hs,he] <;> norm_num
  have hY(x:s.carrier):Y x 2= -e*(inner ℝ (X i x) m-c):=by change -e*inner ℝ (X i x-z) m=_;rw [inner_sub_left,level]
  have absY(x:s.carrier):|Y x 2|=|inner ℝ (X i x) m-c|:=by rw [hY,abs_mul,abs_neg];rcases sg with he|he <;> rw [he] <;> norm_num
  have dY(x:s.carrier):(-σ*e)*Y x 2=σ*(inner ℝ (X i x) m-c):=by rw [hY];rcases sg with he|he <;> rw [he] <;> ring
  obtain ⟨r,rb,β,cont,be,en',stay,v,vb,high⟩:=both (-σ*e) ds
  rw [absY] at be en'
  rw [dY] at high
  refine ⟨r,rb,β,cont,be.trans_le μB,en'.trans_le μB,?_,v,vb,?_⟩
  · intro j jb
    obtain ⟨jW,rad,side⟩:=stay j jb
    rw [size] at rad;rw [dY] at side
    exact ⟨jW,rad,(neg_le_neg μB).trans side⟩
  · dsimp only [H] at high;linarith only [high]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_non_simple_true_column_and_every_small_prescribed_radius_each_signed_height_has_a_genuine_continuous_spherical_material_excursion_with_arbitrarily_shallow_ends_in_the_same_five_radius_original_disk_as_every_sufficiently_near_seed
