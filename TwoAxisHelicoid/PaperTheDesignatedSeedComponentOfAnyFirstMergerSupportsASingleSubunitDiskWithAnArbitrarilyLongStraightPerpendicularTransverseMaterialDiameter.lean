import TwoAxisHelicoid.PaperEveryDesignatedFirstMergerSeedHasGenuineLowTransverseMaterialSectionsAcrossAnyCompactRadiallyStarShapedSetOfRegularCentralDirections
import TwoAxisHelicoid.PaperAChosenTrueUnitCentralSingularityFixesAnIsometricComplexReferencePlaneWithThatSingularityAsRealUnitAndAnEntireRegularImaginaryDiameter
import TwoAxisHelicoid.PaperAContinuousProjectionWithOneExteriorSectionOnATopologicalPlaneIsProper
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The normalized real axis passes through a genuine central unit contact, while the
imaginary material diameter extends out to any prescribed radius on both sides. The whole
subunit disk belongs to the specified separated component. -/
theorem one_designated_first_merger_sheet_covers_each_nearly_unit_disk_and_a_straight_perpendicular_diameter_of_any_prescribed_length
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){w:E3}(ws:w∈D.P)(wl:inner ℝ w m=0)(wu:‖w‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (p:s.carrier)=>a i • X p
    let J:=concentrationPlaneInclusion flat.1
    let P:=concentrationPlaneProjection flat.1
    ∃e:ℂ,‖e‖=1 ∧ (∀t:ℝ,J ((t:ℂ)*e)=t • w) ∧ (∀t:ℝ,inner ℝ (J (((t:ℂ)*Complex.I)*e)) w=0) ∧
    ∃r>0,r<1 ∧ ∀H:ℝ,1<H→∀c:ℝ,r<c→c<1→∀δ>0,c+δ<1→
      let W:=closedBall (0:ℂ) c
      let V:=(fun t:ℝ=>((H*t:ℝ):ℂ)*Complex.I) '' Icc (-1:ℝ) 1
      ∀ᶠ i in (D.l:Filter ℕ),∃F:ℂ→s.carrier,ContinuousOn F (W∪V) ∧ InjOn F (W∪V) ∧ F '' W∈𝓝 (F 0) ∧
        F '' W⊆connectedComponentIn ((Y i) ⁻¹' ball 0 1) (D.marks.point i) ∧
        ∀z∈W∪V,P (Y i (F z))=z*e ∧ dist (Y i (F z)) (J (z*e))<δ := by
  intro X Y J P
  obtain ⟨e,eu,_,along,perp,strip,proj⟩:=a_genuine_first_merger_unit_singularity_selects_an_isometric_complex_reference_coordinate_with_real_unit_at_the_singularity_and_regular_imaginary_axis D flat ws wl wu
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨r,rp,r1,graphs⟩:=the_designated_seed_of_every_first_merger_has_uniformly_low_transverse_sections_across_each_compact_radially_star_shaped_regular_central_domain D normal flat
  refine ⟨e,eu,along,perp,r,rp,r1,?_⟩
  intro M hM c rc c1 δ dp room W V
  have cp:0<c:=rp.trans rc
  have en:e≠0:=norm_ne_zero_iff.mp (by rw [eu];norm_num)
  let H:=closedBall (0:ℂ) M ∩ (fun z:ℂ=>|inner ℝ (J z) w|) ⁻¹' Iic c
  have hc:IsCompact H:=(isCompact_closedBall (0:ℂ) M).inter_right (isClosed_Iic.preimage (J.continuous.inner continuous_const).abs)
  have radial(z:ℂ)(hz:z∈H)(u:ℝ)(hu:u∈Icc (0:ℝ) 1):u • z∈H:=by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz.1) hu.1).trans (mul_le_of_le_one_left (by linarith : 0≤M) hu.2)
    · change |inner ℝ (J (u • z)) w|≤c
      rw [map_smul,real_inner_smul_left,abs_mul,abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left hz.2 hu.1).trans (mul_le_of_le_one_left cp.le hu.2)
  have clear(z:ℂ)(hz:z∈H)(nz:z≠0):J z∉D.P:=strip z nz (lt_of_le_of_lt hz.2 c1)
  have iso(z:ℂ):‖J z‖=‖z‖:=(concentrationPlaneProjection_properties flat.1).2.2.2 z
  have rot(z:ℂ):‖z*e‖=‖z‖:=by rw [norm_mul,eu,mul_one]
  have wh(z:ℂ)(zW:z∈W):z∈H:=by
    refine ⟨ball_subset_closedBall ?_,?_⟩
    · exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp zW).trans_lt (c1.trans hM))
    · change |inner ℝ (J z) w|≤c
      have h:=abs_real_inner_le_norm (J z) w
      rw [wu,mul_one,iso] at h
      exact h.trans (mem_closedBall_zero_iff.mp zW)
  have toH(z:ℂ)(hz:z∈W∪V):z*e∈H:=by
    rcases hz with sm|⟨t,ht,rfl⟩
    · exact wh _ (mem_closedBall_zero_iff.mpr ((rot z).le.trans (mem_closedBall_zero_iff.mp sm)))
    · refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
      · rw [rot,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
        rw [abs_mul,abs_of_nonneg (by linarith : 0≤M)]
        exact mul_le_of_le_one_right (by linarith) (abs_le.mpr ht)
      · change |inner ℝ (J (_*e)) w|≤c
        rw [perp,abs_zero]
        exact cp.le
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have loc:=(the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s (N ∘ X) nc unit orth flat.1).2
  filter_upwards [graphs H hc radial clear δ dp] with i ⟨f,cf,⟨z₀,zr,seed⟩,graph⟩
  let F:=fun z:ℂ=>f (z*e)
  let dom:={z:ℂ|‖z‖≤r}∪H
  have inD(z:ℂ)(hz:z∈W∪V):z*e∈dom:=Or.inr (toH z hz)
  have fc:ContinuousOn F (W∪V):=cf.comp (continuous_id.mul continuous_const).continuousOn inD
  have fi:InjOn F (W∪V):=by
    intro z hz v hv eq
    have p: z*e=v*e:=((graph _ (inD z hz)).1).symm.trans ((congrArg (fun q=>P (Y i q)) eq).trans (graph _ (inD v hv)).1)
    exact mul_right_cancel₀ en p
  have values(z:ℂ)(hz:z∈W∪V):P (Y i (F z))=z*e ∧ dist (Y i (F z)) (J (z*e))<δ:=by
    obtain ⟨coord,_,low⟩:=graph _ (inD z hz)
    refine ⟨coord,?_⟩
    change dist (Y i (f (z*e))) (J (z*e))<δ
    have drop:J (z*e)=Y i (f (z*e))-inner ℝ (Y i (f (z*e))) m • m:=(congrArg J coord).symm.trans (proj _)
    rw [drop,dist_eq_norm,sub_sub_cancel,norm_smul,flat.1,mul_one,Real.norm_eq_abs]
    exact low
  have sameImage:F '' W=f '' W:=by
    apply Subset.antisymm
    · rintro _ ⟨z,zW,rfl⟩
      exact ⟨z*e,mem_closedBall_zero_iff.mpr ((rot z).le.trans (mem_closedBall_zero_iff.mp zW)),rfl⟩
    · rintro _ ⟨z,zW,rfl⟩
      have eq:z/e*e=z:=div_mul_cancel₀ _ en
      refine ⟨z/e,mem_closedBall_zero_iff.mpr ?_,congrArg f eq⟩
      rw [←rot (z/e),eq]
      exact mem_closedBall_zero_iff.mp zW
  have point:D.marks.point i∈F '' W:=sameImage ▸ ⟨z₀,mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp zr).le.trans rc.le),seed⟩
  have fit:F '' W⊆(Y i) ⁻¹' ball 0 1:=by
    rintro _ ⟨z,zw,rfl⟩
    have bd:=dist_triangle (Y i (F z)) (J (z*e)) 0
    rw [dist_zero_right,dist_zero_right,iso,rot] at bd
    exact mem_ball_zero_iff.mpr (by linarith only [(values z (Or.inl zw)).2,bd,mem_closedBall_zero_iff.mp zw,room])
  refine ⟨F,fc,fi,?_,((convex_closedBall (0:ℂ) c).isPreconnected.image F (fc.mono subset_union_left)).subset_connectedComponentIn point fit,values⟩
  rw [sameImage,show F 0=f 0 by simp [F]]
  let g:C(W,s.carrier):=⟨fun z=>f z,continuousOn_iff_continuous_domRestrict.mp (cf.mono (fun z hz=>Or.inr (wh z hz)))⟩
  let scale:ℂ≃ₜℂ:=Homeomorph.smulOfNeZero (a i) (D.marks.positive i).ne'
  let Q:=scale ∘ (P ∘ X)
  have lc:IsLocalHomeomorphOn Q {p:s.carrier|inner ℝ m (N (X p))≠0}:=scale.isLocalHomeomorph.isLocalHomeomorphOn.comp loc (mapsTo_univ _ _)
  have eqQ(p:s.carrier):Q p=P (Y i p):=by change a i • P (X p)=P (a i • X p);rw [map_smul]
  let z:W:=⟨0,mem_closedBall_self cp.le⟩
  have in0:z.val∈interior W:= (interior_mono ball_subset_closedBall) (show (0:ℂ)∈interior (ball 0 c) from by rw [isOpen_ball.interior_eq];exact mem_ball_self cp)
  have here:=an_interior_point_of_a_continuous_projection_section_has_an_open_neighborhood_in_its_image Q
    (scale.continuous.comp (P.continuous.comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous))) g
    (fun w=>(eqQ _).trans (graph _ (Or.inr (wh _ w.property))).1) in0 lc (graph _ (Or.inr (wh _ z.property))).2.1
  have im:range g=f '' W:=by
    ext p
    constructor
    · rintro ⟨w,h⟩;exact ⟨w,w.property,h⟩
    · rintro ⟨w,hw,eq⟩;exact ⟨⟨w,hw⟩,eq⟩
  rw [←im]
  exact mem_interior_iff_mem_nhds.mp here
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_designated_first_merger_sheet_covers_each_nearly_unit_disk_and_a_straight_perpendicular_diameter_of_any_prescribed_length
