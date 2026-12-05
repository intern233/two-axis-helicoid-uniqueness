import TwoAxisHelicoid.PaperEveryFarOriginalMaterialMarkInOneFixedCentralPolarWindowLiesAtItsExactPrescribedParameterOnAGenuineEmbeddedOrderedSpiralInTheSamePhysicalPlane
import TwoAxisHelicoid.PaperAPlanePhysicallySampledAtEveryFarOriginalScaleSuppliesGenuineEmbeddedOrderedMultiturnSpiralsInThatExactSameFixedPlaneAtEveryFarScale
import TwoAxisHelicoid.PaperTrueMaterialRectanglesOnAllConcentricFixedFrameWindowsWithTheSameInnerRowGlueUniquelyToAProperEmbeddedInfiniteOutwardSpiralWheneverTheTrueProjectionIsRegular
import TwoAxisHelicoid.PaperAllPhysicalOriginalPointsOnEachTrackedFixedCylinderInsideTheTrueHeightConeHaveArbitrarilySmallUnorientedGaussOscillationIndependentOfTheHorizonAndOfTheFixedFrameTrackingError

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Proper embedded material continuation in the *same exact limiting
plane*, at all radii, for any prescribed finite number of turns. Bounds
include the initially chosen small amplitude on a prescribed annulus.
Both the normal and radius times true curvature flatten uniformly on the
outgoing end, at the real physical positions of this very embedding. -/
theorem through_each_prescribed_low_material_mark_on_a_sufficiently_far_original_fixed_window_there_is_a_genuine_proper_closed_embedded_ordered_spiral_which_keeps_that_mark_and_extends_to_infinity
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(un:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (B:ℝ)(turn:1≤B):
    let X:=coordinateToEuclidean ∘ s.position
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀ζ>0,∀S≥1,∃b>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,
      let T:=Icc (0:ℝ) B
      let Y:=fun p:s.carrier=>a • X p
      let P:=concentrationPlaneProjection un
      let H:=fun p:s.carrier=>inner ℝ (Y p) m
      ∀(r₀:Icc (1:ℝ) S)(t₀:T)(p:s.carrier),|H p|<b → P (Y p)=r₀.val • orientationRay (t₀.val:OrientationCircle) →
      ∃F:C(Ici (1:ℝ) × T,s.carrier),F (⟨r₀.val,r₀.property.1⟩,t₀)=p ∧ IsClosedEmbedding F ∧ IsProperMap F ∧
        (∀(r:Ici (1:ℝ))(y:T),let p:=F (r,y)
          P (Y p)=r.val • orientationRay (y.val:OrientationCircle) ∧ |H p|≤8*ε*r.val ∧
          (r.val≤S→|H p|<ζ) ∧ p∈OriginalProjectionChartRegion (P ∘ Y) ∧
          surfaceCurvatureScale s.position p<ε*(a/r.val) ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) ∧
        ((∀(r:Ici (1:ℝ))(y z:T),z.val=y.val+1→H (F (r,y))<H (F (r,z))) ∨
         (∀(r:Ici (1:ℝ))(y z:T),z.val=y.val+1→H (F (r,z))<H (F (r,y)))) ∧
        ∀τ>0,∃R:ℝ,∀(r:Ici (1:ℝ)),R<r.val→∀y:T,let p:=F (r,y)
          surfaceCurvatureScale s.position p<τ*(a/r.val) ∧ (‖N (X p)-m‖<τ ∨ ‖N (X p)+m‖<τ):=by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let T:=Icc (0:ℝ) B
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ un fixed
  obtain ⟨d,dp,_,transport⟩:=every_original_material_unit_row_in_one_fixed_frame_tracking_all_sampled_planes_across_a_finite_physical_annulus_extends_to_a_single_joint_material_graph_over_the_entire_radial_rectangle (T:=T) s normal choice
  obtain ⟨η,ηp,exactSample⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  refine ⟨min (d/64) η,lt_min (by positivity) ηp,?_⟩
  intro ε eb ζ zp S s1
  have ep:=eb.1
  let σ:=min ζ (ε/4)
  have sz:σ≤ζ:=min_le_left _ _
  have se:σ≤ε/4:=min_le_right _ _
  obtain ⟨δ₁,p₁,fill⟩:=transport ε ⟨ep,eb.2.trans (min_le_left _ _)⟩
  obtain ⟨b,bpos,δ₂,p₂,sp⟩:=every_sufficiently_low_original_material_mark_over_a_far_fixed_polar_rectangle_lies_at_its_prescribed_parameter_of_a_strictly_ordered_embedded_spiral s normal un fixed (lo:=1) (hi:=S) zero_lt_one ⟨le_rfl,s1⟩ turn (show 0<σ from lt_min zp (by positivity))
  obtain ⟨δ₃,p₃,uniform⟩:=exactSample ε ⟨ep,eb.2.trans (min_le_right _ _)⟩ ε ep
  refine ⟨b,bpos,min δ₁ (min δ₂ δ₃),lt_min p₁ (lt_min p₂ p₃),?_⟩
  intro a ab _ Y P H r₀ t₀ p plow pFoot
  have a1:a∈Ioo (0:ℝ) δ₁:=⟨ab.1,ab.2.trans_le (min_le_left _ _)⟩
  have a2:a∈Ioo (0:ℝ) δ₂:=⟨ab.1,ab.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have a3:a∈Ioo (0:ℝ) δ₃:=⟨ab.1,ab.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨_,_,G,marked,emb,initial,order,_⟩:=sp a a2 ⟨(r₀.val,t₀.val),⟨r₀.property,t₀.property⟩⟩ p plow pFoot
  let D:=Icc (1:ℝ) S ×ˢ Icc (0:ℝ) B
  let ι:T→D:=fun y=>⟨(1,y.val),⟨⟨le_rfl,s1⟩,y.property⟩⟩
  have ic:Continuous ι:=(continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let base:C(T,s.carrier):=⟨fun y=>G (1,y.val),emb.continuous.comp ic⟩
  have inject:Injective base:=by
    intro y z same
    have eq:ι y=ι z:=emb.injective same
    exact Subtype.ext (congrArg (fun b:D=>b.val.2) eq)
  let ray:C(T,ℂ):=⟨fun y=>orientationRay (y.val:OrientationCircle),orientationRay_continuous.comp (by fun_prop)⟩
  have unit(y:T):‖ray y‖=1:=orientationRay_norm _
  have seed(y:T):P (Y (base y))=ray y ∧ |H (base y)|<σ:=by
    obtain ⟨thin,_,eq⟩:=initial (1,y.val) (ι y).property
    change Y (base y)=concentrationPlaneInclusion un ((1:ℝ) • ray y)+H (base y) • m at eq
    refine ⟨?_,thin.trans_le (min_le_right _ _)⟩
    rw [eq,one_smul,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
    exact (concentrationPlaneProjection_properties un).1 _

  have files(j:ℕ):=fill a a1 m un ((j:ℝ)+2) (by linarith only [j.cast_nonneg (α:=ℝ)]) (fun _ _=>Or.inl (by rw [sub_self,norm_zero];exact ep.le)) base ray unit (fun y=>⟨(seed y).1,(seed y).2.le.trans (by linarith only [se,ep])⟩)
  choose wins start law using files
  have yc:Continuous Y:=(continuous_const (y:=a)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have yi:Injective Y:=(Homeomorph.smulOfNeZero a ab.1.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have sorted(j:ℕ):=a_continuous_fixed_frame_original_material_rectangle_with_local_projection_charts_and_an_injective_inner_row_is_embedded_and_preserves_all_initial_strict_fiber_height_orders Y yc yi un ray unit (show 1≤(j:ℝ)+2 by linarith only [j.cast_nonneg (α:=ℝ)]) (wins j) (by intro y z e;apply inject;simpa only [start] using e) (fun r hr y=>⟨(law j r hr y).1,(law j r hr y).2.2⟩)
  obtain ⟨F,closed,proper,matchWin⟩:=compatible_true_material_windows_on_all_radii_with_exact_polar_projection_and_a_common_start_glue_to_one_proper_closed_embedded_infinite_rectangle (P ∘ Y) (P.continuous.comp yc) ray unit base wins start (fun j r hr y=>⟨(law j r hr y).1,(law j r hr y).2.2⟩) (fun j=>(sorted j).1.injective)
  let G':=fun z:ℝ×T=>G (z.1,z.2.val)
  have gc:ContinuousOn G' (Icc 1 S ×ˢ univ):=by
    have old:ContinuousOn G D:=continuousOn_iff_continuous_domRestrict.mpr emb.continuous
    exact old.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn (fun z hz=>⟨hz.1,z.2.property⟩)
  have agrees(j:ℕ):=original_radial_graphs_with_the_same_inner_material_row_and_the_same_true_projection_agree_on_the_entire_common_radial_window (P ∘ Y) (wins j) G' gc (start j) (by
    intro r hr y
    have inR:r∈Icc 1 ((j:ℝ)+2):=⟨hr.1,hr.2.trans (min_le_left _ _)⟩
    have inS:r∈Icc 1 S:=⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    obtain ⟨_,_,eq⟩:=initial (r,y.val) ⟨inS,y.property⟩
    change Y (G' (r,y))=concentrationPlaneInclusion un (r • ray y)+H (G' (r,y)) • m at eq
    refine ⟨?_,((law j) r inR y).2.2⟩
    change P (Y (wins j (r,y)))=P (Y (G' (r,y)))
    rw [((law j) r inR y).1,eq,map_add]
    simp only [map_smul,show P m=0 from (concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero,show P (concentrationPlaneInclusion un (ray y))=ray y from (concentrationPlaneProjection_properties un).1 _])

  have initialWindow(r:Ici (1:ℝ)):r.val≤(⌈r.val⌉₊:ℝ)+2:=by linarith only [Nat.le_ceil r.val]
  have data(r:Ici (1:ℝ))(y:T):
      P (Y (F (r,y)))=r.val • ray y ∧ |H (F (r,y))|≤8*ε*r.val ∧
      (r.val≤S→|H (F (r,y))|<ζ) ∧ F (r,y)∈OriginalProjectionChartRegion (P ∘ Y):=by
    let j:=⌈r.val⌉₊
    have bound:r.val≤(j:ℝ)+2:=initialWindow r
    rw [matchWin j r bound y]
    obtain ⟨pr,height,chart⟩:=law j r.val ⟨r.property,bound⟩ y
    refine ⟨pr,height,?_,chart⟩
    intro insideS
    rw [agrees j _ ⟨r.property,le_min bound insideS⟩ y]
    exact ((initial (r.val,y.val) ⟨⟨r.property,insideS⟩,y.property⟩).1.trans_le (min_le_right _ _)).trans_le sz
  have flat(r:Ici (1:ℝ))(y:T):=uniform a a3 r.val r.property m un (Or.inl (by rw [sub_self,norm_zero];exact ep.le)) (F (r,y)) (by
    change ‖P (Y (F (r,y)))‖=r.val
    rw [(data r y).1,norm_smul,Real.norm_of_nonneg (zero_le_one.trans r.property),unit,mul_one]) (data r y).2.1
  let rmark:Ici (1:ℝ):=⟨r₀.val,r₀.property.1⟩
  have mark:F (rmark,t₀)=p:=by
    let j:=⌈rmark.val⌉₊
    rw [matchWin j rmark (initialWindow rmark) t₀,agrees j _ ⟨rmark.property,le_min (initialWindow rmark) r₀.property.2⟩ t₀]
    exact marked
  refine ⟨F,mark,closed,proper,fun r y=>⟨(data r y).1,(data r y).2.1,(data r y).2.2.1,(data r y).2.2.2,flat r y⟩,?_,?_⟩
  · have same(y z:T)(eq:z.val=y.val+1):ray y=ray z:=by
      change orientationRay (y.val:OrientationCircle)=orientationRay (z.val:OrientationCircle)
      rw [eq,AddCircle.coe_add_period]
    have inside(y z:T)(eq:z.val=y.val+1):(1,y.val)∈Icc (1:ℝ) S ×ˢ Icc (0:ℝ) (B-1):=
      ⟨⟨le_rfl,s1⟩,y.property.1,by linarith only [z.property.2,eq]⟩
    rcases order with up|down
    · left;intro r y z eq
      let j:=⌈r.val⌉₊
      rw [matchWin j r (initialWindow r) y,matchWin j r (initialWindow r) z]
      apply (sorted j).2 y z (same y z eq) _ r.val ⟨r.property,initialWindow r⟩
      rw [start,start]
      have old:=up (1,y.val) (inside y z eq)
      change H (G (1,y.val))<H (G (1,y.val+1)) at old
      change H (G (1,y.val))<H (G (1,z.val))
      rwa [eq]
    · right;intro r y z eq
      let j:=⌈r.val⌉₊
      rw [matchWin j r (initialWindow r) y,matchWin j r (initialWindow r) z]
      apply (sorted j).2 z y (same y z eq).symm _ r.val ⟨r.property,initialWindow r⟩
      rw [start,start]
      have old:=down (1,y.val) (inside y z eq)
      change H (G (1,y.val+1))<H (G (1,y.val)) at old
      change H (G (1,z.val))<H (G (1,y.val))
      rwa [eq]
  · intro τ tp
    obtain ⟨b,bp,far⟩:=exactSample ε ⟨ep,eb.2.trans (min_le_right _ _)⟩ τ tp
    refine ⟨a/b,?_⟩
    intro r large y q
    have pos:0<r.val:=zero_lt_one.trans_le r.property
    let c:=a/r.val
    have cb:c∈Ioo (0:ℝ) b:=⟨div_pos ab.1 pos,(div_lt_iff₀ pos).mpr (by have v:=(div_lt_iff₀ bp).mp large;linarith only [v,mul_comm b r.val])⟩
    have rel:a • X q=r.val • (c • X q):=by rw [smul_smul];change a • X q=(r.val*(a/r.val)) • X q;rw [mul_div_cancel₀ _ pos.ne']
    have proj : ‖P (c • X q)‖=1:=by
      have pv:P (a • X q)=r.val • ray y:=(data r y).1
      rw [rel,map_smul] at pv
      rw [smul_right_injective _ pos.ne' pv,unit]
    have hg:|inner ℝ (c • X q) m|≤8*ε:=by
      have h:|inner ℝ (a • X q) m|≤8*ε*r.val:=(data r y).2.1
      rw [rel,real_inner_smul_left,abs_mul,abs_of_pos pos] at h
      exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) pos
    have ok:=far c cb 1 le_rfl m un (Or.inl (by rw [sub_self,norm_zero];exact ep.le)) q proj (by simpa only [mul_one] using hg)
    simpa only [div_one,c] using ok

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.through_each_prescribed_low_material_mark_on_a_sufficiently_far_original_fixed_window_there_is_a_genuine_proper_closed_embedded_ordered_spiral_which_keeps_that_mark_and_extends_to_infinity
