import TwoAxisHelicoid.PaperEveryFarOriginalUnmarkedSurfaceCarriesOneFixedFrameOrderedEmbeddedMultiturnRectangleOnEveryAnnulusWhereItsActuallySampledCentralPlanesStayCloseToTheInitialFrameWithTrueGaussAndCurvatureControl
import TwoAxisHelicoid.PaperAnyTwoOriginalRadialRectanglesWithTheSamePhysicalProjectionAndInnerRowAgreeOnTheirCommonRadiiWheneverOneIsARegularProjectionSheet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A single true material sheet for an arbitrary number of turns on an
actual fixed reference annulus.  Bounds are measured on the original
embedding and its own differential geometry, at the exact physical radius. -/
def HasOriginalFixedFrameOrderedRadialRectangleWithThinInnerWindow (s:PaperSurface)(N:E3→E3)(a R B ε ζ S:ℝ)(m:E3)(mu:‖m‖=1):Prop:=
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun p:s.carrier=>a • X p
  let P:=concentrationPlaneProjection mu
  let H:=fun p:s.carrier=>inner ℝ (Y p) m
  let T:=Icc (0:ℝ) B
  ∃F:C(Icc (1:ℝ) R × T,s.carrier),IsClosedEmbedding F ∧
    (∀(r:Icc (1:ℝ) R)(y:T),let p:=F (r,y)
      P (Y p)=r.val • orientationRay (y.val:OrientationCircle) ∧ |H p|≤8*ε*r.val ∧
      (r.val≤S→|H p|<ζ) ∧ p∈OriginalProjectionChartRegion (P ∘ Y) ∧
      surfaceCurvatureScale s.position p<ε*(a/r.val) ∧
      (‖N (X p)-m‖≤2*ε ∨ ‖N (X p)+m‖≤2*ε)) ∧
    ((∀(r:Icc (1:ℝ) R)(y z:T),z.val=y.val+1→H (F (r,y))<H (F (r,z))) ∨
     (∀(r:Icc (1:ℝ) R)(y z:T),z.val=y.val+1→H (F (r,z))<H (F (r,y))))

theorem a_fixed_frame_embedded_ordered_original_material_spiral_with_an_arbitrarily_thin_prescribed_inner_annulus_keeps_its_identical_inner_material_on_every_finite_tracked_outward_continuation
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (B:ℝ)(turn:1≤B):
    ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,∀ζ>0,∀S≥1,∃δ>0,∀a∈Ioo (0:ℝ) δ,∃m:E3,∃mu:‖m‖=1,
      ‖m-u a‖ < min ζ (ε/4) ∧ ∀R>1,(∀r∈Icc (1:ℝ) R,‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε) →
        HasOriginalFixedFrameOrderedRadialRectangleWithThinInnerWindow s N a R B ε ζ S m mu:=by
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let T:=Icc (0:ℝ) B
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨d,dp,_,transport⟩:=every_original_material_unit_row_in_one_fixed_frame_tracking_all_sampled_planes_across_a_finite_physical_annulus_extends_to_a_single_joint_material_graph_over_the_entire_radial_rectangle (T:=T) s normal choice
  obtain ⟨η,ηp,regular⟩:=every_material_point_in_a_finite_fixed_frame_tracking_annulus_with_normalized_height_at_most_eight_times_the_tracking_tolerance_has_small_true_gauss_tilt_and_inverse_radial_curvature s normal choice
  refine ⟨min (d/64) η,lt_min (by positivity) ηp,?_⟩
  intro ε eb ζ zp S s1
  have ep:=eb.1
  let σ:=min ζ (ε/4)
  have sp:0<σ:=lt_min zp (by positivity)
  have sz:σ≤ζ:=min_le_left _ _
  have se:σ≤ε/4:=min_le_right _ _
  obtain ⟨δ₁,p₁,fill⟩:=transport ε ⟨ep,eb.2.trans (min_le_left _ _)⟩
  obtain ⟨δ₂,p₂,control⟩:=regular ε ⟨ep,eb.2.trans (min_le_right _ _)⟩
  obtain ⟨δ₃,p₃,spiral⟩:=all_sufficiently_large_spatial_scales_of_one_original_unmarked_surface_have_an_actual_strictly_ordered_spiral_in_its_true_moving_central_equatorial_window s normal choice (lo:=1) (hi:=S) zero_lt_one ⟨le_rfl,s1⟩ turn sp
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min p₁ (lt_min p₂ p₃),?_⟩
  intro a ab
  have a1:a∈Ioo (0:ℝ) δ₁:=⟨ab.1,ab.2.trans_le (min_le_left _ _)⟩
  have a2:a∈Ioo (0:ℝ) δ₂:=⟨ab.1,ab.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have a3:a∈Ioo (0:ℝ) δ₃:=⟨ab.1,ab.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨m,mu,near,δ,_,G,emb,initial,order,_⟩:=spiral a a3
  refine ⟨m,mu,near,?_⟩
  intro R rp tracks
  let Y:=fun p:s.carrier=>a • X p
  let P:=concentrationPlaneProjection mu
  let H:=fun p:s.carrier=>inner ℝ (Y p) m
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
    obtain ⟨thin,_,_,eq⟩:=initial (1,y.val) (ι y).property
    change Y (base y)=concentrationPlaneInclusion mu ((1:ℝ) • ray y)+H (base y) • m at eq
    refine ⟨?_,thin.trans_le (min_le_right _ _)⟩
    rw [eq,one_smul,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero]
    exact (concentrationPlaneProjection_properties mu).1 _
  obtain ⟨F,start,law⟩:=fill a a1 m mu R rp tracks base ray unit (fun y=>⟨(seed y).1,(seed y).2.le.trans (by linarith only [se,ep])⟩)
  have yc:Continuous Y:=(continuous_const (y:=a)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have yi:Injective Y:=(Homeomorph.smulOfNeZero a ab.1.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have orig:Injective (fun y:T=>F (1,y)):=by intro y z eq;apply inject;simpa only [start] using eq
  obtain ⟨closed,ordered⟩:=a_continuous_fixed_frame_original_material_rectangle_with_local_projection_charts_and_an_injective_inner_row_is_embedded_and_preserves_all_initial_strict_fiber_height_orders Y yc yi mu ray unit rp.le F orig (fun r hr y=>⟨(law r hr y).1,(law r hr y).2.2⟩)
  let f:C(Icc (1:ℝ) R × T,s.carrier):=⟨fun z=>F (z.1.val,z.2),F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  let G':=fun z:ℝ×T=>G (z.1,z.2.val)
  have gc:ContinuousOn G' (Icc 1 S ×ˢ univ):=by
    have old:ContinuousOn G D:=continuousOn_iff_continuous_domRestrict.mpr emb.continuous
    exact old.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn (fun z hz=>⟨hz.1,z.2.property⟩)
  have agrees:=original_radial_graphs_with_the_same_inner_material_row_and_the_same_true_projection_agree_on_the_entire_common_radial_window (P ∘ Y) F G' gc start (by
    intro r hr y
    have inR:r∈Icc 1 R:=⟨hr.1,hr.2.trans (min_le_left _ _)⟩
    have inS:r∈Icc 1 S:=⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    obtain ⟨_,_,_,eq⟩:=initial (r,y.val) ⟨inS,y.property⟩
    change Y (G' (r,y))=concentrationPlaneInclusion mu (r • ray y)+H (G' (r,y)) • m at eq
    refine ⟨?_,(law r inR y).2.2⟩
    change P (Y (F (r,y)))=P (Y (G' (r,y)))
    rw [(law r inR y).1,eq,map_add]
    simp only [map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero,show P (concentrationPlaneInclusion mu (ray y))=ray y from (concentrationPlaneProjection_properties mu).1 _])
  refine ⟨f,closed,?_,?_⟩
  · intro r y p
    obtain ⟨pr,ht,chart⟩:=law r.val r.property y
    have nr:‖P (Y p)‖=r.val:=by rw [show P (Y p)=r.val • ray y from pr,norm_smul,Real.norm_of_nonneg (zero_le_one.trans r.property.1),unit,mul_one]
    obtain ⟨curv,direction⟩:=control a a2 r.val r.property.1 m mu (tracks _ r.property) p nr ht
    refine ⟨pr,ht,?_,chart,curv,direction⟩
    intro insideS
    change |H (F (r.val,y))|<ζ
    rw [agrees _ ⟨r.property.1,le_min r.property.2 insideS⟩ y]
    exact ((initial (r.val,y.val) ⟨⟨r.property.1,insideS⟩,y.property⟩).1.trans_le (min_le_right _ _)).trans_le sz
  · have same(y z:T)(eq:z.val=y.val+1):ray y=ray z:=by
      change orientationRay (y.val:OrientationCircle)=orientationRay (z.val:OrientationCircle)
      rw [eq,AddCircle.coe_add_period]
    have inside(y z:T)(eq:z.val=y.val+1):(1,y.val)∈Icc (1:ℝ) S ×ˢ Icc (0:ℝ) (B-1):=
      ⟨⟨le_rfl,s1⟩,y.property.1,by linarith only [z.property.2,eq]⟩
    rcases order with up|down
    · left;intro r y z eq
      apply ordered y z (same y z eq) _ r.val r.property
      rw [start,start]
      have old:=up (1,y.val) (inside y z eq)
      change H (G (1,y.val))<H (G (1,y.val+1)) at old
      change H (G (1,y.val))<H (G (1,z.val))
      rwa [eq]
    · right;intro r y z eq
      apply ordered z y (same y z eq).symm _ r.val r.property
      rw [start,start]
      have old:=down (1,y.val) (inside y z eq)
      change H (G (1,y.val+1))<H (G (1,y.val)) at old
      change H (G (1,z.val))<H (G (1,y.val))
      rwa [eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_frame_embedded_ordered_original_material_spiral_with_an_arbitrarily_thin_prescribed_inner_annulus_keeps_its_identical_inner_material_on_every_finite_tracked_outward_continuation
