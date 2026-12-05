import TwoAxisHelicoid.PaperEveryOrdinaryPointOfEverySingularHorizontalPlaneOfAnArbitraryTrueSecondaryZoomHasUnboundedOriginalMultiplicityAtItsExactFiberInsideEveryNeighborhood
import TwoAxisHelicoid.PaperAnArbitraryNumberOfOriginalMarksCoalescingOnOneExactProjectedFiberAndUniformThroughMarkContinuationForceThatManyPairwiseDisjointSectionsAcrossOneWholeDisk
import TwoAxisHelicoid.PaperEachOfAnyFiniteFamilyOfDisjointTransverseProjectionSectionsOfACenteredOriginalRescalingPaysItsWholeProjectedAreaInActualSurfaceArea
import TwoAxisHelicoid.PaperOnAnyCompactExteriorProjectionWindowAllOriginalSheetsOfAFixedHeightSlabHaveUniformlySmallHeightDerivativeOnEveryTrueUnitTangent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff unitInterval ENNReal
/-- In every true secondary zoom the complete affine plane through any
curvature singularity, including that singularity itself, is in the
physical area concentration set of the actual moving surfaces. -/
theorem the_entire_horizontal_plane_through_each_true_secondary_curvature_singularity_including_its_puncture_has_diverging_original_rescaled_riemannian_area_in_every_neighborhood
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let _P:=concentrationPlaneProjection flat.1
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,∀x:E3,H x=H z → x∈C := by
  classical
  intro o b Z S H P C here z zs
  let _:Nonempty s.carrier:=⟨core⟩
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have marks:=every_regular_point_of_every_secondary_singular_horizontal_plane_has_unbounded_true_ordered_original_multiplicity_on_its_own_exact_fiber_in_each_spatial_neighborhood D nz wh flat normal p tp tz here z zs
  have disks:=at_each_punctured_point_of_each_genuine_secondary_singular_plane_all_original_material_seeds_in_one_low_window_have_uniform_exact_projected_disks_for_every_smaller_height_tolerance D nz wh flat normal p tp tz here z zs
  obtain ⟨d,dp,_,tangent⟩:=every_original_unit_tangent_has_arbitrarily_small_primary_normal_height_component_in_a_sufficiently_thin_cone_over_each_genuine_secondary_singular_plane D nz wh flat normal p tp tz here (1/2) (by norm_num)
  obtain ⟨_,unit,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have regular(x:E3)(xh:H x=H z)(xn:x≠z):x∈C:=by
    intro U near
    obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp near
    have py:P z≠P x:=fun eq=>xn (plane_projection_and_height_separate_points flat.1 eq.symm ((real_inner_comm n x).trans (xh.trans (real_inner_comm z n))))
    let r:=dist (P z) (P x)/16
    have ds:0<dist (P z) (P x):=dist_pos.mpr py
    have rp:0<r:=div_pos ds (by norm_num)
    have far:8*r<dist (P z) (P x):=by dsimp only [r];linarith only [ds]
    let τ:=min ε (d*r)
    have τp:0<τ:=lt_min ep (mul_pos dp rp)
    obtain ⟨r₁,r1p,d₁,d1p,patch⟩:=disks x xh xn
    let ρ:=min d₁ (τ/4)
    have ρp:0<ρ:=lt_min d1p (div_pos τp (by norm_num))
    obtain ⟨η,ηp,section₀⟩:=patch (τ/4) (div_pos τp (by norm_num))
    let E:=ball (P x) ρ
    let B:=ball x τ
    have mass:0<volume E:=measure_ball_pos volume (P x) ρp
    have grow:Tendsto (fun k:ℕ=>(k:ℝ≥0∞)*volume E) atTop (𝓝 ⊤):=by
      simpa only [ENNReal.top_mul mass.ne'] using (ENNReal.Tendsto.mul_const (b:=volume E) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp)))
    apply ENNReal.tendsto_nhds_top
    intro m
    obtain ⟨N,big⟩:=(grow.eventually (Ioi_mem_nhds (by simp:(m:ℝ≥0∞)<⊤))).exists
    have sheets:=original_marks_coalescing_on_one_exact_projected_fiber_with_uniform_through_mark_sections_have_pairwise_disjoint_material_disks D.l D.finer Z P x ρp B N
    have many:∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃q:Fin N→s.carrier,Injective q ∧ ∀j,P (Z i (q j))=P x ∧ dist (Z i (q j)) x<ε:=by
      intro η hp
      filter_upwards [marks x xh xn N η hp] with i ⟨u,prop,ord⟩
      refine ⟨fun j=>u j.val,?_,fun j=>prop j.val j.isLt.le⟩
      intro j l eq
      by_contra ne
      have vals:j.val≠l.val:=fun h=>ne (Fin.ext h)
      have same:=congrArg (H ∘ Z i) eq
      rcases lt_or_gt_of_ne vals with lt|lt <;> rcases ord with pos|neg
      · exact (pos j j.isLt.le l l.isLt.le lt).ne same
      · exact (neg j j.isLt.le l l.isLt.le lt).ne same.symm
      · exact (pos l l.isLt.le j j.isLt.le lt).ne same.symm
      · exact (neg l l.isLt.le j j.isLt.le lt).ne same
    have all:=sheets many (by
      intro q cv proj
      have ch:Continuous (fun y:E3=>|H y-H z|):=((continuous_const.inner continuous_id).sub continuous_const).abs
      have low:Tendsto (fun i=>|H (Z i (q i))-H z|) (D.l:Filter ℕ) (𝓝 0):=by
        have eq:|H x-H z|=0:=by rw [xh,sub_self,abs_zero]
        exact eq ▸ ch.continuousAt.tendsto.comp cv
      filter_upwards [section₀,Metric.tendsto_nhds.mp cv r₁ r1p,low (Iio_mem_nhds ηp),proj] with i act near small center
      obtain ⟨g,cg,g0,law⟩:=act (q i) near small
      change ContinuousOn g (ball (P (Z i (q i))) d₁) at cg
      change g (P (Z i (q i)))=q i at g0
      change ∀u∈ball (P (Z i (q i))) d₁,_ at law
      rw [center] at cg g0 law
      have inc:E⊆ball (P x) d₁:=ball_subset_ball (min_le_left _ _)
      refine ⟨g,cg.mono inc,g0,?_⟩
      intro u iu
      obtain ⟨pr,h0⟩:=law u (inc iu)
      refine ⟨pr,?_⟩
      have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (Z i (g u)) x
      change dist (Z i (g u)) x≤dist (P (Z i (g u))) (P x)+|H (Z i (g u))-H x| at tri
      rw [pr,xh] at tri
      have step:dist u (P x)<τ/4:=(show dist u (P x)<ρ from iu).trans_le (min_le_right _ _)
      change dist (Z i (g u)) x<τ
      change |H (Z i (g u))-H z|<τ/4 at h0
      linarith only [tri,step,h0,τp])
    filter_upwards [all,tangent z zs x xh r rp far] with i ⟨g,dis,law⟩ normals
    apply big.trans_le (disjoint_transverse_original_projection_sections_in_a_centered_dilation_force_the_original_area_to_count_each_whole_projected_disk s normal (div_pos (D.marks.positive i) (tp i)) (p i) flat.1 (U:=E) isOpen_ball (B:=U) N g dis (fun j=>(law j).1) ?_)
    intro j u hu
    obtain ⟨proj,near⟩:=(law j).2 u hu
    have nb:dist (Z i (g j u)) x<τ:=near
    refine ⟨proj,sub (nb.trans_le (min_le_left _ _)),?_⟩
    have angle:=if_all_unit_tangent_height_derivatives_are_less_than_one_half_the_true_unit_normal_has_axial_component_at_least_one_half flat.1 (unit (g j u)) (normals _ (nb.trans_le (min_le_right _ _)))
    intro zero
    change 1/2≤|inner ℝ n (ν (coordinateToEuclidean (s.position (g j u))))| at angle
    rw [zero,abs_zero] at angle
    norm_num at angle
  intro x xh
  by_cases distinct:x≠z
  · exact regular x xh distinct
  have eq:x=z:=not_not.mp distinct
  subst x
  have cl:IsClosed C:=areaConcentrationSet_closed _ _
  rw [←cl.closure_eq,Metric.mem_closure_iff]
  intro ε ep
  let J:=concentrationPlaneInclusion flat.1
  let u:ℂ:=((ε/2:ℝ):ℂ)
  let y:=z+J u
  have nd:dist y z=ε/2:=by
    change dist (z+J u) z=ε/2
    rw [dist_eq_norm,add_sub_cancel_left,(concentrationPlaneProjection_properties flat.1).2.2.2]
    change ‖((ε/2:ℝ):ℂ)‖=ε/2
    rw [Complex.norm_real,Real.norm_of_nonneg (half_pos ep).le]
  have hi:H y=H z:=by
    have perp:inner ℝ (J u) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    change inner ℝ n (z+J _)=_
    rw [inner_add_right,real_inner_comm (J _) n,perp,add_zero]
  refine ⟨y,regular y hi (dist_pos.mp (nd ▸ half_pos ep)),?_⟩
  rw [dist_comm,nd]
  exact half_lt_self ep
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_horizontal_plane_through_each_true_secondary_curvature_singularity_including_its_puncture_has_diverging_original_rescaled_riemannian_area_in_every_neighborhood
