import TwoAxisHelicoid.PaperFailureOfWeakChordArcAtOneUniversalFractionOfAPhysicalRadiusForcesActualOriginalCurvatureGreaterThanTwoOverThatRadiusInsideItsDoubleIntrinsicBall
import TwoAxisHelicoid.PaperEveryNonzeroOriginalCurvatureSingularityHasQuantitativePhysicalMaterialOnBothSidesOfEveryPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- On a good weak chord-arc scale, the extrinsic one-sided estimate on
one genuine sphere-bounded disk gives a controlled signed excursion within
the actual intrinsic half ball. The direction is arbitrary. -/
theorem a_good_weak_chord_arc_scale_at_a_high_curvature_material_point_forces_a_true_short_path_raising_height_by_a_fixed_fraction_of_the_scale_in_any_prescribed_direction:
    ∃b>0,∀s:PaperSurface,∃D>0,∀{a δ u:ℝ},0<a→0<δ→0<u→
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    ∀p:s.carrier,a*D+δ*u≤‖X p‖→OriginalWeakChordArcAt s a δ p u→
      8/(δ*u)<surfaceCurvatureScale (fun q=>a • s.position q) p→
      ∀n:E3,‖n‖=1→∃q:s.carrier,riemannianEDistOf s.physicalInducedMetric p q<ENNReal.ofReal ((u/2)/a) ∧
        HasShortPhysicalPath X p q (u/2) ∧ b*(δ*u)≤ inner ℝ (X q-X p) n := by
  let cm:=paper_unconditional_one_sided_disk_estimate
  let ζ:=min (1:ℝ) cm.choose
  have ep:0<cm.choose:=cm.choose_spec.1
  have zp:0<ζ:=lt_min zero_lt_one ep
  refine ⟨ζ/64,by positivity,?_⟩
  intro s
  obtain ⟨D,dp,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  refine ⟨D,dp,?_⟩
  intro a δ u ap δp up X p far good high n unit
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let Y:=fun q=>a • s.position q
  let Z:=coordinateToEuclidean ∘ Y
  have coord:Z=X:=funext (fun q=>map_smul _ _ _)
  let o:=X p
  let r:=δ*u/8
  have rp:0<r:=div_pos (mul_pos δp up) (by norm_num)
  let α:=ζ*r/4
  have hp:0<α:=by dsimp only [α];positivity
  have hr:α≤r/4:=by dsimp only [α];linarith only [mul_le_mul_of_nonneg_right (show ζ≤1 from min_le_left _ _) rp.le]
  have he:α≤cm.choose*r/4:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show ζ≤cm.choose from min_le_right _ _) rp.le) (by norm_num)
  let c:=o+α • n
  have gap:dist c o=α:=by simp only [c,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,unit,mul_one]
  have lower:=dist_triangle o c 0
  rw [dist_zero_right,dist_zero_right,dist_comm o,gap] at lower
  have window:δ*u=8*r:=by dsimp only [r];ring
  have remote:a*D+3*r≤‖c‖:=by
    change a*D+δ*u≤‖o‖ at far
    linarith only [far,lower,window,hr,rp]
  obtain ⟨t,ts,cut⟩:=cuts a ap c (2*r) (3*r) (by positivity) (by linarith only [rp]) remote
  have actual:regularDiskCutAt Y c t:=by
    unfold regularDiskCutAt
    change (_ ∧ _)
    dsimp only at cut
    change (∀q:s.carrier,dist (Z q) c=t→_) ∧ _
    rw [coord];exact cut
  have nearR:dist (Z p) c<t/2:=by rw [coord,dist_comm,show X p=o from rfl,gap];linarith only [hr,ts.1,rp]
  have nearE:dist (Z p) c<cm.choose*(t/2):=by rw [coord,dist_comm,show X p=o from rfl,gap];nlinarith only [he,mul_lt_mul_of_pos_left ts.1 ep,mul_pos ep rp]
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) ap 0
  have minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal q)
  let V:=connectedComponentIn (Z ⁻¹' ball c t) p
  have pu:p∈V:=mem_connectedComponentIn (nearR.trans (half_lt_self (by linarith only [ts.1,rp])))
  have zc:Continuous Z:=coordinateToEuclidean.continuous.comp emb.continuous
  have closed:closure V⊆Z ⁻¹' closedBall c t:=closure_minimal ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage zc)
  have inBall:closure V⊆X ⁻¹' ball o (δ*u):=by
    intro q hq
    have tbound:=mem_closedBall.mp (closed hq)
    rw [coord] at tbound
    exact mem_ball.mpr ((dist_triangle (X q) c o).trans_lt (by rw [gap];linarith only [tbound,ts.2,hr,window,rp]))
  have capture:closure V⊆connectedComponentIn (X ⁻¹' ball o (δ*u)) p:=isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure pu) inBall
  by_contra! none
  have side(q:s.carrier)(member:q∈closure V):0 < inner ℝ (Z q-c) (-n):=by
    have near:=good q (capture member)
    let X₀:=coordinateToEuclidean ∘ s.position
    have raw:=has_short_physical_path_of_intrinsic_distance s.physicalInducedMetric X₀ s.physical_position_smooth_immersion.1 (fun _ _=>rfl) p q (div_pos (half_pos up) ap) near
    have scale(x y:s.carrier):dist (X x) (X y)=a*dist (X₀ x) (X₀ y):=by change dist (a • _) (a • _)=_;rw [dist_smul₀,Real.norm_of_nonneg ap.le];rfl
    have short:HasShortPhysicalPath X p q (u/2):=by convert raw.of_dist_scale ap scale using 1;field_simp
    have bound:=none q near short
    rw [coord,inner_neg_right,inner_sub_left,show c=o+α • n from rfl,inner_add_left]
    rw [show inner ℝ (α • n) n=α by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]]
    rw [inner_sub_left] at bound
    have eq:ζ/64*(δ*u)=α/2:=by dsimp only [α,r];ring
    change inner ℝ (X q) n-inner ℝ o n<ζ/64*(δ*u) at bound
    linarith only [bound,eq,hp]
  have bd:=curvature_bound_of_single_transverse_disk_on_one_side cm emb reg minimal p c (-n) (by rw [norm_neg,unit]) (by linarith only [rp,ts.1]) actual nearR nearE side
  have size:r≤t/2:=by linarith only [ts.1]
  have eq:r⁻¹=8/(δ*u):=by dsimp only [r];field_simp
  exact ((bd.trans (inv_anti₀ rp size)).trans_eq eq).not_gt high
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_good_weak_chord_arc_scale_at_a_high_curvature_material_point_forces_a_true_short_path_raising_height_by_a_fixed_fraction_of_the_scale_in_any_prescribed_direction
