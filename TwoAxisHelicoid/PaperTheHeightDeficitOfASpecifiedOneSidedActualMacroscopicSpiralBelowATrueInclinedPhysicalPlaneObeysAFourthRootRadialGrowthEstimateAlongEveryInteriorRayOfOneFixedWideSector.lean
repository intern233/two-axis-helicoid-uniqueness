import TwoAxisHelicoid.PaperAnyOneSidedActualCMLogarithmicMultigraphAndAnInclinedAffineCeilingOfSmallSlopeFormATrueOrderedMinimalComparisonPairOnTheirWholeCommonWindow
import TwoAxisHelicoid.PaperInTheTrueFrameOfAnAlignedOriginalBlowupMultigraphThePhysicalHalfspaceCeilingIsAnExplicitSmallSlopeAffineLogarithmicGraphAndItsSeparationIsTheActualNormalHeightDeficit
import TwoAxisHelicoid.PaperAUniversalFixedAngularWidthIsEnoughForTheSeparationOfTwoOrderedActualMinimalLogarithmicGraphsToGrowByAtMostTheFourthRootOfTheirRadiusRatioAlongAnyRadialSegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem the_signed_physical_height_deficit_of_an_actual_one_sided_anchored_multigraph_below_a_true_plane_obeys_a_fourth_root_radial_growth_bound_on_every_ray_in_one_universal_fixed_width_sector:
    ∃W>0,∀{s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{N:ℕ},
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    ∀G:OriginalAnchoredBlowupGraph X (fun v=>a • s.position v) q ℓ L N σ b,
    ∀{n:E3},‖n‖=1→‖graphFrameHorizontal G.T n‖≤1/4→σ^2≤1/4→∀c:ℝ,
    let U:=almostFlatLogRegion (ℓ/4) L G.α N
    let h:=fun w:ℂ=>c-inner ℝ (X (G.Ψ w)) n
    (∀w∈U,0<h w)→∀{z w:ℂ},(∀v∈segment ℝ w z,closedBall v W⊆U) →
    h z ≤ minimalGraphSeparationHarnackConstant^2*Real.exp (‖w-z‖/4)*h w:=by
  obtain ⟨W,wp,compare⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  refine ⟨W,wp,?_⟩
  intro s a q ℓ L σ b N X G n unit tilt small c U h positive z w tube
  let k:=G.T (surfaceCartesianEquiv n) 2
  obtain ⟨P,Psmall,large,_,law⟩:=the_true_physical_halfspace_ceiling_in_the_orthogonal_frame_of_an_aligned_original_blowup_graph_is_a_small_slope_affine_plane_whose_signed_separation_is_exactly_the_physical_height_deficit G unit tilt c
  let v:=fun x:ℂ=>(c-inner ℝ (X q) n)/k+P (Complex.exp x)
  have defic(x:ℂ)(hx:x∈U):h x=k*(v x-G.u x):=law x hx
  have pair:=an_actual_colding_minicozzi_material_multigraph_and_any_affine_plane_strictly_to_one_side_of_it_form_an_ordered_minimal_logarithmic_graph_pair_with_their_true_cartesian_slopes G.graph small ((c-inner ℝ (X q) n)/k) P Psmall
  have zl:=right_mem_segment ℝ w z
  have wl:=left_mem_segment ℝ w z
  have zU:z∈U:=tube z zl (mem_closedBall_self wp.le)
  have wU:w∈U:=tube w wl (mem_closedBall_self wp.le)
  let D:=minimalGraphSeparationHarnackConstant^2*Real.exp (‖w-z‖/4)
  by_cases kp:0<k
  · have ordered(x:ℂ)(hx:x∈U):G.u x<v x:=by have h:=positive x hx;rw [defic x hx] at h;exact sub_pos.mp (pos_of_mul_pos_right h kp.le)
    have result:v z-G.u z≤D*(v w-G.u w):=compare (pair.1 ordered) (convex_segment w z) tube zl wl
    rw [defic z zU,defic w wU];change k*(v z-G.u z)≤D*(k*(v w-G.u w))
    nlinarith only [mul_le_mul_of_nonneg_left result kp.le]
  · have kn:k<0:=lt_of_le_of_ne (le_of_not_gt kp) (fun eq=>by change 1/2≤|k| at large;rw [eq,abs_zero] at large;linarith)
    have ordered(x:ℂ)(hx:x∈U):v x<G.u x:=by have pos:=positive x hx;rw [defic x hx] at pos;exact sub_neg.mp (neg_of_mul_pos_right pos kn.le)
    have result:G.u z-v z≤D*(G.u w-v w):=compare (pair.2 ordered) (convex_segment w z) tube zl wl
    rw [defic z zU,defic w wU];change k*(v z-G.u z)≤D*(k*(v w-G.u w))
    nlinarith only [mul_le_mul_of_nonneg_left result (neg_nonneg.mpr kn.le)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_physical_height_deficit_of_an_actual_one_sided_anchored_multigraph_below_a_true_plane_obeys_a_fourth_root_radial_growth_bound_on_every_ray_in_one_universal_fixed_width_sector
