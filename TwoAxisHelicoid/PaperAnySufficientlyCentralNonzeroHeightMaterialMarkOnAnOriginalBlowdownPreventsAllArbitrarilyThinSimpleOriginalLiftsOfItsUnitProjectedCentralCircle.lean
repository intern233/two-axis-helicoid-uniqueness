import TwoAxisHelicoid.PaperAConnectedOriginalBallComponentCannotEscapeTheTrueCompactSideOfARemoteMaterialRimOrViolateItsPhysicalLinearHeightBounds
import TwoAxisHelicoid.PaperEveryShrinkingSequenceOfTrueMaterialDilationsCapturesAllPointsInOneUniformFixedSubballInTheCoreComponentOfTheUnitBall
import TwoAxisHelicoid.PaperEveryProjectedCircleAroundANonzeroSingularityInAnArbitrarilyOrientedTrueNormalPlaneHasNoClosedThinOriginalMaterialLift
import TwoAxisHelicoid.PaperRawEndLimit
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Linear access to the fixed core and the harmonic height bound on a true compact
side preclude thin circles surrounding a material mark of a different limiting height. -/
theorem any_sufficiently_central_supported_mark_at_nonzero_height_forces_a_positive_lower_bound_on_the_thickness_of_every_original_unit_projected_circle
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(un:‖n‖=1):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection un
    ∃ε>0,∀x∈D.L,‖x‖<ε → inner ℝ x n≠0 →
      ∃δ>0,∀ᶠ i in atTop,¬∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧
        (∀t,P (X i (γ t))=t) ∧ ∀t,|inner ℝ (X i (γ t)) n|≤δ:=by
  intro X P
  obtain ⟨core,B,_,cut⟩:=every_sufficiently_remote_simple_closed_original_material_curve_bounds_a_relatively_compact_side_containing_one_fixed_core_or_its_own_continuous_disk s
  obtain ⟨ε,ep,access⟩:=the_original_core_component_of_the_unit_ball_contains_every_sample_in_a_single_uniform_subball_at_all_sufficiently_small_scales s core D.atlas.positive D.shrinks
  refine ⟨ε,ep,?_⟩
  intro x xl xn xh
  let δ:=min ε |inner ℝ x n|/2
  have dp:0<δ:=half_pos (lt_min ep (abs_pos.mpr xh))
  have de:δ<ε:=(half_lt_self (lt_min ep (abs_pos.mpr xh))).trans_le (min_le_left _ _)
  have dh:δ< |inner ℝ x n|:=(half_lt_self (lt_min ep (abs_pos.mpr xh))).trans_le (min_le_right _ _)
  let W:Set E3:={y|‖y‖<ε ∧ δ< |inner ℝ y n|}
  have hc:Continuous (fun y:E3=>|inner ℝ y n|):=Continuous.abs (continuous_id.inner (continuous_const (y:=n)) : Continuous (fun y:E3=>inner ℝ y n))
  have op:IsOpen W:=(isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hc)
  have hits:=D.hits x xl W (op.mem_nhds ⟨xn,dh⟩)
  have bsmall:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa using D.shrinks.mul_const B
  refine ⟨δ,dp,?_⟩
  filter_upwards [access,hits,(tendsto_order.mp bsmall).2 1 zero_lt_one] with i ⟨coreInside,get⟩ ⟨q,marked⟩ low
  rintro ⟨γ,cont,circle,thin⟩
  have embed:IsEmbedding γ:=(IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨cont,fun v w e=>Subtype.ext ((circle v).symm.trans ((congrArg (fun p=>P (X i p)) e).trans (circle w))),fun k cl=>(cl.isCompact.image cont).isClosed⟩).isEmbedding
  have normR(t:sphere (0:ℂ) 1):1≤‖X i (γ t)‖:=by
    have distP:‖P (X i (γ t))-P 0‖≤dist (X i (γ t)) 0:=(the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights un _ _).1
    simpa only [map_zero,sub_zero,dist_zero_right,circle,mem_sphere_zero_iff_norm.mp t.property] using distP
  obtain ⟨Ω,oo,ck,edge,side⟩:=cut γ embed (by
    intro t
    have one:=normR t
    change 1≤‖a i • coordinateToEuclidean (s.position (γ t))‖ at one
    rw [norm_smul,Real.norm_of_nonneg (D.atlas.positive i).le] at one
    exact (mul_lt_mul_iff_right₀ (D.atlas.positive i)).mp (low.trans_le one))
  let T:=connectedComponentIn ((X i) ⁻¹' ball 0 1) core
  have miss:Disjoint T (frontier Ω):=by
    apply Set.disjoint_left.mpr
    intro p pt bd
    obtain ⟨t,rfl⟩:=edge bd
    have near:X i (γ t)∈ball 0 1:=connectedComponentIn_subset ((X i) ⁻¹' ball 0 1) core pt
    exact (normR t).not_gt (mem_ball_zero_iff.mp near)
  let H:E3→L[ℝ]ℝ:=a i • (innerSL ℝ n)
  have scale(p:s.carrier):H (coordinateToEuclidean (s.position p))=inner ℝ (X i p) n:=by
    change a i * inner ℝ n (coordinateToEuclidean (s.position p))=inner ℝ (a i • coordinateToEuclidean (s.position p)) n
    rw [real_inner_smul_left,real_inner_comm n]
  have slab(p:s.carrier)(po:p∈Ω):|inner ℝ (X i p) n|≤δ:=by
    apply abs_le.mpr
    rw [←scale]
    apply each_compact_open_side_of_a_continuous_material_rim_stays_in_the_physical_height_slab_of_that_rim s γ cont oo ck edge H _ p po
    intro t;rw [scale];exact abs_le.mp (thin t)
  have meets:(T∩Ω).Nonempty:=by
    rcases side with coreSide|⟨F,cF,bdy,ins⟩
    · exact ⟨core,coreInside,coreSide⟩
    · have cx:Continuous (X i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
      obtain ⟨w,wi,proj⟩:=every_continuous_disk_whose_boundary_is_a_positive_round_parameter_hits_its_center
        ((P.continuous.comp cx).comp_continuousOn cF) (c:=0) (r:=1) zero_lt_one (by
          intro t;change P (X i (F t))=0+(1:ℝ) • (t:ℂ);rw [bdy t,circle t,one_smul,zero_add])
      have height:=slab _ (ins w wi)
      have normBound:= (the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights un (X i (F w)) 0).2
      change P (X i (F w))=0 at proj
      change dist (X i (F w)) 0≤‖P (X i (F w))-P 0‖+|inner ℝ n (X i (F w))-inner ℝ n 0| at normBound
      rw [dist_zero_right,proj,map_zero,sub_zero,norm_zero,zero_add,inner_zero_right,sub_zero,real_inner_comm (X i (F w)) n] at normBound
      exact ⟨_,get _ (normBound.trans_lt (height.trans_lt de)),ins w wi⟩
  have locked:T⊆Ω:=a_preconnected_material_set_missing_the_frontier_of_an_open_side_stays_on_that_side_after_one_interior_mark oo (isPreconnected_connectedComponentIn) meets miss
  have qlow:=slab q (locked (get q marked.1))
  exact (show δ< |inner ℝ (X i q) n| from marked.2).not_ge qlow
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.any_sufficiently_central_supported_mark_at_nonzero_height_forces_a_positive_lower_bound_on_the_thickness_of_every_original_unit_projected_circle
