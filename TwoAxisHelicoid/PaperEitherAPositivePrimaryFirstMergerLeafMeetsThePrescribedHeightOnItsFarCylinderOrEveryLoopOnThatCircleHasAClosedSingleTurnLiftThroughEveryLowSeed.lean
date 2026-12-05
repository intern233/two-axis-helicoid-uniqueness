import TwoAxisHelicoid.PaperAnyProjectedPathOnAFarFixedCylinderLiftsOnTheSamePossiblyUnboundedPositivePrimaryLeafUntilThatLeafHitsThePrescribedHeightOnTheVerySameCylinder
import TwoAxisHelicoid.PaperInALocallyInjectivelyProjectedOrderedSurfaceFiniteUpperTailsOfTheFiberForbidAnyUpwardMonodromyForALoopLiftedFromEveryPoint
set_option maxHeartbeats 1300000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Even with no upper flat plane and no global bound on the leaf, an
actual low leaf either reaches the chosen regular height on its far
cylinder or has closed lifts there of all based loops, including one turn. -/
theorem below_a_nonflat_positive_height_every_low_primary_first_merger_seed_on_a_far_cylinder_meets_that_height_on_the_cylinder_or_has_closed_lifts_of_every_based_projected_loop :
    ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3},
    IsFlatBlowdownPlane D.atlas n 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
    ∀c>0,(∀d∈Ioc (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n d) →
    ∃R>0,∀y∈D.L\D.P,R<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) c →
    (∃v∈D.atlas.leaf y,inner ℝ v n=c ∧ ‖P v‖=‖P y‖) ∨
    ∀β:C(unitInterval,ℂ),β 0=P y → β 1=β 0 → (∀t,‖β t‖=‖P y‖) →
      ∃γ:C(unitInterval,E3),γ 0=y ∧ γ 1=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=β t ∧ inner ℝ (γ t) n<c := by
  classical
  intro s core a D n flat ν normal P pn split c cp gap
  obtain ⟨R,rp,lifting⟩:=any_far_cylinder_path_lifts_on_the_same_positive_first_merger_leaf_below_the_target_unless_that_leaf_meets_the_target_on_the_same_cylinder D flat P pn split cp
  obtain ⟨U,_,loc⟩:=far_enough_from_the_axis_the_horizontal_projection_is_injective_on_a_spatial_neighborhood_of_every_bounded_nonflat_height_point_of_a_first_merger_support D flat normal P pn split cp
  obtain ⟨T,_,counts⟩:=in_every_compact_exterior_window_of_regular_nonflat_levels_the_entire_first_merger_support_has_a_uniform_finite_bound_on_all_projection_fibers D flat normal P pn split cp
  refine ⟨max R (max U T),rp.trans_le (le_max_left _ _),?_⟩
  intro y yr far yh
  by_cases hit:∃v∈D.atlas.leaf y,inner ℝ v n=c ∧ ‖P v‖=‖P y‖
  · exact Or.inl hit
  right
  let h:=fun x:E3=>inner ℝ x n
  have hc:Continuous h:=continuous_id.inner continuous_const
  let r:=‖P y‖
  have rR:R<r:=(le_max_left _ _).trans_lt far
  have rU:U<r:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt far
  have rT:T<r:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt far
  have positive(z:E3)(hz:z∈D.atlas.leaf y):0<h z:=((a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.atlas.mem_leaf_self _)))) z hz
  let S:={z:E3|z∈D.atlas.leaf y ∧ ‖P z‖=r ∧ h z<c}
  let H:=fun z:S=>h z.val
  let π₀:=fun z:S=>P z.val
  have inj(z:S):∃W∈𝓝 z,InjOn π₀ W:=by
    have pos:=positive _ z.property.1
    have hs:=z.property.2.2
    obtain ⟨W,wn,actual⟩:=loc z.val (D.atlas.leaf_subset_regular yr z.property.1) (z.property.2.1 ▸ rU) (by change |h z.val|≤c;rw [abs_of_pos pos];exact hs.le) (gap _ ⟨pos,hs.le⟩)
    refine ⟨Subtype.val ⁻¹' W,continuous_subtype_val.continuousAt.preimage_mem_nhds wn,?_⟩
    intro u hu v hv e
    exact Subtype.ext (actual ⟨hu,(D.atlas.leaf_subset_regular yr u.property.1).1⟩ ⟨hv,(D.atlas.leaf_subset_regular yr v.property.1).1⟩ e)
  have sep(u v:S)(eq:π₀ u=π₀ v)(height:H u=H v):u=v:=by
    have bound:=split (u.val-v.val)
    rw [map_sub,show P u.val=P v.val from eq,sub_self,norm_zero,inner_sub_left,show inner ℝ u.val n=inner ℝ v.val n from height,sub_self,abs_zero,add_zero] at bound
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp bound))
  have paths(β:C(unitInterval,ℂ))(radius:∀t,‖β t‖=r)(z:S)(p0:π₀ z=β 0):
      ∃g:C(unitInterval,S),g 0=z ∧ ∀t,π₀ (g t)=β t:=by
    have same:=z.property.2.1
    have eq:D.atlas.leaf z.val=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun ds=>Set.disjoint_left.mp ds (D.atlas.mem_leaf_self _) z.property.1
    have absence:¬∃v∈D.atlas.leaf z.val,inner ℝ v n=c ∧ ‖P v‖=‖P z.val‖:=by
      rintro ⟨v,vl,ht,rad⟩;exact hit ⟨v,eq ▸ vl,ht,rad.trans same⟩
    obtain ⟨γ,g0,edges⟩:=((lifting z.val (D.atlas.leaf_subset_regular yr z.property.1) (same ▸ rR) ⟨positive _ z.property.1,z.property.2.2⟩).resolve_left absence) β p0.symm (fun t=>(radius t).trans same.symm)
    let g(t:unitInterval):S:=⟨γ t,eq ▸ (edges t).1,(congrArg norm (edges t).2.1).trans (radius t),(edges t).2.2⟩
    exact ⟨⟨g,Continuous.subtype_mk γ.continuous _⟩,Subtype.ext g0,fun t=>(edges t).2.1⟩
  have rank(z:S):∃N:ℕ,∀k:ℕ,∀u:Fin k→S,Injective u → (∀j,π₀ (u j)=π₀ z ∧ H z≤H (u j)) → k≤N:=by
    let K:=closedBall (0:E3) (r+c) ∩ ({v:E3|P v=π₀ z} ∩ h ⁻¹' Icc (H z) c)
    have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right ((isClosed_eq P.continuous continuous_const).inter (isClosed_Icc.preimage hc))
    have low:=positive _ z.property.1
    obtain ⟨N,bound⟩:=counts K ck (by
      intro v hv
      obtain ⟨pv,l,u⟩:=hv.1.2
      have rad:‖P v‖=r:=(congrArg norm pv).trans z.property.2.1
      exact ⟨rad ▸ rT,by change |h v|≤c;rw [abs_of_pos (low.trans_le l)];exact u,gap _ ⟨low.trans_le l,u⟩⟩)
    refine ⟨N,?_⟩
    intro k u ui tests
    apply bound (π₀ z) k (fun j=>(u j).val) (Subtype.val_injective.comp ui)
    intro j
    have sh:|h (u j).val|≤c:=by rw [abs_of_pos (positive _ (u j).property.1)];exact (u j).property.2.2.le
    have size:‖(u j).val‖≤r+c:=(split _).trans (by rw [(u j).property.2.1];exact add_le_add le_rfl sh)
    exact ⟨⟨⟨mem_closedBall_zero_iff.mpr size,(tests j).1,(tests j).2,(u j).property.2.2.le⟩,(D.atlas.leaf_subset_regular yr (u j).property.1).1⟩,(tests j).1⟩
  intro β start loop radius
  let seed:S:=⟨y,D.atlas.mem_leaf_self _,rfl,yh.2⟩
  obtain ⟨g,g0,proj⟩:=paths β radius seed start.symm
  have stop(α:C(unitInterval,ℂ))(rad:∀t,‖α t‖=r)(closed:α 1=α 0)(G:C(unitInterval,S))(chart:∀t,π₀ (G t)=α t):H (G 1)≤H (G 0):=by
    apply every_lift_of_a_loop_with_locally_injective_projection_and_finite_vertical_upper_tails_ends_no_higher_than_its_start π₀ H (hc.comp continuous_subtype_val) inj sep α closed (paths α rad) G chart
    simpa only [←chart 0] using rank (G 0)
  have fw:=stop β radius loop g proj
  let rev:C(unitInterval,unitInterval):=⟨unitInterval.symm,unitInterval.continuous_symm⟩
  have bw:=stop (β.comp rev) (fun t=>radius _) (by simpa [rev] using loop.symm) (g.comp rev) (fun t=>proj _)
  have eq:g 1=g 0:=sep _ _ ((proj 1).trans (loop.trans (proj 0).symm)) (le_antisymm fw (by simpa [rev] using bw))
  exact ⟨⟨fun t=>(g t).val,continuous_subtype_val.comp g.continuous⟩,congrArg Subtype.val g0,congrArg Subtype.val (eq.trans g0),fun t=>⟨(g t).property.1,proj t,(g t).property.2.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.below_a_nonflat_positive_height_every_low_primary_first_merger_seed_on_a_far_cylinder_meets_that_height_on_the_cylinder_or_has_closed_lifts_of_every_based_projected_loop
