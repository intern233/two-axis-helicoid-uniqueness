import TwoAxisHelicoid.PaperThroughAnyLowMaterialSeedOfEveryFarOriginalCylinderBothSignedFullTurnsHaveActualLiftsInTheSameThinHeightBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- In the original surface, an entire signed projected turn lying above a
floor leads, in the very same open superlevel component, to a fixed positive
cone. The output aperture is independent of scale, floor and incoming turn. -/
theorem any_whole_original_material_turn_strictly_above_a_floor_on_a_far_physical_cylinder_can_be_followed_in_its_own_positive_component_to_a_uniform_positive_cone
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃b>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀θ:OrientationCircle,∀sign:ℝ,sign=1 ∨ sign= -1 →
    ∀c:ℝ,|c|<b → ∀κ:C(unitInterval,s.carrier),
    let H:=fun v:s.carrier=>inner ℝ (a • X v) m
    (∀t:unitInterval,P (a • X (κ t))=orientationRay (θ+((sign*t.val:ℝ):OrientationCircle)) ∧ c<H (κ t)) →
    H (κ 0)<H (κ 1) →
    ∃q∈connectedComponentIn {v:s.carrier|c<H v} (κ 0),‖P (a • X q)‖=1 ∧ b≤H q:=by
  intro X P
  obtain ⟨η,ηp,δ₁,p₁,sep⟩:=at_each_fixed_sufficiently_far_equatorial_annulus_of_the_original_surface_all_actual_distinct_points_of_each_horizontal_fiber_in_its_true_height_cone_have_a_common_positive_physical_height_separation s normal mu fixed
  obtain ⟨b,bp,δ₂,p₂,lift⟩:=at_every_sufficiently_far_original_cylinder_each_low_material_mark_admits_an_actual_entire_turn_in_either_prescribed_angular_orientation_inside_one_fixed_thin_height_band s normal mu fixed ηp
  let A:=min b η
  have Ap:0<A:=lt_min bp ηp
  refine ⟨A,Ap,min δ₁ δ₂,lt_min p₁ p₂,?_⟩
  intro a ab θ sign sg c cb κ H path up
  obtain ⟨d,dp,gap⟩:=sep a ⟨ab.1,ab.2.trans_le (min_le_left _ _)⟩ 1
  let U:={v:s.carrier|c<H v}
  let K:=connectedComponentIn U (κ 0)
  let foot:=fun t:unitInterval=>orientationRay (θ+((sign*t.val:ℝ):OrientationCircle))
  have foot0:foot 0=orientationRay θ:=by simp [foot]
  have foot1:foot 1=orientationRay θ:=by
    change orientationRay (θ+((sign*1:ℝ):OrientationCircle))=_
    rcases sg with eq|eq
    · rw [eq,mul_one,AddCircle.coe_period,add_zero]
    · rw [eq,mul_one,AddCircle.coe_neg,AddCircle.coe_period,neg_zero,add_zero]
  have unit(t:unitInterval):‖foot t‖=1:=orientationRay_norm _
  have inside(γ:C(unitInterval,s.carrier))(positive:∀t,c<H (γ t)):
      range γ⊆connectedComponentIn U (γ 0):=(isPreconnected_range γ.continuous).subset_connectedComponentIn (mem_range_self 0) (by rintro _ ⟨t,rfl⟩;exact positive t)
  by_contra! none
  have low(q:s.carrier)(qK:q∈K)(f:‖P (a • X q)‖=1):H q<A:=none q qK f
  have win(p:s.carrier)(size:‖P (a • X p)‖=1)(lowp:|H p|<η):
      ‖P (a • X p)‖∈Icc (1:ℝ) 1 ∧ |H p|≤8*η*‖P (a • X p)‖:=by
    rw [size,mul_one]
    exact ⟨⟨le_rfl,le_rfl⟩,by linarith only [lowp,ηp]⟩
  let Good:=fun γ:C(unitInterval,s.carrier)=>
    (∀t:unitInterval, P (a • X (γ t))=foot t ∧ c<H (γ t) ∧ |H (γ t)|<η ∧ γ t∈K) ∧ H (γ 0)<H (γ 1)
  have first:Good κ:=by
    refine ⟨?_,up⟩
    intro t
    have pos:κ t∈K:=inside κ (fun t=>(path t).2) (mem_range_self t)
    have small:=low _ pos ((congrArg norm (path t).1).trans (unit t))
    exact ⟨(path t).1,(path t).2,abs_lt.mpr ⟨by linarith only [(abs_lt.mp cb).1,(path t).2,min_le_right b η],small.trans_le (min_le_right _ _)⟩,pos⟩
  have Hc:Continuous H:=((Homeomorph.smulOfNeZero a ab.1.ne').continuous.comp (surfaceCartesianEquiv.symm.continuous.comp s.closedEmbedding.continuous)).inner continuous_const
  have step(γ:C(unitInterval,s.carrier))(ok:Good γ):
      ∃β:C(unitInterval,s.carrier),Good β ∧ H (γ 1)+d≤H (β 1):=by
    have endp:=ok.1 1
    have size:‖P (a • X (γ 1))‖=1:=(congrArg norm endp.1).trans (unit _)
    have low₁:=low _ endp.2.2.2 size
    have little:|H (γ 1)|<b:=abs_lt.mpr ⟨by linarith only [(abs_lt.mp cb).1,endp.2.1,min_le_left b η],low₁.trans_le (min_le_left _ _)⟩
    obtain ⟨β,start,travel⟩:=lift a ⟨ab.1,ab.2.trans_le (min_le_right _ _)⟩ θ (γ 1) little (endp.1.trans foot1) sign sg
    have distance(t:unitInterval)(neq:H (γ t)≠H (β t)):d≤|H (β t)-H (γ t)|:=by
      have v:=ok.1 t
      have w:=travel t
      have unequal:β t≠γ t:=fun eq=>neq (congrArg H eq.symm)
      exact gap _ (win _ ((congrArg norm w.1).trans (unit t)) w.2) _ (win _ ((congrArg norm v.1).trans (unit t)) v.2.2.1) unequal (w.1.trans v.1.symm)
    have startOrder:H (γ 0)<H (β 0):=by rw [start];exact ok.2
    have order:=two_continuous_real_material_levels_with_a_uniform_gap_whenever_distinct_keep_their_order_on_an_entire_connected_parameter_space (Hc.comp γ.continuous) (Hc.comp β.continuous) dp distance startOrder
    change ∀t:unitInterval,H (γ t)<H (β t) at order
    have above(t:unitInterval):c<H (β t):=(ok.1 t).2.1.trans (order t)
    have bK:β 0∈K:=start ▸ endp.2.2.2
    have Ksame:K=connectedComponentIn U (β 0):=connectedComponentIn_eq bK
    have pay:=distance 1 (order 1).ne
    rw [abs_of_nonneg (sub_nonneg.mpr (order 1).le)] at pay
    refine ⟨β,⟨fun t=>⟨(travel t).1,above t,(travel t).2,Ksame ▸ inside β above (mem_range_self t)⟩,?_⟩,by linarith only [pay]⟩
    rw [start];exact order 1
  have walk(k:ℕ):∃γ:C(unitInterval,s.carrier),Good γ ∧ H (κ 1)+(k:ℝ)*d≤H (γ 1):=by
    induction k with
    | zero => exact ⟨κ,first,by simp⟩
    | succ k ih =>
      obtain ⟨γ,ok,advance⟩:=ih
      obtain ⟨β,ok',more⟩:=step γ ok
      exact ⟨β,ok',by rw [Nat.cast_succ,add_mul,one_mul];linarith only [advance,more]⟩
  obtain ⟨k,hk⟩:=exists_nat_gt ((A-H (κ 1))/d)
  obtain ⟨γ,ok,advance⟩:=walk k
  have upper:=low _ (ok.1 1).2.2.2 ((congrArg norm (ok.1 1).1).trans (unit 1))
  have big:=(div_lt_iff₀ dp).mp hk
  linarith only [upper,advance,big]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_whole_original_material_turn_strictly_above_a_floor_on_a_far_physical_cylinder_can_be_followed_in_its_own_positive_component_to_a_uniform_positive_cone
