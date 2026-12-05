import TwoAxisHelicoid.PaperEveryActualRectifiableMaterialCurveSeparatingALargeCompactCoreHasLengthExceedingAnyFixedMultipleOfItsLeastPhysicalRadius
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Topology Manifold InnerProductSpace Metric MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal unitInterval

/-- One fixed marked material point suffices. Every continuous trace beyond
the indicated radius carrying the frontier of a relatively compact open
side containing that point has physical variation greater than A times R. -/
theorem actual_material_separators_around_one_fixed_point_have_superlinear_physical_length_at_every_sufficiently_large_inner_radius
    (s:PaperSurface)(o:s.carrier)(A:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    ∃B>0,∀R≥B,∀Ω:Set s.carrier,IsOpen Ω→IsCompact (closure Ω) → o ∈ Ω →
      ∀γ:C(unitInterval,s.carrier),frontier Ω⊆range γ→(∀t,R≤‖X (γ t)‖)→
      ENNReal.ofReal (A*R)<eVariationOn (X ∘ γ) univ:=by
  intro X
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨b,_,B,_,bound⟩:=every_material_curve_enclosing_a_large_enough_original_core_has_length_greater_than_any_linear_multiple_of_its_inner_physical_radius s A
  let K:=X ⁻¹' closedBall 0 b
  obtain ⟨D,_,capture⟩:=compact_set_eventually_in_distinguished_ball_component X emb.continuous o
    (show IsCompact K from emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  let H:=max (max D B) ‖X o‖+1
  have positive:0<H:=by dsimp [H];linarith only [le_max_right (max D B) ‖X o‖,norm_nonneg (X o)]
  refine ⟨H,positive,?_⟩
  intro R rb Ω op comp mark γ edge far
  have lower:R≥B:=by dsimp [H] at rb;linarith only [rb,le_max_right D B,le_max_left (max D B) ‖X o‖]
  apply bound R lower Ω op comp _ γ edge far
  intro p hp
  let V:=connectedComponentIn (X ⁻¹' ball 0 R) o
  have core:K⊆V:=capture R (by dsimp [H] at rb;linarith only [rb,le_max_left D B,le_max_left (max D B) ‖X o‖])
  have oo:o∈V:=mem_connectedComponentIn (show o∈X ⁻¹' ball 0 R from mem_ball_zero_iff.mpr (by dsimp [H] at rb;linarith only [rb,le_max_right (max D B) ‖X o‖]))
  have side:V⊆Ω:=by
    apply (show IsPreconnected V from isPreconnected_connectedComponentIn).subset_of_closure_inter_subset op ⟨o,oo,mark⟩
    intro q hq
    by_contra miss
    have qf:q∈frontier Ω:=by rw [frontier,op.interior_eq];exact ⟨hq.1,miss⟩
    obtain ⟨t,eq⟩:=edge qf
    have small:‖X q‖<R:=mem_ball_zero_iff.mp (connectedComponentIn_subset (X ⁻¹' ball 0 R) o hq.2)
    exact small.not_ge (eq ▸ far t)
  exact side (core (mem_closedBall_zero_iff.mpr hp))

/-- Every escaping family of such traces has normalized physical length
tending to infinity, also allowing curves of infinite variation. -/
theorem physical_variation_divided_by_inner_radius_tends_to_infinity_for_every_escaping_family_of_material_separators
    (s:PaperSurface)(o:s.carrier){ι:Type*}{l:Filter ι}
    (R:ι→ℝ)(escape:Tendsto R l atTop)(Ω:ι→Set s.carrier)(γ:ι→C(unitInterval,s.carrier))
    (geometric:∀ᶠ i in l,IsOpen (Ω i) ∧ IsCompact (closure (Ω i)) ∧ o∈Ω i ∧
      frontier (Ω i)⊆range (γ i) ∧ ∀t,R i≤‖coordinateToEuclidean (s.position (γ i t))‖):
    Tendsto (fun i=>eVariationOn ((coordinateToEuclidean ∘ s.position) ∘ γ i) univ / ENNReal.ofReal (R i)) l (𝓝 ⊤):=by
  apply ENNReal.tendsto_nhds_top_iff_nat.mpr
  intro k
  obtain ⟨B,bp,bound⟩:=actual_material_separators_around_one_fixed_point_have_superlinear_physical_length_at_every_sufficiently_large_inner_radius s o (k:ℝ)
  filter_upwards [escape.eventually (eventually_ge_atTop B),geometric] with i large h
  have rp:=bp.trans_le large
  have off:=bound (R i) large (Ω i) h.1 h.2.1 h.2.2.1 (γ i) h.2.2.2.1 h.2.2.2.2
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast] at off
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr rp)) (Or.inl ENNReal.ofReal_ne_top)).mpr off
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_material_separators_around_one_fixed_point_have_superlinear_physical_length_at_every_sufficiently_large_inner_radius
#print axioms TwoAxisHelicoid.Paper.physical_variation_divided_by_inner_radius_tends_to_infinity_for_every_escaping_family_of_material_separators
