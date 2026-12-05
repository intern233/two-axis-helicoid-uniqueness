import TwoAxisHelicoid.PaperArbitrarilyShortPhysicalArcsCrossTwoApproachingMaterialSides
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology NNReal

/-- Inside each chosen material neighborhood of the attachment there is
an arbitrarily short original arc with both endpoints strictly inside the
critical sphere but in different open components. It reaches the exact
critical sphere between them. -/
theorem PhysicalFirstMergerSequence.arbitrarily_short_original_arcs_that_must_reach_first_sphere
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)(i:ℕ)
    {W:Set s.carrier}(near:W∈𝓝 (D.attach i))(ε:ℝ≥0)(ep:0<ε):
    let Y:=fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)
    let U:=Y ⁻¹' ball (0:E3) 1
    let C:=connectedComponentIn U core
    ∃γ:unitInterval→s.carrier,Continuous γ ∧ γ 0∈C ∧ γ 1∈U\closure C ∧ (∀t,γ t∈W) ∧
      LipschitzWith ε (Y ∘ γ) ∧ ∃t:unitInterval,‖Y (γ t)‖=1:=by
  intro Y U C
  obtain ⟨inside,outside⟩:=D.genuine_lower_material_on_both_sides_of_attachment i
  obtain ⟨γ,ct,left,right,stays,short⟩:=short_physical_arc_between_two_material_sets_approaching_same_point s (a i)
    (D.attach i) inside outside near ε ep
  refine ⟨γ,ct,left,right,stays,short,?_⟩
  have crosses:∃t:unitInterval,1≤‖Y (γ t)‖:=by
    by_contra! low
    have subset:range γ⊆U:=by rintro _ ⟨t,rfl⟩;exact mem_ball_zero_iff.mpr (low t)
    have joined:γ 1∈connectedComponentIn U (γ 0):=(isConnected_range ct).isPreconnected.subset_connectedComponentIn
      (mem_range_self 0) subset (mem_range_self 1)
    have eq:C=connectedComponentIn U (γ 0):=connectedComponentIn_eq left
    have endsInCore : γ 1 ∈ C := by rw [eq]; exact joined
    exact right.2 (subset_closure endsInCore)
  obtain ⟨v,high⟩:=crosses
  have start:‖Y (γ 0)‖<1:=mem_ball_zero_iff.mp (connectedComponentIn_subset U core left)
  have ch:Continuous (fun t=>‖Y (γ t)‖):=short.continuous.norm
  obtain ⟨t,_,value⟩:=isPreconnected_univ.intermediate_value (mem_univ (0:unitInterval)) (mem_univ v) ch.continuousOn
    (show 1∈Icc (‖Y (γ 0)‖) (‖Y (γ v)‖) from ⟨start.le,high⟩)
  exact ⟨t,value⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalFirstMergerSequence.arbitrarily_short_original_arcs_that_must_reach_first_sphere

