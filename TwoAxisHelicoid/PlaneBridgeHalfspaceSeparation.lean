import TwoAxisHelicoid.BridgeSphereCrossingSigns
import TwoAxisHelicoid.FilledPathScalarCrossing
import TwoAxisHelicoid.OpenEmbeddingCompactBoundary

namespace TwoAxisHelicoid
open Complex Set Metric Topology

/-- The actual two separated ball branches, joined through the
forward bridge, cannot also be joined through the backward
half-space in the plane-parametrized minimal disk. The compact
filling and its double-sphere point are constructed from the two
paths. No Jordan simplicity, level-set arc, curvature estimate,
or separation conclusion is assumed. -/
theorem plane_minimal_bridge_halfspace_separation {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : ℂ → M} (parameter : IsOpenEmbedding χ)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ z, |Y (χ z) 2|≤r/200)
    {a b : ℂ} (aNear : ‖coordinateToEuclidean (Y (χ a))‖<r)
    (bNear : ‖coordinateToEuclidean (Y (χ b))‖<r)
    (separate : connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} (χ a)≠
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} (χ b))
    (bridge : JoinedIn {z | χ z∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
      ‖coordinateToEuclidean (Y (χ z)-horizontalBridgeCenter B)‖<5*B/4} a b) :
    ¬JoinedIn {z | Y (χ z) 0<4*r} a b := by
  intro backward
  have bp : 0<B := by linarith
  have rb : r<B := by linarith
  let X := Y ∘ χ
  have continuousX : Continuous X := continuousY.comp parameter.continuous
  let f := fun z : ℂ => ‖coordinateToEuclidean (X z)‖-B
  let g := fun z : ℂ => ‖coordinateToEuclidean (X z-horizontalBridgeCenter B)‖-2*B
  have cf : Continuous f := (coordinateToEuclidean.continuous.comp continuousX).norm.sub continuous_const
  have cg : Continuous g := (coordinateToEuclidean.continuous.comp
    (continuousX.sub continuous_const)).norm.sub continuous_const
  have aNegative : f a<0 := sub_neg.mpr (aNear.trans rb)
  have bNegative : f b<0 := sub_neg.mpr (bNear.trans rb)
  have apart : connectedComponentIn {z | f z<0} a≠
      connectedComponentIn {z | f z<0} b := by
    intro same
    let C := connectedComponentIn {z | f z<0} a
    have member : b∈C := by
      change b∈connectedComponentIn {z | f z<0} a
      rw [same]
      exact mem_connectedComponentIn bNegative
    have conn : IsPreconnected (χ '' C) := isPreconnected_connectedComponentIn.image
      χ parameter.continuous.continuousOn
    have sub : χ '' C⊆{q | ‖coordinateToEuclidean (Y q)‖<B} := by
      rintro q ⟨z,hz,rfl⟩
      have negative : ‖coordinateToEuclidean (Y (χ z))‖-B<0 :=
        connectedComponentIn_subset {z | f z<0} a hz
      exact sub_neg.mp negative
    have inComponent := conn.subset_connectedComponentIn
      (show χ a∈χ '' C from ⟨a,mem_connectedComponentIn aNegative,rfl⟩) sub
      (show χ b∈χ '' C from ⟨b,member,rfl⟩)
    exact separate (connectedComponentIn_eq inComponent)
  obtain ⟨γ,hγ⟩ := bridge
  obtain ⟨η,hη⟩ := backward
  have firstSign : ∀ t, f (γ t)=0 → g (γ t)<0 := by
    intro t zero
    have sphere : ‖coordinateToEuclidean (Y (χ (γ t)))‖=B := sub_eq_zero.mp zero
    apply sub_neg.mpr
    rcases hγ t with tube | ball
    · exact bridge_tube_first_sphere_inside_second positive gap (thin _) sphere tube
    · exact ball.trans (by linarith)
  have secondSign : ∀ t, f (η t)=0 → 0<g (η t) := by
    intro t _
    exact sub_pos.mpr (bridge_halfspace_outside_second positive gap (hη t))
  let U := {z : ℂ | X z 0<4*r ∨ |X z 1|<4*r ∨
    ‖coordinateToEuclidean (X z-horizontalBridgeCenter B)‖<5*B/4}
  have openU : IsOpen U :=
    (isOpen_lt ((continuous_apply 0).comp continuousX) continuous_const).union
      ((isOpen_lt (((continuous_apply 1).comp continuousX).abs) continuous_const).union
        (isOpen_lt (coordinateToEuclidean.continuous.comp
          (continuousX.sub continuous_const)).norm continuous_const))
  have firstInside : ∀ t, γ t∈U := by
    intro t
    rcases hγ t with tube | ball
    · exact Or.inr (Or.inl (horizontal_bridge_tube_transverse_bound tube))
    · exact Or.inr (Or.inr ball)
  have secondInside : ∀ t, η t∈U := fun t => Or.inl (hη t)
  obtain ⟨D,compactD,boundaryD,z,zD,firstZero,secondZero⟩ :=
    compact_filled_path_scalar_crossing cf cg aNegative bNegative apart γ η
      firstSign secondSign openU firstInside secondInside
  let K := χ '' D
  have compactK : IsCompact K := compactD.image parameter.continuous
  have thinK : ∀ q∈K, |Y q 2|≤r/200 := by
    rintro q ⟨w,hw,rfl⟩
    exact thin w
  have edgeK : ∀ q∈frontier K, Y q 0≤4*r ∨ |Y q 1|≤4*r ∨
      ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖≤5*B/4 := by
    intro q hq
    change q∈frontier (χ '' D) at hq
    rw [open_embedding_frontier_compact_image parameter compactD] at hq
    obtain ⟨w,hw,rfl⟩ := hq
    rcases boundaryD hw with left | strip | ball
    · exact Or.inl left.le
    · exact Or.inr (Or.inl strip.le)
    · exact Or.inr (Or.inr ball.le)
  exact compact_minimal_thin_bridge_spheres_disjoint continuousY regular minimal compactK
    positive gap thinK edgeK (χ z) ⟨z,zD,rfl⟩
    ⟨sub_eq_zero.mp firstZero,sub_eq_zero.mp secondZero⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.plane_minimal_bridge_halfspace_separation
