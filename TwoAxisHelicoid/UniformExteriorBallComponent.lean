import TwoAxisHelicoid.PlanarExteriorBallComponent

namespace TwoAxisHelicoid
open Set Filter Metric Topology
open scoped Topology OnePoint Manifold

/-- A single compact-core bound works for all ball radii simultaneously.
This is the uniform geometry needed when the radius grows with the distance
from the topological core; there is no asymptotic or curvature assumption. Each connected open component
is represented by a relatively compact plane domain with preconnected
spherical complement; the statement allows critical radii. -/
theorem proper_ball_components_outside_fixed_core {M E : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    [NoncompactSpace M] [LocallyCompactSpace M] [NormedAddCommGroup E] [ProperSpace E] (X : M → E) (proper : IsProperMap X)
    {j : ℂ → OnePoint M} (emb : IsOpenEmbedding j) (inf : ∞∈range j) (extra : ∃ y, y∉range j)
    (exterior : ∀ c r p, IsPreconnected (connectedComponentIn (X ⁻¹' ball c r) p)ᶜ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (r : ℝ) (c : E), B+r≤‖c‖ → ∀ p : M, p∈X ⁻¹' ball c r →
      ∃ W : Set ℂ, IsOpen W ∧ IsConnected W ∧ IsCompact (closure W) ∧
        IsPreconnected ((OnePoint.some : ℂ → OnePoint ℂ) '' W)ᶜ ∧
        j '' W=(OnePoint.some : M → OnePoint M) '' connectedComponentIn (X ⁻¹' ball c r) p := by
  have K := ((OnePoint.isOpen_iff_of_mem' inf).mp emb.isOpen_range).1
  obtain ⟨T,size⟩ := (K.image proper.continuous).isBounded.exists_norm_le
  refine ⟨max T 0+1, by positivity, ?_⟩
  intro r c far p inside
  let A := X ⁻¹' closedBall c r
  have comp : IsCompact A := proper.isCompact_preimage (isCompact_closedBall _ _)
  have sub : (OnePoint.some : M → OnePoint M) '' A⊆range j := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra nx
    have n := size (X x) (mem_image_of_mem X nx)
    have d := norm_sub_norm_le c (X x)
    rw [← dist_eq_norm,dist_comm] at d
    have h : dist (X x) c≤r := hx
    linarith [le_max_left T 0]
  let V := connectedComponentIn (X ⁻¹' ball c r) p
  have vs : V⊆A := (connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)
  have vk := comp.of_isClosed_subset isClosed_closure (closure_minimal vs comp.isClosed)
  let Q := (OnePoint.some : M → OnePoint M) '' V
  let W := j ⁻¹' Q
  have qj : Q⊆range j := (image_mono vs).trans sub
  have eq : j '' W=Q := image_preimage_eq_of_subset qj
  have vo : IsOpen V := (isOpen_ball.preimage proper.continuous).connectedComponentIn
  have vc : IsConnected V := ⟨⟨p,mem_connectedComponentIn inside⟩,isPreconnected_connectedComponentIn⟩
  have fit : W ⊆ j ⁻¹' ((OnePoint.some : M → OnePoint M) '' A) := preimage_mono (image_mono vs)
  have bounded := emb.isEmbedding.isInducing.isCompact_preimage' (comp.image OnePoint.continuous_coe) sub
  refine ⟨W,((OnePoint.isOpen_image_coe).mpr vo).preimage emb.continuous,
    (vc.image _ OnePoint.continuous_coe.continuousOn).preimage_of_isOpenMap emb.injective emb.isOpenMap qj,
    bounded.of_isClosed_subset isClosed_closure (closure_minimal fit bounded.isClosed),?_,eq⟩
  exact chart_spherical_complement_preconnected emb qj (one_point_complement_of_relatively_compact vk (exterior c r p)) extra


end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.proper_ball_components_outside_fixed_core
